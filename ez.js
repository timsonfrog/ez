// ==UserScript==
// @name         [N]yx Chess.com Best Move Dots + Autoplay + Elo Soften
// @namespace    https://nyx.local/
// @version      1.9.5
// @description  Local Stockfish ASM.js dots + autoplay. Real low-Elo play: Skill+UCI_Elo always applied, aggressive soft picks, lower depth at low targets. ASM Stockfish 19.
// @author       [N]yx
// @match        https://www.chess.com/*
// @match        https://chess.com/*
// @grant        GM_xmlhttpRequest
// @connect      unpkg.com
// @connect      cdn.jsdelivr.net
// @run-at       document-idle
// ==/UserScript==

(function () {
  'use strict';

  const DEPTH = 12;
  const POLL_MS = 1200;
  const SEARCH_TIMEOUT_MS = 28000;
  const STUCK_RESET_MS = 30000;
  const DOT_SIZE = 3;
  const AUTOPLAY_INTERVAL_MS = 2000;
  let ELO_OFFSET = 400;           // adjustable in UI
  const ELO_FLOOR = 1320;
  const ELO_CEIL = 3190;
  const MULTIPV = 4;
  let SECOND_BEST_CHANCE = 0.55;
  // style: balanced | aggro | solid — changes Contempt + pick bias
  let playStyle = 'balanced';

  const ENGINE_JS =
    'https://unpkg.com/stockfish@19.0.1/bin/stockfish-19-asm.js';

  const PIECE_MAP = {
    wp: 'P', wn: 'N', wb: 'B', wr: 'R', wq: 'Q', wk: 'K',
    bp: 'p', bn: 'n', bb: 'b', br: 'r', bq: 'q', bk: 'k'
  };

  let lastFen = '';
  let analyzing = false;
  let analyzeStartedAt = 0;
  let statusEl = null;
  let panelEl = null;
  let eloEl = null;
  let reqId = 0;
  let engine = null;
  let engineReady = false;
  let engineLoading = false;
  let pendingResolve = null;
  let pendingReject = null;
  let pendingTimer = null;
  let lastScore = '';
  let bootAttempts = 0;
  let autoplay = false;
  let autoplayTimer = null;
  let lastPlayedFen = '';
  let lastBestUci = null;
  let lastCandidates = [];
  let playingMove = false;

  let randomDelay = false;
  let randomMinMs = 2000;
  let randomMaxMs = 3000;

  let softMode = true;
  let detectedElo = null;
  let targetElo = 1800;
  let manualTargetElo = null;   // if set, ignore board auto
  let autoEloFromBoard = true;  // default: board + offset
  let lastAppliedElo = null;
  let mpvLines = {};
  // 'auto' | 'w' | 'b' — forced side for FEN + my-turn
  let myColor = 'auto';

  function ensureUI() {
    if (panelEl) return;

    panelEl = document.createElement('div');
    panelEl.id = 'nyx-chess-panel';
    Object.assign(panelEl.style, {
      position: 'fixed',
      bottom: '12px',
      left: '12px',
      zIndex: '2147483646',
      background: 'rgba(0,0,0,0.85)',
      color: '#9f9',
      font: '11px/1.35 monospace',
      padding: '8px 10px',
      borderRadius: '8px',
      pointerEvents: 'auto',
      opacity: '0.95',
      userSelect: 'none',
      display: 'flex',
      flexDirection: 'column',
      gap: '6px',
      minWidth: '220px',
      boxShadow: '0 2px 12px rgba(0,0,0,0.45)'
    });

    statusEl = document.createElement('div');
    statusEl.id = 'nyx-chess-status';
    statusEl.style.cursor = 'pointer';
    statusEl.title = 'click to force reset';
    statusEl.textContent = '[N] boot…';
    statusEl.addEventListener('click', forceReset);

    eloEl = document.createElement('div');
    eloEl.id = 'nyx-chess-elo';
    eloEl.style.color = '#8cf';
    eloEl.style.fontSize = '11px';
    eloEl.textContent = 'elo: —  target: —';

    const rowAuto = document.createElement('div');
    Object.assign(rowAuto.style, { display: 'flex', alignItems: 'center', gap: '8px' });

    const labelAuto = document.createElement('span');
    labelAuto.textContent = 'autoplay';
    labelAuto.style.color = '#aaa';

    const toggleAuto = document.createElement('button');
    toggleAuto.id = 'nyx-autoplay-btn';
    Object.assign(toggleAuto.style, {
      background: '#222', color: '#f66', border: '1px solid #444',
      borderRadius: '4px', padding: '3px 10px', font: '11px monospace',
      cursor: 'pointer', minWidth: '42px'
    });
    toggleAuto.textContent = 'OFF';
    toggleAuto.title = 'toggle autoplay';
    toggleAuto.addEventListener('click', (e) => {
      e.stopPropagation();
      setAutoplay(!autoplay);
    });

    rowAuto.appendChild(labelAuto);
    rowAuto.appendChild(toggleAuto);

    const rowSoft = document.createElement('div');
    Object.assign(rowSoft.style, { display: 'flex', alignItems: 'center', gap: '8px' });

    const labelSoft = document.createElement('span');
    labelSoft.textContent = 'soft (2nd+)';
    labelSoft.style.color = '#aaa';

    const toggleSoft = document.createElement('button');
    toggleSoft.id = 'nyx-soft-btn';
    Object.assign(toggleSoft.style, {
      background: '#222', color: '#6f6', border: '1px solid #363',
      borderRadius: '4px', padding: '3px 10px', font: '11px monospace',
      cursor: 'pointer', minWidth: '42px'
    });
    toggleSoft.textContent = 'ON';
    toggleSoft.title = 'pick 2nd/3rd best sometimes + limit engine Elo';
    toggleSoft.addEventListener('click', (e) => {
      e.stopPropagation();
      setSoftMode(!softMode);
    });

    rowSoft.appendChild(labelSoft);
    rowSoft.appendChild(toggleSoft);

    // --- my color + rethink ---
    const rowSide = document.createElement('div');
    Object.assign(rowSide.style, {
      display: 'flex', alignItems: 'center', gap: '6px', flexWrap: 'wrap'
    });
    const labelSide = document.createElement('span');
    labelSide.textContent = 'i play';
    labelSide.style.color = '#aaa';

    function makeSideBtn(id, label, val) {
      const b = document.createElement('button');
      b.id = id;
      b.textContent = label;
      b.dataset.color = val;
      Object.assign(b.style, {
        background: '#222', color: '#aaa', border: '1px solid #444',
        borderRadius: '4px', padding: '3px 8px', font: '11px monospace',
        cursor: 'pointer'
      });
      b.addEventListener('click', (e) => {
        e.stopPropagation();
        setMyColor(val);
      });
      return b;
    }
    const btnAuto = makeSideBtn('nyx-side-auto', 'auto', 'auto');
    const btnW = makeSideBtn('nyx-side-w', 'white', 'w');
    const btnB = makeSideBtn('nyx-side-b', 'black', 'b');

    const rethinkBtn = document.createElement('button');
    rethinkBtn.id = 'nyx-rethink';
    rethinkBtn.textContent = 'rethink';
    rethinkBtn.title = 'force re-analyze this position';
    Object.assign(rethinkBtn.style, {
      background: '#222', color: '#fc6', border: '1px solid #664',
      borderRadius: '4px', padding: '3px 10px', font: '11px monospace',
      cursor: 'pointer', marginLeft: '4px'
    });
    rethinkBtn.addEventListener('click', (e) => {
      e.stopPropagation();
      forceRethink();
    });

    rowSide.appendChild(labelSide);
    rowSide.appendChild(btnAuto);
    rowSide.appendChild(btnW);
    rowSide.appendChild(btnB);
    rowSide.appendChild(rethinkBtn);

    // --- direct target elo ---
    const rowElo = document.createElement('div');
    Object.assign(rowElo.style, {
      display: 'flex', alignItems: 'center', gap: '6px', flexWrap: 'wrap'
    });
    const labelTgt = document.createElement('span');
    labelTgt.textContent = 'target elo';
    labelTgt.style.color = '#aaa';
    const tgtInput = document.createElement('input');
    tgtInput.id = 'nyx-target-elo';
    tgtInput.type = 'number';
    tgtInput.min = '100';
    tgtInput.max = '3200';
    tgtInput.step = '50';
    tgtInput.value = String(targetElo != null ? targetElo : 1800);
    Object.assign(tgtInput.style, {
      width: '64px', background: '#111', color: '#8cf',
      border: '1px solid #444', borderRadius: '3px',
      padding: '2px 4px', font: '11px monospace', textAlign: 'center'
    });
    tgtInput.title = 'engine strength 100–3200 (SF clamps ~1320–3190)';
    const applyManualTarget = () => {
      let v = parseInt(tgtInput.value, 10);
      if (isNaN(v)) v = 1800;
      v = Math.max(100, Math.min(3200, Math.round(v)));
      tgtInput.value = String(v);
      manualTargetElo = v;
      autoEloFromBoard = false;
      targetElo = v; // keep exact user value in UI
      lastAppliedElo = null;
      const ab = document.getElementById('nyx-elo-auto');
      if (ab) {
        ab.textContent = 'manual';
        ab.style.color = '#f96';
        ab.style.borderColor = '#633';
      }
      updateEloDisplay();
      if (engineReady) applyStrength();
    };
    tgtInput.addEventListener('change', applyManualTarget);
    tgtInput.addEventListener('input', () => {
      // mark manual as soon as user types so refreshElo won't overwrite
      autoEloFromBoard = false;
    });
    tgtInput.addEventListener('keydown', (e) => {
      if (e.key === 'Enter') {
        e.preventDefault();
        applyManualTarget();
        tgtInput.blur();
      }
    });
    const autoBtn = document.createElement('button');
    autoBtn.id = 'nyx-elo-auto';
    autoBtn.textContent = 'auto';
    autoBtn.title = 'sync target from your board rating +400';
    Object.assign(autoBtn.style, {
      background: '#222', color: '#8cf', border: '1px solid #444',
      borderRadius: '4px', padding: '2px 8px', font: '11px monospace', cursor: 'pointer'
    });
    autoBtn.addEventListener('click', (e) => {
      e.stopPropagation();
      if (autoEloFromBoard) {
        // already auto — switch to manual using current field value
        autoEloFromBoard = false;
        let v = parseInt(tgtInput.value, 10);
        if (isNaN(v)) v = targetElo != null ? targetElo : 1800;
        v = Math.max(100, Math.min(3200, Math.round(v)));
        manualTargetElo = v;
        targetElo = v;
        lastAppliedElo = null;
        autoBtn.textContent = 'manual';
        autoBtn.style.color = '#f96';
        autoBtn.style.borderColor = '#633';
        updateEloDisplay();
        if (engineReady) applyStrength();
      } else {
        autoEloFromBoard = true;
        manualTargetElo = null;
        autoBtn.textContent = 'auto';
        autoBtn.style.color = '#8cf';
        autoBtn.style.borderColor = '#444';
        refreshElo(true);
      }
    });
    rowElo.appendChild(labelTgt);
    rowElo.appendChild(tgtInput);
    rowElo.appendChild(autoBtn);

    // --- style ---
    const rowStyle = document.createElement('div');
    Object.assign(rowStyle.style, {
      display: 'flex', alignItems: 'center', gap: '6px', flexWrap: 'wrap'
    });
    const labelStyle = document.createElement('span');
    labelStyle.textContent = 'style';
    labelStyle.style.color = '#aaa';
    const styleSel = document.createElement('select');
    styleSel.id = 'nyx-style';
    Object.assign(styleSel.style, {
      background: '#111', color: '#9f9', border: '1px solid #444',
      borderRadius: '3px', padding: '2px 4px', font: '11px monospace'
    });
    [['balanced', 'balanced'], ['aggro', 'aggro'], ['solid', 'solid']].forEach(([v, t]) => {
      const o = document.createElement('option');
      o.value = v; o.textContent = t;
      if (v === playStyle) o.selected = true;
      styleSel.appendChild(o);
    });
    styleSel.title = 'aggro = high contempt / sharper picks; solid = drawish / safer 2nd';
    styleSel.addEventListener('change', () => {
      playStyle = styleSel.value;
      lastAppliedElo = null;
      if (playStyle === 'aggro') SECOND_BEST_CHANCE = 0.35;
      else if (playStyle === 'solid') SECOND_BEST_CHANCE = 0.70;
      else SECOND_BEST_CHANCE = 0.55;
      updateEloDisplay();
      if (engineReady) applyStrength();
    });
    rowStyle.appendChild(labelStyle);
    rowStyle.appendChild(styleSel);

    const rowRand = document.createElement('div');
    Object.assign(rowRand.style, {
      display: 'flex', alignItems: 'center', gap: '6px', flexWrap: 'wrap'
    });

    const labelRand = document.createElement('span');
    labelRand.textContent = 'random';
    labelRand.style.color = '#aaa';

    const toggleRand = document.createElement('button');
    toggleRand.id = 'nyx-random-btn';
    Object.assign(toggleRand.style, {
      background: '#222', color: '#f66', border: '1px solid #444',
      borderRadius: '4px', padding: '3px 10px', font: '11px monospace',
      cursor: 'pointer', minWidth: '42px'
    });
    toggleRand.textContent = 'OFF';
    toggleRand.title = 'random delay between min–max ms';
    toggleRand.addEventListener('click', (e) => {
      e.stopPropagation();
      setRandomDelay(!randomDelay);
    });

    const inputStyle = {
      width: '52px', background: '#111', color: '#9f9',
      border: '1px solid #444', borderRadius: '3px',
      padding: '2px 4px', font: '11px monospace', textAlign: 'center'
    };

    const minInput = document.createElement('input');
    minInput.id = 'nyx-rand-min';
    minInput.type = 'number';
    minInput.min = '100';
    minInput.step = '100';
    minInput.value = String(randomMinMs);
    Object.assign(minInput.style, inputStyle);
    minInput.title = 'min delay ms';
    minInput.addEventListener('change', () => {
      let v = parseInt(minInput.value, 10);
      if (isNaN(v) || v < 100) v = 100;
      randomMinMs = v;
      minInput.value = String(v);
      if (randomMaxMs < randomMinMs) {
        randomMaxMs = randomMinMs;
        maxInput.value = String(randomMaxMs);
      }
    });

    const dash = document.createElement('span');
    dash.textContent = '–';
    dash.style.color = '#666';

    const maxInput = document.createElement('input');
    maxInput.id = 'nyx-rand-max';
    maxInput.type = 'number';
    maxInput.min = '100';
    maxInput.step = '100';
    maxInput.value = String(randomMaxMs);
    Object.assign(maxInput.style, inputStyle);
    maxInput.title = 'max delay ms';
    maxInput.addEventListener('change', () => {
      let v = parseInt(maxInput.value, 10);
      if (isNaN(v) || v < 100) v = 100;
      randomMaxMs = v;
      maxInput.value = String(v);
      if (randomMinMs > randomMaxMs) {
        randomMinMs = randomMaxMs;
        minInput.value = String(randomMinMs);
      }
    });

    const msLabel = document.createElement('span');
    msLabel.textContent = 'ms';
    msLabel.style.color = '#666';

    rowRand.appendChild(labelRand);
    rowRand.appendChild(toggleRand);
    rowRand.appendChild(minInput);
    rowRand.appendChild(dash);
    rowRand.appendChild(maxInput);
    rowRand.appendChild(msLabel);

    panelEl.appendChild(statusEl);
    panelEl.appendChild(eloEl);
    panelEl.appendChild(rowAuto);
    panelEl.appendChild(rowSoft);
    panelEl.appendChild(rowSide);
    panelEl.appendChild(rowElo);
    panelEl.appendChild(rowStyle);
    panelEl.appendChild(rowRand);
    (document.body || document.documentElement).appendChild(panelEl);
  }

  function setStatus(t) {
    ensureUI();
    statusEl.textContent = t;
  }

  function updateEloDisplay() {
    ensureUI();
    const d = detectedElo != null ? String(detectedElo) : '—';
    const t = targetElo != null ? String(targetElo) : '—';
    const mode = autoEloFromBoard ? 'auto' : 'manual';
    let line = 'you: ' + d + '  tgt: ' + t + '  ' + mode + '  ' + playStyle + (softMode ? ' soft' : '');
    if (targetElo != null) {
      const sp = strengthParams(targetElo);
      line += '  sk' + sp.skill + ' d' + sp.depth;
    }
    eloEl.textContent = line;
    const inp = document.getElementById('nyx-target-elo');
    if (inp && targetElo != null && document.activeElement !== inp) {
      inp.value = String(Math.max(100, Math.min(3200, targetElo)));
    }
  }

  function setAutoplay(on) {
    autoplay = !!on;
    const btn = document.getElementById('nyx-autoplay-btn');
    if (btn) {
      btn.textContent = autoplay ? 'ON' : 'OFF';
      btn.style.color = autoplay ? '#6f6' : '#f66';
      btn.style.borderColor = autoplay ? '#363' : '#444';
    }
    if (autoplay) {
      setStatus('[N] autoplay ON' + (randomDelay ? ' · rand' : '') + (softMode ? ' · soft' : ''));
      scheduleAutoplay();
    } else {
      if (autoplayTimer) {
        clearTimeout(autoplayTimer);
        autoplayTimer = null;
      }
      setStatus(engineReady ? '[N] autoplay OFF' : '[N] loading…');
    }
  }

  function setSoftMode(on) {
    softMode = !!on;
    const btn = document.getElementById('nyx-soft-btn');
    if (btn) {
      btn.textContent = softMode ? 'ON' : 'OFF';
      btn.style.color = softMode ? '#6f6' : '#f66';
      btn.style.borderColor = softMode ? '#363' : '#444';
    }
    lastAppliedElo = null;
    updateEloDisplay();
    if (engineReady) applyStrength();
  }

  function paintSideButtons() {
    const map = { auto: 'nyx-side-auto', w: 'nyx-side-w', b: 'nyx-side-b' };
    Object.keys(map).forEach((k) => {
      const el = document.getElementById(map[k]);
      if (!el) return;
      const on = myColor === k;
      el.style.color = on ? '#6f6' : '#aaa';
      el.style.borderColor = on ? '#363' : '#444';
    });
  }

  function setMyColor(c) {
    if (c !== 'auto' && c !== 'w' && c !== 'b') c = 'auto';
    myColor = c;
    paintSideButtons();
    // side change invalidates cached analysis
    lastFen = '';
    lastBestUci = null;
    lastCandidates = [];
    clearDots();
    setStatus('[N] side: ' + (c === 'auto' ? 'auto' : c === 'w' ? 'white' : 'black'));
    setTimeout(() => { try { analyze(); } catch (_) {} }, 50);
  }

  function forceRethink() {
    analyzing = false;
    analyzeStartedAt = 0;
    lastFen = '';
    lastBestUci = null;
    lastCandidates = [];
    lastPlayedFen = '';
    playingMove = false;
    reqId++;
    if (pendingTimer) {
      clearTimeout(pendingTimer);
      pendingTimer = null;
    }
    if (pendingReject) {
      try { pendingReject(new Error('rethink')); } catch (_) {}
    }
    pendingResolve = null;
    pendingReject = null;
    if (engine) {
      try { engine.postMessage('stop'); } catch (_) {}
    }
    clearDots();
    setStatus('[N] rethink…');
    setTimeout(() => { try { analyze(); } catch (_) {} }, 80);
  }

  function resolvePlayingAs() {
    if (myColor === 'w' || myColor === 'b') return myColor;
    // auto: from game controller
    const game = getGame();
    if (game) {
      try {
        if (typeof game.getPlayingAs === 'function') {
          const p = game.getPlayingAs();
          if (p === 'w' || p === 'b') return p;
          if (p === 1) return 'w';
          if (p === 2) return 'b';
        }
        const playingAs = game.playingAs || game._playingAs;
        if (playingAs === 'w' || playingAs === 'b') return playingAs;
        if (playingAs === 1) return 'w';
        if (playingAs === 2) return 'b';
      } catch (_) {}
    }
    // board orientation: flipped → we are black
    const root = getBoardRoot();
    if (root && isFlipped(root)) return 'b';
    return 'w';
  }

  function setRandomDelay(on) {
    randomDelay = !!on;
    const btn = document.getElementById('nyx-random-btn');
    if (btn) {
      btn.textContent = randomDelay ? 'ON' : 'OFF';
      btn.style.color = randomDelay ? '#6f6' : '#f66';
      btn.style.borderColor = randomDelay ? '#363' : '#444';
    }
    if (autoplay) {
      setStatus('[N] autoplay ON' + (randomDelay ? ' · rand' : '') + (softMode ? ' · soft' : ''));
    }
  }

  function nextDelayMs() {
    if (!randomDelay) return AUTOPLAY_INTERVAL_MS;
    const lo = Math.min(randomMinMs, randomMaxMs);
    const hi = Math.max(randomMinMs, randomMaxMs);
    return lo + Math.floor(Math.random() * (hi - lo + 1));
  }

  function forceReset() {
    analyzing = false;
    analyzeStartedAt = 0;
    lastFen = '';
    lastPlayedFen = '';
    lastBestUci = null;
    lastCandidates = [];
    playingMove = false;
    reqId++;
    if (pendingTimer) {
      clearTimeout(pendingTimer);
      pendingTimer = null;
    }
    if (pendingReject) {
      try { pendingReject(new Error('reset')); } catch (_) {}
    }
    pendingResolve = null;
    pendingReject = null;
    if (engine) {
      try { engine.postMessage('stop'); } catch (_) {}
    }
    clearDots();
    setStatus(engineReady ? '[N] reset' : '[N] loading…');
    if (!engineReady && !engineLoading) loadEngine();
  }

  function getBoardRoot() {
    return (
      document.querySelector('wc-chess-board') ||
      document.querySelector('chess-board') ||
      document.querySelector('#board-play-computer') ||
      document.querySelector('#board-single') ||
      document.querySelector('.board') ||
      document.querySelector('[class*="board"]')
    );
  }

  function getGame() {
    const root = getBoardRoot();
    if (!root) return null;
    if (root.game) return root.game;
    if (root.chessBoard && root.chessBoard.game) return root.chessBoard.game;
    const board = document.querySelector('.board');
    if (board && board.game) return board.game;
    let el = root;
    for (let i = 0; i < 5 && el; i++) {
      if (el.game) return el.game;
      el = el.parentElement;
    }
    return null;
  }

  function isMyTurn() {
    const me = resolvePlayingAs();
    const game = getGame();
    if (game) {
      try {
        if (typeof game.getTurn === 'function') {
          let turn = game.getTurn();
          if (turn === 1) turn = 'w';
          if (turn === 2) turn = 'b';
          if (turn === 'w' || turn === 'b') return turn === me;
        }
      } catch (_) {}
    }
    // FEN side-to-move fallback
    const fen = buildFenFromDom();
    if (fen) {
      const parts = fen.split(' ');
      if (parts[1] === 'w' || parts[1] === 'b') return parts[1] === me;
    }
    return true;
  }

  function parseRatingText(txt) {
    if (!txt) return null;
    const m = String(txt).replace(/,/g, '').match(/\b(\d{3,4})\b/);
    if (!m) return null;
    const n = parseInt(m[1], 10);
    if (n < 100 || n > 3500) return null;
    return n;
  }

  function detectPlayerElo() {
    const selectors = [
      '.board-player-bottom .user-tagline-rating',
      '.board-layout-player .board-player-bottom .user-tagline-rating',
      '[class*="board-player-bottom"] [class*="rating"]',
      '.player-bottom .user-tagline-rating',
      '.player-component.player-bottom .user-tagline-rating',
      '.cc-user-rating-white',
      '.cc-user-rating-black'
    ];

    for (const sel of selectors) {
      const el = document.querySelector(sel);
      if (el) {
        const n = parseRatingText(el.textContent);
        if (n != null) return n;
      }
    }

    const root = getBoardRoot();
    if (root) {
      const rect = root.getBoundingClientRect();
      const candidates = [];
      document.querySelectorAll('[class*="rating"], .user-tagline-rating, [class*="user-tagline"]').forEach((el) => {
        const n = parseRatingText(el.textContent);
        if (n == null) return;
        const r = el.getBoundingClientRect();
        if (r.top > rect.top + rect.height * 0.4) {
          candidates.push({ n, dist: Math.abs(r.top - (rect.bottom + 20)) });
        }
      });
      candidates.sort((a, b) => a.dist - b.dist);
      if (candidates.length) return candidates[0].n;
    }

    const all = document.querySelectorAll('.user-tagline-rating, [class*="player-rating"], [data-cy*="rating"]');
    for (const el of all) {
      const n = parseRatingText(el.textContent);
      if (n != null) return n;
    }
    return null;
  }

  function engineElo(v) {
    // Stockfish UCI_Elo legal range; UI can show wider
    if (v == null || isNaN(v)) return 1800;
    return Math.max(ELO_FLOOR, Math.min(ELO_CEIL, Math.round(v)));
  }

  // Continuous map: 100 = skill0 + worst multipv almost always; 3200 = pure best
  // Critical: MultiPV top lines are ALL strong — strength must come from Skill Level
  // + UCI_LimitStrength, shallow depth, AND soft rank selection. Soft alone cannot
  // make 100-elo play; the engine itself must be limited.
  function strengthParams(elo) {
    let e = elo == null || isNaN(elo) ? 1800 : Math.round(elo);
    e = Math.max(100, Math.min(3200, e));
    // t: 0 at 100, 1 at 3200
    const t = (e - 100) / (3200 - 100);

    // Skill Level 0..20 — nonlinear so low targets stay weak longer
    // t^1.35 keeps skill low until mid-range
    const skill = Math.max(0, Math.min(20, Math.round(Math.pow(t, 1.35) * 20)));

    // Shallow search at low elo so "best" lines are still noisy / tactical misses
    // 100→depth 2 / 80ms ; 1800→~6 / ~900ms ; 3200→DEPTH / 3500ms
    const depth = Math.max(2, Math.round(2 + Math.pow(t, 1.2) * (DEPTH - 2)));
    const movetime = Math.max(60, Math.round(60 + Math.pow(t, 1.15) * 3440));

    // Soft-pick: probability of NOT taking multipv #1
    // 100 → ~0.98, 800 → ~0.85, 1400 → ~0.55, 2000 → ~0.25, 3200 → 0
    const blunderChance = Math.max(0, Math.min(1, Math.pow(1 - t, 0.72)));

    // Among non-best ranks, pull toward the worst available line
    const preferWorst = Math.max(0, Math.min(1, Math.pow(1 - t, 0.55)));

    // Highest multipv rank we may select (0-based). Need MultiPV ≥ maxRank+1
    let maxRank;
    if (e <= 500) maxRank = 3;
    else if (e <= 1000) maxRank = 3;
    else if (e <= 1500) maxRank = 2;
    else if (e <= 2100) maxRank = 2;
    else if (e <= 2600) maxRank = 1;
    else maxRank = 0;

    // Always limit when below full strength. SF clamps UCI_Elo to ~1320–3190,
    // so below floor we still set Skill Level 0 and rely on soft + shallow depth.
    const full = skill >= 20 && e >= 3000;
    const useLimit = !full;
    // Map UI elo into SF's UCI_Elo band; sub-floor targets stay at floor + skill0
    const uciElo = useLimit ? engineElo(Math.max(e, ELO_FLOOR)) : null;
    return {
      skill, depth, movetime, useLimit, uciElo, elo: e, full,
      blunderChance, preferWorst, maxRank, t
    };
  }

  function refreshElo(force) {
    const elo = detectPlayerElo();
    if (elo != null) detectedElo = elo;

    if (!autoEloFromBoard && manualTargetElo != null) {
      const next = Math.max(100, Math.min(3200, Math.round(manualTargetElo)));
      if (force || next !== targetElo) {
        targetElo = next;
        lastAppliedElo = null;
        updateEloDisplay();
        if (engineReady) applyStrength();
      } else {
        updateEloDisplay();
      }
      return;
    }

    // auto from board: show board+offset (may be outside SF range; engine clamps)
    if (detectedElo != null) {
      const next = Math.max(100, Math.min(3200, Math.round(detectedElo + ELO_OFFSET)));
      if (force || next !== targetElo) {
        targetElo = next;
        lastAppliedElo = null;
        updateEloDisplay();
        if (engineReady) applyStrength();
      } else {
        updateEloDisplay();
      }
    } else if (targetElo == null) {
      targetElo = 1800;
      updateEloDisplay();
    } else {
      updateEloDisplay();
    }
  }

  function styleContempt() {
    // Stockfish Contempt: positive prefers complex/winning chances over draws
    if (playStyle === 'aggro') return 40;
    if (playStyle === 'solid') return -20;
    return 8;
  }

  function applyStrength() {
    if (!engine || !engineReady) return;
    try {
      // Strength ALWAYS follows target elo. Soft only chooses among multipv ranks.
      // Without Skill Level + UCI_LimitStrength the multipv lines stay master-strength.
      const hasTarget = targetElo != null;
      const sp = hasTarget ? strengthParams(targetElo) : strengthParams(3200);
      const full = !hasTarget || sp.full;
      const key = (softMode ? 'S' : 'H') + ':' + sp.skill + ':' + (sp.uciElo || 0) + ':' + playStyle + ':' + sp.depth;
      if (lastAppliedElo === key) return;

      engine.postMessage('setoption name Contempt value ' + styleContempt());
      // MultiPV always on when soft or limited — needed for rank picks + SF skill internals
      const mpv = (!full || softMode) ? 4 : 1;
      engine.postMessage('setoption name MultiPV value ' + mpv);

      if (full) {
        engine.postMessage('setoption name UCI_LimitStrength value false');
        engine.postMessage('setoption name Skill Level value 20');
      } else {
        // Order matters on some SF builds: LimitStrength before Elo
        engine.postMessage('setoption name Skill Level value ' + sp.skill);
        engine.postMessage('setoption name UCI_LimitStrength value true');
        if (sp.uciElo != null) {
          engine.postMessage('setoption name UCI_Elo value ' + sp.uciElo);
        }
      }
      lastAppliedElo = key;
      window.__nyxStrength = sp;
    } catch (_) {}
  }

  function getPieces(root) {
    if (!root) return [];
    return Array.from(root.querySelectorAll('.piece'));
  }

  function isFlipped(root) {
    if (!root) return false;
    const cls = (root.className || '') + ' ' + (root.getAttribute('class') || '');
    return /flipped/i.test(cls);
  }

  function squareFromClass(cls) {
    const m = String(cls).match(/square-(\d)(\d)/);
    if (!m) return null;
    const file = parseInt(m[1], 10);
    const rank = parseInt(m[2], 10);
    if (file < 1 || file > 8 || rank < 1 || rank > 8) return null;
    return String.fromCharCode(96 + file) + rank;
  }

  function pieceFromClass(clsList) {
    for (const c of clsList) {
      if (PIECE_MAP[c]) return PIECE_MAP[c];
    }
    return null;
  }

  function detectSideToMove() {
    const game = getGame();
    if (game) {
      try {
        if (typeof game.getFEN === 'function') {
          const fen = game.getFEN();
          if (fen) {
            const parts = fen.split(' ');
            if (parts[1] === 'w' || parts[1] === 'b') return parts[1];
          }
        }
        if (typeof game.getTurn === 'function') {
          const t = game.getTurn();
          if (t === 'w' || t === 'b') return t;
          if (t === 1) return 'w';
          if (t === 2) return 'b';
        }
      } catch (_) {}
    }
    // move list: after white's move it's black to move
    const nodes = document.querySelectorAll(
      '.move-list-move, .node, [data-node], .vertical-move-list-component .move, .main-line-ply, .move-text-component'
    );
    if (nodes.length) {
      const last = nodes[nodes.length - 1];
      const c = (last.className || '').toLowerCase();
      const txt = (last.textContent || '').toLowerCase();
      if (c.includes('black') || c.includes('black-move') || txt.includes('…')) return 'w';
      if (c.includes('white') || c.includes('white-move')) return 'b';
      // ply count: odd completed plies → black just moved → white to move? 
      // nodes often one per ply; after 1 ply black to move
      if (nodes.length % 2 === 1) return 'b';
      return 'w';
    }
    return 'w';
  }

  function buildFenFromDom() {
    const game = getGame();
    if (game && typeof game.getFEN === 'function') {
      try {
        const fen = game.getFEN();
        if (fen && fen.length > 10) return fen;
      } catch (_) {}
    }

    const root = getBoardRoot();
    const pieces = getPieces(root);
    if (!pieces.length) return null;

    const grid = Array.from({ length: 8 }, () => Array(8).fill(''));

    for (const el of pieces) {
      const sq = squareFromClass(el.className);
      if (!sq) continue;
      const p = pieceFromClass(el.classList);
      if (!p) continue;
      const file = sq.charCodeAt(0) - 97;
      const rank = parseInt(sq[1], 10) - 1;
      grid[7 - rank][file] = p;
    }

    let placement = '';
    for (let r = 0; r < 8; r++) {
      let empty = 0;
      for (let f = 0; f < 8; f++) {
        const cell = grid[r][f];
        if (!cell) empty++;
        else {
          if (empty) {
            placement += empty;
            empty = 0;
          }
          placement += cell;
        }
      }
      if (empty) placement += empty;
      if (r < 7) placement += '/';
    }

    const side = detectSideToMove();
    return `${placement} ${side} KQkq - 0 1`;
  }

  function clearDots() {
    document.querySelectorAll('.nyx-best-dot').forEach((n) => n.remove());
  }

  function squareToPercent(square, flipped) {
    const file = square.charCodeAt(0) - 97;
    const rank = parseInt(square[1], 10) - 1;
    let x = file;
    let y = 7 - rank;
    if (flipped) {
      x = 7 - x;
      y = 7 - y;
    }
    return {
      left: ((x + 0.5) / 8) * 100,
      top: ((y + 0.5) / 8) * 100
    };
  }

  function placeDot(board, square, flipped, label, color) {
    if (!board || !square) return;
    const pos = squareToPercent(square, flipped);
    const dot = document.createElement('div');
    dot.className = 'nyx-best-dot';
    Object.assign(dot.style, {
      position: 'absolute',
      width: DOT_SIZE + 'px',
      height: DOT_SIZE + 'px',
      background: color || '#000',
      borderRadius: '50%',
      left: `calc(${pos.left}% - ${DOT_SIZE / 2}px)`,
      top: `calc(${pos.top}% - ${DOT_SIZE / 2}px)`,
      zIndex: '50',
      pointerEvents: 'none',
      boxShadow: '0 0 0 1px rgba(255,255,255,0.35)',
      opacity: '0.95'
    });
    if (label) dot.title = label;
    if (getComputedStyle(board).position === 'static') {
      board.style.position = 'relative';
    }
    board.appendChild(dot);
  }

  function parseBestMove(uci) {
    if (!uci || typeof uci !== 'string' || uci.length < 4) return null;
    if (uci === '(none)' || uci === '0000') return null;
    return {
      from: uci.slice(0, 2),
      to: uci.slice(2, 4),
      promo: uci[4] || null
    };
  }

  function pickSoftMove(candidates) {
    if (!candidates || !candidates.length) return null;

    const sp = strengthParams(targetElo != null ? targetElo : 3200);
    const n = candidates.length;

    // Even with soft OFF, very low targets still skip pure best sometimes so
    // Skill Level alone isn't the only weakness source.
    const forceSoft = softMode || (sp.elo <= 900 && sp.skill <= 6);
    if (!forceSoft || n === 1) return candidates[0].uci;

    const hi = Math.min(sp.maxRank != null ? sp.maxRank : 1, n - 1);
    if (hi < 1) {
      // maxRank 0 → only best, but at low elo still randomize vs itself is noop
      return candidates[0].uci;
    }

    const bc = sp.blunderChance != null ? sp.blunderChance : 0;
    // Skip best with probability blunderChance
    if (Math.random() >= bc) {
      return candidates[0].uci;
    }

    // candidates[0]=best ... candidates[hi]=worse multipv
    const preferWorst = sp.preferWorst != null ? sp.preferWorst : 0;
    let idx = 1;
    if (hi === 1) {
      idx = 1;
    } else {
      // High preferWorst → mass on higher indices (worse lines)
      const u = Math.random();
      const power = 1 + preferWorst * 5; // 1..6
      idx = 1 + Math.floor(Math.pow(u, 1 / power) * hi);
      if (idx < 1) idx = 1;
      if (idx > hi) idx = hi;
      // Floor targets: frequently lock to worst available multipv
      if (preferWorst > 0.75 && Math.random() < 0.55 + preferWorst * 0.4) {
        idx = hi;
      }
    }
    return candidates[idx].uci;
  }

  function squareToClientPoint(square, flipped) {
    const root = getBoardRoot();
    if (!root || !square) return null;
    const rect = root.getBoundingClientRect();
    if (rect.width < 8 || rect.height < 8) return null;
    const file = square.charCodeAt(0) - 97;
    const rank = parseInt(square[1], 10) - 1;
    let x = file;
    let y = 7 - rank;
    if (flipped) {
      x = 7 - x;
      y = 7 - y;
    }
    return {
      x: rect.left + ((x + 0.5) / 8) * rect.width,
      y: rect.top + ((y + 0.5) / 8) * rect.height
    };
  }

  function firePointer(target, type, x, y, buttons) {
    const opts = {
      bubbles: true,
      cancelable: true,
      view: window,
      clientX: x,
      clientY: y,
      screenX: x + (window.screenX || 0),
      screenY: y + (window.screenY || 0),
      button: 0,
      buttons: buttons != null ? buttons : (type === 'pointerup' || type === 'mouseup' ? 0 : 1),
      pointerId: 1,
      pointerType: 'mouse',
      isPrimary: true,
      width: 1,
      height: 1,
      pressure: type === 'pointerup' ? 0 : 0.5
    };
    try {
      target.dispatchEvent(new PointerEvent(type, opts));
    } catch (_) {}
    const mouseType =
      type === 'pointerdown' ? 'mousedown' :
      type === 'pointerup' ? 'mouseup' :
      type === 'pointermove' ? 'mousemove' : null;
    if (mouseType) {
      try {
        target.dispatchEvent(new MouseEvent(mouseType, opts));
      } catch (_) {}
    }
  }

  function findPieceEl(square) {
    const root = getBoardRoot();
    if (!root) return null;
    const pieces = getPieces(root);
    for (const el of pieces) {
      if (squareFromClass(el.className) === square) return el;
    }
    return null;
  }

  function clickPromotion(promo) {
    if (!promo) return false;
    const map = { q: 'queen', r: 'rook', b: 'bishop', n: 'knight' };
    const name = map[String(promo).toLowerCase()] || 'queen';
    const selectors = [
      `[class*="promotion"] [class*="${name}"]`,
      `.promotion-piece-${name}`,
      `[data-piece*="${name}"]`,
      `.promotion-piece`,
      '[data-cy="promotion-piece"]',
      '.promotion-modal .piece',
      '[class*="promo"] .piece'
    ];
    for (const sel of selectors) {
      const els = document.querySelectorAll(sel);
      for (const el of els) {
        const cls = (el.className || '').toLowerCase();
        const txt = (el.getAttribute('data-piece') || '').toLowerCase();
        if (cls.includes(name) || txt.includes(name) || name === 'queen') {
          try {
            el.click();
            return true;
          } catch (_) {}
        }
      }
    }
    const any = document.querySelector(
      '.promotion-piece, [class*="promotion-piece"], [data-cy="promotion-piece"], [class*="promo"] .piece'
    );
    if (any) {
      try { any.click(); return true; } catch (_) {}
    }
    return false;
  }

  function playViaController(from, to, promo) {
    const game = getGame();
    if (!game || typeof game.move !== 'function') return false;
    try {
      let moveObj = null;
      if (typeof game.getLegalMoves === 'function') {
        const legal = game.getLegalMoves();
        if (Array.isArray(legal)) {
          moveObj = legal.find((m) => m.from === from && m.to === to);
        }
      }
      if (moveObj) {
        const payload = Object.assign({}, moveObj, {
          animate: true,
          userGenerated: true
        });
        if (promo) payload.promotion = promo.toLowerCase();
        game.move(payload);
        return true;
      }
      const payload = {
        from,
        to,
        animate: true,
        userGenerated: true
      };
      if (promo) payload.promotion = promo.toLowerCase();
      game.move(payload);
      return true;
    } catch (e) {
      console.warn('[N]yx controller move fail', e);
      return false;
    }
  }

  function playViaClicks(from, to, promo) {
    const root = getBoardRoot();
    if (!root) return false;
    const flipped = isFlipped(root);
    const fromPt = squareToClientPoint(from, flipped);
    const toPt = squareToClientPoint(to, flipped);
    if (!fromPt || !toPt) return false;

    const piece = findPieceEl(from);
    const fromEl = piece || document.elementFromPoint(fromPt.x, fromPt.y) || root;

    firePointer(fromEl, 'pointerdown', fromPt.x, fromPt.y, 1);
    firePointer(fromEl, 'pointerup', fromPt.x, fromPt.y, 0);
    try { fromEl.click(); } catch (_) {}

    setTimeout(() => {
      const dropEl = document.elementFromPoint(toPt.x, toPt.y) || root;
      firePointer(dropEl, 'pointerdown', toPt.x, toPt.y, 1);
      firePointer(dropEl, 'pointerup', toPt.x, toPt.y, 0);
      try { dropEl.click(); } catch (_) {}

      if (promo) {
        setTimeout(() => clickPromotion(promo), 120);
      }
    }, 80);

    return true;
  }

  function playMove(uci) {
    const best = parseBestMove(uci);
    if (!best) return false;
    if (!isMyTurn()) {
      setStatus('[N] not my turn');
      return false;
    }

    if (playViaController(best.from, best.to, best.promo)) {
      return true;
    }
    return playViaClicks(best.from, best.to, best.promo);
  }

  function scheduleAutoplay() {
    if (autoplayTimer) {
      clearTimeout(autoplayTimer);
      autoplayTimer = null;
    }
    if (!autoplay) return;
    const delay = nextDelayMs();
    autoplayTimer = setTimeout(runAutoplayTick, delay);
  }

  function runAutoplayTick() {
    autoplayTimer = null;
    if (!autoplay) return;

    if (playingMove || analyzing) {
      scheduleAutoplay();
      return;
    }

    if (!isMyTurn()) {
      scheduleAutoplay();
      return;
    }

    const fen = buildFenFromDom();
    if (!fen) {
      scheduleAutoplay();
      return;
    }

    if (!lastBestUci || fen !== lastFen) {
      if (!analyzing && fen !== lastFen) {
        lastFen = '';
      }
      scheduleAutoplay();
      return;
    }

    if (fen === lastPlayedFen) {
      scheduleAutoplay();
      return;
    }

    playingMove = true;
    const uci = lastBestUci;
    const ok = playMove(uci);
    if (ok) {
      lastPlayedFen = fen;
      setStatus(`[N] played ${uci} ${lastScore}` + (randomDelay ? ' · rand' : '') + (softMode ? ' · soft' : ''));
      setTimeout(() => {
        lastFen = '';
        lastBestUci = null;
        lastCandidates = [];
        playingMove = false;
        scheduleAutoplay();
      }, 600);
    } else {
      playingMove = false;
      setStatus('[N] play failed — retry');
      scheduleAutoplay();
    }
  }

  function handleEngineLine(line) {
    if (typeof line !== 'string') return;

    if (line.indexOf('uciok') !== -1 || line === 'readyok') {
      engineReady = true;
      setStatus('[N] engine ready');
      applyStrength();
    }

    if (line.startsWith('info ') && line.indexOf(' score ') !== -1) {
      const mMate = line.match(/\bscore mate (-?\d+)/);
      const mCp = line.match(/\bscore cp (-?\d+)/);
      const mPv = line.match(/\bmultipv (\d+)/);
      const mBest = line.match(/\bpv ([a-h][1-8][a-h][1-8][nbrq]?)/i);
      const mpv = mPv ? parseInt(mPv[1], 10) : 1;

      let scoreCp = null;
      let mate = null;
      if (mMate) {
        mate = parseInt(mMate[1], 10);
        lastScore = 'M' + mMate[1];
      } else if (mCp) {
        scoreCp = parseInt(mCp[1], 10);
        const cp = scoreCp / 100;
        lastScore = (cp > 0 ? '+' : '') + cp.toFixed(2);
      }

      if (mBest) {
        mpvLines[mpv] = {
          uci: mBest[1].toLowerCase(),
          scoreCp: scoreCp,
          mate: mate
        };
      }
    }

    if (line.startsWith('bestmove ')) {
      const parts = line.split(/\s+/);
      const move = parts[1];
      if (pendingTimer) {
        clearTimeout(pendingTimer);
        pendingTimer = null;
      }
      if (pendingResolve) {
        const res = pendingResolve;
        pendingResolve = null;
        pendingReject = null;
        const cands = [];
        const keys = Object.keys(mpvLines).map(Number).sort((a, b) => a - b);
        for (const k of keys) {
          if (mpvLines[k] && mpvLines[k].uci) cands.push(mpvLines[k]);
        }
        if (!cands.length && move && move !== '(none)') {
          cands.push({ uci: move, scoreCp: null, mate: null });
        } else if (move && move !== '(none)' && (!cands.length || cands[0].uci !== move)) {
          cands.unshift({ uci: move, scoreCp: null, mate: null });
        }
        res({ best: move, candidates: cands });
      }
      mpvLines = {};
    }
  }

  function loadEngine() {
    if (engine || engineLoading) return;
    if (bootAttempts > 3) {
      setStatus('[N] engine dead');
      return;
    }
    engineLoading = true;
    bootAttempts++;
    setStatus('[N] loading stockfish asm…');

    const boot = (jsText) => {
      try {
        const blob = new Blob([jsText], { type: 'application/javascript' });
        const url = URL.createObjectURL(blob);
        engine = new Worker(url);
        engine.onmessage = (e) => {
          const d = e.data;
          if (typeof d === 'string') handleEngineLine(d);
          else if (d && typeof d === 'object' && typeof d.data === 'string') handleEngineLine(d.data);
        };
        engine.onerror = (e) => {
          console.warn('[N]yx engine error', e);
          setStatus('[N] engine error');
          engineLoading = false;
          engine = null;
          engineReady = false;
        };
        engine.postMessage('uci');
        setTimeout(() => {
          try { engine.postMessage('isready'); } catch (_) {}
        }, 200);
        setTimeout(() => {
          try {
            engine.postMessage('setoption name Threads value 1');
            engine.postMessage('setoption name Hash value 32');
            applyStrength();
          } catch (_) {}
        }, 400);
        setTimeout(() => {
          if (!engineReady) {
            engineReady = true;
            setStatus('[N] engine ready');
            applyStrength();
          }
          engineLoading = false;
        }, 1500);
      } catch (err) {
        engineLoading = false;
        engine = null;
        setStatus('[N] engine fail');
        console.warn(err);
      }
    };

    if (typeof GM_xmlhttpRequest === 'function') {
      GM_xmlhttpRequest({
        method: 'GET',
        url: ENGINE_JS,
        onload: (res) => {
          if (res.status >= 200 && res.status < 300 && res.responseText) boot(res.responseText);
          else {
            engineLoading = false;
            setStatus('[N] download fail ' + res.status);
          }
        },
        onerror: () => {
          engineLoading = false;
          setStatus('[N] download fail');
        },
        ontimeout: () => {
          engineLoading = false;
          setStatus('[N] download timeout');
        },
        timeout: 120000
      });
    } else {
      fetch(ENGINE_JS)
        .then((r) => {
          if (!r.ok) throw new Error('http ' + r.status);
          return r.text();
        })
        .then(boot)
        .catch((e) => {
          engineLoading = false;
          setStatus('[N] download fail');
          console.warn(e);
        });
    }
  }

  function searchFen(fen) {
    return new Promise((resolve, reject) => {
      if (!engine || !engineReady) {
        reject(new Error('engine not ready'));
        return;
      }
      if (pendingReject) {
        try { pendingReject(new Error('superseded')); } catch (_) {}
      }
      pendingResolve = resolve;
      pendingReject = reject;
      lastScore = '';
      mpvLines = {};

      pendingTimer = setTimeout(() => {
        pendingTimer = null;
        if (pendingReject) {
          const rej = pendingReject;
          pendingResolve = null;
          pendingReject = null;
          try { engine.postMessage('stop'); } catch (_) {}
          rej(new Error('search timeout'));
        }
      }, SEARCH_TIMEOUT_MS);

      try {
        applyStrength();
        engine.postMessage('stop');
        engine.postMessage('ucinewgame');
        engine.postMessage('position fen ' + fen);
        const sp = strengthParams(targetElo != null ? targetElo : 3200);
        engine.postMessage('go depth ' + sp.depth + ' movetime ' + sp.movetime);
      } catch (e) {
        if (pendingTimer) clearTimeout(pendingTimer);
        pendingResolve = null;
        pendingReject = null;
        reject(e);
      }
    });
  }

  async function analyze() {
    const now = Date.now();

    if (analyzing && analyzeStartedAt && now - analyzeStartedAt > STUCK_RESET_MS) {
      forceReset();
    }

    if (analyzing || playingMove) return;
    if (!engineReady) {
      if (!engineLoading) loadEngine();
      return;
    }

    refreshElo();

    const fen = buildFenFromDom();
    if (!fen) {
      setStatus('[N] no board');
      return;
    }
    if (fen === lastFen) return;

    lastFen = fen;
    analyzing = true;
    analyzeStartedAt = now;
    const thisReq = ++reqId;
    setStatus('[N] thinking…');

    try {
      const result = await searchFen(fen);
      if (thisReq !== reqId) return;

      const candidates = result.candidates || [];
      lastCandidates = candidates;
      const pickedUci = pickSoftMove(candidates) || result.best;
      lastBestUci = pickedUci;

      clearDots();
      const best = parseBestMove(pickedUci);

      if (!best) {
        setStatus('[N] no move');
        return;
      }

      const root = getBoardRoot();
      const flipped = isFlipped(root);
      placeDot(root, best.from, flipped, 'from ' + best.from, '#000');
      placeDot(root, best.to, flipped, 'to ' + best.to + (best.promo ? '=' + best.promo : ''), '#000');

      if (softMode && candidates.length > 1) {
        const alt = parseBestMove(candidates[1].uci);
        if (alt && (alt.from !== best.from || alt.to !== best.to)) {
          placeDot(root, alt.from, flipped, '2nd ' + alt.from, '#444');
          placeDot(root, alt.to, flipped, '2nd ' + alt.to, '#444');
        }
      }

      const rankTag = candidates.length && candidates[0].uci === pickedUci ? '1st' : '2nd+';
      setStatus(
        `[N] ${best.from}→${best.to}${best.promo || ''} ${lastScore} ${rankTag}` +
        (autoplay ? (randomDelay ? ' · auto·rand' : ' · auto') : '') +
        (softMode ? ' · soft' : '')
      );

      if (autoplay && fen !== lastPlayedFen && isMyTurn()) {
        scheduleAutoplay();
      }
    } catch (e) {
      if (thisReq !== reqId) return;
      lastFen = '';
      lastBestUci = null;
      lastCandidates = [];
      setStatus('[N] ' + (e && e.message ? e.message : 'fail'));
      console.warn('[N]yx chess', e && e.message ? e.message : e);
    } finally {
      if (thisReq === reqId) {
        analyzing = false;
        analyzeStartedAt = 0;
      }
    }
  }

  function start() {
    ensureUI();
    paintSideButtons();
    loadEngine();
    refreshElo();

    const root = getBoardRoot();
    if (root) {
      const mo = new MutationObserver(() => {
        lastFen = '';
      });
      mo.observe(root, {
        childList: true,
        subtree: true,
        attributes: true,
        attributeFilter: ['class']
      });
    }

    setInterval(() => {
      if (analyzing && analyzeStartedAt && Date.now() - analyzeStartedAt > STUCK_RESET_MS) {
        forceReset();
      }
    }, 2000);

    setInterval(refreshElo, 4000);
    setInterval(analyze, POLL_MS);
    setTimeout(analyze, 2500);
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', start);
  } else {
    start();
  }
})();
