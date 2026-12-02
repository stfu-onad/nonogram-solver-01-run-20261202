// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Exact DP line solving (O(n*k) via prefix sums) + propagation + DFS with
// whole-line placement branching, plus full single-cell probing rounds at
// the root for small/medium puzzles. All search is bounded by a deterministic
// count of line-solve calls, never the wall clock, so two runs produce
// identical bytes. State is saved/restored through an assignment trail
// (no grid copies). No network, no randomness, no clock reads.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

export function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

export class Solver {
  constructor(puzzle) {
    this.p = puzzle;
    this.W = puzzle.width; this.H = puzzle.height;
    this.grid = new Int8Array(this.W * this.H).fill(-1);
    this.unknown = this.W * this.H;
    this.work = 0; // line-solve calls
    this.nodes = 0;
    this.maxWork = 200000;
    this.branchChoice = 'minunk';
    this.probeBefore = false;
    this.rootProbeRounds = 20;
    this.probeMaxUnk = 12;
    const maxN = Math.max(this.W, this.H);
    let maxK = 0;
    for (const c of [...puzzle.rows, ...puzzle.cols]) maxK = Math.max(maxK, c.length);
    this.maxN = maxN; this.maxK = maxK;
    const S = (maxN + 1) * (maxK + 1);
    this.can = new Uint8Array(S); this.cnt = new Float64Array(S);
    this.suf = new Uint8Array(S); this.scnt = new Float64Array(S);
    this.canV = new Int32Array(S); this.sufV = new Int32Array(S);
    this.stamp = 0;
    this.stride = maxK + 1;
    this.rowBuf = new Int8Array(this.W);
    this.colBuf = new Int8Array(this.H);
    this.rowUnk = new Int32Array(this.H).fill(this.W);
    this.colUnk = new Int32Array(this.W).fill(this.H);
    this.prefE = new Int32Array(maxN + 1);
    this.prefF = new Int32Array(maxN + 1);
    this.diff = new Int32Array(maxN + 1);
    this.trail = [];
  }

  assign(idx, v) {
    if (this.grid[idx] === -1) {
      this.trail.push(idx);
      this.grid[idx] = v; this.unknown--;
      this.rowUnk[Math.floor(idx / this.W)]--;
      this.colUnk[idx % this.W]--;
      return true;
    }
    return this.grid[idx] === v;
  }

  // Save/restore via the assignment trail: no grid copies.
  saveState() { return this.trail.length; }
  restoreState(mark) {
    while (this.trail.length > mark) {
      const idx = this.trail.pop();
      this.grid[idx] = -1; this.unknown++;
      this.rowUnk[Math.floor(idx / this.W)]++;
      this.colUnk[idx % this.W]++;
    }
  }

  // DP line solve on `known` (Int8Array length n) with clue.
  // Returns null on contradiction, else {forced: Int8Array, count}.
  solveLine(clue, known, n, cap = 1000000) {
    const k = clue.length, st = this.stride;
    const can = this.can, cnt = this.cnt, suf = this.suf, scnt = this.scnt;
    const canV = this.canV, sufV = this.sufV;
    if (++this.stamp >= 2000000000) { this.canV.fill(0); this.sufV.fill(0); this.stamp = 1; }
    const stamp = this.stamp;
    const canAt = (i, j) => (canV[i * st + j] === stamp ? can[i * st + j] : 0);
    const cntAt = (i, j) => (canV[i * st + j] === stamp ? cnt[i * st + j] : 0);
    const sufAt = (i, j) => (sufV[i * st + j] === stamp ? suf[i * st + j] : 0);
    const scntAt = (i, j) => (sufV[i * st + j] === stamp ? scnt[i * st + j] : 0);
    const setCan = (i, j, v, c) => { canV[i * st + j] = stamp; can[i * st + j] = v; cnt[i * st + j] = c; };
    const setSuf = (i, j, v, c) => { sufV[i * st + j] = stamp; suf[i * st + j] = v; scnt[i * st + j] = c; };
    const prefE = this.prefE, prefF = this.prefF;
    prefE[0] = 0; prefF[0] = 0;
    for (let i = 0; i < n; i++) {
      prefE[i + 1] = prefE[i] + (known[i] === 0 ? 1 : 0);
      prefF[i + 1] = prefF[i] + (known[i] === 1 ? 1 : 0);
    }
    setCan(0, 0, 1, 1);
    for (let i = 1; i <= n; i++) {
      for (let j = 0; j <= k; j++) {
        let ok = 0, c = 0;
        if (known[i - 1] !== 1 && canAt(i - 1, j)) { ok = 1; c += cntAt(i - 1, j); }
        if (j > 0) {
          const b = clue[j - 1], s = i - b;
          if (s >= 0 && prefE[i] - prefE[s] === 0
            && (s === 0 || known[s - 1] !== 1)
            && (s === 0 ? j - 1 === 0 : canAt(s - 1, j - 1))) {
            ok = 1; c += (s === 0 ? 1 : cntAt(s - 1, j - 1));
          }
        }
        setCan(i, j, ok, c > cap ? cap : c);
      }
    }
    if (!canAt(n, k)) return null;
    setSuf(n, k, 1, 1);
    for (let i = n - 1; i >= 0; i--) {
      for (let j = k; j >= 0; j--) {
        let ok = 0, c = 0;
        if (known[i] !== 1 && sufAt(i + 1, j)) { ok = 1; c += scntAt(i + 1, j); }
        if (j < k) {
          const b = clue[j], e = i + b;
          if (e <= n && prefE[e] - prefE[i] === 0
            && (e === n || known[e] !== 1)
            && (e === n ? j + 1 === k : sufAt(e + 1, j + 1))) {
            ok = 1; c += (e === n ? 1 : scntAt(e + 1, j + 1));
          }
        }
        setSuf(i, j, ok, c > cap ? cap : c);
      }
    }
    const forced = new Int8Array(n).fill(-1);
    // canFill via viable placements + difference array.
    const diff = this.diff;
    for (let i = 0; i <= n; i++) diff[i] = 0;
    for (let t = 0; t < k; t++) {
      const b = clue[t];
      for (let s = 0; s + b <= n; s++) {
        const e = s + b;
        if (prefE[e] - prefE[s] !== 0) continue;
        const pre = s === 0 ? (t === 0 ? 1 : 0) : (known[s - 1] !== 1 && canAt(s - 1, t) ? 1 : 0);
        if (!pre) continue;
        const post = e === n ? (t + 1 === k ? 1 : 0) : (known[e] !== 1 && sufAt(e + 1, t + 1) ? 1 : 0);
        if (!post) continue;
        diff[s]++; diff[e]--;
      }
    }
    let run = 0;
    for (let i = 0; i < n; i++) {
      run += diff[i];
      if (known[i] !== -1) { forced[i] = known[i]; continue; }
      const canFill = run > 0 ? 1 : 0;
      let canEmpty = 0;
      for (let j = 0; j <= k; j++) if (canAt(i, j) && sufAt(i + 1, j)) { canEmpty = 1; break; }
      if (canFill && !canEmpty) forced[i] = 1;
      else if (canEmpty && !canFill) forced[i] = 0;
      else if (!canFill && !canEmpty) return null;
    }
    return { forced, count: cntAt(n, k) };
  }

  rowCells(y, out) { for (let x = 0; x < this.W; x++) out[x] = this.grid[y * this.W + x]; return out; }
  colCells(x, out) { for (let y = 0; y < this.H; y++) out[y] = this.grid[y * this.W + x]; return out; }

  // Propagate. dirtyR/dirtyC: Uint8Array flags (null = all dirty).
  // Returns 'solved' | 'stuck' | 'contradiction' | 'overwork'.
  propagate(dirtyR, dirtyC) {
    const { W, H, p } = this;
    const rowDirty = dirtyR ? dirtyR : new Uint8Array(H).fill(1);
    const colDirty = dirtyC ? dirtyC : new Uint8Array(W).fill(1);
    let changed = true;
    while (changed) {
      changed = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        this.work++;
        if (this.work > this.maxWork) return 'overwork';
        const r = this.solveLine(p.rows[y], this.rowCells(y, this.rowBuf), W);
        if (r === null) return 'contradiction';
        for (let x = 0; x < W; x++) {
          const f = r.forced[x], idx = y * W + x;
          if (this.grid[idx] === -1 && f !== -1) { this.assign(idx, f); colDirty[x] = 1; changed = true; }
          else if (this.grid[idx] !== -1 && f !== -1 && this.grid[idx] !== f) return 'contradiction';
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        this.work++;
        if (this.work > this.maxWork) return 'overwork';
        const r = this.solveLine(p.cols[x], this.colCells(x, this.colBuf), H);
        if (r === null) return 'contradiction';
        for (let y = 0; y < H; y++) {
          const f = r.forced[y], idx = y * W + x;
          if (this.grid[idx] === -1 && f !== -1) { this.assign(idx, f); rowDirty[y] = 1; changed = true; }
          else if (this.grid[idx] !== -1 && f !== -1 && this.grid[idx] !== f) return 'contradiction';
        }
      }
    }
    return this.unknown === 0 ? 'solved' : 'stuck';
  }

  pickLineCheap() {
    const { W, H } = this;
    let best = null;
    for (let y = 0; y < H; y++) {
      const unk = this.rowUnk[y];
      if (unk > 0 && (!best || unk < best.unk)) best = { isRow: true, index: y, unk };
    }
    for (let x = 0; x < W; x++) {
      const unk = this.colUnk[x];
      if (unk > 0 && (!best || unk < best.unk)) best = { isRow: false, index: x, unk };
    }
    return best;
  }

  pickLinePlace() {
    const { W, H, p } = this;
    let best = null;
    for (let y = 0; y < H; y++) {
      const unk = this.rowUnk[y];
      if (!unk) continue;
      this.work++;
      const r = this.solveLine(p.rows[y], this.rowCells(y, this.rowBuf), W, 10000);
      if (r === null) return null;
      if (r.count <= 1) continue;
      if (!best || r.count < best.count) {
        best = { isRow: true, index: y, count: r.count, unk };
        if (r.count === 2) return best;
      }
    }
    for (let x = 0; x < W; x++) {
      const unk = this.colUnk[x];
      if (!unk) continue;
      this.work++;
      const r = this.solveLine(p.cols[x], this.colCells(x, this.colBuf), H, 10000);
      if (r === null) return null;
      if (r.count <= 1) continue;
      if (!best || r.count < best.count) {
        best = { isRow: false, index: x, count: r.count, unk };
        if (r.count === 2) return best;
      }
    }
    return best;
  }

  enumPlacements(clue, known, n, cap) {
    const out = [];
    const cur = new Int8Array(n).fill(0);
    const k = clue.length;
    const rec = (bi, pos) => {
      if (out.length >= cap) return;
      if (bi === k) {
        for (let i = pos; i < n; i++) if (known[i] === 1) return;
        out.push(cur.slice());
        return;
      }
      let need = 0;
      for (let j = bi; j < k; j++) need += clue[j] + (j < k - 1 ? 1 : 0);
      for (let s = pos; s + need <= n; s++) {
        let ok = 1;
        for (let i = pos; i < s; i++) if (known[i] === 1) { ok = 0; break; }
        if (!ok) break;
        for (let i = s; i < s + clue[bi]; i++) if (known[i] === 0) { ok = 0; break; }
        if (!ok) continue;
        if (s + clue[bi] < n && known[s + clue[bi]] === 1) continue;
        for (let i = s; i < s + clue[bi]; i++) cur[i] = 1;
        rec(bi + 1, s + clue[bi] + 1);
        for (let i = s; i < s + clue[bi]; i++) cur[i] = 0;
        if (out.length >= cap) return;
      }
    };
    rec(0, 0);
    return out;
  }

  // Probe unknown cells of line L with incremental propagation.
  probeLine(L) {
    const { W, H } = this;
    const forced = new Map();
    const cells = [];
    if (L.isRow) { for (let x = 0; x < W; x++) if (this.grid[L.index * W + x] === -1) cells.push(L.index * W + x); }
    else { for (let y = 0; y < H; y++) if (this.grid[y * W + L.index] === -1) cells.push(y * W + L.index); }
    for (const idx of cells) {
      let badFilled = false, badEmpty = false;
      for (const v of [1, 0]) {
        const mark = this.saveState(), savedWork = this.work;
        this.assign(idx, v);
        const dR = new Uint8Array(H), dC = new Uint8Array(W);
        dR[Math.floor(idx / W)] = 1; dC[idx % W] = 1;
        const st = this.propagate(dR, dC);
        if (st === 'solved') { this.solvedGrid = this.grid.slice(); }
        this.restoreState(mark);
        this.work = Math.max(savedWork, this.work);
        if (st === 'contradiction') { if (v === 1) badFilled = true; else badEmpty = true; }
        else if (st === 'overwork') return 'overwork';
        else if (st === 'solved') return 'solved';
      }
      if (badFilled && badEmpty) return 'contradiction';
      if (badFilled) forced.set(idx, 0);
      if (badEmpty) forced.set(idx, 1);
    }
    return forced.size ? forced : null;
  }

  // Full probing: every unknown cell, both values, in row-major order.
  // Applies forced cells as found. Returns 'solved' | 'contradiction' |
  // 'overwork' | number of cells forced this round.
  probeAll() {
    const { W, H } = this;
    let forcedCount = 0;
    const total = W * H;
    for (let idx = 0; idx < total; idx++) {
      if (this.grid[idx] !== -1) continue;
      if (this.work > this.maxWork) return 'overwork';
      let forced = -1;
      for (const v of [1, 0]) {
        const mark = this.saveState(), savedWork = this.work;
        this.assign(idx, v);
        const dR = new Uint8Array(H), dC = new Uint8Array(W);
        dR[Math.floor(idx / W)] = 1; dC[idx % W] = 1;
        const st = this.propagate(dR, dC);
        if (st === 'solved') { this.solvedGrid = this.grid.slice(); }
        this.restoreState(mark);
        this.work = Math.max(savedWork, this.work);
        if (st === 'solved') return 'solved';
        if (st === 'overwork') return 'overwork';
        if (st === 'contradiction') { forced = v === 1 ? 0 : 1; break; }
      }
      if (forced !== -1) {
        this.assign(idx, forced);
        forcedCount++;
        const dR = new Uint8Array(H), dC = new Uint8Array(W);
        dR[Math.floor(idx / W)] = 1; dC[idx % W] = 1;
        const st = this.propagate(dR, dC);
        if (st === 'solved') return 'solved';
        if (st === 'contradiction') return 'contradiction';
        if (st === 'overwork') return 'overwork';
      }
    }
    return forcedCount;
  }

  // One search step: propagate from dirty set, then branch.
  search(dR, dC) {
    this.nodes++;
    if (this.work > this.maxWork) return 'overwork';
    const st = this.propagate(dR, dC);
    if (st === 'solved') return 'solved';
    if (st === 'contradiction' || st === 'overwork') return st;
    const L = this.branchChoice === 'minplace' ? this.pickLinePlace() : this.pickLineCheap();
    if (!L) return 'contradiction';
    const saved = this.saveState();
    const { W, H, p } = this;
    if (this.probeBefore && L.unk <= this.probeMaxUnk) {
      const pr0 = this.probeLine(L);
      if (pr0 === 'solved') { this.grid = this.solvedGrid; this.unknown = 0; return 'solved'; }
      if (pr0 === 'contradiction' || pr0 === 'overwork') { this.restoreState(saved); return pr0; }
      if (pr0) {
        const dR0 = new Uint8Array(H), dC0 = new Uint8Array(W);
        for (const [idx, v] of pr0) { this.assign(idx, v); dR0[Math.floor(idx / W)] = 1; dC0[idx % W] = 1; }
        return this.search(dR0, dC0);
      }
    }
    const clue = L.isRow ? p.rows[L.index] : p.cols[L.index];
    const n = L.isRow ? W : H;
    const known = new Int8Array(n);
    if (L.isRow) this.rowCells(L.index, known); else this.colCells(L.index, known);
    const placements = this.enumPlacements(clue, known, n, 601);
    if (placements.length > 0 && placements.length <= 600) {
      for (const pl of placements) {
        this.restoreState(saved);
        if (L.isRow) for (let x = 0; x < W; x++) this.assign(L.index * W + x, pl[x]);
        else for (let y = 0; y < H; y++) this.assign(y * W + L.index, pl[y]);
        const dR2 = new Uint8Array(H), dC2 = new Uint8Array(W);
        if (L.isRow) dC2.fill(1); else dR2.fill(1);
        const r = this.search(dR2, dC2);
        if (r === 'solved') return 'solved';
        if (r === 'overwork') { this.restoreState(saved); return 'overwork'; }
      }
      this.restoreState(saved);
      return 'contradiction';
    }
    // Too many placements: probe the line's unknown cells (only if few).
    if (L.unk > this.probeMaxUnk) {
      // fall through to single-cell branch below
    } else {
    const pr = this.probeLine(L);
    if (pr === 'solved') { this.grid = this.solvedGrid; this.unknown = 0; return 'solved'; }
    if (pr === 'contradiction' || pr === 'overwork') { this.restoreState(saved); return pr; }
    if (pr) {
      const dR2 = new Uint8Array(H), dC2 = new Uint8Array(W);
      for (const [idx, v] of pr) { this.assign(idx, v); dR2[Math.floor(idx / W)] = 1; dC2[idx % W] = 1; }
      const r = this.search(dR2, dC2);
      if (r === 'solved' || r === 'overwork') { if (r === 'overwork') { this.restoreState(saved); } return r; }
      this.restoreState(saved);
      return 'contradiction';
    }
    }
    let idx = -1;
    if (L.isRow) { for (let x = 0; x < W; x++) if (this.grid[L.index * W + x] === -1) { idx = L.index * W + x; break; } }
    else { for (let y = 0; y < H; y++) if (this.grid[y * W + L.index] === -1) { idx = y * W + L.index; break; } }
    if (idx < 0) return 'contradiction';
    for (const v of [1, 0]) {
      this.restoreState(saved);
      this.assign(idx, v);
      const dR2 = new Uint8Array(H), dC2 = new Uint8Array(W);
      dR2[Math.floor(idx / W)] = 1; dC2[idx % W] = 1;
      const r = this.search(dR2, dC2);
      if (r === 'solved') return 'solved';
      if (r === 'overwork') { this.restoreState(saved); return 'overwork'; }
    }
    this.restoreState(saved);
    return 'contradiction';
  }

  solve() {
    // Root propagation, then full-probing rounds, then DFS.
    let st = this.propagate(null, null);
    if (st === 'solved') return { status: 'solved', work: this.work, nodes: this.nodes };
    if (st === 'contradiction' || st === 'overwork') return { status: st, work: this.work, nodes: this.nodes };
    const probeRounds = (this.W * this.H > 2500) ? 0 : this.rootProbeRounds;
    for (let round = 0; round < probeRounds; round++) {
      const before = this.unknown;
      const pr = this.probeAll();
      if (pr === 'solved') { this.grid = this.solvedGrid; this.unknown = 0; return { status: 'solved', work: this.work, nodes: this.nodes }; }
      if (pr === 'contradiction' || pr === 'overwork') return { status: pr, work: this.work, nodes: this.nodes };
      if (pr === 0) break;
    }
    const r = this.search(null, null);
    return { status: r, work: this.work, nodes: this.nodes };
  }
}

export function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === 1 ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// Entry point: solve every instance in one run. Input/output dirs follow
// the documented interface (MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR,
// defaulting to /input and /output). Per-puzzle work caps keep the whole
// run inside the 60 s wall budget with margin; a puzzle that exhausts its
// cap is still answered with its best partial grid in the valid format.
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const s = new Solver(puzzle);
  const area = puzzle.width * puzzle.height;
  s.maxWork = area <= 1000 ? 30000 : area <= 2500 ? 120000 : 30000;
  s.solve();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, s.grid));
}
