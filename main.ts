// Nonogram solver for make.fun's "Build the best nonogram solver" bounty.
//
// Reads every instance under /input/<id>/puzzle.txt and writes /output/<id>/solution.txt:
// one line per row, '#' for a filled cell and '.' for an empty one.
//
// Method: each line clue is solved exactly with a forward/backward block DP that
// reports every cell all placements of the clue agree on (or that no placement
// fits). Line results propagate through a queue of dirty lines to a fixed point.
// When propagation stalls, the solver probes: it tentatively sets unknown cells
// (most constrained lines first) to filled and to empty, propagates each trial,
// rules out any value that contradicts, and keeps every deduction both trials
// agree on; probing repeats while it keeps moving the grid. The probe deduction
// counts choose the branching cell and value order for a depth-first search.
// When some line has only a handful of placements left, the search branches on
// whole placements of that line instead of single cells, best-scoring placement
// first (scored by agreement with the crossing lines' placement counts). A
// search that runs past its node limit restarts with different deterministic
// tie-breaking (a PRNG seeded from the puzzle itself), which escapes the
// heavy-tailed thrashing a single fixed order can fall into. Work is budgeted
// in line solves, never by the clock, so two runs on the same set agree byte
// for byte: small puzzles go first with a modest budget, and leftover budget
// is redistributed to the puzzles still unsolved.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Puzzle parsing. puzzle.txt: first line "<width> <height>", then one clue per
// row (top to bottom), then one clue per column (left to right). A clue is the
// block lengths separated by spaces, or "0" for a line with no filled cell.
// ---------------------------------------------------------------------------

type Puzzle = {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
};

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n').map((l) => l.trim()).filter((l) => l.length > 0);
  const head = lines[0]!.split(/\s+/).map(Number);
  const width = head[0]!;
  const height = head[1]!;
  const clueOf = (line: string): number[] => line.split(/\s+/).map(Number).filter((n) => Number.isFinite(n) && n > 0);
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let y = 0; y < height; y++) rows.push(clueOf(lines[1 + y] ?? '0'));
  for (let x = 0; x < width; x++) cols.push(clueOf(lines[1 + height + x] ?? '0'));
  return { width, height, rows, cols };
}

function gridText(puzzle: Puzzle, grid: Int8Array): string {
  const out: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Line solving. For a clue b[0..k-1] on a line of length L, fwd[j][i] says
// blocks 0..j-1 fit inside the first i cells, and bwd[j][i] says blocks
// j..k-1 fit inside cells i..L-1; both respect the cells already set. A cell
// can be empty when some split point j has fwd[j][c] and bwd[j][c+1]; it can
// be filled when some block j covers it in a placement the tables allow. The
// cells where only one value is possible are forced. A counting variant of
// the same DP (capped counts) gives placement totals and per-cell fill
// probabilities for branching decisions.
// ---------------------------------------------------------------------------

const COUNT_CAP = 1e15;

class LineScratch {
  maxL: number;
  maxK: number;
  emptyBefore: Int32Array;
  filledBefore: Int32Array;
  fwd: Uint8Array;
  bwd: Uint8Array;
  canEmpty: Uint8Array;
  fillMark: Int32Array;
  fwdC: Float64Array;
  bwdC: Float64Array;
  fillCount: Float64Array;
  constructor(maxL: number, maxK: number) {
    this.maxL = maxL;
    this.maxK = maxK;
    this.emptyBefore = new Int32Array(maxL + 1);
    this.filledBefore = new Int32Array(maxL + 1);
    this.fwd = new Uint8Array((maxK + 1) * (maxL + 1));
    this.bwd = new Uint8Array((maxK + 1) * (maxL + 2));
    this.canEmpty = new Uint8Array(maxL);
    this.fillMark = new Int32Array(maxL + 1);
    this.fwdC = new Float64Array((maxK + 1) * (maxL + 1));
    this.bwdC = new Float64Array((maxK + 1) * (maxL + 2));
    this.fillCount = new Float64Array(maxL);
  }
}

// Solve one line exactly. `line[0..L)` holds the current cells; `out` receives,
// per cell, the value every consistent placement agrees on (UNKNOWN when both
// values occur). Returns false when no placement fits the current cells.
function solveLine(line: Int8Array, L: number, clue: number[], out: Int8Array, sc: LineScratch): boolean {
  const k = clue.length;
  const eb = sc.emptyBefore;
  const fb = sc.filledBefore;
  for (let i = 0; i < L; i++) {
    eb[i + 1] = eb[i]! + (line[i] === EMPTY ? 1 : 0);
    fb[i + 1] = fb[i]! + (line[i] === FILLED ? 1 : 0);
  }
  const W1 = L + 1;
  const fwd = sc.fwd;
  for (let i = 0; i <= L; i++) fwd[i] = fb[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    const row = j * W1;
    const prev = (j - 1) * W1;
    fwd[row] = 0; // no block fits in zero cells (scratch is reused: never trust stale slots)
    for (let i = 1; i <= L; i++) {
      let ok = fwd[row + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && eb[i]! - eb[s]! === 0) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      }
      fwd[row + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2;
  const bwd = sc.bwd;
  const kRow = k * W2;
  for (let i = 0; i <= L; i++) bwd[kRow + i] = fb[L]! - fb[i]! === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    bwd[j * W2 + L] = 0; // blocks remain but no cells do
    const len = clue[j]!;
    const row = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[row + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && eb[e]! - eb[i]! === 0) {
        if (j === k - 1) ok = bwd[kRow + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[row + i] = ok ? 1 : 0;
    }
  }
  const canEmpty = sc.canEmpty;
  const fillMark = sc.fillMark;
  fillMark.fill(0, 0, L + 1);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) {
      canEmpty[c] = 0;
      continue;
    }
    let ce = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        ce = 1;
        break;
      }
    }
    canEmpty[c] = ce;
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    const prev = j * W1;
    const next = (j + 1) * W2;
    for (let s = 0; s + len <= L; s++) {
      const e = s + len;
      if (eb[e]! - eb[s]! !== 0) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      if (!left) continue;
      const right = j === k - 1 ? bwd[kRow + e] === 1 : e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      if (!right) continue;
      fillMark[s]!++;
      fillMark[e]!--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c]!;
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// Placement total only (forward counting DP; the cheap screening variant).
function countTotal(line: Int8Array, L: number, clue: number[], sc: LineScratch): number {
  const k = clue.length;
  const eb = sc.emptyBefore;
  const fb = sc.filledBefore;
  for (let i = 0; i < L; i++) {
    eb[i + 1] = eb[i]! + (line[i] === EMPTY ? 1 : 0);
    fb[i + 1] = fb[i]! + (line[i] === FILLED ? 1 : 0);
  }
  const W1 = L + 1;
  const fwd = sc.fwdC;
  for (let i = 0; i <= L; i++) fwd[i] = fb[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    const row = j * W1;
    const prev = (j - 1) * W1;
    fwd[row] = 0;
    for (let i = 1; i <= L; i++) {
      let v = line[i - 1] !== FILLED ? fwd[row + i - 1]! : 0;
      const s = i - len;
      if (s >= 0 && eb[i]! - eb[s]! === 0) {
        if (j === 1) v += fwd[s]!;
        else if (s >= 1 && line[s - 1] !== FILLED) v += fwd[prev + s - 1]!;
      }
      fwd[row + i] = v > COUNT_CAP ? COUNT_CAP : v;
    }
  }
  return fwd[k * W1 + L]!;
}

// Counting DP: how many placements fit, and how many fill each cell (counts
// capped; used only for branching heuristics). Returns the total (0 when no
// placement fits); per-cell counts land in sc.fillCount.
function countLine(line: Int8Array, clue: number[], sc: LineScratch): number {
  const L = line.length;
  const k = clue.length;
  const eb = sc.emptyBefore;
  const fb = sc.filledBefore;
  for (let i = 0; i < L; i++) {
    eb[i + 1] = eb[i]! + (line[i] === EMPTY ? 1 : 0);
    fb[i + 1] = fb[i]! + (line[i] === FILLED ? 1 : 0);
  }
  const W1 = L + 1;
  const fwd = sc.fwdC;
  for (let i = 0; i <= L; i++) fwd[i] = fb[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    const row = j * W1;
    const prev = (j - 1) * W1;
    fwd[row] = 0;
    for (let i = 1; i <= L; i++) {
      let v = line[i - 1] !== FILLED ? fwd[row + i - 1]! : 0;
      const s = i - len;
      if (s >= 0 && eb[i]! - eb[s]! === 0) {
        if (j === 1) v += fwd[s]!;
        else if (s >= 1 && line[s - 1] !== FILLED) v += fwd[prev + s - 1]!;
      }
      fwd[row + i] = v > COUNT_CAP ? COUNT_CAP : v;
    }
  }
  const total = fwd[k * W1 + L]!;
  if (total === 0) return 0;
  const W2 = L + 2;
  const bwd = sc.bwdC;
  const kRow = k * W2;
  for (let i = 0; i <= L; i++) bwd[kRow + i] = fb[L]! - fb[i]! === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    const row = j * W2;
    const next = (j + 1) * W2;
    bwd[row + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let v = line[i] !== FILLED ? bwd[row + i + 1]! : 0;
      const e = i + len;
      if (e <= L && eb[e]! - eb[i]! === 0) {
        if (j === k - 1) v += bwd[kRow + e]!;
        else if (e < L && line[e] !== FILLED) v += bwd[next + e + 1]!;
      }
      bwd[row + i] = v > COUNT_CAP ? COUNT_CAP : v;
    }
  }
  sc.fillCount.fill(0, 0, L);
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    const prev = j * W1;
    const next = (j + 1) * W2;
    for (let s = 0; s + len <= L; s++) {
      const e = s + len;
      if (eb[e]! - eb[s]! !== 0) continue;
      const left = j === 0 ? fwd[s]! : s >= 1 && line[s - 1] !== FILLED ? fwd[prev + s - 1]! : 0;
      if (left === 0) continue;
      const right = j === k - 1 ? bwd[kRow + e]! : e < L && line[e] !== FILLED ? bwd[next + e + 1]! : 0;
      if (right === 0) continue;
      const ways = left * right > COUNT_CAP ? COUNT_CAP : left * right;
      for (let c = s; c < e; c++) {
        const v = sc.fillCount[c]! + ways;
        sc.fillCount[c] = v > COUNT_CAP ? COUNT_CAP : v;
      }
    }
  }
  return total;
}

// Enumerate the placements of a line consistent with its current cells (at
// most `cap`), as FILLED/EMPTY arrays. Block-by-block recursion pruned by the
// boolean tables.
function enumPlacements(line: Int8Array, clue: number[], cap: number, sc: LineScratch): Int8Array[] {
  const L = line.length;
  const k = clue.length;
  const eb = sc.emptyBefore;
  const fb = sc.filledBefore;
  for (let i = 0; i < L; i++) {
    eb[i + 1] = eb[i]! + (line[i] === EMPTY ? 1 : 0);
    fb[i + 1] = fb[i]! + (line[i] === FILLED ? 1 : 0);
  }
  const W2 = L + 2;
  const bwd = sc.bwd;
  const kRow = k * W2;
  for (let i = 0; i <= L; i++) bwd[kRow + i] = fb[L]! - fb[i]! === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    const row = j * W2;
    const next = (j + 1) * W2;
    bwd[row + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[row + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && eb[e]! - eb[i]! === 0) {
        if (j === k - 1) ok = bwd[kRow + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[row + i] = ok ? 1 : 0;
    }
  }
  const out: Int8Array[] = [];
  const cur = new Int8Array(L).fill(EMPTY);
  const rec = (j: number, pos: number): void => {
    if (out.length >= cap) return;
    if (j === k) {
      if (fb[L]! - fb[pos]! === 0) out.push(cur.slice());
      return;
    }
    const len = clue[j]!;
    const next = (j + 1) * W2;
    for (let s = pos; s + len <= L; s++) {
      if (fb[s]! - fb[pos]! !== 0) break; // a filled cell would be skipped
      const e = s + len;
      if (eb[e]! - eb[s]! !== 0) continue;
      if (s > pos && line[s - 1] === FILLED) continue;
      const right = j === k - 1 ? bwd[kRow + e] === 1 : e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      if (!right) continue;
      for (let c = s; c < e; c++) cur[c] = FILLED;
      rec(j + 1, e);
      for (let c = s; c < e; c++) cur[c] = EMPTY;
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

// ---------------------------------------------------------------------------
// Solver: propagation, probing, search with restarts.
// ---------------------------------------------------------------------------

type Status = 'solved' | 'stuck' | 'contradiction';

class OutOfBudget extends Error {}
class Restart extends Error {}

function mulberry32(seed: number): () => number {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

class Solver {
  puzzle: Puzzle;
  scratch: LineScratch;
  lineBuf: Int8Array;
  outBuf: Int8Array;
  work: number;
  budget: number;
  nodes: number;
  nodeLimit: number;
  rng: () => number;
  randomized: boolean;
  bestPartial: Int8Array;
  bestUnknown: number;

  constructor(puzzle: Puzzle, budget: number) {
    this.puzzle = puzzle;
    let maxK = 0;
    for (const c of puzzle.rows) maxK = Math.max(maxK, c.length);
    for (const c of puzzle.cols) maxK = Math.max(maxK, c.length);
    const maxL = Math.max(puzzle.width, puzzle.height);
    this.scratch = new LineScratch(maxL, maxK);
    this.lineBuf = new Int8Array(maxL);
    this.outBuf = new Int8Array(maxL);
    this.work = 0;
    this.budget = budget;
    this.nodes = 0;
    this.nodeLimit = Infinity;
    this.rng = mulberry32(1);
    this.randomized = false;
    this.bestPartial = new Int8Array(puzzle.width * puzzle.height);
    this.bestUnknown = puzzle.width * puzzle.height;
  }

  seedOf(): number {
    let h = 2166136261;
    const mix = (n: number): void => {
      h ^= n + 1;
      h = Math.imul(h, 16777619);
    };
    mix(this.puzzle.width);
    mix(this.puzzle.height);
    for (const c of this.puzzle.rows) for (const n of c) mix(n);
    for (const c of this.puzzle.cols) for (const n of c) mix(n);
    return h >>> 0;
  }

  queue: number[] = [];
  inQ: Uint8Array = new Uint8Array(0);
  seedR: Uint8Array = new Uint8Array(0);
  seedC: Uint8Array = new Uint8Array(0);
  changed: number[] = []; // cells the latest propagate call settled
  mark: Int32Array = new Int32Array(0);
  markGen: number = 0;
  // Memoized line solves per line id (rows 0..H-1, then columns): probing
  // trials revisit the same line states again and again. A hit still counts
  // as one work unit; it only saves the DP time.
  lineCache: Map<number, { cells: Int8Array; out: Int8Array; ok: boolean }>[] = [];

  solveLineCached(lineId: number, L: number, clue: number[]): boolean {
    const lineBuf = this.lineBuf;
    let h = 2166136261;
    for (let i = 0; i < L; i++) {
      h ^= lineBuf[i]! + 1;
      h = Math.imul(h, 16777619);
    }
    h = (h ^ L) >>> 0;
    let cache = this.lineCache[lineId];
    if (cache === undefined) {
      cache = new Map();
      this.lineCache[lineId] = cache;
    }
    const hit = cache.get(h);
    if (hit !== undefined && hit.cells.length === L) {
      let same = true;
      for (let i = 0; i < L; i++) {
        if (hit.cells[i] !== lineBuf[i]) {
          same = false;
          break;
        }
      }
      if (same) {
        this.outBuf.set(hit.out);
        return hit.ok;
      }
    }
    const ok = solveLine(lineBuf, L, clue, this.outBuf, this.scratch);
    if (cache.size < 8192) {
      cache.set(h, { cells: lineBuf.slice(0, L), out: this.outBuf.slice(0, L), ok });
    }
    return ok;
  }

  // Propagate line deductions on `grid` (changed in place) from the seeded
  // lines (null seeds mean every line), via a queue of dirty lines. `unkIn`
  // is the grid's unknown-cell count on entry; the result carries the count
  // after propagation, tracked through the settled-cell list so no full-grid
  // scan is needed. The settled cells are left in this.changed.
  propagate(grid: Int8Array, seedRows: Uint8Array | null, seedCols: Uint8Array | null, unkIn: number): { status: Status; unk: number } {
    const { width: W, height: H } = this.puzzle;
    if (this.inQ.length !== H + W) {
      this.inQ = new Uint8Array(H + W);
      this.seedR = new Uint8Array(H);
      this.seedC = new Uint8Array(W);
    }
    const inQ = this.inQ;
    inQ.fill(0);
    const queue = this.queue;
    queue.length = 0;
    const push = (id: number): void => {
      if (inQ[id] === 0) {
        inQ[id] = 1;
        queue.push(id);
      }
    };
    if (seedRows === null || seedCols === null) {
      for (let y = 0; y < H; y++) push(y);
      for (let x = 0; x < W; x++) push(H + x);
    } else {
      for (let y = 0; y < H; y++) if (seedRows[y] === 1) push(y);
      for (let x = 0; x < W; x++) if (seedCols[x] === 1) push(H + x);
    }
    const lineBuf = this.lineBuf;
    const outBuf = this.outBuf;
    const changed = this.changed;
    changed.length = 0;
    for (let head = 0; head < queue.length; head++) {
      const id = queue[head]!;
      inQ[id] = 0;
      if (id < H) {
        const y = id;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          const v = grid[y * W + x]!;
          lineBuf[x] = v;
          if (v === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > this.budget) throw new OutOfBudget();
        if (!this.solveLineCached(y, W, this.puzzle.rows[y]!)) return { status: 'contradiction', unk: unkIn - changed.length };
        for (let x = 0; x < W; x++) {
          if (outBuf[x] !== lineBuf[x]) {
            grid[y * W + x] = outBuf[x]!;
            changed.push(y * W + x);
            push(H + x);
          }
        }
      } else {
        const x = id - H;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          const v = grid[y * W + x]!;
          lineBuf[y] = v;
          if (v === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > this.budget) throw new OutOfBudget();
        if (!this.solveLineCached(H + x, H, this.puzzle.cols[x]!)) return { status: 'contradiction', unk: unkIn - changed.length };
        for (let y = 0; y < H; y++) {
          if (outBuf[y] !== lineBuf[y]) {
            grid[y * W + x] = outBuf[y]!;
            changed.push(y * W + x);
            push(y);
          }
        }
      }
    }
    const unknown = unkIn - changed.length;
    if (unknown < this.bestUnknown) {
      this.bestUnknown = unknown;
      this.bestPartial = grid.slice();
    }
    if (unknown > 0) return { status: 'stuck', unk: unknown };
    return { status: this.verify(grid) ? 'solved' : 'contradiction', unk: 0 };
  }

  verify(grid: Int8Array): boolean {
    const { width: W, height: H, rows, cols } = this.puzzle;
    const same = (a: number[], b: number[]): boolean => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let y = 0; y < H; y++) {
      const runs: number[] = [];
      let run = 0;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === FILLED) run++;
        else if (run > 0) { runs.push(run); run = 0; }
      }
      if (run > 0) runs.push(run);
      if (!same(runs, rows[y]!)) return false;
    }
    for (let x = 0; x < W; x++) {
      const runs: number[] = [];
      let run = 0;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === FILLED) run++;
        else if (run > 0) { runs.push(run); run = 0; }
      }
      if (run > 0) runs.push(run);
      if (!same(runs, cols[x]!)) return false;
    }
    return true;
  }

  // Shared seed arrays naming one cell's row and column (propagate reads them
  // synchronously, so reuse across calls is safe).
  seedFor(cell: number): { sr: Uint8Array; sc: Uint8Array } {
    const { width: W, height: H } = this.puzzle;
    if (this.seedR.length !== H) {
      this.seedR = new Uint8Array(H);
      this.seedC = new Uint8Array(W);
    }
    this.seedR.fill(0);
    this.seedC.fill(0);
    this.seedR[(cell / W) | 0] = 1;
    this.seedC[cell % W] = 1;
    return { sr: this.seedR, sc: this.seedC };
  }

  trial(grid: Int8Array, cell: number, value: number, unk: number): { grid: Int8Array; status: Status; unk: number; changed: number[] } {
    const g = grid.slice();
    g[cell] = value;
    const { sr, sc } = this.seedFor(cell);
    const r = this.propagate(g, sr, sc, unk - 1);
    const changed = this.changed.slice();
    changed.push(cell);
    return { grid: g, status: r.status, unk: r.unk, changed };
  }

  lineUnknowns(grid: Int8Array): { rowUnk: Int32Array; colUnk: Int32Array } {
    const { width: W, height: H } = this.puzzle;
    const rowUnk = new Int32Array(H);
    const colUnk = new Int32Array(W);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNKNOWN) {
          rowUnk[y]!++;
          colUnk[x]!++;
        }
      }
    }
    return { rowUnk, colUnk };
  }

  // One probing pass over the most constrained unknown cells (at most
  // maxCells of them, within an absolute work cap): try each both ways, keep
  // forced values and the deductions both trials agree on (the intersection
  // of the two trials' settled-cell lists, same value). Probe scores (when
  // `scored` is given) record how much each value deduced, for branching.
  probePass(
    grid: Int8Array,
    unk: number,
    workCapAbs: number,
    maxCells: number,
    scored: { cell: number; score: number; order: number[] }[] | null,
  ): { status: Status; moved: boolean; unk: number } {
    const { width: W, height: H } = this.puzzle;
    if (this.mark.length !== grid.length) this.mark = new Int32Array(grid.length);
    const { rowUnk, colUnk } = this.lineUnknowns(grid);
    const cells: number[] = [];
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) cells.push(i);
    if (cells.length === 0) return { status: 'stuck', moved: false, unk };
    cells.sort((a, b) => {
      const sa = rowUnk[(a / W) | 0]! + colUnk[a % W]!;
      const sb = rowUnk[(b / W) | 0]! + colUnk[b % W]!;
      return sa - sb || a - b;
    });
    let moved = false;
    for (const cell of cells.slice(0, maxCells)) {
      if (this.work > workCapAbs) break;
      if (grid[cell] !== UNKNOWN) continue;
      const a = this.trial(grid, cell, FILLED, unk);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return { status: 'solved', moved: true, unk: 0 };
      }
      const b = this.trial(grid, cell, EMPTY, unk);
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return { status: 'solved', moved: true, unk: 0 };
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') {
        return { status: 'contradiction', moved, unk };
      }
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        unk = b.unk;
        moved = true;
        continue;
      }
      if (b.status === 'contradiction') {
        grid.set(a.grid);
        unk = a.unk;
        moved = true;
        continue;
      }
      if (scored !== null) {
        const dedF = a.changed.length;
        const dedE = b.changed.length;
        const score = Math.min(dedF, dedE) * 8192 + dedF + dedE;
        scored.push({ cell, score, order: dedF >= dedE ? [FILLED, EMPTY] : [EMPTY, FILLED] });
      }
      const gen = ++this.markGen;
      for (const i of a.changed) this.mark[i] = gen;
      if (this.seedR.length !== H) {
        this.seedR = new Uint8Array(H);
        this.seedC = new Uint8Array(W);
      }
      this.seedR.fill(0);
      this.seedC.fill(0);
      let settled = 0;
      for (const i of b.changed) {
        if (this.mark[i] === gen && grid[i] === UNKNOWN && a.grid[i] === b.grid[i]) {
          grid[i] = a.grid[i]!;
          this.seedR[(i / W) | 0] = 1;
          this.seedC[i % W] = 1;
          settled++;
        }
      }
      if (settled > 0) {
        moved = true;
        unk -= settled;
        const r = this.propagate(grid, this.seedR, this.seedC, unk);
        unk = r.unk;
        if (r.status !== 'stuck') return { status: r.status, moved, unk };
      }
    }
    return { status: 'stuck', moved, unk };
  }

  // Probing at a search node: passes until nothing moves, within a per-node
  // work cap. Returns the status, the unknown count after probing, and, when
  // stuck, the branching cell and value order the scores favour.
  probe(grid: Int8Array, unk: number, depth: number): { status: Status; unk: number; cell: number; order: number[] } {
    const capByDepth = depth === 0 ? 250000 : depth === 1 ? 60000 : depth === 2 ? 25000 : 10000;
    const workCap = this.work + Math.min(capByDepth, Math.max(20000, Math.floor((this.budget - this.work) * 0.5)));
    const scored: { cell: number; score: number; order: number[] }[] = [];
    for (let round = 0; round < 6; round++) {
      const r = this.probePass(grid, unk, workCap, Infinity, scored);
      unk = r.unk;
      if (r.status !== 'stuck') return { status: r.status, unk, cell: -1, order: [FILLED, EMPTY] };
      if (!r.moved || this.work > workCap) break;
    }
    let bestCell = -1;
    let bestScore = -1;
    let bestOrder = [FILLED, EMPTY];
    for (const s of scored) {
      if (grid[s.cell] === UNKNOWN && s.score > bestScore) {
        bestScore = s.score;
        bestCell = s.cell;
        bestOrder = s.order;
      }
    }
    if (this.randomized && scored.length > 1) {
      const live = scored.filter((s) => grid[s.cell] === UNKNOWN);
      if (live.length > 0) {
        live.sort((a, b) => b.score - a.score || a.cell - b.cell);
        const top = live.slice(0, Math.min(6, live.length));
        const pick = top[Math.floor(this.rng() * top.length)]!;
        bestCell = pick.cell;
        bestOrder = this.rng() < 0.3 ? [pick.order[1]!, pick.order[0]!] : pick.order;
      }
    }
    if (bestCell < 0 || grid[bestCell] !== UNKNOWN) {
      bestCell = this.fallbackCell(grid);
      bestOrder = [FILLED, EMPTY];
    }
    return { status: 'stuck', unk, cell: bestCell, order: bestOrder };
  }

  fallbackCell(grid: Int8Array): number {
    const { width: W } = this.puzzle;
    const { rowUnk, colUnk } = this.lineUnknowns(grid);
    let best = -1;
    let bestScore = Infinity;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNKNOWN) continue;
      const s = rowUnk[(i / W) | 0]! + colUnk[i % W]!;
      if (s < bestScore) {
        bestScore = s;
        best = i;
      }
    }
    return best;
  }

  // If some line has very few placements left, branch on its placements.
  // Returns the placement list to branch on, or null to branch on a cell.
  placementBranch(grid: Int8Array, unk: number): { isRow: boolean; idx: number; placements: Int8Array[] } | null {
    if (unk > 1800) return null; // placement totals only collapse once the grid fills in
    const { width: W, height: H } = this.puzzle;
    const { rowUnk, colUnk } = this.lineUnknowns(grid);
    type Cand = { isRow: boolean; idx: number; unk: number };
    const cands: Cand[] = [];
    for (let y = 0; y < H; y++) if (rowUnk[y]! > 0) cands.push({ isRow: true, idx: y, unk: rowUnk[y]! });
    for (let x = 0; x < W; x++) if (colUnk[x]! > 0) cands.push({ isRow: false, idx: x, unk: colUnk[x]! });
    cands.sort((a, b) => a.unk - b.unk || (a.isRow === b.isRow ? a.idx - b.idx : a.isRow ? -1 : 1));
    let best: { isRow: boolean; idx: number; total: number } | null = null;
    for (const c of cands.slice(0, 18)) {
      const L = c.isRow ? W : H;
      const line = new Int8Array(L);
      for (let i = 0; i < L; i++) line[i] = c.isRow ? grid[c.idx * W + i]! : grid[i * W + c.idx]!;
      if (++this.work > this.budget) throw new OutOfBudget();
      const total = countTotal(line, L, c.isRow ? this.puzzle.rows[c.idx]! : this.puzzle.cols[c.idx]!, this.scratch);
      if (total > 1 && total <= 128 && (best === null || total < best.total)) best = { isRow: c.isRow, idx: c.idx, total };
    }
    if (best === null) return null;
    const L = best.isRow ? W : H;
    const line = new Int8Array(L);
    for (let i = 0; i < L; i++) line[i] = best.isRow ? grid[best.idx * W + i]! : grid[i * W + best.idx]!;
    const placements = enumPlacements(line, best.isRow ? this.puzzle.rows[best.idx]! : this.puzzle.cols[best.idx]!, 160, this.scratch);
    if (placements.length === 0) return null;
    // Score each placement by agreement with the crossing lines' fill counts.
    const crossTotal: number[] = [];
    const crossFill: Float64Array[] = [];
    for (let i = 0; i < L; i++) {
      const cL = best.isRow ? H : W;
      const cline = new Int8Array(cL);
      for (let j = 0; j < cL; j++) cline[j] = best.isRow ? grid[j * W + i]! : grid[i * W + j]!;
      if (++this.work > this.budget) throw new OutOfBudget();
      const t = countLine(cline, best.isRow ? this.puzzle.cols[i]! : this.puzzle.rows[i]!, this.scratch);
      crossTotal.push(t);
      crossFill.push(this.scratch.fillCount.slice(0, cL));
    }
    const scored = placements.map((pl, pi) => {
      let s = 0;
      for (let i = 0; i < L; i++) {
        const t = crossTotal[i]!;
        if (t <= 1) continue;
        const pF = crossFill[i]![best.idx]! / t;
        s += pl[i] === FILLED ? Math.log(pF + 1e-9) : Math.log(1 - pF + 1e-9);
      }
      return { pl, s, pi };
    });
    scored.sort((a, b) => b.s - a.s || a.pi - b.pi);
    return { isRow: best.isRow, idx: best.idx, placements: scored.map((x) => x.pl) };
  }

  dfs(grid: Int8Array, unk: number, depth: number, seedRows: Uint8Array | null, seedCols: Uint8Array | null): Int8Array | null {
    if (++this.nodes > this.nodeLimit) throw new Restart();
    const pr0 = this.propagate(grid, seedRows, seedCols, unk);
    if (pr0.status === 'solved') return grid;
    if (pr0.status === 'contradiction') return null;
    unk = pr0.unk;
    const pr = this.probe(grid, unk, depth);
    if (pr.status === 'solved') return grid;
    if (pr.status === 'contradiction') return null;
    unk = pr.unk;
    const pb = this.placementBranch(grid, unk);
    const { width: W, height: H } = this.puzzle;
    if (pb !== null) {
      for (const pl of pb.placements) {
        const g = grid.slice();
        const sr = new Uint8Array(H);
        const sc = new Uint8Array(W);
        let gUnk = unk;
        for (let i = 0; i < pl.length; i++) {
          if (pb.isRow) {
            if (g[pb.idx * W + i] === UNKNOWN) gUnk--;
            g[pb.idx * W + i] = pl[i]!;
            sc[i] = 1;
          } else {
            if (g[i * W + pb.idx] === UNKNOWN) gUnk--;
            g[i * W + pb.idx] = pl[i]!;
            sr[i] = 1;
          }
        }
        if (pb.isRow) sr[pb.idx] = 1;
        else sc[pb.idx] = 1;
        const r = this.dfs(g, gUnk, depth + 1, sr, sc);
        if (r !== null) return r;
      }
      return null;
    }
    const cell = pr.cell;
    if (cell < 0) return null;
    for (const value of pr.order) {
      const g = grid.slice();
      g[cell] = value;
      const sr = new Uint8Array(H);
      const sc = new Uint8Array(W);
      sr[(cell / W) | 0] = 1;
      sc[cell % W] = 1;
      const r = this.dfs(g, unk - 1, depth + 1, sr, sc);
      if (r !== null) return r;
    }
    return null;
  }

  solve(): Int8Array {
    const area = this.puzzle.width * this.puzzle.height;
    const baseSeed = this.seedOf();
    const limits = area <= 2600 ? [Infinity] : [60, 150, 400, 1000, 2500, Infinity];
    for (let restart = 0; restart < limits.length; restart++) {
      this.nodes = 0;
      this.nodeLimit = limits[restart]!;
      this.randomized = restart > 0;
      this.rng = mulberry32((baseSeed ^ Math.imul(restart + 1, 2654435769)) >>> 0);
      const grid = new Int8Array(area);
      try {
        const r = this.dfs(grid, area, 0, null, null);
        if (r !== null && this.verify(r)) return r;
        if (r === null && restart === limits.length - 1) break;
        if (r === null && this.nodeLimit === Infinity) break; // whole tree searched: no solution
      } catch (e) {
        if (e instanceof OutOfBudget) break;
        if (!(e instanceof Restart)) throw e;
      }
      if (this.work >= this.budget) break;
    }
    return this.bestPartial;
  }
}

// ---------------------------------------------------------------------------
// Budgeting across the set. Work is counted in line solves. Pass 1 gives every
// puzzle a budget by size (smallest first, so easy points bank early); pass 2
// redistributes the leftover to the puzzles still unsolved.
// ---------------------------------------------------------------------------

const TOTAL_BUDGET = 2400000;

function pass1Budget(area: number): number {
  if (area <= 900) return 30000;
  if (area <= 2600) return 300000;
  return 250000;
}

function solveSet(puzzles: { id: string; puzzle: Puzzle }[]): Map<string, Int8Array> {
  const solved = new Map<string, Int8Array>();
  const order = puzzles.slice().sort((a, b) => {
    const d = a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height;
    return d !== 0 ? d : a.id < b.id ? -1 : 1;
  });
  let spent = 0;
  const pending: { id: string; puzzle: Puzzle }[] = [];
  for (const item of order) {
    const solver = new Solver(item.puzzle, pass1Budget(item.puzzle.width * item.puzzle.height));
    const grid = solver.solve();
    spent += solver.work;
    solved.set(item.id, grid);
    if (!solver.verify(grid)) pending.push(item);
  }
  for (let i = 0; i < pending.length; i++) {
    const leftover = TOTAL_BUDGET - spent;
    if (leftover <= 0) break;
    const share = Math.floor(leftover / (pending.length - i));
    const item = pending[i]!;
    const solver = new Solver(item.puzzle, share);
    const grid = solver.solve();
    spent += solver.work;
    if (solver.verify(grid)) solved.set(item.id, grid);
  }
  return solved;
}

// ---------------------------------------------------------------------------
// Entry point: answer every instance in the input directory.
// ---------------------------------------------------------------------------

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const items: { id: string; puzzle: Puzzle }[] = [];
for (const id of readdirSync(INPUT_DIR).sort()) {
  let puzzle: Puzzle;
  try {
    puzzle = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
  } catch {
    continue;
  }
  items.push({ id, puzzle });
}
const answers = solveSet(items);
for (const item of items) {
  const grid = answers.get(item.id) ?? new Int8Array(item.puzzle.width * item.puzzle.height);
  mkdirSync(join(OUTPUT_DIR, item.id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, item.id, 'solution.txt'), gridText(item.puzzle, grid));
}
