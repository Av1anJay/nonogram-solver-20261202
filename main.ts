// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Exact line solving (forward/backward block-fit tables give the cells forced in every placement
// of a line), propagated to a fixed point; then probing (tentatively set a cell, propagate, keep
// what a contradiction proves) and depth-first search branching on single cells. Deterministic:
// everything is budgeted by work (line solves), never by the clock, and instances go smallest first.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const U = 0, F = 1, E = 2; // unknown, filled, empty

type Puzzle = { w: number; h: number; rows: number[][]; cols: number[][] };

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [w, h] = lines[0]!.trim().split(/\s+/).map(Number);
  const clue = (s: string | undefined): number[] => {
    if (s === undefined) return [];
    const t = s.trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number).filter((n) => n > 0);
  };
  const rows: number[][] = [];
  for (let r = 0; r < h!; r++) rows.push(clue(lines[1 + r]));
  const cols: number[][] = [];
  for (let c = 0; c < w!; c++) cols.push(clue(lines[1 + h! + c]));
  return { w: w!, h: h!, rows, cols };
}

// Exact line solver. line[0..L-1] holds cell states; clue = block lengths. Writes the refined
// line into out (known cells unchanged, newly forced cells set) and returns false on contradiction.
// Method: fwd[j][i] = first j blocks fit in line[0..i); bwd[j][i] = blocks j.. fit in line[i..L).
// A cell can be empty when some split point works on both sides; it can be filled when some block
// placement covering it works on both sides. Cells that can only be one thing are forced.
function solveLine(line: Int8Array, clue: number[], out: Int8Array): boolean {
  const L = line.length;
  const k = clue.length;
  // prefix counts of known-empty / known-filled cells for O(1) range queries
  const emptyBefore = new Int32Array(L + 1);
  const filledBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i]! + (line[i] === E ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i]! + (line[i] === F ? 1 : 0);
  }
  const noEmpty = (a: number, b: number) => emptyBefore[b]! - emptyBefore[a]! === 0;
  const noFilled = (a: number, b: number) => filledBefore[b]! - filledBefore[a]! === 0;
  const W1 = L + 1;
  const fwd = new Uint8Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== F;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== F && fwd[(j - 1) * W1 + s - 1] === 1;
      }
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== F && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  const canEmpty = new Uint8Array(L);
  for (let c = 0; c < L; c++) {
    if (line[c] === F) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canEmpty[c] = 1; break; }
    }
  }
  const fillMark = new Int32Array(L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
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
    out[c] = f && e ? U : f ? F : E;
  }
  return true;
}

// Count placements of a line consistent with its known cells, capped at `cap`.
// DP over (pos, block, run): run = length of the current open run of block `block`.
function countPlacements(line: Int8Array, clue: number[], cap: number): number {
  const n = line.length;
  const B = clue.length;
  const maxRun = B ? Math.max(...clue) : 0;
  const stride = maxRun + 1;
  const idx = (b: number, run: number) => b * stride + run;
  let cur = new Int32Array((B + 1) * stride);
  let nxt = new Int32Array((B + 1) * stride);
  cur[idx(0, 0)] = 1;
  for (let pos = 0; pos < n; pos++) {
    nxt.fill(0);
    const cell = line[pos]!;
    for (let b = 0; b <= B; b++) {
      const runCap = b < B ? clue[b]! : 0;
      for (let run = 0; run <= runCap; run++) {
        const ways = cur[idx(b, run)]!;
        if (!ways) continue;
        if (cell !== F) {
          if (run === 0) nxt[idx(b, 0)] = Math.min(cap, nxt[idx(b, 0)]! + ways);
          else if (run === runCap) nxt[idx(b + 1, 0)] = Math.min(cap, nxt[idx(b + 1, 0)]! + ways);
        }
        if (cell !== E && run < runCap) nxt[idx(b, run + 1)] = Math.min(cap, nxt[idx(b, run + 1)]! + ways);
      }
    }
    [cur, nxt] = [nxt, cur];
  }
  let total = cur[idx(B, 0)]!;
  if (B > 0) total += cur[idx(B - 1, clue[B - 1]!)]!;
  return Math.min(cap, total);
}

// Enumerate up to `limit` placements of a line consistent with its known cells.
function placements(line: Int8Array, clue: number[], limit: number): Int8Array[] {
  const n = line.length;
  const out: Int8Array[] = [];
  const cur = new Int8Array(n);
  const rec = (pos: number, b: number, run: number): void => {
    if (out.length >= limit) return;
    if (pos === n) {
      if ((run === 0 && b === clue.length) || (b === clue.length - 1 && run === clue[b])) out.push(Int8Array.from(cur));
      return;
    }
    const cell = line[pos]!;
    if (cell !== F) {
      if (run === 0) { cur[pos] = E; rec(pos + 1, b, 0); }
      else if (b < clue.length && run === clue[b]) { cur[pos] = E; rec(pos + 1, b + 1, 0); }
    }
    if (cell !== E && b < clue.length && run < clue[b]!) { cur[pos] = F; rec(pos + 1, b, run + 1); }
    cur[pos] = U;
  };
  rec(0, 0, 0);
  return out;
}

class Solver {
  p: Puzzle;
  grid: Int8Array;
  work = 0; // line solves spent
  budget: number;
  constructor(p: Puzzle, budget: number) {
    this.p = p;
    this.grid = new Int8Array(p.w * p.h);
    this.budget = budget;
  }
  // line solving to a fixed point on `grid` (changed in place), seeded by dirty lines.
  // Returns 'solved' | 'stuck' | 'contradiction'.
  propagate(grid: Int8Array, dirtyR: Uint8Array | null = null, dirtyC: Uint8Array | null = null): string {
    const { w, h, rows, cols } = this.p;
    dirtyR ??= new Uint8Array(h).fill(1);
    dirtyC ??= new Uint8Array(w).fill(1);
    const buf = new Int8Array(Math.max(w, h));
    const out = new Int8Array(Math.max(w, h));
    let more = true;
    while (more) {
      more = false;
      for (let r = 0; r < h; r++) {
        if (!dirtyR[r]) continue;
        dirtyR[r] = 0;
        let unknown = 0;
        for (let c = 0; c < w; c++) { buf[c] = grid[r * w + c]!; if (buf[c] === U) unknown++; }
        if (!unknown) continue;
        if (++this.work > this.budget) return 'stuck';
        if (!solveLine(buf.subarray(0, w), rows[r]!, out.subarray(0, w))) return 'contradiction';
        for (let c = 0; c < w; c++) {
          if (out[c] !== buf[c]) { grid[r * w + c] = out[c]!; dirtyC[c] = 1; more = true; }
        }
      }
      for (let c = 0; c < w; c++) {
        if (!dirtyC[c]) continue;
        dirtyC[c] = 0;
        let unknown = 0;
        for (let r = 0; r < h; r++) { buf[r] = grid[r * w + c]!; if (buf[r] === U) unknown++; }
        if (!unknown) continue;
        if (++this.work > this.budget) return 'stuck';
        if (!solveLine(buf.subarray(0, h), cols[c]!, out.subarray(0, h))) return 'contradiction';
        for (let r = 0; r < h; r++) {
          if (out[r] !== buf[r]) { grid[r * w + c] = out[r]!; dirtyR[r] = 1; more = true; }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }
  verify(grid: Int8Array): boolean {
    const { w, h, rows, cols } = this.p;
    const clueOf = (cells: number[]): number[] => {
      const out: number[] = [];
      let run = 0;
      for (const v of cells) { if (v === F) run++; else if (run) { out.push(run); run = 0; } }
      if (run) out.push(run);
      return out;
    };
    const same = (a: number[], b: number[]) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let r = 0; r < h; r++) {
      const cells: number[] = [];
      for (let c = 0; c < w; c++) cells.push(grid[r * w + c]!);
      if (!same(clueOf(cells), rows[r]!)) return false;
    }
    for (let c = 0; c < w; c++) {
      const cells: number[] = [];
      for (let r = 0; r < h; r++) cells.push(grid[r * w + c]!);
      if (!same(clueOf(cells), cols[c]!)) return false;
    }
    return true;
  }
  // probing: for each unknown cell (in scan order), try F then E on a copy; a contradiction
  // proves the other value, which is applied to the real grid. Returns false on contradiction.
  probe(grid: Int8Array): boolean {
    const { w, h } = this.p;
    let progress = true;
    while (progress) {
      progress = false;
      const st = this.propagate(grid);
      if (st === 'contradiction') return false;
      if (st === 'solved') return true;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== U) continue;
        if (this.work > this.budget) return true;
        const r = Math.floor(i / w), c = i % w;
        let proved = 0;
        for (const v of [F, E]) {
          const trial = Int8Array.from(grid);
          trial[i] = v;
          const dR = new Uint8Array(h); dR[r] = 1;
          const dC = new Uint8Array(w); dC[c] = 1;
          const ts = this.propagate(trial, dR, dC);
          if (ts === 'contradiction') { proved = v === F ? E : F; break; }
          if (ts === 'solved') { grid.set(trial); return true; }
        }
        if (proved) { grid[i] = proved; progress = true; }
      }
    }
    return true;
  }
  // depth-first search: propagate + probe, then branch on one unknown cell.
  search(grid: Int8Array): boolean {
    if (this.work > this.budget) return false;
    const st = this.propagate(grid);
    if (st === 'contradiction') return false;
    if (st === 'solved') return true;
    // pick the unknown cell whose row+column have the fewest unknowns left
    const { w, h } = this.p;
    const rowUnk = new Int32Array(h);
    const colUnk = new Int32Array(w);
    let anyUnknown = false;
    for (let r = 0; r < h; r++) for (let c = 0; c < w; c++) {
      if (grid[r * w + c] === U) { rowUnk[r]!++; colUnk[c]!++; anyUnknown = true; }
    }
    if (!anyUnknown) return this.verify(grid);
    // branch on the line with the fewest placements when one is small enough
    let bestKind = -1, bestIdx = -1, bestCount = Infinity;
    let bestLine: Int8Array | null = null;
    const lineBuf = new Int8Array(Math.max(w, h));
    for (let r = 0; r < h; r++) {
      if (!rowUnk[r]) continue;
      for (let c = 0; c < w; c++) lineBuf[c] = grid[r * w + c]!;
      const cnt = countPlacements(lineBuf.subarray(0, w), this.p.rows[r]!, 49);
      if (cnt > 1 && cnt < bestCount) { bestCount = cnt; bestKind = 0; bestIdx = r; bestLine = Int8Array.from(lineBuf.subarray(0, w)); }
    }
    for (let c = 0; c < w; c++) {
      if (!colUnk[c]) continue;
      for (let r = 0; r < h; r++) lineBuf[r] = grid[r * w + c]!;
      const cnt = countPlacements(lineBuf.subarray(0, h), this.p.cols[c]!, 49);
      if (cnt > 1 && cnt < bestCount) { bestCount = cnt; bestKind = 1; bestIdx = c; bestLine = Int8Array.from(lineBuf.subarray(0, h)); }
    }
    const saved = Int8Array.from(grid);
    if (bestKind >= 0 && bestLine && bestCount <= 48) {
      const clue = bestKind === 0 ? this.p.rows[bestIdx]! : this.p.cols[bestIdx]!;
      for (const opt of placements(bestLine, clue, 48)) {
        grid.set(saved);
        if (bestKind === 0) for (let c = 0; c < w; c++) grid[bestIdx * w + c] = opt[c]!;
        else for (let r = 0; r < h; r++) grid[r * w + bestIdx] = opt[r]!;
        if (this.search(grid)) return true;
        if (this.work > this.budget) { grid.set(saved); return false; }
      }
      grid.set(saved);
      return false;
    }
    let best = -1, bestScore = Infinity;
    for (let r = 0; r < h; r++) for (let c = 0; c < w; c++) {
      if (grid[r * w + c] !== U) continue;
      const s = rowUnk[r]! + colUnk[c]!;
      if (s < bestScore) { bestScore = s; best = r * w + c; }
    }
    const saved2 = Int8Array.from(grid);
    for (const v of [F, E]) {
      grid.set(saved2);
      grid[best] = v;
      if (this.search(grid)) return true;
      if (this.work > this.budget) { grid.set(saved2); return false; }
    }
    grid.set(saved2);
    return false;
  }
  solve(): boolean {
    return this.search(this.grid);
  }
  render(): string {
    const { w, h } = this.p;
    const lines: string[] = [];
    for (let r = 0; r < h; r++) {
      let s = '';
      for (let c = 0; c < w; c++) s += this.grid[r * w + c] === F ? '#' : '.';
      lines.push(s);
    }
    return lines.join('\n') + '\n';
  }
}

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, p: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
puzzles.sort((a, b) => a.p.w * a.p.h - b.p.w * b.p.h);
let totalBudget = 700000;
for (const { id, p } of puzzles) {
  const area = p.w * p.h;
  const base = area <= 800 ? 30000 : area <= 2200 ? 100000 : 200000;
  const budget = Math.min(base, totalBudget);
  const solver = new Solver(p, budget);
  const ok = solver.solve();
  totalBudget -= Math.min(solver.work, budget);
  if (totalBudget < 20000) totalBudget = 20000;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), solver.render());
  console.error(`${id} ${p.w}x${p.h} solved=${ok} work=${solver.work}`);
}
