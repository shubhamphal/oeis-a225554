# OEIS A225554: King and Empress Versus King on an $n \times n$ Chessboard

Lean 4 formalization of an unconditional disproof of Václav Kotěšovec's 2013
conjecture on [OEIS A225554](https://oeis.org/A225554) that the longest forced
checkmate $a(n)$ in the king and empress (rook plus knight) versus lone king
endgame on an $n \times n$ chessboard satisfies $a(n) \sim \frac{7}{4} n$, with
the companion paper in [`paper/oeis_a225554.pdf`](paper/oeis_a225554.pdf).

## Main Results

All public definitions and theorems are in `OeisA225554.lean` (namespace
`OeisA225554`), depending on two Mathlib modules
(`Mathlib.Topology.Algebra.Ring.Real` and
`Mathlib.Analysis.Complex.Exponential`) and only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`:

- `longestMate_lower_bound`: for all `13 ≤ n` and `10 ≤ L` with
  `n ≤ (L + 1) ^ 3`, `(9 / 5 : ℝ) * n - 32 * L ^ 2 ≤ longestMate n`.
- `longestMate_deficit_cube_le`: for all `1000 ≤ n`,
  `((9 / 5 : ℝ) * n - longestMate n) ^ 3 ≤ 32768 * n ^ 2` (equivalently
  `longestMate n ≥ (9 / 5) n - 32 n^{2/3}`).
- `eventually_le_longestMate_div`: for every `c < 9 / 5`,
  `∀ᶠ n : ℕ in Filter.atTop, c ≤ (longestMate n : ℝ) / (n : ℝ)`.
- `oeis_a225554`: `longestMate n / n` does not tend to `7 / 4` as `n → ∞`.

## Repository Layout

- `OeisA225554.lean`: game definitions, constructive file-barrier forced mate,
  smooth $\ell_\infty$ exponential potential calculus, pre-rendezvous
  lone-empress supermartingale, post-rendezvous five-interval clamped X-ray
  afterstate certificates, and main theorems.
- `Challenge.lean`, `Solution.lean`, `comparator.json`: statement-only
  challenge module, solution entry point, and comparator configuration.
- `formalization.yaml`: project and theorem-alignment metadata.
- `paper/oeis_a225554.tex`, `paper/oeis_a225554.pdf`: companion AMS LaTeX paper.

## Building

Requires Lean `v4.35.0-rc2` (via `elan`):

```sh
lake exe cache get
lake build
```

## License

Apache-2.0 (see `LICENSE`).
