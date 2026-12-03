module

public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

namespace OeisA225554

/-- A square on an `n x n` chessboard, indexed by `Fin n x Fin n`. -/
abbrev Square (n : ℕ) := Fin n × Fin n

/-- A configuration of White king, Black king, and optional White empress on an `n x n` board. -/
structure Position (n : ℕ) where
  /-- Coordinates of the White king. -/
  whiteKing : Square n
  /-- Coordinates of the Black king. -/
  blackKing : Square n
  /-- Coordinates of the White empress, or `none` once captured. -/
  empress : Option (Square n)

/-- Unsigned one-dimensional coordinate distance `max a b - min a b`. -/
def distance (a b : ℕ) : ℕ := max a b - min a b

/-- Strict betweenness of a natural coordinate `b` between `a` and `c`. -/
def between (a b c : ℕ) : Prop := min a c < b ∧ b < max a c

/-- One-square king step (orthogonal or diagonal) between distinct squares. -/
def kingStep {n : ℕ} (a b : Square n) : Prop :=
  a ≠ b ∧ distance a.1 b.1 ≤ 1 ∧ distance a.2 b.2 ≤ 1

/-- An empress can leap like a knight or slide like a rook without jumping occupied squares. -/
def empressStep {n : ℕ} (a b : Square n) (occupied : Square n → Prop) : Prop :=
  (distance a.1 b.1 = 1 ∧ distance a.2 b.2 = 2) ∨
  (distance a.1 b.1 = 2 ∧ distance a.2 b.2 = 1) ∨
  (a.1 = b.1 ∧ a.2 ≠ b.2 ∧
    ∀ j : Fin n, between a.2 j b.2 → ¬ occupied (a.1, j)) ∨
  (a.2 = b.2 ∧ a.1 ≠ b.1 ∧
    ∀ i : Fin n, between a.1 i b.1 → ¬ occupied (i, a.2))

/-- A position is legal if the kings are distinct and non-adjacent and any empress is disjoint
from both kings. -/
def Position.legal {n : ℕ} (p : Position n) : Prop :=
  p.whiteKing ≠ p.blackKing ∧ ¬ kingStep p.whiteKing p.blackKing ∧
    ∀ e, p.empress = some e → e ≠ p.whiteKing ∧ e ≠ p.blackKing

/-- Black is in check if White's empress is present and attacks Black's king (with White's king
blocking rook lines). -/
def Position.blackInCheck {n : ℕ} (p : Position n) : Prop :=
  ∃ e, p.empress = some e ∧ empressStep e p.blackKing (· = p.whiteKing)

/-- Legal White move: either a White king step or a White empress step blocked by either king. -/
def whiteMove {n : ℕ} (p q : Position n) : Prop :=
  q.legal ∧ q.blackKing = p.blackKing ∧
    ((kingStep p.whiteKing q.whiteKing ∧ q.empress = p.empress) ∨
      (q.whiteKing = p.whiteKing ∧ ∃ e e', p.empress = some e ∧ q.empress = some e' ∧
        empressStep e e' (fun s => s = p.whiteKing ∨ s = p.blackKing)))

/-- Legal Black king move, capturing the empress if landing on its square and not ending in
check. -/
def blackMove {n : ℕ} (p q : Position n) : Prop :=
  q.legal ∧ q.whiteKing = p.whiteKing ∧ kingStep p.blackKing q.blackKing ∧
    q.empress = (if p.empress = some q.blackKing then none else p.empress) ∧
    ¬ q.blackInCheck

/-- Black is checkmated if Black is in check and has no legal reply. -/
def checkmate {n : ℕ} (p : Position n) : Prop :=
  p.blackInCheck ∧ ¬ ∃ q, blackMove p q

/-- Starting with White to move, White can force mate within the given number of
White moves. Requiring a Black reply in the recursive case excludes stalemate. -/
def whiteMatesWithin {n : ℕ} : ℕ → Position n → Prop
  | 0, _ => False
  | m + 1, p => ∃ q, whiteMove p q ∧
      (checkmate q ∨
        ((∃ r, blackMove q r) ∧ ∀ r, blackMove q r → whiteMatesWithin m r))

/-- The maximum of the minimum mate lengths from winning positions with White
on move, counting the mating move and using no move-count draw cutoff. -/
noncomputable def longestMate (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ p : Position n, p.legal ∧ p.empress.isSome = true ∧
    ¬ p.blackInCheck ∧ IsLeast {k : ℕ | whiteMatesWithin k p} m}


/-- Quantitative block-scale lower bound: for every board size `n >= 13` and block length
`L >= 10` with `n <= (L + 1)^3`, `longestMate n >= (9 / 5) n - 32 L^2`. -/
theorem longestMate_lower_bound {n L : ℕ} (hn : 13 ≤ n) (hL : 10 ≤ L) (hnL : n ≤ (L + 1) ^ 3) :
    (9 / 5 : ℝ) * (n : ℝ) - 32 * (L : ℝ) ^ 2 ≤ (longestMate n : ℝ) := by
  sorry

/-- Explicit `O(n^{2/3})` lower bound for king and empress versus king: for every `n >= 1000`,
`((9 / 5) n - longestMate n)^3 <= 32768 n^2`, i.e., `longestMate n >= (9 / 5) n - 32 n^{2/3}`. -/
theorem longestMate_deficit_cube_le {n : ℕ} (hn : 1000 ≤ n) :
    ((9 / 5 : ℝ) * (n : ℝ) - (longestMate n : ℝ)) ^ 3 ≤ 32768 * (n : ℝ) ^ 2 := by
  sorry

/-- The normalized longest mate length `longestMate n / n` eventually exceeds every real constant
strictly below `9 / 5`, establishing `liminf_{n -> infinity} longestMate n / n >= 9 / 5`. -/
theorem eventually_le_longestMate_div {c : ℝ} (hc : c < 9 / 5) :
    ∀ᶠ n : ℕ in Filter.atTop, c ≤ (longestMate n : ℝ) / (n : ℝ) := by
  sorry

/-- Disproof of Vaclav Kotesovec's conjecture (OEIS A225554, May 10, 2013): `longestMate n / n`
does not converge to `7 / 4` as `n -> infinity`. -/
theorem oeis_a225554 :
    ¬ Filter.Tendsto (fun n : ℕ => (longestMate n : ℝ) / (n : ℝ))
        Filter.atTop (nhds (7 / 4 : ℝ)) := by
  sorry

end OeisA225554

end
