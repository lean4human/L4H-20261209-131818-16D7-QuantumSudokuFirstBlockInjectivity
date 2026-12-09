import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup

open scoped BigOperators Matrix

/-- A row, column, or basis label is a pair of side-`N` coordinates.
For a row or column, the first coordinate gives the block index. -/
abbrev FirstBlockSudoku.Index (N : ℕ) := ZMod N × ZMod N

abbrev FirstBlockSudoku.Operator (N : ℕ) :=
  Matrix (FirstBlockSudoku.Index N) (FirstBlockSudoku.Index N) ℂ

abbrev FirstBlockSudoku.Grid (N : ℕ) :=
  FirstBlockSudoku.Index N → FirstBlockSudoku.Index N → FirstBlockSudoku.Operator N

/-- An orthogonal rank-one projection onto the span of a unit vector. -/
def FirstBlockSudoku.IsRankOneProjection {N : ℕ} [NeZero N]
    (P : FirstBlockSudoku.Operator N) : Prop :=
  ∃ v : FirstBlockSudoku.Index N → ℂ,
    (∑ t, star (v t) * v t) = 1 ∧
      ∀ i j, P i j = v i * star (v j)

/-- Every cell is a rank-one projection. Every row, column, and block sums to the identity. -/
def FirstBlockSudoku.IsSudoku {N : ℕ} [NeZero N] (P : FirstBlockSudoku.Grid N) : Prop :=
  (∀ r c, FirstBlockSudoku.IsRankOneProjection (P r c)) ∧
    (∀ r, (∑ c, P r c) = 1) ∧
    (∀ c, (∑ r, P r c) = 1) ∧
    (∀ a c : ZMod N, (∑ b : FirstBlockSudoku.Index N, P (a, b.1) (c, b.2)) = 1)

/-- The outcome labelled by `s` in the grid's own first block, at cell `(r,c)`. -/
noncomputable def FirstBlockSudoku.probability {N : ℕ} [NeZero N]
    (P : FirstBlockSudoku.Grid N) (s r c : FirstBlockSudoku.Index N) : ℂ :=
  Matrix.trace (P (0, s.1) (0, s.2) * P r c)

/-- One unitary conjugates both grids cell by cell at their original labels. -/
def FirstBlockSudoku.CommonUnitary {N : ℕ} [NeZero N]
    (P Q : FirstBlockSudoku.Grid N) : Prop :=
  ∃ U : Matrix.unitaryGroup (FirstBlockSudoku.Index N) ℂ,
    ∀ r c, Q r c = (U : FirstBlockSudoku.Operator N) * P r c *
      Matrix.conjTranspose (U : FirstBlockSudoku.Operator N)

/-- There is a side `N ≥ 3` at which equality of first-block probabilities forces equivalence. -/
def wishpool_target_prop : Prop :=
  ∃ (N : ℕ) (hN : 3 ≤ N),
    letI : NeZero N := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hN)⟩
    ∀ P Q : FirstBlockSudoku.Grid N,
      FirstBlockSudoku.IsSudoku P → FirstBlockSudoku.IsSudoku Q →
      (∀ s r c, FirstBlockSudoku.probability P s r c = FirstBlockSudoku.probability Q s r c) →
      FirstBlockSudoku.CommonUnitary P Q
