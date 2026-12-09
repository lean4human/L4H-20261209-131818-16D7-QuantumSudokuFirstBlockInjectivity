-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.LatinSquares.SudoQFirstBlockRefutation

private theorem isSudoku_of_pairedGrid {N : ℕ} [NeZero N]
    {P : D5.S3.Quantum.LatinSquares.SudoQFirstBlockRefutation.Grid N}
    (h : D5.S3.Quantum.LatinSquares.SudoQFirstBlockRefutation.IsSudoku P) :
    FirstBlockSudoku.IsSudoku (fun r c => P (r, c)) := by
  obtain ⟨hcell, hrow, hcol, hblock⟩ := h
  refine ⟨?_, hrow, hcol, hblock⟩
  intro r c
  obtain ⟨v, hv, hp⟩ := hcell (r, c)
  refine ⟨v, hv, ?_⟩
  intro i j
  change P (r, c) i j = v i * star (v j)
  rw [hp] <;> rfl

/-- At each admissible side, the fixed TrureTuring collision has equal ordered
first-block traces and no common unitary at the original cell labels. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨N, hN, hinj⟩
  letI : NeZero N := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hN)⟩
  let w := D5.S3.Quantum.LatinSquares.SudoQFirstBlockRefutation.counterexample N hN
  have hw := w.property.2
  have hprob : ∀ s r c : FirstBlockSudoku.Index N,
      FirstBlockSudoku.probability (fun r c => w.val.1 (r, c)) s r c =
        FirstBlockSudoku.probability (fun r c => w.val.2 (r, c)) s r c := by
    intro s r c
    exact hw.pairTrace ((0, s.1), (0, s.2)) (r, c)
  obtain ⟨U, hU⟩ := hinj (fun r c => w.val.1 (r, c)) (fun r c => w.val.2 (r, c))
    (isSudoku_of_pairedGrid hw.sudokuP) (isSudoku_of_pairedGrid hw.sudokuQ) hprob
  apply hw.inequivalent
  refine ⟨U, ?_⟩
  rintro ⟨r, c⟩
  exact hU r c
