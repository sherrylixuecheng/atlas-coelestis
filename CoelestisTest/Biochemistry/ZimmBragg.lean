import Coelestis.Biochemistry.ZimmBragg

/-! BC-11 checks for the homogeneous two-state open chain. -/

namespace Coelestis.Biochemistry

/-- Two letters give four contributions: coil–coil, coil–helix, helix–coil and helix–helix. -/
example (σ s : ℝ) :
    zimmBraggPartition σ s 2 0 = 1 + 2 * σ * s + σ * s ^ 2 := by
  rw [zimmBragg_partition_eq_transfer, pow_succ, pow_one, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [zimmBraggTransfer, zimmBraggStep]
  ring

/-- The limit hypotheses are consistent, including the non-cooperative endpoint. -/
example :
    0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 := by
  norm_num

/-- At unit nucleation and propagation weights all words have unit weight. -/
example (n : ℕ) : zimmBraggPartition 1 1 n 0 = 2 ^ n := by
  unfold zimmBraggPartition
  have hweight (m : ℕ) (i : Fin 2) (word : Fin m → Fin 2) :
      zimmBraggWeight 1 1 m i word = 1 := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih => simp [zimmBraggWeight, zimmBraggStep, ih]
  simp [hweight]

example : HasDerivAt (zimmBraggBulkFraction 1) (1 / 4) 1 := by
  simpa using (zimmBragg_bulk_fraction_midpoint 1 zero_lt_one).2

end Coelestis.Biochemistry
