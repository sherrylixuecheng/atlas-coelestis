import Coelestis.ParticlePhysics.SU2AnomalyParity

/-! # PP-35 · Known answers for the doublet and higher-isospin sign factors

The theorems are applied to concrete multiplets: the weight-sum identity for the
triplet (`4 + 0 + 4 = 2 · 4`), the parity criterion for the doublet and the spin-3/2
multiplet, and the sign criterion for one doublet plus one spin-5/2 multiplet. -/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open scoped BigOperators

example : su2QuadraticIndex 0 = 0 ∧ su2QuadraticIndex 1 = 1 ∧
    su2QuadraticIndex 3 = 10 ∧ su2QuadraticIndex 5 = 35 := by
  decide

-- One doublet flips the sign, while two doublets leave it invariant.
example : (∏ _i ∈ Finset.range 1, (-1 : ℤ) ^ su2QuadraticIndex 1) = -1 := by
  decide

example : (∏ _i ∈ Finset.range 2, (-1 : ℤ) ^ su2QuadraticIndex 1) = 1 := by
  decide

-- In the ordinary anomaly, a spin-5/2 multiplet cancels the sign of a single doublet.
example : (∏ i ∈ Finset.range 2, (-1 : ℤ) ^ su2QuadraticIndex (4 * i + 1)) = 1 := by
  decide

-- A spin-3/2 multiplet leaves the ordinary sign of a single doublet unchanged.
example : (∏ i ∈ Finset.range 2, (-1 : ℤ) ^ su2QuadraticIndex (2 * i + 1)) = -1 := by
  decide

/-- Weight sum for the triplet `n = 2`: weights `2, 0, -2`, index `4`. -/
example : (∑ k ∈ Finset.range (2 + 1), ((2 : ℕ) - 2 * (k : ℤ)) ^ 2) = 8 := by
  rw [su2QuadraticIndex_weight_sum 2]
  decide

/-- The doublet has odd index, the spin-3/2 multiplet (`n = 3`) even index. -/
example : Odd (su2QuadraticIndex 1) ∧ ¬ Odd (su2QuadraticIndex 3) :=
  ⟨(su2QuadraticIndex_odd_iff 1).2 rfl, fun h => by
    have := (su2QuadraticIndex_odd_iff 3).1 h
    omega⟩

/-- One doublet and one spin-5/2 multiplet (`n = 1, 5`): two factors with `n % 4 = 1`, so
the ordinary anomaly sign is `+1`. -/
example : (∏ i ∈ Finset.range 2, (-1 : ℤ) ^ su2QuadraticIndex (4 * i + 1)) = 1 :=
  (su2_anomaly_sign_eq_one_iff (Finset.range 2) (fun i => 4 * i + 1)).2 (by decide)

/-- Three doublets: an odd count, so the sign is not `+1`. -/
example : (∏ _i ∈ Finset.range 3, (-1 : ℤ) ^ su2QuadraticIndex 1) ≠ 1 := fun h =>
  absurd ((su2_doublet_sign_eq_one_iff 3).1 h) (by decide)

/-! ## PP-35.5 (PP-12 restore) -/

/-- Three generations: four doublets each, trivial sign. -/
example : (∏ s ∈ (Finset.univ : Finset (Fin 3 × (Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Unit ⊕ Unit))),
    (-1 : ℤ) ^ su2QuadraticIndex (smDoubledIsospin s.2)) = 1 :=
  (sm_generations_su2_doublet_count_sign 3).2

/-- Known answer: without the lepton doublet the three quark-colour doublets give sign `−1`. -/
example : (∏ c : Fin 3, (-1 : ℤ) ^ su2QuadraticIndex (smDoubledIsospin (Sum.inl c))) = -1 := by
  decide

end Coelestis.ParticlePhysics
