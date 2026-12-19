import ComparatorChallenges.CoulsonRushbrooke

/-!
# CG-100 (CG-04 statement) · Coulson–Rushbrooke pairing

For the finite real Hückel matrix of an alternant hydrocarbon, the two diagonal
blocks vanish and the coupling blocks are transposes. The energy reference sets
the common on-site term to zero. The reflection sign of the characteristic
polynomial is fixed by the total number of orbitals. Changing the sign of the
coordinates on one sublattice pairs the eigenspaces at opposite energies.
-/

namespace Coelestis.ChemicalGraph

open ComparatorChallenges.CoulsonRushbrooke Matrix

/-- Characteristic-polynomial reflection and pairing of eigenvalues in the alternant model. -/
theorem coulsonRushbrooke : ComparatorChallenges.CoulsonRushbrooke.AlternantPairing := by
  intro p q B _
  let sign : Fin p ⊕ Fin q → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  let D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := diagonal sign
  have hD : D * D = 1 := by
    change diagonal sign * diagonal sign = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    ext (i | i) (j | j) <;> simp [sign, diagonal_apply]
  have hConj (a : ℝ) :
      D * (scalar _ a - adjacency B) * D = scalar _ a + adjacency B := by
    change diagonal sign * (scalar _ a - adjacency B) * diagonal sign = _
    ext (i | i) (j | j) <;>
      simp [mul_diagonal, diagonal_mul, sign, adjacency, scalar_apply, diagonal_apply]
    split <;> simp_all
  have hReflect (a : ℝ) :
      scalar _ (-a) - adjacency B = -(scalar _ a + adjacency B) := by
    rw [map_neg, neg_add_rev, sub_eq_add_neg]
    exact add_comm _ _
  have hAnti : adjacency B * D = -(D * adjacency B) := by
    change adjacency B * diagonal sign = -(diagonal sign * adjacency B)
    ext (i | i) (j | j) <;> simp [mul_diagonal, diagonal_mul, sign, adjacency]
  have hPair (a : ℝ) (v : Fin p ⊕ Fin q → ℝ) (hv : v ≠ 0)
      (heigen : adjacency B *ᵥ v = a • v) :
      ∃ w : Fin p ⊕ Fin q → ℝ, w ≠ 0 ∧ adjacency B *ᵥ w = (-a) • w := by
    refine ⟨D *ᵥ v, ?_, ?_⟩
    · intro h
      apply hv
      calc
        v = (D * D) *ᵥ v := by rw [hD, one_mulVec]
        _ = 0 := by rw [← mulVec_mulVec, h, mulVec_zero]
    · rw [mulVec_mulVec, hAnti, neg_mulVec, ← mulVec_mulVec, heigen,
        mulVec_smul, neg_smul]
  constructor
  · intro a
    rw [eval_charpoly, eval_charpoly, hReflect, det_neg, ← hConj a, det_mul, det_mul]
    have hDet : D.det * D.det = 1 := by rw [← det_mul, hD, det_one]
    rw [mul_right_comm D.det, hDet, one_mul]
    simp
  · intro a
    constructor
    · rintro ⟨v, hv, heigen⟩
      exact hPair a v hv heigen
    · rintro ⟨v, hv, heigen⟩
      simpa using hPair (-a) v hv heigen

end Coelestis.ChemicalGraph
