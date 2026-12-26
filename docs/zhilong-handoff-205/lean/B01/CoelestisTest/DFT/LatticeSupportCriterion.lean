import Coelestis.DFT.LatticeSupportCriterion
import DFT.Lattice.HK.Examples

/-! The support hypothesis fails for the shared ground state of the triangle counterexample,
and the hypotheses of the criterion are satisfiable. Draft author: Claude Opus 5.6. Unbuilt. -/

namespace CoelestisTest.DFT

open DFT.Lattice.HK QM.Finite Matrix

/-- Known answer: on the triangle the weight of site 2 is constant on the support of `(1,0,-1)`. -/
example : ¬ ∀ (w : Fin 3 → ℝ) (κ : ℝ),
    (∀ c, (![1, 0, -1] : Fin 3 → ℝ) c ≠ 0 → ∑ i, w i * occ3 i c = κ) → ∃ k, ∀ i, w i = k := by
  intro h
  obtain ⟨k, hk⟩ := h ![0, 1, 0] 1 (by
    intro c hc
    fin_cases c <;> simp [occ3, Fin.sum_univ_three] at hc ⊢)
  have h0 := hk 0
  have h1 := hk 1
  simp at h0 h1
  linarith

/-- Non-vacuity: one site, one configuration, unit gap. -/
example :
    (∀ (w : Fin 1 → ℝ) (κ : ℝ), (∀ c, (fun _ : Fin 1 => (1 : ℝ)) c ≠ 0 →
      ∑ i, w i * (fun (_ _ : Fin 1) => (1 : ℝ)) i c = κ) → ∃ k, ∀ i, w i = k) ↔
    ∀ v' : Fin 1 → ℝ, IsGroundState (hamN 0 (fun _ _ => 1) v') (fun _ : Fin 1 => (1 : ℝ)) →
      ∃ k, ∀ i, (0 : Fin 1 → ℝ) i - v' i = k := by
  refine Coelestis.DFT.lattice_hk_unique_iff_support (g := 1) (Matrix.transpose_zero) ?_ ?_
    one_pos ?_
  · refine ⟨fun h => one_ne_zero (congrFun h 0), fun φ => ?_⟩
    simp [qf, hamN, dotProduct, Matrix.mulVec]
  · simp [dotProduct]
  · intro χ hχ
    have h0 : χ 0 = 0 := by simpa [dotProduct] using hχ
    simp [qf, hamN, dotProduct, Matrix.mulVec, h0]

end CoelestisTest.DFT
