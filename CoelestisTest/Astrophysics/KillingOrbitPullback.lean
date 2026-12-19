import Lightlike.Spacetime.KillingOrbitFLRW

/-! AC-09.1 permits a degenerate pullback, even after keeping only translation parameters. -/

set_option autoImplicit false

namespace Coelestis.Astrophysics.KillingOrbitTest

open Lightlike Metric

private abbrev Spacetime := ℝ × (Fin 3 → ℝ)
private abbrev Idx := SpaceForm.Idx

private def spatialMode (x : Fin 3 → ℝ) : Idx → ℝ := Sum.elim x (fun _ => 0)

/-- Zero fields and a zero symmetric metric satisfy the pullback theorem in four ambient
dimensions. The derivative restricted to spatial translations still has a kernel. -/
example :
    ∃ Φ : ℝ × (Idx → ℝ) → Spacetime,
      Φ (0, 0) = 0 ∧ DifferentiableAt ℝ Φ (0, 0) ∧
      (∀ u v, (0 : Spacetime →L[ℝ] Spacetime →L[ℝ] ℝ)
        (fderiv ℝ Φ (0, 0) u) (fderiv ℝ Φ (0, 0) v) = 0) ∧
      ¬ Function.Injective (fun x : Fin 3 → ℝ => fderiv ℝ Φ (0, 0) (0, spatialMode x)) := by
  obtain ⟨T, ε, Φ, o₂, hT, hε, ho₂, hDo₂, hΦ⟩ :=
    flrw_of_killing_algebra 0
      (fun _ : Spacetime => (0 : Spacetime →L[ℝ] Spacetime →L[ℝ] ℝ))
      (fun _ _ => (0 : Spacetime)) (fun _ => (0 : Spacetime)) (fun _ => (0 : Spacetime))
      0 (ρ := 1) (by norm_num) (fun _ => contDiffAt_const)
      (fun _ _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
      (by simp) (by simp [VectorField.lieBracket]) (by simp)
      (fun t => hasDerivAt_const t 0) (by simp)
  obtain ⟨hCenter, _, hSpace, hAt⟩ := hΦ 0 (mem_ball_self hε)
  refine ⟨Φ, hCenter, (hAt 0 (mem_ball_self hε)).1, by simp, ?_⟩
  intro hInj
  have hImage : fderiv ℝ Φ (0, 0) (0, spatialMode (fun _ => 1)) =
      fderiv ℝ Φ (0, 0) (0, spatialMode 0) := by
    rw [hSpace, hSpace]
    simp
  have hInput := congrFun (hInj hImage) (0 : Fin 3)
  norm_num at hInput

/-- For the independent flat comparison, the coordinate derivative is invertible and the
Minkowski form has trivial radical, a negative time sign, and positive spatial signs. -/
example :
    let G : Spacetime → Spacetime → ℝ := fun u v => -u.1 * v.1 + ∑ i, u.2 i * v.2 i
    Function.Bijective (fderiv ℝ (id : Spacetime → Spacetime) 0) ∧
    (∀ u, (∀ v, G u v = 0) → u = 0) ∧
    G (1, 0) (1, 0) = -1 ∧
    ∀ i, G (0, Pi.single i 1) (0, Pi.single i 1) = 1 := by
  classical
  dsimp only
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · simpa using (Function.bijective_id : Function.Bijective (id : Spacetime → Spacetime))
  · intro u hu
    apply Prod.ext
    · simpa using hu (1, 0)
    · funext i
      simpa [Pi.single_apply, mul_ite] using hu (0, Pi.single i 1)
  · intro i
    simp [Pi.single_apply, mul_ite]

end Coelestis.Astrophysics.KillingOrbitTest
