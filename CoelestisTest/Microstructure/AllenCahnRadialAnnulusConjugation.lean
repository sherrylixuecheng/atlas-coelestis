import Coelestis.Microstructure.AllenCahnRadialAnnulusConjugation

/-! MK-14 · Concrete lifted Dirichlet data and the three-dimensional residual. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example :
    allenCahnAnnulusLift 2 (fun x => x - 2) (fun _ => 0) (0, 1) = -1 ∧
      allenCahnAnnulusLift 2 (fun x => x - 2) (fun _ => 0) (0, 3) = 1 := by
  exact (allenCahn_annulus_lift_data 1 3 2 0 (fun x => x - 2) (fun _ => 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.mpr ⟨rfl, rfl⟩

example : allenCahnAnnulusResidual 1 2
    (allenCahnAnnulusLift 2 (fun _ => 1) (fun p => p.2 ^ 2)) 0 2 = 23 := by
  have hDeriv : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    simpa using ((hasDerivAt_id' x).pow 2).deriv
  have hSpace : Differentiable ℝ (fun x : ℝ => x ^ 2) := by fun_prop
  have hSecond : DifferentiableAt ℝ (deriv (fun x : ℝ => x ^ 2)) 2 := by
    rw [hDeriv]
    fun_prop
  rw [allenCahn_annulus_lift_residual 1 2 0 2 (fun _ => 1) (fun p => p.2 ^ 2)
    (by norm_num) (differentiable_const 1) (by simp) (differentiableAt_const _) hSpace hSecond]
  norm_num [allenCahnAnnulusLiftSource, hDeriv, Real.rpow_neg, Real.rpow_one]

end Coelestis.Microstructure
