import Coelestis.GeneralRelativity.ConformalHarmonicRigidity

/-! The normalized constant factor meets the hypotheses of GR-16 rigidity. -/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

example (x : Fin 3 → ℝ) : (fun _ : Fin 3 → ℝ => (1 : ℝ)) x = 1 := by
  have hPartial (i : Fin 3) : conformalPartial (fun _ => (1 : ℝ)) i = fun _ => 0 := by
    funext y
    simp [conformalPartial]
  apply conformal_harmonic_factor_eq_one (fun _ => 1) (x := x)
  · exact differentiable_const _
  · intro i
    rw [hPartial]
    exact differentiable_const _
  · intro y
    simp only [conformalLaplacian, hPartial]
    simp [conformalPartial]
  · intro ε hε
    exact ⟨0, fun _ _ => by simpa using hε⟩

end CoelestisTest.GeneralRelativity
