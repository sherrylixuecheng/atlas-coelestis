import Coelestis.Plasma.GradShafranovConnectedFlux

/-! A scalar equal to the transverse coordinate is constant on its flux levels. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Set Filter
open scoped Topology

example (x : ℝ × ℝ) :
    ∀ᶠ y in 𝓝 x, y.2 = x.2 → y.2 = x.2 := by
  apply gradShafranov_locally_constant_on_level univ isOpen_univ
    (Prod.snd : ℝ × ℝ → ℝ) Prod.snd
  · exact fun _ _ => contDiff_snd.contDiffAt
  · exact fun _ _ => differentiable_snd _
  · exact fun _ _ => ⟨1, by simp⟩
  · exact mem_univ _
  · change (fderiv ℝ (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) x) (0, 1) ≠ 0
    rw [(ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv]
    exact one_ne_zero

end CoelestisTest.Plasma
