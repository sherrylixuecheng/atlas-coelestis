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

/-- Nonlinear flux `ψ(R, Z) = R² + Z` (transverse slope `∂ψ/∂Z = 1`) and the flux function
`F = ψ²`, whose gradient is `2ψ ∇ψ`. -/
example (x : ℝ × ℝ) :
    ∀ᶠ y in 𝓝 x, y.1 ^ 2 + y.2 = x.1 ^ 2 + x.2 →
      (y.1 ^ 2 + y.2) ^ 2 = (x.1 ^ 2 + x.2) ^ 2 := by
  have hψd : Differentiable ℝ (fun y : ℝ × ℝ => y.1 ^ 2 + y.2) := by fun_prop
  have hψ' : ∀ z : ℝ × ℝ, HasFDerivAt (fun y : ℝ × ℝ => y.1 ^ 2 + y.2)
      ((2 • z.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    fun z => (hasFDerivAt_fst.pow 2).add hasFDerivAt_snd
  apply gradShafranov_locally_constant_on_level univ isOpen_univ
    (fun y : ℝ × ℝ => y.1 ^ 2 + y.2) (fun y => (y.1 ^ 2 + y.2) ^ 2)
  · exact fun _ _ => by fun_prop
  · exact fun _ _ => by fun_prop
  · exact fun z _ => ⟨_, ((hψd z).hasFDerivAt.pow 2).fderiv⟩
  · exact mem_univ _
  · rw [(hψ' x).fderiv]
    simp

end CoelestisTest.Plasma
