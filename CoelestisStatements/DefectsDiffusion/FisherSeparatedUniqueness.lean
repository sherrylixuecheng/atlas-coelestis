import CoelestisStatements.DefectsDiffusion.FisherQuasisteady
import CoelestisStatements.DefectsDiffusion.FisherCoupledTemporalMode

/-!
# DD-09 · Uniqueness of the decaying separated mode

For a positive temporal rate s, take a separated grain profile
exp(st) V(x) W(z) and normalize V(0)=1. The bulk heat equation and decay
in the transverse direction determine V and its wall derivative. This
fixes the leakage coefficient in the storage equation for W, so decay and
prescribed surface concentration determine W as well. The theorem applies to
separated exponentially driven data with smooth extensions of the profiles
to the real line. The converse constructs those factors, and amplitude scaling
verifies the corresponding bulk and wall PDEs. General histories remain open.
-/

set_option autoImplicit false
namespace Coelestis.DefectsDiffusion

open Filter
open scoped Topology

/-- The two decaying factors and the transverse wall flux are uniquely
forced by the separated coupled Fisher equations. -/
theorem fisher_separated_mode_unique (s D Dgb η c₀ : ℝ)
    (hs : 0 < s) (hD : 0 < D) (hDgb : 0 < Dgb) (hη : 0 ≤ η) (hc₀ : 0 < c₀)
    (V dV W dW : ℝ → ℝ) (hV0 : V 0 = 1) (hW0 : W 0 = c₀)
    (hVDecay : Tendsto V atTop (𝓝 0)) (hWDecay : Tendsto W atTop (𝓝 0))
    (hV' : ∀ x, HasDerivAt V (dV x) x)
    (hBulk : ∀ x, HasDerivAt dV ((s / D) * V x) x)
    (hW' : ∀ z, HasDerivAt W (dW z) z)
    (hWall : ∀ z, HasDerivAt dW (((s - η * D * dV 0) / Dgb) * W z) z) :
    let a := Real.sqrt (s / D)
    let b := Real.sqrt ((s + η * D * a) / Dgb)
    (∀ x, V x = Real.exp (-a * x)) ∧ dV 0 = -a ∧
      (∀ z, W z = c₀ * Real.exp (-b * z)) := by
  sorry

/-- The normalized decaying separated factors satisfy the Fisher equations
exactly when they are the transverse and longitudinal exponentials. -/
theorem fisher_separated_mode_factors_iff (s D Dgb η c₀ : ℝ)
    (hs : 0 < s) (hD : 0 < D) (hDgb : 0 < Dgb) (hη : 0 ≤ η) (hc₀ : 0 < c₀)
    (V W : ℝ → ℝ) :
    let a := Real.sqrt (s / D)
    let b := Real.sqrt ((s + η * D * a) / Dgb)
    (V 0 = 1 ∧ W 0 = c₀ ∧ Tendsto V atTop (𝓝 0) ∧ Tendsto W atTop (𝓝 0) ∧
      ∃ dV dW : ℝ → ℝ,
        (∀ x, HasDerivAt V (dV x) x) ∧
        (∀ x, HasDerivAt dV ((s / D) * V x) x) ∧
        (∀ z, HasDerivAt W (dW z) z) ∧
        (∀ z, HasDerivAt dW (((s - η * D * dV 0) / Dgb) * W z) z)) ↔
    V = (fun x => Real.exp (-a * x)) ∧ W = (fun z => c₀ * Real.exp (-b * z)) := by
  sorry

/-- The factorized mode of amplitude c₀ has the prescribed inlet amplitude
and satisfies the bulk heat equation and the dynamic wall equation. -/
theorem fisher_separated_mode_coupled_solution (s D Dgb η c₀ : ℝ)
    (hs : 0 < s) (hD : 0 < D) (hDgb : 0 < Dgb) (hη : 0 ≤ η) (hc₀ : 0 < c₀)
    (t x z : ℝ) :
    let a := Real.sqrt (s / D)
    let b := Real.sqrt ((s + η * D * a) / Dgb)
    let C := fun T X Z => c₀ * fisherTemporalMode s a b T X Z
    C t x z = Real.exp (s * t) * Real.exp (-a * x) * (c₀ * Real.exp (-b * z)) ∧
    C t 0 0 = c₀ * Real.exp (s * t) ∧ 0 < C t 0 0 ∧
    (HasDerivAt (fun T => C T x z)
      (D * deriv (fun X => deriv (fun Y => C t Y z) X) x) t) ∧
    (HasDerivAt (fun T => C T 0 z)
      (Dgb * deriv (fun Z => deriv (C t 0) Z) z +
        η * D * deriv (fun X => C t X z) 0) t) := by
  sorry

end Coelestis.DefectsDiffusion
