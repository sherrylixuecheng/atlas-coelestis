import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# FL-25 · Reynolds transport in material coordinates

The moving integral is pulled back by the flow to a fixed reference measure
with volume Jacobian `J`. Use the change-of-variables identity and the
Jacobian evolution law `J_t = J div v` as explicit geometric hypotheses. The
chain rule differentiates the transported scalar, and dominated
differentiation under the integral gives the transport formula. The geometric
identities are supplied by the smooth flow in applications; this theorem does
not establish the flow map, change of variables, or the Jacobian identity.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open MeasureTheory Filter
open scoped Topology

/-- Material derivative plus the dilatation term, expressed at a flow-map point. -/
def reynoldsMaterialRate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ × E → ℝ) (Dq : ℝ × E → (ℝ × E) →L[ℝ] ℝ)
    (v : ℝ → E → E) (divV : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  Dq (t, x) (1, v t x) + q (t, x) * divV t x

/-- Reynolds transport with material change of variables, Jacobian evolution and local
domination supplied explicitly. -/
theorem reynolds_material_transport {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure A) (ω : ℝ → Measure E)
    (X : ℝ → A → E) (J : ℝ → A → ℝ)
    (q : ℝ × E → ℝ) (Dq : ℝ × E → (ℝ × E) →L[ℝ] ℝ)
    (v : ℝ → E → E) (divV : ℝ → E → ℝ) (bound : A → ℝ)
    (t₀ : ℝ) (s : Set ℝ) (hs : s ∈ 𝓝 t₀)
    (hpull : ∀ᶠ t in 𝓝 t₀,
      (∫ x, q (t, x) ∂(ω t)) = ∫ a, q (t, X t a) * J t a ∂μ)
    (hpush : (∫ x, reynoldsMaterialRate q Dq v divV t₀ x ∂(ω t₀)) =
      ∫ a, reynoldsMaterialRate q Dq v divV t₀ (X t₀ a) * J t₀ a ∂μ)
    (hX : ∀ᵐ a ∂μ, ∀ t ∈ s, HasDerivAt (fun u => X u a) (v t (X t a)) t)
    (hq : ∀ᵐ a ∂μ, ∀ t ∈ s, HasFDerivAt q (Dq (t, X t a)) (t, X t a))
    (hJ : ∀ᵐ a ∂μ, ∀ t ∈ s,
      HasDerivAt (fun u => J u a) (J t a * divV t (X t a)) t)
    (hfmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun a => q (t, X t a) * J t a) μ)
    (hfint : Integrable (fun a => q (t₀, X t₀ a) * J t₀ a) μ)
    (hrmeas : AEStronglyMeasurable
      (fun a => reynoldsMaterialRate q Dq v divV t₀ (X t₀ a) * J t₀ a) μ)
    (hbound : ∀ᵐ a ∂μ, ∀ t ∈ s, ‖reynoldsMaterialRate q Dq v divV t (X t a) * J t a‖ ≤ bound a)
    (hbint : Integrable bound μ) :
    HasDerivAt (fun t => ∫ x, q (t, x) ∂(ω t))
      (∫ x, reynoldsMaterialRate q Dq v divV t₀ x ∂(ω t₀)) t₀ := by
  have hdiff : ∀ᵐ a ∂μ, ∀ t ∈ s,
      HasDerivAt (fun u => q (u, X u a) * J u a)
        (reynoldsMaterialRate q Dq v divV t (X t a) * J t a) t := by
    filter_upwards [hX, hq, hJ] with a ha hqa hja
    intro t ht
    have hcurve := (hasDerivAt_id t).prodMk (ha t ht)
    have htransport := (hqa t ht).comp_hasDerivAt t hcurve
    exact (htransport.mul (hja t ht)).congr_deriv (by unfold reynoldsMaterialRate; dsimp; ring)
  have hfixed := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hfmeas hfint hrmeas hbound hbint hdiff).2
  rw [hpush]
  exact hfixed.congr_of_eventuallyEq hpull

end Coelestis.ContinuumMechanics
