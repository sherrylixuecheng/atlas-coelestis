import Mathlib

/-!
# NE-43 · Finite-time uncertainty from stationary jump moment equations (part of NE-16)

For one orientation per edge, a and b are the two stationary fluxes.
The compensated signed count Z for weights z has jumps ±z and its
conditional drift is subtracted continuously. Its conditional first
moment m at each vertex satisfies the weak forward equation below.
At z = (a-b)/(a+b), stationarity kills its source. A dissipative
weighted energy then forces m = 0 at every time. No mixing rate,
irreducibility, Poisson corrector or long-time limit is required.
-/

set_option autoImplicit false
open Set
namespace Coelestis.Nonequilibrium

noncomputable def networkScore (a b : ℝ) : ℝ := (a-b)/(a+b)

/-- The source from forward and backward jumps is the stationary flux. -/
theorem network_score_source {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    networkScore a b * (a+b) = a-b :=
  by sorry

/-- The quadratic variation per time of the compensated score is bounded
by half the stationary entropy production rate. -/
theorem network_score_information {E : Type*} [Fintype E] (a b : E → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) :
    2 * (∑ e, (networkScore (a e) (b e))^2 * (a e+b e)) ≤
      ∑ e, (a e-b e) * Real.log (a e/b e) := by
  sorry

/-- Stationarity is in weak form. The input evolution holds for each
fixed test u. It is evaluated with u=m(t) only after differentiation. -/
theorem network_score_conditional_zero {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (a b : E → ℝ) (π : V → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) (hp : ∀ i, 0 < π i)
    (hstat : ∀ u : V → ℝ, (∑ e, (a e-b e)*(u (dst e)-u (src e))) = 0)
    (m dm : ℝ → V → ℝ) (h0 : ∀ i, m 0 i = 0)
    (hc : ∀ i, ContinuousOn (fun t => m t i) (Ici 0))
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => m s i) (dm t i) t)
    (he : ∀ t, 0 < t → ∀ u : V → ℝ,
      (∑ i, π i * dm t i * u i) = ∑ e,
        (a e * m t (src e) - b e * m t (dst e) +
          networkScore (a e) (b e) * (a e+b e)) * (u (dst e)-u (src e)))
    (T : ℝ) (hT : 0 < T) : ∀ i, m T i = 0 := by
  sorry

end Coelestis.Nonequilibrium
