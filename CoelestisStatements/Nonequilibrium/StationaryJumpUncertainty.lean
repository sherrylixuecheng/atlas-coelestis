import CoelestisStatements.Nonequilibrium.StationaryNetworkScore

/-!
# NE-44 · Finite-time thermodynamic uncertainty for stationary networks (part of NE-16)

Represent square-integrable random variables in a real Hilbert space
with unit constant vector one. X is the integrated antisymmetric jump
current and Z the compensated count with score increments ±z. We take
the weak moment equations of the stationary jump generator as input.
In the mixed moment equation the compensator cancels the pre-jump
current times the score increment. The remaining terms are the score
times the current increment and the simultaneous jump product.
We derive the covariance and the bound for the original current,
without postulating its variance formula. This formulation does not
construct a path measure from rates.
-/

set_option autoImplicit false
open Set
open scoped InnerProductSpace
namespace Coelestis.Nonequilibrium

/-- Integrate a constant derivative with continuity at the initial time. -/
theorem network_zero_initial_linear (f : ℝ → ℝ) (c : ℝ) (h0 : f 0 = 0)
    (hc : ContinuousOn f (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt f c t)
    (T : ℝ) (hT : 0 < T) : f T = T*c := by
  sorry

/-- First and second moment equations for a stationary jump process with
arbitrary compensated edge weights. m is the conditional mean of Z. -/
structure JumpMomentLaw {V E H : Type*} [Fintype V] [Fintype E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (src dst : E → V) (a b w z : E → ℝ) (π : V → ℝ)
    (one : H) (X Z : ℝ → H) (m dm : ℝ → V → ℝ) : Prop where
  unit : ‖one‖ = 1
  initial : X 0 = 0
  score_initial : Z 0 = 0
  cond_initial : ∀ i, m 0 i = 0
  cond_cont : ∀ i, ContinuousOn (fun t => m t i) (Ici 0)
  cond_deriv : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => m s i) (dm t i) t
  forward : ∀ t, 0 < t → ∀ u : V → ℝ,
    (∑ i, π i * dm t i * u i) = ∑ e,
      (a e * m t (src e) - b e * m t (dst e) + z e * (a e+b e)) * (u (dst e)-u (src e))
  total : ∀ t, 0 < t → ⟪one,Z t⟫_ℝ = ∑ i, π i * m t i
  mean_cont : ContinuousOn (fun t => ⟪one,X t⟫_ℝ) (Ici 0)
  mean : ∀ t, 0 < t → HasDerivAt (fun s => ⟪one,X s⟫_ℝ) (∑ e, w e*(a e-b e)) t
  bracket_cont : ContinuousOn (fun t => ‖Z t‖^2) (Ici 0)
  bracket : ∀ t, 0 < t →
    HasDerivAt (fun s => ‖Z s‖^2) (∑ e, z e^2 * (a e+b e)) t
  mixed_cont : ContinuousOn (fun t => ⟪X t,Z t⟫_ℝ) (Ici 0)
  mixed : ∀ t, 0 < t → HasDerivAt (fun s => ⟪X s,Z s⟫_ℝ)
    (∑ e, w e * (a e * (m t (src e) + z e) - b e * (m t (dst e) - z e))) t

/-- The cross-multiplied bound covers zero mean and equilibrium too. -/
theorem stationary_jump_uncertainty {V E H : Type*} [Fintype V] [Fintype E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (src dst : E → V) (a b w : E → ℝ) (π : V → ℝ) (one : H)
    (X Z : ℝ → H) (m dm : ℝ → V → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) (hp : ∀ i, 0 < π i)
    (hstat : ∀ u : V → ℝ, (∑ e, (a e-b e)*(u (dst e)-u (src e))) = 0)
    (law : JumpMomentLaw src dst a b w (fun e => networkScore (a e) (b e)) π one X Z m dm)
    (T : ℝ) (hT : 0 < T) :
    2 * ⟪one,X T⟫_ℝ ^ 2 ≤ ‖X T - ⟪one,X T⟫_ℝ • one‖^2 *
      (T * ∑ e, (a e-b e) * Real.log (a e/b e)) := by
  sorry

end Coelestis.Nonequilibrium
