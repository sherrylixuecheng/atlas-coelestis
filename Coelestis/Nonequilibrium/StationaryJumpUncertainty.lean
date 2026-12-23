import Coelestis.Nonequilibrium.StationaryNetworkScore

/-!
# NE-44 · Finite-time thermodynamic uncertainty for stationary networks (part of NE-16)

Represent square-integrable random variables in a real Hilbert space
with unit constant vector one. X is the integrated antisymmetric jump
current and Z the compensated count with score increments ±z. We take
the weak moment equations of the stationary jump generator as input.
In the mixed moment equation the compensator cancels the pre-jump
current times the score increment. The remaining terms are the score
times the current increment and the simultaneous jump product.
The mixed moment and the mean current have the same derivative once
the conditional score vanishes. Subtract the two moments to obtain the
covariance, then use the centered current in the Cauchy–Schwarz bound.
The weak generator equations are supplied as hypotheses.
-/

set_option autoImplicit false
open Set
open scoped InnerProductSpace
namespace Coelestis.Nonequilibrium

/-- Integrate a constant derivative with continuity at the initial time. -/
theorem network_zero_initial_linear (f : ℝ → ℝ) (c : ℝ) (h0 : f 0 = 0)
    (hc : ContinuousOn f (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt f c t)
    (T : ℝ) (hT : 0 < T) : f T = T*c := by
  -- Mean value theorem for f t - t c on [0, T]; its derivative vanishes inside.
  obtain ⟨ξ, _, hSlope⟩ := exists_hasDerivAt_eq_slope (fun t => f t - t * c)
    (fun _ => (0 : ℝ)) hT
    ((hc.mono Icc_subset_Ici_self).sub (continuousOn_id.mul continuousOn_const))
    (fun t ht => by
      simpa using (hd t ht.1).fun_sub ((hasDerivAt_id' t).mul_const c))
  simp only [h0, zero_mul, sub_zero] at hSlope
  rw [eq_div_iff hT.ne', zero_mul] at hSlope
  linarith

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
  -- The conditional score vanishes at every positive time.
  have hm : ∀ t, 0 < t → ∀ i, m t i = 0 := fun t ht =>
    network_score_conditional_zero src dst a b π ha hb hp hstat m dm
      law.cond_initial law.cond_cont law.cond_deriv law.forward t ht
  set μ := ⟪one,X T⟫_ℝ with hμ
  have hOneZ : ⟪one,Z T⟫_ℝ = 0 := by
    rw [law.total T hT]
    exact Finset.sum_eq_zero fun i _ => by rw [hm T hT i, mul_zero]
  -- Mixed moment and mean current both grow linearly with the same rate.
  have hMixedRate : ∀ t, 0 < t →
      HasDerivAt (fun s => ⟪X s,Z s⟫_ℝ) (∑ e, w e * (a e - b e)) t := by
    intro t ht
    refine (law.mixed t ht).congr_deriv (Finset.sum_congr rfl fun e _ => ?_)
    rw [hm t ht, hm t ht, ← network_score_source (ha e) (hb e)]
    ring
  have hMixed : ⟪X T,Z T⟫_ℝ = T * ∑ e, w e * (a e - b e) :=
    network_zero_initial_linear _ _ (by simp [law.initial]) law.mixed_cont hMixedRate T hT
  have hMean : μ = T * ∑ e, w e * (a e - b e) :=
    network_zero_initial_linear _ _ (by simp [law.initial]) law.mean_cont law.mean T hT
  have hNormZ : ‖Z T‖^2 = T * ∑ e, networkScore (a e) (b e)^2 * (a e + b e) :=
    network_zero_initial_linear _ _ (by simp [law.score_initial]) law.bracket_cont
      law.bracket T hT
  -- Covariance of the centered current with the score equals the mean.
  have hCov : ⟪X T - μ • one, Z T⟫_ℝ = μ := by
    rw [inner_sub_left, real_inner_smul_left, hOneZ, mul_zero, sub_zero, hMixed, hMean]
  have hCS : μ ^ 2 ≤ ‖X T - μ • one‖^2 * ‖Z T‖^2 := by
    have hAbs := abs_real_inner_le_norm (X T - μ • one) (Z T)
    rw [hCov] at hAbs
    rw [← mul_pow, ← sq_abs μ]
    exact pow_le_pow_left₀ (abs_nonneg μ) hAbs 2
  have hInfo := network_score_information a b ha hb
  have hEntropy : 2 * ‖Z T‖^2 ≤ T * ∑ e, (a e - b e) * Real.log (a e / b e) := by
    rw [hNormZ]
    nlinarith [mul_le_mul_of_nonneg_left hInfo hT.le]
  nlinarith [mul_le_mul_of_nonneg_left hEntropy (sq_nonneg ‖X T - μ • one‖)]

end Coelestis.Nonequilibrium
