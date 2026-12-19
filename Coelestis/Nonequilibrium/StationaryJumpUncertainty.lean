import Coelestis.Nonequilibrium.StationaryNetworkScore

/-!
# NE-16 · Finite-time thermodynamic uncertainty for stationary networks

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
  let g (t : ℝ) := f t - t * c
  have hDeriv (t : ℝ) (ht : t ∈ Ioi 0) : HasDerivAt g 0 t := by
    simpa only [one_mul, sub_self] using (hd t ht).fun_sub ((hasDerivAt_id' t).mul_const c)
  have hConstant : EqOn g (fun _ => g T) (Ioi 0) := by
    intro t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun u hu => (hDeriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hDeriv u hu).deriv) ht hT
  have hContinuous : ContinuousOn g (Ici 0) :=
    hc.sub (continuous_id.mul continuous_const).continuousOn
  have hRight := (hContinuous 0 self_mem_Ici).mono Ioi_subset_Ici_self
  have hAtZero := hRight.eq_const_of_mem_closure
    (show (0 : ℝ) ∈ closure (Ioi 0) by rw [closure_Ioi]; exact self_mem_Ici) hConstant
  have hZero : g 0 = 0 := by simp [g, h0]
  exact sub_eq_zero.mp (hAtZero.symm.trans hZero)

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
  have hConditional := network_score_conditional_zero src dst a b π ha hb hp hstat m dm
    law.cond_initial law.cond_cont law.cond_deriv law.forward
  have hScoreMean : ⟪one,Z T⟫_ℝ = 0 := by
    rw [law.total T hT]
    simp [hConditional T hT]
  have hMixedDeriv (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => ⟪X s,Z s⟫_ℝ) (∑ e, w e * (a e - b e)) t := by
    apply (law.mixed t ht).congr_deriv
    apply Finset.sum_congr rfl
    intro e _
    rw [hConditional t ht, hConditional t ht]
    calc
      _ = w e * (networkScore (a e) (b e) * (a e + b e)) := by ring
      _ = _ := by rw [network_score_source (ha e) (hb e)]
  -- The mixed moment and mean start together and have equal derivatives.
  have hMixedMean : ⟪X T,Z T⟫_ℝ = ⟪one,X T⟫_ℝ := by
    have hDifference := network_zero_initial_linear
      (fun t => ⟪X t,Z t⟫_ℝ - ⟪one,X t⟫_ℝ) 0
      (by simp [law.initial]) (law.mixed_cont.sub law.mean_cont)
      (fun t ht => by simpa only [sub_self] using (hMixedDeriv t ht).fun_sub (law.mean t ht))
      T hT
    exact sub_eq_zero.mp (by simpa only [mul_zero] using hDifference)
  have hBracket : ‖Z T‖^2 = T * ∑ e, networkScore (a e) (b e)^2 * (a e + b e) :=
    network_zero_initial_linear (fun s => ‖Z s‖^2) _
      (by simp [law.score_initial]) law.bracket_cont law.bracket T hT
  have hEntropy : 2 * ‖Z T‖^2 ≤ T * ∑ e, (a e - b e) * Real.log (a e / b e) := calc
    2 * ‖Z T‖^2 = T * (2 * ∑ e, networkScore (a e) (b e)^2 * (a e + b e)) := by
      rw [hBracket]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (network_score_information a b ha hb) hT.le
  let Y := X T - ⟪one,X T⟫_ℝ • one
  have hCentered : ⟪Y,Z T⟫_ℝ = ⟪one,X T⟫_ℝ := by
    rw [show ⟪Y,Z T⟫_ℝ = ⟪X T,Z T⟫_ℝ - ⟪one,X T⟫_ℝ * ⟪one,Z T⟫_ℝ by
      simp only [Y, inner_sub_left, real_inner_smul_left]]
    rw [hScoreMean, mul_zero, sub_zero, hMixedMean]
  have hGram : ⟪one,X T⟫_ℝ ^ 2 ≤ ‖Y‖^2 * ‖Z T‖^2 := by
    rw [pow_two, ← hCentered, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact real_inner_mul_inner_self_le Y (Z T)
  calc
    _ ≤ 2 * (‖Y‖^2 * ‖Z T‖^2) := mul_le_mul_of_nonneg_left hGram (by norm_num)
    _ = ‖Y‖^2 * (2 * ‖Z T‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hEntropy (sq_nonneg _)

end Coelestis.Nonequilibrium
