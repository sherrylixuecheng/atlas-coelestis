import Coelestis.Plasma.VlasovPhaseSpaceConservation
import Coelestis.Plasma.VlasovMomentBound

/-!
# PL-33 · Velocity moment growth for periodic classical Vlasov transport

Use the Euclidean speed in the velocity coordinates, with unit charge and mass.
A nonnegative classical solution is periodic in position and has locally uniform
compact velocity support. The force is continuous in position and bounded on the
time interval of interest. The weighted transport balance removes both fluxes.
Cauchy–Schwarz bounds the derivative of the regularized speed, and the integrated
Young inequality gives the mass factor in Hölder's estimate. Comparing positive
moment roots and passing to zero regularization includes order one at zero velocity.
The force bound is prescribed. Self-consistent field estimates and existence are open.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.Plasma

/-- The order-m moment of the speed regularized by ε, over one period cell. -/
noncomputable def vlasovSpeedMoment {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (m : ℕ) (ε t : ℝ) : ℝ :=
  ∫ z, (Real.sqrt (ε ^ 2 + ∑ i, z.2 i ^ 2)) ^ m * f t z ∂(vlasovTorusMeasure d)

private lemma moment_integrable {d : ℕ} (g : VlasovPhaseSpace d → ℝ) (hg : Continuous g)
    (R : ℝ) (hR : ∀ z : VlasovPhaseSpace d, R < ‖z.2‖ → g z = 0) :
    Integrable g (vlasovTorusMeasure d) := by
  set K : Set (VlasovPhaseSpace d) := vlasovCell d ×ˢ Metric.closedBall 0 R
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_closedBall 0 R)
  have hOn : IntegrableOn g K (vlasovTorusMeasure d) := hg.continuousOn.integrableOn_compact hK
  have hm : MeasurableSet (vlasovCell d) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have h0 : vlasovTorusMeasure d ((vlasovCell d)ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply hm.compl, Set.compl_inter_self,
      measure_empty, zero_mul]
  refine (hOn.integrable_indicator hK.isClosed.measurableSet).congr ?_
  have hcell : ∀ᵐ z ∂(vlasovTorusMeasure d), z.1 ∈ vlasovCell d := by
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro z hz
    exact ⟨hz, Set.mem_univ _⟩
  filter_upwards [hcell] with z hz
  by_cases hzK : z ∈ K
  · rw [Set.indicator_of_mem hzK]
  · rw [Set.indicator_of_notMem hzK, hR z]
    by_contra hle
    exact hzK ⟨hz, by simpa using not_lt.1 hle⟩

private lemma moment_weight_integrable {d : ℕ} (g : VlasovPhaseSpace d → ℝ)
    (hg : Continuous g) (R : ℝ) (hR : ∀ x v, R < ‖v‖ → g (x,v) = 0)
    (ε : ℝ) (k : ℕ) :
    Integrable (fun z => (Real.sqrt (ε ^ 2 + ∑ i, z.2 i ^ 2)) ^ k * g z)
      (vlasovTorusMeasure d) :=
  moment_integrable _ (by fun_prop) R (fun z hz => by rw [hR _ _ hz, mul_zero])

private lemma moment_positive {d : ℕ} (g : VlasovPhaseSpace d → ℝ)
    (hg : Continuous g) (R : ℝ) (hR : ∀ x v, R < ‖v‖ → g (x,v) = 0)
    (hNonneg : ∀ z, 0 ≤ g z) (hMass : 0 < ∫ z, g z ∂(vlasovTorusMeasure d))
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    0 < ∫ z, (Real.sqrt (ε ^ 2 + ∑ i, z.2 i ^ 2)) ^ m * g z ∂(vlasovTorusMeasure d) := by
  have hi := moment_integrable g hg R (fun z hz => hR _ _ hz)
  refine lt_of_lt_of_le (mul_pos (pow_pos hε m) hMass) ?_
  rw [← integral_const_mul]
  apply integral_mono (hi.const_mul _) (moment_weight_integrable g hg R hR ε m)
  intro z
  apply mul_le_mul_of_nonneg_right _ (hNonneg z)
  exact pow_le_pow_left₀ hε.le (Real.le_sqrt_of_sq_le
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))) m

-- Hölder in its normalized Young form. The normalization is the m-th root
-- of the moment per unit mass, so no restriction on the size of the mass is needed.
private lemma moment_interpolation {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (y g : α → ℝ) (m : ℕ) (hm : m ≠ 0) (hy : ∀ z, 0 ≤ y z) (hg : ∀ z, 0 ≤ g z)
    (hi : Integrable g μ) (hlo : Integrable (fun z => y z ^ (m - 1) * g z) μ)
    (hhi : Integrable (fun z => y z ^ m * g z) μ)
    (hB : 0 < ∫ z, g z ∂μ) (hM : 0 < ∫ z, y z ^ m * g z ∂μ) :
    (∫ z, y z ^ (m - 1) * g z ∂μ) ≤
      (∫ z, g z ∂μ) ^ (m : ℝ)⁻¹ * ((∫ z, y z ^ m * g z ∂μ) ^ (m : ℝ)⁻¹) ^ (m - 1) := by
  let B := ∫ z, g z ∂μ
  let M := ∫ z, y z ^ m * g z ∂μ
  let b := B ^ (m : ℝ)⁻¹
  let u := M ^ (m : ℝ)⁻¹
  let a := u / b
  have hb : 0 < b := Real.rpow_pos_of_pos hB _
  have hu : 0 < u := Real.rpow_pos_of_pos hM _
  have ha : 0 < a := div_pos hu hb
  have hbm : b ^ m = B := Real.rpow_inv_natCast_pow hB.le hm
  have hum : u ^ m = M := Real.rpow_inv_natCast_pow hM.le hm
  have ham : a ^ m * B = M := by
    rw [show a = u / b from rfl, div_pow, hbm, hum, div_mul_cancel₀ _ hB.ne']
  have hmn : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hcast : (↑(m - 1) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (Nat.pos_of_ne_zero hm)
  have hw : ((m : ℝ) - 1) / m + 1 / (m : ℝ) = 1 := by field_simp; ring
  have hpoint (z : α) : a * y z ^ (m - 1) ≤
      ((m : ℝ) - 1) / m * y z ^ m + 1 / (m : ℝ) * a ^ m := by
    have h := Real.geom_mean_le_arith_mean2_weighted
      (div_nonneg (by rw [← hcast]; positivity) hmn.le) (by positivity)
      (pow_nonneg (hy z) m) (pow_nonneg ha.le m) hw
    rw [← Real.rpow_natCast_mul (hy z), ← Real.rpow_natCast_mul ha.le,
      show (m : ℝ) * (((m : ℝ) - 1) / m) = (↑(m - 1) : ℝ) by rw [hcast]; field_simp,
      show (m : ℝ) * (1 / (m : ℝ)) = 1 by field_simp, Real.rpow_natCast, Real.rpow_one,
      mul_comm] at h
    exact h
  have h := integral_mono (hlo.const_mul a)
    ((hhi.const_mul (((m : ℝ) - 1) / m)).add (hi.const_mul (1 / (m : ℝ) * a ^ m)))
    (fun z => by
      dsimp
      simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hpoint z) (hg z))
  simp only [Pi.add_apply] at h
  rw [integral_add (hhi.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  change a * _ ≤ _ * M + _ * B at h
  rw [mul_assoc (1 / (m : ℝ)), ham, ← add_mul, hw, one_mul] at h
  change _ ≤ b * u ^ (m - 1)
  apply (mul_le_mul_iff_of_pos_left ha).mp
  rw [← mul_assoc, show a * b = u from div_mul_cancel₀ _ hb.ne', ← pow_succ',
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hm), hum]
  exact h

private lemma speed_derivative_bound {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z : VlasovPhaseSpace d) (e : Fin d → ℝ) (A : ℝ)
    (he : Real.sqrt (∑ i, e i ^ 2) ≤ A) (m : ℕ) :
    fderiv ℝ (fun p : VlasovPhaseSpace d => (Real.sqrt (ε ^ 2 + ∑ i, p.2 i ^ 2)) ^ m)
      z (z.2, e) ≤ (m : ℝ) * A * (Real.sqrt (ε ^ 2 + ∑ i, z.2 i ^ 2)) ^ (m - 1) := by
  let S := ε ^ 2 + ∑ i, z.2 i ^ 2
  have hS : 0 < S := add_pos_of_pos_of_nonneg (pow_pos hε 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hroot := Real.sqrt_pos.2 hS
  have hsum := HasFDerivAt.fun_sum (𝕜 := ℝ) (u := Finset.univ)
    (A := fun i (p : VlasovPhaseSpace d) => p.2 i ^ 2)
    (fun i _ => ((hasFDerivAt_apply (𝕜 := ℝ) i z.2).comp z
      (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin d → ℝ) (F := Fin d → ℝ) (p := z))).pow 2)
  have hd := ((hsum.const_add (ε ^ 2)).sqrt hS.ne').pow m
  rw [hd.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Nat.reduceSub, pow_one, Function.comp_apply, nsmul_eq_mul, Nat.cast_ofNat,
    mul_assoc, ← Finset.mul_sum]
  have hdot : (∑ i, z.2 i * e i) ≤ Real.sqrt S * A := by
    refine (Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z.2 e)).trans ?_
    rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))) he
      (Real.sqrt_nonneg _) hroot.le
  have hratio : 1 / (2 * Real.sqrt S) * (2 * ∑ i, z.2 i * e i) ≤ A := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  rw [mul_comm A]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)

/-- Differential inequality for the regularized moment, with the mass explicit. -/
theorem vlasov_periodic_speed_moment_rate
    {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (m : ℕ) (A : ℝ)
    (hm : m ≠ 0) (hA : 0 ≤ A)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hNonneg : ∀ t z, 0 ≤ f t z)
    (hMass : 0 < ∫ z, f 0 z ∂(vlasovTorusMeasure d))
    (ε t : ℝ) (hε : 0 < ε) (hField : ∀ x, Real.sqrt (∑ i, E t x i ^ 2) ≤ A) :
    DifferentiableAt ℝ (vlasovSpeedMoment f m ε) t ∧
    deriv (vlasovSpeedMoment f m ε) t ≤
      (m : ℝ) * (A * (∫ z, f 0 z ∂(vlasovTorusMeasure d)) ^ (m : ℝ)⁻¹) *
        ((vlasovSpeedMoment f m ε t) ^ (m : ℝ)⁻¹) ^ (m - 1) := by
  let y (z : VlasovPhaseSpace d) := Real.sqrt (ε ^ 2 + ∑ i, z.2 i ^ 2)
  let w (z : VlasovPhaseSpace d) := y z ^ m
  have hw : ContDiff ℝ 1 w := by
    apply ContDiff.pow
    apply ContDiff.sqrt (by fun_prop)
    intro z
    exact (add_pos_of_pos_of_nonneg (pow_pos hε 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).ne'
  have hder := vlasov_torus_weighted_moment_hasDerivAt f E w hf hE hw (fun _ _ _ => rfl)
    hPer hVel hVlasov t
  refine ⟨hder.differentiableAt, ?_⟩
  change deriv (fun s => ∫ z, w z * f s z ∂(vlasovTorusMeasure d)) t ≤ _
  rw [hder.deriv]
  obtain ⟨R, hR⟩ := hVel t
  have hRt := hR t (Metric.mem_ball_self one_pos)
  have hft : Continuous (f t) := hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hi := moment_integrable (f t) hft R (fun z hz => hRt _ _ hz)
  have hlo := moment_weight_integrable (f t) hft R hRt ε (m - 1)
  have hhi := moment_weight_integrable (f t) hft R hRt ε m
  have hB := vlasov_torus_mass_conserved f E hf hE hPer hVel hVlasov t
  have hp := hB.symm ▸ hMass
  have hM := moment_positive (f t) hft R hRt (hNonneg t) hp ε hε m
  have hInterp := moment_interpolation y (f t) m hm (fun _ => Real.sqrt_nonneg _)
    (hNonneg t) hi hlo hhi hp hM
  rw [hB] at hInterp
  have hwork : Integrable (fun z => fderiv ℝ w z (z.2, E t z.1) * f t z)
      (vlasovTorusMeasure d) := by
    apply moment_integrable _ _ R (fun z hz => by rw [hRt _ _ hz, mul_zero])
    exact ((hw.continuous_fderiv (by simp)).clm_apply
      (continuous_snd.prodMk ((hE t).comp continuous_fst))).mul hft
  refine le_trans (integral_mono hwork (hlo.const_mul ((m : ℝ) * A)) ?_) ?_
  · intro z
    dsimp only [w, y]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (speed_derivative_bound ε hε z _ A (hField _) m)
      (hNonneg t z)
  · rw [integral_const_mul]
    rw [← mul_assoc, mul_assoc ((m : ℝ) * A)]
    exact mul_le_mul_of_nonneg_left hInterp (by positivity)

private lemma moment_limit {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hNonneg : ∀ t z, 0 ≤ f t z)
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (m : ℕ) (t : ℝ) :
    Tendsto (fun ε => vlasovSpeedMoment f m ε t) (𝓝[>] 0) (𝓝 (vlasovSpeedMoment f m 0 t)) := by
  obtain ⟨R, hR⟩ := hVel t
  have hft : Continuous (f t) := hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hi := moment_weight_integrable (f t) hft R (hR t (Metric.mem_ball_self one_pos))
  unfold vlasovSpeedMoment
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hi 1 m) ?_
  · exact Eventually.of_forall fun ε => (hi ε m).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with ε hε hε'
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (hNonneg t z))]
    apply mul_le_mul_of_nonneg_right _ (hNonneg t z)
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
      (add_le_add_left (pow_le_pow_left₀ (le_of_lt hε) (le_of_lt hε') 2) _)) _
  · refine ae_of_all _ fun z => ?_
    exact (show Continuous (fun ε : ℝ => (Real.sqrt (ε ^ 2 + ∑ i, z.2 i ^ 2)) ^ m *
      f t z) by fun_prop).continuousAt.continuousWithinAt

/-- Polynomial propagation of the actual velocity moment, including m = 1. -/
theorem vlasov_periodic_speed_moment_le
    {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (m : ℕ) (A : ℝ)
    (hm : m ≠ 0) (hA : 0 ≤ A)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hNonneg : ∀ t z, 0 ≤ f t z)
    (hMass : 0 < ∫ z, f 0 z ∂(vlasovTorusMeasure d))
    (T : ℝ) (hField : ∀ s ∈ Icc 0 T, ∀ x, Real.sqrt (∑ i, E s x i ^ 2) ≤ A)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    vlasovSpeedMoment f m 0 t ≤
      ((vlasovSpeedMoment f m 0 0) ^ (m : ℝ)⁻¹ +
        A * (∫ z, f 0 z ∂(vlasovTorusMeasure d)) ^ (m : ℝ)⁻¹ * t) ^ m := by
  let B := ∫ z, f 0 z ∂(vlasovTorusMeasure d)
  let C := A * B ^ (m : ℝ)⁻¹
  let U (ε s : ℝ) := (vlasovSpeedMoment f m ε s) ^ (m : ℝ)⁻¹
  have hlim (s : ℝ) : Tendsto (fun ε => U ε s) (𝓝[>] 0) (𝓝 (U 0 s)) :=
    (moment_limit f hf hNonneg hVel m s).rpow_const (Or.inr (by positivity))
  refine le_of_tendsto_of_tendsto (moment_limit f hf hNonneg hVel m t)
    (((hlim 0).add_const (C * t)).pow m) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  have hM (s : ℝ) : 0 < vlasovSpeedMoment f m ε s := by
    obtain ⟨R, hR⟩ := hVel s
    have hft : Continuous (f s) := hf.continuous.comp (continuous_const.prodMk continuous_id)
    apply moment_positive (f s) hft R (hR s (Metric.mem_ball_self one_pos)) (hNonneg s) _ ε hε' m
    rw [vlasov_torus_mass_conserved f E hf hE hPer hVel hVlasov s]
    exact hMass
  have hPow : (fun s => U ε s ^ m) = vlasovSpeedMoment f m ε :=
    funext fun s => Real.rpow_inv_natCast_pow (hM s).le hm
  have hRate (s : ℝ) (hs : s ∈ Icc 0 T) :=
    vlasov_periodic_speed_moment_rate f E m A hm hA hf hE hPer hVel hVlasov hNonneg
      hMass ε s hε' (hField s hs)
  have hBound := vlasov_moment_le_pow_of_rate m C T (U ε) (deriv (U ε)) hm
    (fun s _ => Real.rpow_pos_of_pos (hM s) _)
    (fun s hs => ((hRate s hs).1.hasDerivAt.rpow_const (Or.inl (hM s).ne')).differentiableAt.hasDerivAt)
    (fun s hs => by rw [hPow]; exact (hRate s hs).2) t ht
  rw [congrFun hPow t] at hBound
  exact hBound

end Coelestis.Plasma
