import Coelestis.ContinuumMechanics.RayleighBenardInitialValue
import PDE.Analysis.Fourier.SineSeries.IntervalL2
import PDE.Parabolic.Heat.Spectral.Estimates

/-!
# FL-20 · Vertical (L²) reconstruction for the linear initial-value problem

Each horizontal wavenumber evolves its vertical sine coefficients by the
two-component Boussinesq system. For square-integrable initial profiles the
coupled sine series converge in (L²) on the circle of length two, using odd
reflection across the plates. The evolution is norm continuous at time zero,
where the sums equal the odd extensions of the prescribed data.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open Filter
open scoped NNReal ENNReal Topology lp

namespace Coelestis.ContinuumMechanics

private noncomputable def extendPositiveModes {E : Type*} [Zero E] (positive negative : ℕ → E) : ℤ → E :=
  Int.rec (fun
    | 0 => 0
    | n + 1 => positive n) negative

private theorem summable_extendPositiveModes {a b : ℕ → ℝ}
    (ha : Summable a) (hb : Summable b) : Summable (extendPositiveModes a b) := by
  have hShift : Summable (fun n : ℕ => match n with
    | 0 => 0
    | i + 1 => a i) := (summable_nat_add_iff 1).mp ha
  exact hShift.int_rec hb

private theorem summable_intervalCoefficient_sq (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1))) :
    Summable (fun n => intervalCoefficient g n ^ 2) := by
  have h := (lp.memℓp (AddCircle.fourierBasis.repr (oddIntervalL2 g hg))).summable
    (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hinj : Function.Injective (fun n : ℕ => (n.succ : ℤ)) :=
    fun _ _ h => Nat.succ.inj (Int.ofNat.inj h)
  have hh : Summable (fun n : ℕ =>
      ‖AddCircle.fourierBasis.repr (oddIntervalL2 g hg) (n.succ : ℤ)‖ ^ (2 : ℝ≥0∞).toReal) :=
    h.comp_injective hinj
  have hEq (n : ℕ) :
      ‖AddCircle.fourierBasis.repr (oddIntervalL2 g hg) (n.succ : ℤ)‖ ^ (2 : ℝ≥0∞).toReal =
        (1 / 4 : ℝ) * intervalCoefficient g n ^ 2 := by
    rw [AddCircle.fourierBasis_repr, fourierCoeff_oddIntervalL2_pos hg n, norm_mul, norm_div,
      norm_neg, Complex.norm_I, Complex.norm_two, Complex.norm_real, ENNReal.toReal_ofNat,
      Real.rpow_two, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp only [hEq] at hh
  convert hh.mul_left (4 : ℝ) using 1
  funext n
  ring

private theorem reconstruct_vertical_sine_flow (a : ℕ → ℝ → ℝ)
    (ha : ∀ n, Continuous (a n)) (B : ℕ → ℝ) (hB : Summable B) (hBpos : ∀ n, 0 ≤ B n)
    (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ n (t : ℝ≥0), a n t ^ 2 ≤ B n * Real.exp (C * t)) :
    ∃ U : ℝ≥0 → Lp ℂ 2 (haarAddCircle (T := (2 : ℝ))), Continuous U ∧
      ∀ t : ℝ≥0, HasSum (fun n => (a n t : ℂ) • sineL2Mode n) (U t) := by
  let D := extendPositiveModes B B
  let F := fun t : ℝ≥0 => extendPositiveModes
    (fun n => (-Complex.I / 2) * (a n t : ℂ))
    (fun n => (Complex.I / 2) * (a n t : ℂ))
  have hD : Summable D := summable_extendPositiveModes hB hB
  have hDpos (i : ℤ) : 0 ≤ D i := by
    cases i with
    | ofNat n =>
        cases n with
        | zero => exact le_rfl
        | succ n => exact hBpos n
    | negSucc n => exact hBpos n
  have hfBound (i : ℤ) (t : ℝ≥0) : ‖F t i‖ ^ 2 ≤ D i * Real.exp (C * t) := by
    have hpos (n : ℕ) :
        ‖(-Complex.I / 2) * (a n t : ℂ)‖ ^ 2 ≤ B n * Real.exp (C * t) := by
      rw [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_two,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [hBound n t, sq_nonneg (a n t)]
    have hneg (n : ℕ) :
        ‖(Complex.I / 2) * (a n t : ℂ)‖ ^ 2 ≤ B n * Real.exp (C * t) := by
      simpa only [neg_div, neg_mul, norm_neg] using hpos n
    cases i with
    | ofNat n =>
        cases n with
        | zero =>
            change ‖(0 : ℂ)‖ ^ 2 ≤ (0 : ℝ) * Real.exp (C * t)
            simp
        | succ n => exact hpos n
    | negSucc n => exact hneg n
  have hcontF (i : ℤ) : Continuous (fun t => F t i) := by
    cases i with
    | ofNat n =>
        cases n with
        | zero => exact continuous_const
        | succ n =>
            exact continuous_const.mul (Complex.continuous_ofReal.comp
              ((ha n).comp continuous_subtypeVal))
    | negSucc n =>
        exact continuous_const.mul (Complex.continuous_ofReal.comp
          ((ha n).comp continuous_subtypeVal))
  let coeff (t : ℝ≥0) : ℓ²(ℤ, ℂ) :=
    ⟨F t, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 (by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      exact (hD.mul_right _).of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => hfBound i t))⟩
  let basis := AddCircle.fourierBasis (T := (2 : ℝ))
  let U : ℝ≥0 → Lp ℂ 2 (haarAddCircle (T := (2 : ℝ))) :=
    fun t => basis.repr.symm (coeff t)
  refine ⟨U, ?_, ?_⟩
  · have hnorm (s t : ℝ≥0) :
        ‖U t - U s‖ ^ 2 = ∑' i, ‖F t i - F s i‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (coeff t - coeff s)
      change ‖basis.repr.symm (coeff t) -
        basis.repr.symm (coeff s)‖ ^ 2 = _
      rw [← map_sub, basis.repr.symm.norm_map]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] using h
    rw [continuous_iff_continuousAt]
    intro s
    let E := Real.exp (C * ((s : ℝ) + 1))
    have hdom : ∀ᶠ t in 𝓝 s, ∀ i, ‖‖F t i - F s i‖ ^ 2‖ ≤ 4 * (D i * E) := by
      have hnear : ∀ᶠ t : ℝ≥0 in 𝓝 s, (t : ℝ) < (s : ℝ) + 1 :=
        continuous_subtypeVal.continuousAt.eventually_lt continuousAt_const
          (lt_add_of_pos_right (s : ℝ) zero_lt_one)
      filter_upwards [hnear] with t ht i
      have hFt := (hfBound i t).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le hC)) (hDpos i))
      have hs : (s : ℝ) ≤ (s : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      have hFs := (hfBound i s).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hC)) (hDpos i))
      have hnormSub := norm_sub_le (F t i) (F s i)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnormSub 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq.trans (by nlinarith [sq_nonneg (‖F t i‖ - ‖F s i‖)])
    have hT : Tendsto (fun t : ℝ≥0 => ∑' i, ‖F t i - F s i‖ ^ 2) (𝓝 s) (𝓝 0) := by
      have hc (i : ℤ) : Continuous (fun t => ‖F t i - F s i‖ ^ 2) :=
        ((hcontF i).sub continuous_const).norm.pow 2
      simpa using tendsto_tsum_of_dominated_convergence ((hD.mul_right E).mul_left 4)
        (fun i => (hc i).continuousAt.tendsto) hdom
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_order.mp hT).2 _ (sq_pos_of_pos hε)] with t ht
    rwa [← hnorm s t, sq_lt_sq₀ (norm_nonneg _) hε.le, ← dist_eq_norm] at ht
  · intro t
    have ht := (hasSum_nat_add_iff' 1).mpr
      (basis.hasSum_repr_symm (coeff t)).nat_add_neg
    simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero] at ht
    change HasSum (fun n => F t ((n + 1 : ℕ) : ℤ) • basis ((n + 1 : ℕ) : ℤ) +
      F t (-((n + 1 : ℕ) : ℤ)) • basis (-((n + 1 : ℕ) : ℤ)))
        (U t + F t 0 • basis 0 - (F t 0 • basis 0 + F t 0 • basis 0)) at ht
    simp only [show F t 0 = 0 by rfl, zero_smul, add_zero, sub_zero] at ht
    convert ht using 1
    funext n
    rw [sineL2Mode_eq, smul_smul, smul_sub, sub_eq_add_neg, ← neg_smul]
    change ((a n t : ℂ) * (-Complex.I / 2)) • basis (n.succ : ℤ) +
      -((a n t : ℂ) * (-Complex.I / 2)) • basis (-(n.succ : ℤ)) =
      ((-Complex.I / 2) * (a n t : ℂ)) • basis (n.succ : ℤ) +
      ((Complex.I / 2) * (a n t : ℂ)) • basis (-(n.succ : ℤ))
    congr 2 <;> ring

/-- The separated evolution with arbitrary (L²) vertical data, reconstructed by strongly
convergent sine series with the amplitudes of the linear Boussinesq equations. -/
theorem rayleigh_benard_vertical_l2_reconstruction (k Pr Ra : ℝ) (hPr : 0 < Pr)
    (w₀ θ₀ : ℝ → ℝ)
    (hw₀ : MemLp w₀ 2 (volume.restrict (Ioc 0 1)))
    (hθ₀ : MemLp θ₀ 2 (volume.restrict (Ioc 0 1))) :
    ∃ (W T : ℕ → ℝ → ℝ) (w θ : ℝ≥0 → Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))),
      (∀ n, W n 0 = intervalCoefficient w₀ n ∧ T n 0 = intervalCoefficient θ₀ n) ∧
      (∀ (n : ℕ) (t : ℝ),
        let q := k ^ 2 + ((n.succ : ℝ) * Real.pi) ^ 2
        HasDerivAt (W n) (-(Pr * q) * W n t + (Pr * Ra * k ^ 2 / q) * T n t) t ∧
        HasDerivAt (T n) (W n t - q * T n t) t) ∧
      Continuous w ∧ Continuous θ ∧
      w 0 = oddIntervalL2 w₀ hw₀ ∧ θ 0 = oddIntervalL2 θ₀ hθ₀ ∧
      ∀ t : ℝ≥0,
        HasSum (fun n => (W n t : ℂ) • sineL2Mode n) (w t) ∧
        HasSum (fun n => (T n t : ℂ) • sineL2Mode n) (θ t) := by
  choose W T hW₀ hT₀ hODE using
    fun n : ℕ => rayleigh_benard_sine_ivp k Pr Ra
      (intervalCoefficient w₀ n) (intervalCoefficient θ₀ n) n.succ
  have hW (n : ℕ) : Continuous (W n) :=
    continuous_iff_continuousAt.mpr (fun t => ((hODE n t).1).continuousAt)
  have hT (n : ℕ) : Continuous (T n) :=
    continuous_iff_continuousAt.mpr (fun t => ((hODE n t).2).continuousAt)
  let B := fun n => intervalCoefficient w₀ n ^ 2 + intervalCoefficient θ₀ n ^ 2
  have hB := (summable_intervalCoefficient_sq w₀ hw₀).add (summable_intervalCoefficient_sq θ₀ hθ₀)
  let C := 1 + |Pr * Ra|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE (n : ℕ) (t : ℝ≥0) : W n t ^ 2 + T n t ^ 2 ≤ B n * Real.exp (C * t) := by
    have h := rayleigh_benard_sine_energy_bound k Pr Ra hPr n.succ (W n) (T n)
      (hW n) (hT n) (by intro s hs; exact hODE n s) (t : ℝ) t.2
    have hmin : 0 ≤ min Pr 1 := le_min hPr.le (by norm_num)
    rw [hW₀ n, hT₀ n] at h
    apply h.trans
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    apply mul_le_mul_of_nonneg_right _ t.2
    exact sub_le_self _ (by positivity)
  obtain ⟨w, hw, hWsum⟩ := reconstruct_vertical_sine_flow W hW B hB (by intro n; dsimp [B]; positivity)
    C hC (fun n t => (le_add_of_nonneg_right (sq_nonneg (T n t))).trans (hE n t))
  obtain ⟨θ, hθ, hTsum⟩ := reconstruct_vertical_sine_flow T hT B hB (by intro n; dsimp [B]; positivity)
    C hC (fun n t => (le_add_of_nonneg_left (sq_nonneg (W n t))).trans (hE n t))
  refine ⟨W, T, w, θ, fun n => ⟨hW₀ n, hT₀ n⟩, hODE, hw, hθ, ?_, ?_,
    fun t => ⟨hWsum t, hTsum t⟩⟩
  · exact ((hWsum 0).congr_fun (fun n => by rw [NNReal.coe_zero, hW₀ n])).unique
      (hasSum_intervalCoefficient_sineL2Mode hw₀)
  · exact ((hTsum 0).congr_fun (fun n => by rw [NNReal.coe_zero, hT₀ n])).unique
      (hasSum_intervalCoefficient_sineL2Mode hθ₀)

/-- Positive-time strips have uniform summable bounds for every polynomially weighted
vertical coefficient. This supplies bounds for any order of spatial differentiation. -/
theorem rayleigh_benard_vertical_strip_majorant (k Pr Ra : ℝ) (hPr : 0 < Pr)
    (W T : ℕ → ℝ → ℝ) (hW : ∀ n, Continuous (W n)) (hT : ∀ n, Continuous (T n))
    (hODE : ∀ (n : ℕ) (t : ℝ), 0 < t →
      let q := k ^ 2 + ((n.succ : ℝ) * Real.pi) ^ 2
      HasDerivAt (W n) (-(Pr * q) * W n t + (Pr * Ra * k ^ 2 / q) * T n t) t ∧
      HasDerivAt (T n) (W n t - q * T n t) t)
    (M : ℝ) (hM : 0 ≤ M) (hInit : ∀ n, |W n 0| ≤ M ∧ |T n 0| ≤ M)
    (τ R : ℝ) (hτ : 0 < τ) (j : ℕ) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ (n : ℕ) (t : ℝ), t ∈ Icc τ R →
      ((n.succ : ℝ) * Real.pi) ^ j * |W n t| ≤ b n ∧
      ((n.succ : ℝ) * Real.pi) ^ j * |T n t| ≤ b n := by
  let m := min Pr 1
  let g := 1 + |Pr * Ra|
  let B := 2 * M * Real.exp (g * R / 2)
  have hm : 0 < m := lt_min hPr (by norm_num)
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨fun n => B * HeatEquation.intervalHeatMajorant j (m * τ) n,
    (HeatEquation.summable_intervalHeatMajorant j (mul_pos hm hτ)).mul_left B, ?_⟩
  intro n t ht
  let a := (n.succ : ℝ) * Real.pi
  let q := k ^ 2 + a ^ 2
  let E := Real.exp (-a ^ 2 * (m * τ))
  have hEq :
      B * HeatEquation.intervalHeatMajorant j (m * τ) n = a ^ j * (B * E) := by
    dsimp [HeatEquation.intervalHeatMajorant, HeatEquation.intervalHeatTimeMode,
      PDE.Representations.intervalDirichletEigenvalue, E, a]
    ring
  have hExp :
      Real.exp ((g - 2 * m * q) * t) ≤ Real.exp (g * R - 2 * a ^ 2 * (m * τ)) := by
    apply Real.exp_le_exp.mpr
    have hqt : a ^ 2 * τ ≤ q * t := by
      refine (mul_le_mul_of_nonneg_left ht.1 (sq_nonneg a)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg k)) (hτ.le.trans ht.1)
    have hD := mul_le_mul_of_nonneg_left hqt (show 0 ≤ 2 * m by positivity)
    have hG := mul_le_mul_of_nonneg_left ht.2 hg
    nlinarith only [hD, hG]
  have hInitSq : W n 0 ^ 2 + T n 0 ^ 2 ≤ (2 * M) ^ 2 := by
    have hWsq := pow_le_pow_left₀ (abs_nonneg _) (hInit n).1 2
    have hTsq := pow_le_pow_left₀ (abs_nonneg _) (hInit n).2 2
    rw [sq_abs] at hWsq hTsq
    nlinarith only [hWsq, hTsq, sq_nonneg M]
  have hBE : (B * E) ^ 2 = (2 * M) ^ 2 * Real.exp (g * R - 2 * a ^ 2 * (m * τ)) := by
    have hSame : g * R / 2 + -(a ^ 2) * (m * τ) +
        (g * R / 2 + -(a ^ 2) * (m * τ)) = g * R - 2 * a ^ 2 * (m * τ) := by ring
    dsimp only [B, E]
    rw [show 2 * M * Real.exp (g * R / 2) * Real.exp (-a ^ 2 * (m * τ)) =
        (2 * M) * Real.exp (g * R / 2 + -(a ^ 2) * (m * τ)) by rw [Real.exp_add]; ring]
    rw [mul_pow, show Real.exp (g * R / 2 + -a ^ 2 * (m * τ)) ^ 2 =
      Real.exp (g * R - 2 * a ^ 2 * (m * τ)) by rw [pow_two, ← Real.exp_add, hSame]]
  have hEnergy : W n t ^ 2 + T n t ^ 2 ≤ (B * E) ^ 2 := calc
    _ ≤ (W n 0 ^ 2 + T n 0 ^ 2) * Real.exp ((g - 2 * m * q) * t) :=
      rayleigh_benard_sine_energy_bound k Pr Ra hPr n.succ (W n) (T n)
        (hW n) (hT n) (hODE n) t (hτ.le.trans ht.1)
    _ ≤ (2 * M) ^ 2 * Real.exp (g * R - 2 * a ^ 2 * (m * τ)) :=
      mul_le_mul hInitSq hExp (Real.exp_pos _).le (sq_nonneg _)
    _ = _ := hBE.symm
  dsimp only
  rw [hEq]
  have hBEpos : 0 ≤ B * E := mul_nonneg hB (Real.exp_pos _).le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  exact ⟨mul_le_mul_of_nonneg_left
      (abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg (T n t))).trans hEnergy) hBEpos)
      (pow_nonneg ha j),
    mul_le_mul_of_nonneg_left
      (abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg (W n t))).trans hEnergy) hBEpos)
      (pow_nonneg ha j)⟩

end Coelestis.ContinuumMechanics
