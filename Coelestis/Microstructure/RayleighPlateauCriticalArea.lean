import Coelestis.Microstructure.RayleighPlateauArea

/-!
# MK-54 · Critical fixed-volume cosine perturbations of a cylinder

At the critical wave number `kR=1`, the quadratic area change vanishes for
the native one-period axisymmetric cosine family. An exact upper bound gives
strict area decrease for every nonzero amplitude of magnitude less than one.
Applying the second-order square-root polynomial to the actual radius and
slope gives a uniform sixth-order remainder and an exact normalized quartic
coefficient. The volume is fixed by the native normalization. The result
concerns the area of this family of surfaces of revolution.
-/

namespace Coelestis.Microstructure

open Filter
open scoped Topology

open MeasureTheory intervalIntegral Set

private noncomputable def criticalAverage (ε β : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..2 * Real.pi, (1 + ε * Real.cos u) * Real.sqrt (1 + β * Real.sin u ^ 2)) /
    (2 * Real.pi)

private lemma crit_radius_deriv (R k ε z : ℝ) :
    deriv (perturbedRadius R k ε) z =
      -(perturbationAmplitude R ε * ε * k * Real.sin (k * z)) := by
  have hPhase := (hasDerivAt_id' z).const_mul k
  have h := ((hPhase.cos.const_mul ε).const_add 1).const_mul (perturbationAmplitude R ε)
  change HasDerivAt (perturbedRadius R k ε) _ z at h
  rw [h.deriv]
  ring

private lemma crit_area_positive (R k : ℝ) (hR : 0 < R) (hk : 0 < k) :
    0 < lateralArea R k 0 := by
  rw [lateralArea_unperturbed R k hR hk, wavePeriod]
  positivity

private lemma crit_area_average (R k ε : ℝ) (hR : 0 < R) (hk : 0 < k) (hCritical : k * R = 1) :
    let q := 1 + ε ^ 2 / 2
    lateralArea R k ε / lateralArea R k 0 = criticalAverage ε (ε ^ 2 / q) / Real.sqrt q := by
  let q := 1 + ε ^ 2 / 2
  let a := perturbationAmplitude R ε
  let Q := Real.sqrt q
  let g : ℝ → ℝ := fun u => (1 + ε * Real.cos u) * Real.sqrt (1 + (ε ^ 2 / q) * Real.sin u ^ 2)
  have hq : 0 < q := by dsimp [q]; positivity
  have hQ : 0 < Q := Real.sqrt_pos.2 hq
  have hQsq : Q ^ 2 = q := Real.sq_sqrt hq.le
  have hAmp : a = R / Q := rfl
  have hWave : k * wavePeriod k = 2 * Real.pi := by
    rw [wavePeriod, mul_div_assoc', mul_div_cancel_left₀ _ hk.ne']
  have hFactor : a * k = 1 / Q := by
    rw [hAmp]
    field_simp [hQ.ne']
    simpa only [mul_comm] using hCritical
  have hSlope (u : ℝ) : (a * ε * k * Real.sin u) ^ 2 = ε ^ 2 / q * Real.sin u ^ 2 := by
    calc
      _ = (a * k) ^ 2 * ε ^ 2 * Real.sin u ^ 2 := by ring
      _ = _ := by rw [hFactor, div_pow, one_pow, hQsq]; ring
  have hIntegrand :
      (∫ z in (0 : ℝ)..wavePeriod k,
        perturbedRadius R k ε z * Real.sqrt (1 + deriv (perturbedRadius R k ε) z ^ 2)) =
        ∫ z in (0 : ℝ)..wavePeriod k, a * g (k * z) := by
    apply intervalIntegral.integral_congr
    intro z _
    simp only [perturbedRadius, crit_radius_deriv, neg_sq]
    change a * (1 + ε * Real.cos (k * z)) *
      Real.sqrt (1 + (a * ε * k * Real.sin (k * z)) ^ 2) = a * g (k * z)
    rw [hSlope]
    dsimp only [g]
    ring
  have hPeriod : (∫ z in (0 : ℝ)..wavePeriod k, g (k * z)) =
      k⁻¹ * ∫ u in (0 : ℝ)..2 * Real.pi, g u := by
    rw [intervalIntegral.integral_comp_mul_left g hk.ne', smul_eq_mul, mul_zero, hWave]
  change lateralArea R k ε / lateralArea R k 0 =
    ((∫ u in (0 : ℝ)..2 * Real.pi, g u) / (2 * Real.pi)) / Q
  rw [lateralArea, hIntegrand, intervalIntegral.integral_const_mul, hPeriod,
    lateralArea_unperturbed R k hR hk, wavePeriod, hAmp]
  field_simp [Real.pi_ne_zero, hR.ne', hQ.ne', hk.ne']

private lemma crit_weight_moment (ε : ℝ) (m : ℕ) :
    (∫ u in (0 : ℝ)..2 * Real.pi, (1 + ε * Real.cos u) * Real.sin u ^ m) =
      ∫ u in (0 : ℝ)..2 * Real.pi, Real.sin u ^ m := by
  have hOdd : (∫ u in (0 : ℝ)..2 * Real.pi, Real.sin u ^ m * Real.cos u) = 0 := by
    have h := integral_sin_pow_mul_cos_pow_odd (a := 0) (b := 2 * Real.pi) m 0
    simpa using h
  have hF : IntervalIntegrable (fun u => Real.sin u ^ m) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hG : IntervalIntegrable (fun u => ε * (Real.sin u ^ m * Real.cos u)) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  calc
    _ = ∫ u in (0 : ℝ)..2 * Real.pi, Real.sin u ^ m + ε * (Real.sin u ^ m * Real.cos u) := by
      apply intervalIntegral.integral_congr
      intro u _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hF hG, intervalIntegral.integral_const_mul, hOdd,
        mul_zero, add_zero]

private lemma crit_moments (ε b d : ℝ) :
    (∫ u in (0 : ℝ)..2 * Real.pi, (1 + ε * Real.cos u) *
      (1 + b * Real.sin u ^ 2 + d * Real.sin u ^ 4)) =
      (2 * Real.pi) * (1 + b / 2 + 3 * d / 8) := by
  let w : ℝ → ℝ := fun u => 1 + ε * Real.cos u
  let f : ℝ → ℝ := fun u => w u
  let g : ℝ → ℝ := fun u => w u * Real.sin u ^ 2
  let j : ℝ → ℝ := fun u => w u * Real.sin u ^ 4
  have h0 : (∫ u in (0 : ℝ)..2 * Real.pi, f u) = 2 * Real.pi := by
    simpa only [f, w, pow_zero, mul_one, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] using crit_weight_moment ε 0
  have hS2 : (∫ u in (0 : ℝ)..2 * Real.pi, Real.sin u ^ 2) = Real.pi := by
    rw [integral_sin_sq, Real.sin_zero, Real.sin_two_pi]
    ring
  have hS4 : (∫ u in (0 : ℝ)..2 * Real.pi, Real.sin u ^ 4) = 3 * Real.pi / 4 := by
    have h := integral_sin_pow (a := 0) (b := 2 * Real.pi) 2
    rw [Real.sin_zero, Real.sin_two_pi, hS2] at h
    norm_num at h ⊢
    linarith
  have h2 : (∫ u in (0 : ℝ)..2 * Real.pi, g u) = Real.pi :=
    (crit_weight_moment ε 2).trans hS2
  have h4 : (∫ u in (0 : ℝ)..2 * Real.pi, j u) = 3 * Real.pi / 4 :=
    (crit_weight_moment ε 4).trans hS4
  have hf : IntervalIntegrable f volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    dsimp [f, w]
    fun_prop
  have hg : IntervalIntegrable (fun u => b * g u) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    dsimp [g, w]
    fun_prop
  have hj : IntervalIntegrable (fun u => d * j u) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    dsimp [j, w]
    fun_prop
  calc
    _ = ∫ u in (0 : ℝ)..2 * Real.pi, f u + b * g u + d * j u := by
      apply intervalIntegral.integral_congr
      intro u _
      dsimp only [f, g, j, w]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hf.add hg) hj, intervalIntegral.integral_add hf hg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0, h2, h4]
      ring

private lemma crit_weight_bounds {ε : ℝ} (hε : |ε| ≤ 1) (u : ℝ) :
    0 ≤ 1 + ε * Real.cos u ∧ 1 + ε * Real.cos u ≤ 2 := by
  have habs : |ε * Real.cos u| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ 1 * |Real.cos u| := mul_le_mul_of_nonneg_right hε (abs_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using Real.abs_cos_le_one u
  have h := abs_le.mp habs
  constructor <;> linarith [h.1, h.2]

private lemma crit_sqrt_remainder (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ Real.sqrt (1 + y) - (1 + y / 2 - y ^ 2 / 8) ∧
      Real.sqrt (1 + y) - (1 + y / 2 - y ^ 2 / 8) ≤ y ^ 3 / 8 := by
  let s := Real.sqrt (1 + y)
  let p := 1 + y / 2 - y ^ 2 / 8
  have hs : s ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hp : 1 ≤ p := by
    dsimp only [p]
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1)]
  have hsp : (s - p) * (s + p) = y ^ 3 * (8 - y) / 64 := by
    dsimp only [p]
    linear_combination hs
  have hDen : 0 < s + p := by linarith
  have hNonneg : 0 ≤ s - p := by
    apply nonneg_of_mul_nonneg_right _ hDen
    rw [mul_comm (s + p), hsp]
    have : 0 ≤ 8 - y := by linarith
    positivity
  refine ⟨hNonneg, ?_⟩
  calc
    s - p = (s - p) * 1 := by ring
    _ ≤ (s - p) * (s + p) := mul_le_mul_of_nonneg_left (by linarith) hNonneg
    _ = y ^ 3 * (8 - y) / 64 := hsp
    _ ≤ y ^ 3 / 8 := by nlinarith [pow_nonneg hy 4]

private lemma crit_average_upper (ε β : ℝ) (hε : |ε| ≤ 1) (hβ : 0 ≤ β) :
    criticalAverage ε β ≤ 1 + β / 4 := by
  let f : ℝ → ℝ := fun u => (1 + ε * Real.cos u) * Real.sqrt (1 + β * Real.sin u ^ 2)
  let g : ℝ → ℝ := fun u => (1 + ε * Real.cos u) * (1 + (β / 2) * Real.sin u ^ 2)
  have hf : IntervalIntegrable f volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    dsimp only [f]
    fun_prop
  have hg : IntervalIntegrable g volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    dsimp only [g]
    fun_prop
  have hi := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hf hg
    (fun u _ => by
      have hs : Real.sqrt (1 + β * Real.sin u ^ 2) ^ 2 = 1 + β * Real.sin u ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hSqrt : Real.sqrt (1 + β * Real.sin u ^ 2) ≤ 1 + (β / 2) * Real.sin u ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt (1 + β * Real.sin u ^ 2) - 1)]
      exact mul_le_mul_of_nonneg_left hSqrt (crit_weight_bounds hε u).1)
  have hgi : (∫ u in (0 : ℝ)..2 * Real.pi, g u) = 2 * Real.pi * (1 + β / 4) := by
    have h := crit_moments ε (β / 2) 0
    simp only [zero_mul, add_zero, mul_zero, zero_div] at h
    change (∫ u in (0 : ℝ)..2 * Real.pi, g u) = _
    rw [h]
    ring
  rw [hgi] at hi
  exact (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    (hi.trans_eq (by ring))

private lemma crit_average_expansion (ε β : ℝ) (hε : |ε| ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    0 ≤ criticalAverage ε β - (1 + β / 4 - 3 * β ^ 2 / 64) ∧
      criticalAverage ε β - (1 + β / 4 - 3 * β ^ 2 / 64) ≤ β ^ 3 / 4 := by
  let f : ℝ → ℝ := fun u => (1 + ε * Real.cos u) * Real.sqrt (1 + β * Real.sin u ^ 2)
  let g : ℝ → ℝ := fun u => (1 + ε * Real.cos u) *
    (1 + (β / 2) * Real.sin u ^ 2 + (-(β ^ 2) / 8) * Real.sin u ^ 4)
  let G : ℝ → ℝ := fun u => g u + β ^ 3 / 4
  have hf : IntervalIntegrable f volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    dsimp only [f]
    fun_prop
  have hg : IntervalIntegrable g volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    dsimp only [g]
    fun_prop
  have hconst : IntervalIntegrable (fun _ : ℝ => β ^ 3 / 4) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hG : IntervalIntegrable G volume 0 (2 * Real.pi) := hg.add hconst
  have hPoint (u : ℝ) : g u ≤ f u ∧ f u ≤ G u := by
    let y := β * Real.sin u ^ 2
    let w := 1 + ε * Real.cos u
    obtain ⟨hw, hw2⟩ := crit_weight_bounds hε u
    have hy : 0 ≤ y := by dsimp only [y]; positivity
    have hSin2 : Real.sin u ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]
    have hyβ : y ≤ β := by
      dsimp only [y]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hSin2 hβ
    obtain ⟨hLower, hUpper⟩ := crit_sqrt_remainder y hy (hyβ.trans hβ1)
    have hPoly : g u = w * (1 + y / 2 - y ^ 2 / 8) := by
      dsimp only [g, w, y]
      ring
    have hF : f u = w * Real.sqrt (1 + y) := rfl
    have hy3 : y ^ 3 / 8 ≤ β ^ 3 / 8 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hy hyβ _) (by norm_num)
    have hDiff : w * (Real.sqrt (1 + y) - (1 + y / 2 - y ^ 2 / 8)) ≤ β ^ 3 / 4 := calc
      _ ≤ 2 * (Real.sqrt (1 + y) - (1 + y / 2 - y ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_right hw2 hLower
      _ ≤ 2 * (β ^ 3 / 8) := mul_le_mul_of_nonneg_left (hUpper.trans hy3) (by norm_num)
      _ = _ := by ring
    constructor
    · rw [hPoly, hF]
      exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hLower) hw
    · change f u ≤ g u + β ^ 3 / 4
      rw [hPoly, hF]
      simpa only [add_comm] using (sub_le_iff_le_add.mp (by simpa only [mul_sub] using hDiff))
  have hPi : 0 < 2 * Real.pi := by positivity
  have hL := intervalIntegral.integral_mono_on hPi.le hg hf (fun u _ => (hPoint u).1)
  have hU := intervalIntegral.integral_mono_on hPi.le hf hG (fun u _ => (hPoint u).2)
  have hgi : (∫ u in (0 : ℝ)..2 * Real.pi, g u) = 2 * Real.pi * (1 + β / 4 - 3 * β ^ 2 / 64) := by
    have h := crit_moments ε (β / 2) (-(β ^ 2) / 8)
    change (∫ u in (0 : ℝ)..2 * Real.pi, g u) = _ at h
    rw [h]
    ring
  have hGi : (∫ u in (0 : ℝ)..2 * Real.pi, G u) =
      2 * Real.pi * (1 + β / 4 - 3 * β ^ 2 / 64 + β ^ 3 / 4) := by
    change (∫ u in (0 : ℝ)..2 * Real.pi, g u + β ^ 3 / 4) = _
    rw [intervalIntegral.integral_add hg hconst, hgi, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    ring
  rw [hgi] at hL
  rw [hGi] at hU
  have hLower : 1 + β / 4 - 3 * β ^ 2 / 64 ≤ criticalAverage ε β :=
    (le_div_iff₀ hPi).2 ((by ring :
      (1 + β / 4 - 3 * β ^ 2 / 64) * (2 * Real.pi) = _).le.trans hL)
  have hUpper : criticalAverage ε β ≤ 1 + β / 4 - 3 * β ^ 2 / 64 + β ^ 3 / 4 :=
    (div_le_iff₀ hPi).2 (hU.trans_eq (by ring))
  exact ⟨sub_nonneg.mpr hLower, by linarith⟩

/-- A uniform upper bound for the actual normalized lateral area at the critical wave number. -/
theorem rayleigh_plateau_critical_area_upper (R k ε : ℝ)
    (hR : 0 < R) (hk : 0 < k) (hCritical : k * R = 1) (hε : |ε| ≤ 1) :
    lateralArea R k ε / lateralArea R k 0 ≤
      (1 + ε ^ 2 / (4 * (1 + ε ^ 2 / 2))) / Real.sqrt (1 + ε ^ 2 / 2) := by
  let q := 1 + ε ^ 2 / 2
  have hq : 0 < q := by dsimp only [q]; positivity
  have hQ : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hAvg := crit_area_average R k ε hR hk hCritical
  change lateralArea R k ε / lateralArea R k 0 = criticalAverage ε (ε ^ 2 / q) / Real.sqrt q at hAvg
  change lateralArea R k ε / lateralArea R k 0 ≤ (1 + ε ^ 2 / (4 * q)) / Real.sqrt q
  rw [hAvg]
  apply div_le_div_of_nonneg_right _ hQ.le
  have h := crit_average_upper ε (ε ^ 2 / q) hε (by positivity)
  simpa only [div_div, mul_comm q 4] using h

private lemma crit_square_gap (t : ℝ) (ht : 0 ≤ t) :
    1 + t - (1 + t / (2 * (1 + t))) ^ 2 = t ^ 2 * (3 / 4 + t) / (1 + t) ^ 2 := by
  have hd : 1 + t ≠ 0 := by positivity
  field_simp [hd]
  ring

/-- Exact fixed volume and strict area decrease for a nonzero critical cosine perturbation. -/
theorem rayleigh_plateau_critical_area_decreases (R k ε : ℝ)
    (hR : 0 < R) (hk : 0 < k) (hCritical : k * R = 1) (hε : |ε| < 1) (hNonzero : ε ≠ 0) :
    enclosedVolume R k ε = enclosedVolume R k 0 ∧ lateralArea R k ε < lateralArea R k 0 := by
  have hA0 := crit_area_positive R k hR hk
  refine ⟨(enclosedVolume_eq R k ε hk).trans (enclosedVolume_eq R k 0 hk).symm, ?_⟩
  apply (div_lt_one hA0).mp
  apply (rayleigh_plateau_critical_area_upper R k ε hR hk hCritical hε.le).trans_lt
  let t := ε ^ 2 / 2
  let p := 1 + t / (2 * (1 + t))
  let s := Real.sqrt (1 + t)
  have ht : 0 < t := by dsimp only [t]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hSsq : s ^ 2 = 1 + t := Real.sq_sqrt (by positivity)
  have hGap : 0 < s ^ 2 - p ^ 2 := by
    rw [hSsq]
    change 0 < 1 + t - (1 + t / (2 * (1 + t))) ^ 2
    rw [crit_square_gap t ht.le]
    positivity
  have hps : p < s := by
    by_contra! hle
    have hSq := pow_le_pow_left₀ hs.le hle 2
    linarith
  have hNorm : 1 + ε ^ 2 / (4 * (1 + ε ^ 2 / 2)) = p := by
    dsimp only [p, t]
    have hq : 1 + ε ^ 2 / 2 ≠ 0 := by positivity
    field_simp [hq]
    ring
  rw [hNorm]
  exact (div_lt_one hs).mpr hps

/-- The second-order square-root polynomial yields a one-sided sixth-order error bound
for the actual normalized area, uniformly over amplitudes of magnitude at most one. -/
theorem rayleigh_plateau_critical_area_expansion (R k ε : ℝ)
    (hR : 0 < R) (hk : 0 < k) (hCritical : k * R = 1) (hε : |ε| ≤ 1) :
    let q := 1 + ε ^ 2 / 2
    let β := ε ^ 2 / q
    let approximation := (1 + β / 4 - 3 * β ^ 2 / 64) / Real.sqrt q
    0 ≤ lateralArea R k ε / lateralArea R k 0 - approximation ∧
      lateralArea R k ε / lateralArea R k 0 - approximation ≤ ε ^ 6 / 4 := by
  let q := 1 + ε ^ 2 / 2
  let β := ε ^ 2 / q
  let s := Real.sqrt q
  have hq : 0 < q := by dsimp only [q]; positivity
  have hq1 : 1 ≤ q := by dsimp only [q]; linarith [sq_nonneg ε]
  have hs : 0 < s := Real.sqrt_pos.mpr hq
  have hs1 : 1 ≤ s := by
    change 1 ≤ Real.sqrt q
    exact (Real.le_sqrt (by norm_num) hq.le).mpr (by simpa using hq1)
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hβε : β ≤ ε ^ 2 := by
    change ε ^ 2 / q ≤ ε ^ 2
    exact div_le_self (sq_nonneg ε) hq1
  have hβ1 : β ≤ 1 := by
    apply hβε.trans
    have he := abs_le.mp hε
    have hprod : 0 ≤ (1 - ε) * (1 + ε) :=
      mul_nonneg (sub_nonneg.mpr he.2) (by linarith [he.1])
    nlinarith only [hprod]
  have hNorm : lateralArea R k ε / lateralArea R k 0 = criticalAverage ε β / s :=
    crit_area_average R k ε hR hk hCritical
  change 0 ≤ lateralArea R k ε / lateralArea R k 0 - _ / s ∧
    lateralArea R k ε / lateralArea R k 0 - _ / s ≤ ε ^ 6 / 4
  rw [hNorm, ← sub_div]
  obtain ⟨hLower, hUpper⟩ := crit_average_expansion ε β hε hβ hβ1
  refine ⟨div_nonneg hLower hs.le, ?_⟩
  apply (div_le_self hLower hs1).trans
  apply hUpper.trans
  rw [show ε ^ 6 = (ε ^ 2) ^ 3 by ring]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ hβε _) (by norm_num)

private lemma crit_quartic_identity (ε : ℝ) (hε : ε ≠ 0) :
    let q := 1 + ε ^ 2 / 2
    let s := Real.sqrt q
    let β := ε ^ 2 / q
    ((1 + β / 4 - 3 * β ^ 2 / 64) / s - 1) / ε ^ 4 =
      -(2 * s + 1) / (8 * s ^ 3 * (s + 1) ^ 2) - 3 / (64 * s ^ 5) := by
  let t := ε ^ 2 / 2
  let q := 1 + t
  let s := Real.sqrt q
  have hq : 0 < q := by dsimp only [q, t]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hq
  have hs1 : 0 < s + 1 := by positivity
  have hSsq : s ^ 2 = q := Real.sq_sqrt hq.le
  have hT : t = (s - 1) * (s + 1) := by
    dsimp only [q] at hSsq
    linear_combination -hSsq
  have hCore : 1 + t / (2 * s ^ 2) - s =
      -t ^ 2 * (2 * s + 1) / (2 * s ^ 2 * (s + 1) ^ 2) := by
    rw [hT]
    field_simp [hs.ne', hs1.ne']
    ring
  have hEtop : 1 + (ε ^ 2 / q) / 4 - 3 * (ε ^ 2 / q) ^ 2 / 64 - s =
      -(ε ^ 4) * ((2 * s + 1) / (8 * s ^ 2 * (s + 1) ^ 2) + 3 / (64 * s ^ 4)) := by
    rw [← hSsq]
    have hCore' : 1 + (ε ^ 2 / s ^ 2) / 4 - s =
        -ε ^ 4 * (2 * s + 1) / (8 * s ^ 2 * (s + 1) ^ 2) := by
      dsimp only [t] at hCore
      convert hCore using 1 <;> field_simp [hs.ne', hs1.ne'] <;> ring
    calc
      _ = (1 + (ε ^ 2 / s ^ 2) / 4 - s) - 3 * (ε ^ 2 / s ^ 2) ^ 2 / 64 := by ring
      _ = _ := by rw [hCore']; ring
  change ((1 + (ε ^ 2 / q) / 4 - 3 * (ε ^ 2 / q) ^ 2 / 64) / s - 1) / ε ^ 4 =
    -(2 * s + 1) / (8 * s ^ 3 * (s + 1) ^ 2) - 3 / (64 * s ^ 5)
  calc
    _ = ((1 + (ε ^ 2 / q) / 4 - 3 * (ε ^ 2 / q) ^ 2 / 64 - s) / s) / ε ^ 4 := by
      have heq : (1 + (ε ^ 2 / q) / 4 - 3 * (ε ^ 2 / q) ^ 2 / 64) / s - 1 =
          (1 + (ε ^ 2 / q) / 4 - 3 * (ε ^ 2 / q) ^ 2 / 64 - s) / s := by
        field_simp [hq.ne', hs.ne']
      rw [heq]
    _ = _ := by rw [hEtop]; field_simp [hε, hs.ne', hs1.ne']; ring

/-- At the critical wave number the leading normalized area change is
`-(9/64) ε⁴` for the native fixed-volume cosine perturbation. -/
theorem rayleigh_plateau_critical_area_quartic_limit (R k : ℝ)
    (hR : 0 < R) (hk : 0 < k) (hCritical : k * R = 1) :
    Tendsto (fun ε : ℝ =>
      (lateralArea R k ε / lateralArea R k 0 - 1) / ε ^ 4) (𝓝[≠] 0) (𝓝 (-(9 / 64))) := by
  let q : ℝ → ℝ := fun ε => 1 + ε ^ 2 / 2
  let s : ℝ → ℝ := fun ε => Real.sqrt (q ε)
  let p : ℝ → ℝ := fun ε => (1 + (ε ^ 2 / q ε) / 4 - 3 * (ε ^ 2 / q ε) ^ 2 / 64) / s ε
  let A : ℝ → ℝ := fun ε => lateralArea R k ε / lateralArea R k 0
  let g : ℝ → ℝ := fun x => -(2 * x + 1) / (8 * x ^ 3 * (x + 1) ^ 2) - 3 / (64 * x ^ 5)
  let l := 𝓝[≠] (0 : ℝ)
  have hS0 : s 0 = 1 := by norm_num [s, q]
  have hScont : ContinuousAt s 0 := by dsimp only [s, q]; fun_prop
  have hS : Tendsto s l (𝓝 1) := by
    rw [← hS0]
    exact hScont.tendsto.mono_left nhdsWithin_le_nhds
  have hg : ContinuousAt g 1 := by
    dsimp only [g]
    fun_prop (disch := norm_num)
  have hg1 : g 1 = -(9 / 64) := by norm_num [g]
  have hMain : Tendsto (fun ε => g (s ε)) l (𝓝 (-(9 / 64))) := by
    rw [← hg1]
    exact hg.tendsto.comp hS
  have hNonzero : ∀ᶠ ε : ℝ in l, ε ≠ 0 := by
    change ∀ᶠ ε : ℝ in 𝓝[({0}ᶜ : Set ℝ)] 0, ε ∈ ({0}ᶜ : Set ℝ)
    exact self_mem_nhdsWithin
  have hP : Tendsto (fun ε => (p ε - 1) / ε ^ 4) l (𝓝 (-(9 / 64))) :=
    hMain.congr' (hNonzero.mono fun ε hε =>
      (crit_quartic_identity ε hε).symm)
  have hAbs : Tendsto (fun ε : ℝ => |ε|) l (𝓝 0) := by
    simpa only [abs_zero] using
      (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (show l ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hSmall : ∀ᶠ ε in l, |ε| ≤ 1 :=
    (hAbs.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))).mono fun _ h => h.le
  have hBounds : ∀ᶠ ε : ℝ in l, 0 ≤ (A ε - p ε) / ε ^ 4 ∧
      (A ε - p ε) / ε ^ 4 ≤ ε ^ 2 / 4 := by
    filter_upwards [hNonzero, hSmall] with ε hε hε1
    have hExp : 0 ≤ A ε - p ε ∧ A ε - p ε ≤ ε ^ 6 / 4 :=
      rayleigh_plateau_critical_area_expansion R k ε hR hk hCritical hε1
    have hFour : 0 < ε ^ 4 := lt_of_le_of_ne (by positivity) (pow_ne_zero 4 hε).symm
    refine ⟨div_nonneg hExp.1 hFour.le, (div_le_iff₀ hFour).2 ?_⟩
    exact hExp.2.trans_eq (by ring)
  have hBoundLimit : Tendsto (fun ε : ℝ => ε ^ 2 / 4) l (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ => ε ^ 2 / 4) 0 := by fun_prop
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div] using
      hc.tendsto.mono_left (show l ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hError : Tendsto (fun ε => (A ε - p ε) / ε ^ 4) l (𝓝 0) :=
    squeeze_zero' (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2) hBoundLimit
  have hSum := hP.add hError
  rw [add_zero] at hSum
  refine hSum.congr fun ε => ?_
  change (p ε - 1) / ε ^ 4 + (A ε - p ε) / ε ^ 4 = (A ε - 1) / ε ^ 4
  rw [← add_div]
  ring

end Coelestis.Microstructure
