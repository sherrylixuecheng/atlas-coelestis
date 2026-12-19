import Lightlike.Spacetime.Minkowski
import Mathlib.Tactic

/-!
# Inertial worldlines maximize proper time between fixed endpoints (SR-03 extension)

**Theory.** In Minkowski spacetime, among all future-directed timelike worldlines joining two
events, the straight (inertial) one has the largest proper time. This is the general form of the
twin paradox; the imported Physlib results cover only one instantaneous turn and SR-18 only
compares clocks through coordinate-speed bounds.

**Setting.** Flat spacetime `ℝ^{d+1} = Fin (d + 1) → ℝ`, units `c = 1`, metric
`η = diag(-1, 1, …, 1)`, and Lightlike's definitions: `properTime γ a b = ∫ₐᵇ √(-η(γ', γ')) dt`,
`tau v = √(-η(v, v))` (the proper time of the straight segment with displacement `v`), and
`IsFutureTimelike v` (`η(v, v) < 0` and `v⁰ > 0`).

**Assumptions** (explicit hypotheses): `a < b`; the worldline `γ` is `C¹` (`ContDiff ℝ 1 γ`) for an
arbitrary parameter, not necessarily proper or coordinate time; its tangent `γ'(t)` is
future-directed timelike for every `t ∈ [a, b]`.

**Results.**
* `displacement_isFutureTimelike`: the chord `γ b - γ a` is then future-directed timelike.
* `properTime_le_tau_displacement`: `properTime γ a b ≤ tau (γ b - γ a)`, the proper time of the
  inertial worldline with the same endpoints.
* `properTime_eq_tau_displacement_iff`: equality holds iff every tangent `γ'(t)`, `t ∈ [a, b]`, is a
  positive multiple of the chord, that is iff `γ` traverses the straight segment monotonically.
* Coordinate-time form (`γ'(t)⁰ = 1`, spatial speed `|x'(t)|² < 1`):
  `properTime_le_coordinate`: `∫ₐᵇ √(1 - |x'|²) dt ≤ √((b - a)² - |x(b) - x(a)|²)`, and
  `properTime_eq_coordinate_iff`: equality iff `γ'(t) = (γ b - γ a) / (b - a)` on `[a, b]`, that is
  iff the velocity `x'` is constant.

**Proof sketch.** Integrate the tangent: `∫ γ' = γ b - γ a` (fundamental theorem of calculus).
Pairing with a suitable linear functional and the strict Euclidean Cauchy–Schwarz inequality on the
spatial part shows that the chord is future timelike. Then integrate Lightlike's reverse
Cauchy–Schwarz inequality `τ(V) τ(γ') ≤ -η(V, γ')` with `V = γ b - γ a`, giving
`τ(V) · properTime ≤ -η(V, V) = τ(V)²`. Equality forces equality in the reverse Cauchy–Schwarz
inequality at every `t` (continuity), and that equality forces `γ'(t) ∥ V`.

**Not covered.** Merely causal (lightlike) tangents or piecewise-`C¹` worldlines with corners,
curved spacetimes (maximality of geodesics, conjugate points), and the variational
(Euler–Lagrange) derivation.

Catalogue: extension of SR-03 (after SR-18); proposed local entry SR-20.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Set Lightlike
open scoped ContDiff

/-! ## Helper lemmas -/

/-- Pairing the tangent with a continuous linear functional and integrating gives the functional
of the chord (fundamental theorem of calculus). -/
private lemma integral_clm {d : ℕ} {γ : ℝ → Fin (d + 1) → ℝ} {a b : ℝ}
    (L : (Fin (d + 1) → ℝ) →L[ℝ] ℝ) (hγ : ContDiff ℝ 1 γ) :
    ∫ t in a..b, L (deriv γ t) = L (γ b - γ a) := by
  rw [L.intervalIntegral_comp_comm ((hγ.continuous_deriv le_rfl).intervalIntegrable a b),
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hγ.differentiable one_ne_zero x)
      ((hγ.continuous_deriv le_rfl).intervalIntegrable a b)]

/-- The time component of the chord is the integral of the time component of the tangent. -/
private lemma integral_time {d : ℕ} {γ : ℝ → Fin (d + 1) → ℝ} {a b : ℝ}
    (hγ : ContDiff ℝ 1 γ) : ∫ t in a..b, deriv γ t 0 = (γ b - γ a) 0 := by
  simpa only [ContinuousLinearMap.proj_apply] using
    integral_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0) hγ

/-- Euclidean Cauchy–Schwarz on the spatial parts. -/
private lemma spatial_dot_le {d : ℕ} (v w : Fin (d + 1) → ℝ) :
    ∑ i : Fin d, v i.succ * w i.succ ≤ √(spatialSq v) * √(spatialSq w) := by
  have ha : 0 ≤ spatialSq v := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : (∑ i : Fin d, v i.succ * w i.succ) ^ 2 ≤ spatialSq v * spatialSq w :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc ∑ i : Fin d, v i.succ * w i.succ ≤ |∑ i : Fin d, v i.succ * w i.succ| := le_abs_self _
    _ = √((∑ i : Fin d, v i.succ * w i.succ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(spatialSq v * spatialSq w) := Real.sqrt_le_sqrt hcs
    _ = √(spatialSq v) * √(spatialSq w) := Real.sqrt_mul ha _

/-- Equality in the reverse Cauchy–Schwarz inequality forces proportionality. -/
private lemma eq_smul_of_tau_mul_eq {d : ℕ} {u V : Fin (d + 1) → ℝ} (hu : IsFutureTimelike u)
    (hV : IsFutureTimelike V) (hEq : tau V * tau u = -minkowskiForm (d + 1) V u) :
    u = (u 0 / V 0) • V := by
  have hApos : 0 < -mSq V := by linarith [hV.1]
  have hQ : 0 ≤ -mSq u := by linarith [hu.1]
  have e1 : tau V ^ 2 = -mSq V := Real.sq_sqrt hApos.le
  have e2 : tau u ^ 2 = -mSq u := Real.sq_sqrt hQ
  have hsq : (-mSq V) * (-mSq u) = minkowskiForm (d + 1) V u ^ 2 := by
    linear_combination (mSq u) * e1 - tau V ^ 2 * e2 +
      (tau V * tau u - minkowskiForm (d + 1) V u) * hEq
  obtain ⟨w, hw⟩ : ∃ w : Fin (d + 1) → ℝ, w = V 0 • u - u 0 • V := ⟨_, rfl⟩
  have hw0 : w 0 = 0 := by
    rw [hw]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hmw : mSq w = V 0 ^ 2 * mSq u - 2 * (V 0 * u 0) * minkowskiForm (d + 1) V u +
      u 0 ^ 2 * mSq V := by
    have hs := (minkowskiForm_isLorentzian (d + 1)).symm u V
    rw [hw]
    simp only [mSq, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    linear_combination (-(V 0 * u 0)) * hs
  have hBw : minkowskiForm (d + 1) V w = V 0 * minkowskiForm (d + 1) V u - u 0 * mSq V := by
    rw [hw]
    simp only [mSq, map_sub, map_smul, smul_eq_mul]
  have hkey : (-mSq V) * mSq w + minkowskiForm (d + 1) V w ^ 2 = 0 := by
    rw [hmw, hBw]
    linear_combination (-(V 0) ^ 2) * hsq
  have hmS : mSq w = spatialSq w := by rw [mSq_eq, hw0]; ring
  have hSnn : 0 ≤ spatialSq w := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hm_nonneg : 0 ≤ mSq w := by rw [hmS]; exact hSnn
  have hAm : (-mSq V) * mSq w = 0 := by
    nlinarith [sq_nonneg (minkowskiForm (d + 1) V w), mul_nonneg hApos.le hm_nonneg]
  have hm : mSq w = 0 := (mul_eq_zero.mp hAm).resolve_left hApos.ne'
  have hS' : spatialSq w = 0 := by rw [← hmS]; exact hm
  have hS : ∑ i : Fin d, w i.succ ^ 2 = 0 := hS'
  have hsucc : ∀ i : Fin d, w i.succ = 0 := fun i =>
    (pow_eq_zero_iff two_ne_zero).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j.succ))).mp hS i
        (Finset.mem_univ i))
  have hcomp : ∀ i, w i = 0 := fun i => Fin.cases hw0 hsucc i
  funext i
  have hi := hcomp i
  rw [hw] at hi
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hV.2.ne']
  linear_combination hi

/-- Coordinate-time worldlines with subluminal speed have future-timelike tangents. -/
private lemma futureTimelike_of_coordinate {d : ℕ} {γ : ℝ → Fin (d + 1) → ℝ} {a b : ℝ}
    (hTime : ∀ t ∈ Icc a b, deriv γ t 0 = 1)
    (hSub : ∀ t ∈ Icc a b, spatialSq (deriv γ t) < 1) :
    ∀ t ∈ Icc a b, IsFutureTimelike (deriv γ t) := fun t ht =>
  ⟨by rw [mSq_eq, hTime t ht, one_pow]; linarith [hSub t ht],
    by rw [hTime t ht]; exact one_pos⟩

/-- In coordinate-time parametrization the chord has time component `b - a`. -/
private lemma coordinate_displacement_time {d : ℕ} {γ : ℝ → Fin (d + 1) → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContDiff ℝ 1 γ) (hTime : ∀ t ∈ Icc a b, deriv γ t 0 = 1) :
    (γ b - γ a) 0 = b - a := by
  have h1 : ∫ t in a..b, deriv γ t 0 = ∫ _ in a..b, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hab] at ht
      exact hTime t ht
  rw [← integral_time hγ, h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- In coordinate-time parametrization, `tau` of the chord is `√((b - a)² - |Δx|²)`. -/
private lemma coordinate_tau {d : ℕ} {γ : ℝ → Fin (d + 1) → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContDiff ℝ 1 γ) (hTime : ∀ t ∈ Icc a b, deriv γ t 0 = 1) :
    tau (γ b - γ a) = Real.sqrt ((b - a) ^ 2 - spatialSq (γ b - γ a)) := by
  rw [tau, mSq_eq, coordinate_displacement_time hab hγ hTime]
  congr 1
  ring

/-! ## Main results -/

/-- The chord of a `C¹` worldline with future-directed timelike tangents is future-directed
timelike. -/
theorem displacement_isFutureTimelike {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 1 γ)
    (hFut : ∀ t ∈ Icc a b, IsFutureTimelike (deriv γ t)) :
    IsFutureTimelike (γ b - γ a) := by
  have hu : Continuous (fun t => deriv γ t) := hγ.continuous_deriv le_rfl
  have hV0 : 0 < (γ b - γ a) 0 := by
    rw [← integral_time hγ]
    have hc : Continuous fun t => deriv γ t 0 := (continuous_apply 0).comp hu
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable a b)
      (fun t ht => (hFut t (Ioo_subset_Icc_self ht)).2) hab
  refine ⟨?_, hV0⟩
  rw [mSq_eq]
  have hSnn : 0 ≤ spatialSq (γ b - γ a) := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hSnn.eq_or_lt with hS0 | hSpos
  · rw [← hS0]
    have := pow_pos hV0 2
    linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √(spatialSq (γ b - γ a)) := ⟨_, rfl⟩
  have hσpos : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.mpr hSpos
  have hσsq : σ ^ 2 = spatialSq (γ b - γ a) := by rw [hσ]; exact Real.sq_sqrt hSpos.le
  let L : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
    (σ - (γ b - γ a) 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0 -
      minkowskiForm (d + 1) (γ b - γ a)
  have hL : ∀ v, L v = σ * v 0 - ∑ i : Fin d, (γ b - γ a) i.succ * v i.succ := by
    intro v
    simp only [L, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, minkowskiForm_eq]
    ring
  have hpos : ∀ t ∈ Icc a b, 0 < L (deriv γ t) := by
    intro t ht
    obtain ⟨hm, hu0⟩ := hFut t ht
    have hm' : spatialSq (deriv γ t) < deriv γ t 0 ^ 2 := by rw [mSq_eq] at hm; linarith
    have hsu : √(spatialSq (deriv γ t)) < deriv γ t 0 := (Real.sqrt_lt' hu0).mpr hm'
    have hcs := spatial_dot_le (γ b - γ a) (deriv γ t)
    rw [← hσ] at hcs
    rw [hL]
    linarith [mul_lt_mul_of_pos_left hsu hσpos]
  have hint : 0 < ∫ t in a..b, L (deriv γ t) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((L.continuous.comp hu).intervalIntegrable a b)
      (fun t ht => hpos t (Ioo_subset_Icc_self ht)) hab
  rw [integral_clm L hγ, hL] at hint
  have hSS : ∑ i : Fin d, (γ b - γ a) i.succ * (γ b - γ a) i.succ = spatialSq (γ b - γ a) := by
    simp only [spatialSq, sq]
  rw [hSS, ← hσsq] at hint
  have hlt : σ < (γ b - γ a) 0 := by nlinarith
  rw [← hσsq]
  nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hσpos hV0)]

/-- **Maximal proper time.** A `C¹` future-timelike worldline from `γ a` to `γ b` has proper time at
most that of the inertial worldline between the same events. -/
theorem properTime_le_tau_displacement {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 1 γ)
    (hFut : ∀ t ∈ Icc a b, IsFutureTimelike (deriv γ t)) :
    properTime γ a b ≤ tau (γ b - γ a) := by
  have hV := displacement_isFutureTimelike γ hab hγ hFut
  have hu : Continuous (fun t => deriv γ t) := hγ.continuous_deriv le_rfl
  have hApos : 0 < -mSq (γ b - γ a) := by linarith [hV.1]
  have htV : 0 < tau (γ b - γ a) := Real.sqrt_pos.mpr hApos
  have hsq : tau (γ b - γ a) * tau (γ b - γ a) = -mSq (γ b - γ a) := Real.mul_self_sqrt hApos.le
  have hcτ : Continuous fun t => tau (deriv γ t) := continuous_tau.comp hu
  have hf : Continuous fun t => tau (γ b - γ a) * tau (deriv γ t) := continuous_const.mul hcτ
  have hg : Continuous fun t => -(minkowskiForm (d + 1) (γ b - γ a) (deriv γ t)) :=
    ((minkowskiForm (d + 1) (γ b - γ a)).continuous.comp hu).neg
  have hle : ∫ t in a..b, tau (γ b - γ a) * tau (deriv γ t) ≤
      ∫ t in a..b, -(minkowskiForm (d + 1) (γ b - γ a) (deriv γ t)) :=
    intervalIntegral.integral_mono_on hab.le (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)
      (fun t ht => reverse_cauchySchwarz hV (hFut t ht))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_clm _ hγ] at hle
  have hkey : tau (γ b - γ a) * properTime γ a b ≤ -mSq (γ b - γ a) := hle
  nlinarith

/-- **Equality case.** The bound is attained iff every tangent vector is a positive multiple of the
chord, i.e. the worldline is the straight segment traversed monotonically. -/
theorem properTime_eq_tau_displacement_iff {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 1 γ)
    (hFut : ∀ t ∈ Icc a b, IsFutureTimelike (deriv γ t)) :
    properTime γ a b = tau (γ b - γ a) ↔
      ∀ t ∈ Icc a b, ∃ k : ℝ, 0 < k ∧ deriv γ t = k • (γ b - γ a) := by
  have hV := displacement_isFutureTimelike γ hab hγ hFut
  constructor
  · intro hP t ht
    have hu : Continuous (fun t => deriv γ t) := hγ.continuous_deriv le_rfl
    have hApos : 0 < -mSq (γ b - γ a) := by linarith [hV.1]
    have hsq : tau (γ b - γ a) * tau (γ b - γ a) = -mSq (γ b - γ a) :=
      Real.mul_self_sqrt hApos.le
    have hf : Continuous fun s => tau (γ b - γ a) * tau (deriv γ s) :=
      continuous_const.mul (continuous_tau.comp hu)
    have hg : Continuous fun s => -(minkowskiForm (d + 1) (γ b - γ a) (deriv γ s)) :=
      ((minkowskiForm (d + 1) (γ b - γ a)).continuous.comp hu).neg
    have hEqt : tau (γ b - γ a) * tau (deriv γ t) =
        -minkowskiForm (d + 1) (γ b - γ a) (deriv γ t) := by
      by_contra hne
      have hlt : tau (γ b - γ a) * tau (deriv γ t) <
          -minkowskiForm (d + 1) (γ b - γ a) (deriv γ t) :=
        lt_of_le_of_ne (reverse_cauchySchwarz hV (hFut t ht)) hne
      have hstrict : ∫ s in a..b, tau (γ b - γ a) * tau (deriv γ s) <
          ∫ s in a..b, -(minkowskiForm (d + 1) (γ b - γ a) (deriv γ s)) :=
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
          hf.continuousOn hg.continuousOn
          (fun s hs => reverse_cauchySchwarz hV (hFut s (Ioc_subset_Icc_self hs))) ⟨t, ht, hlt⟩
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
        integral_clm _ hγ] at hstrict
      have hstrict' : tau (γ b - γ a) * properTime γ a b < -mSq (γ b - γ a) := hstrict
      rw [hP] at hstrict'
      linarith
    exact ⟨deriv γ t 0 / (γ b - γ a) 0, div_pos (hFut t ht).2 hV.2,
      eq_smul_of_tau_mul_eq (hFut t ht) hV hEqt⟩
  · intro h
    unfold properTime
    have hcongr : ∫ t in a..b, tau (deriv γ t) =
        ∫ t in a..b, (deriv γ t 0 / (γ b - γ a) 0) * tau (γ b - γ a) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hab.le] at ht
      show tau (deriv γ t) = deriv γ t 0 / (γ b - γ a) 0 * tau (γ b - γ a)
      obtain ⟨k, hk, hkv⟩ := h t ht
      have hk' : k = deriv γ t 0 / (γ b - γ a) 0 := by
        rw [hkv, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hV.2.ne', mul_one]
      rw [← hk', hkv, tau_smul hk.le]
    rw [hcongr, intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      integral_time hγ, div_self hV.2.ne', one_mul]

/-- **Coordinate-time form.** For a worldline parametrized by inertial time with subluminal speed,
`∫ₐᵇ √(1 - |x'|²) dt ≤ √((b - a)² - |x(b) - x(a)|²)`. -/
theorem properTime_le_coordinate {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 1 γ)
    (hTime : ∀ t ∈ Icc a b, deriv γ t 0 = 1)
    (hSub : ∀ t ∈ Icc a b, spatialSq (deriv γ t) < 1) :
    properTime γ a b ≤ Real.sqrt ((b - a) ^ 2 - spatialSq (γ b - γ a)) := by
  rw [← coordinate_tau hab.le hγ hTime]
  exact properTime_le_tau_displacement γ hab hγ (futureTimelike_of_coordinate hTime hSub)

/-- **Coordinate-time equality case.** The bound is attained iff the four-velocity
`γ'(t) = (1, x'(t))` is constant, equal to the chord divided by `b - a`. -/
theorem properTime_eq_coordinate_iff {d : ℕ} (γ : ℝ → Fin (d + 1) → ℝ) {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 1 γ)
    (hTime : ∀ t ∈ Icc a b, deriv γ t 0 = 1)
    (hSub : ∀ t ∈ Icc a b, spatialSq (deriv γ t) < 1) :
    properTime γ a b = Real.sqrt ((b - a) ^ 2 - spatialSq (γ b - γ a)) ↔
      ∀ t ∈ Icc a b, deriv γ t = (b - a)⁻¹ • (γ b - γ a) := by
  rw [← coordinate_tau hab.le hγ hTime,
    properTime_eq_tau_displacement_iff γ hab hγ (futureTimelike_of_coordinate hTime hSub)]
  constructor
  · intro h t ht
    obtain ⟨k, -, hkv⟩ := h t ht
    have h1 := congrFun hkv 0
    rw [hTime t ht, Pi.smul_apply, smul_eq_mul,
      coordinate_displacement_time hab.le hγ hTime] at h1
    rw [hkv, eq_inv_of_mul_eq_one_left h1.symm]
  · intro h t ht
    exact ⟨(b - a)⁻¹, inv_pos.mpr (sub_pos.mpr hab), h t ht⟩

end Coelestis.SpecialRelativity
