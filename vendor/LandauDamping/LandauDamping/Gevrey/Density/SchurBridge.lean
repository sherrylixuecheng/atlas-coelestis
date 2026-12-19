/-
# The Schur bridge of `thm:P11-easy` (P11 item 23)

`SchurTest.schur_test_l2` states its hypotheses as `RowBound`/`ColBound`, i.e. as bounds on
`rowSum`/`colSum`, which are `lintegral`s over **`Ici 0`**. Item 21's four suprema are Bochner
integrals over **`Ioc 0 T`**. Two things therefore have to be crossed: the domain and the integral.

**The domain seam is not symmetric between the two directions**, and that is the finding this file
records. §Risks 5 of the P11 blueprint treats `Ici 0` vs `Ioc 0 T` as one seam to be fixed once,
through P10's `trunc`/`wAbsTrunc`. For the **row** bounds it is not a seam at all: both kernels carry
their own time-support indicator, so `N₁(t,·)` and `N₂(w,t,·)` vanish off `[0,t]` and the `Ici 0`
integral *is* the `Ioc 0 t` integral (up to the null point `τ = 0`). No truncation device is needed.
For `N₂`'s **column** bound it is a genuine seam: `N₂(w,·,τ)` is supported on `(max(2τ,2), ∞)`, which
is unbounded, and item 21's `colBound_timeKernel2` bounds only `∫_{Ioc 0 T}` — uniformly in `T`, so the
`Ici 0` bound follows, but only through a monotone limit in `T`, not by a support argument.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Majorant

open MeasureTheory
open CylinderFourier
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Time support of the two kernels -/

/-- `N₁(t,·)` vanishes off `[0,t]`: its indicator requires `0 ≤ τ ≤ t`. -/
theorem timeKernel1_eq_zero_of_notMem (P : LDParameters d) (t : ℝ) {tau : ℝ}
    (h : tau ∉ Set.Icc (0 : ℝ) t) : timeKernel1 P t tau = 0 := by
  rw [timeKernel1, if_neg]
  rintro ⟨h0, hle, -⟩
  exact h ⟨h0, hle⟩

/-- `N₂(w,t,·)` vanishes off `[0,t]` as well — in fact off `[0, t/2)`, since its indicator requires
`2τ < t`. -/
theorem timeKernel2_eq_zero_of_notMem (P : LDParameters d) (w : EuclideanSpace ℝ (Fin d))
    (t : ℝ) {tau : ℝ} (h : tau ∉ Set.Icc (0 : ℝ) t) : timeKernel2 P w t tau = 0 := by
  rw [timeKernel2, if_neg]
  rintro ⟨h0, hlt, -⟩
  exact h ⟨h0, by linarith⟩

/-- **`N₂`'s column direction is genuinely unbounded in time**, unlike every row direction and
unlike `N₁`'s column direction: for `2 < t` and `2τ < t` the kernel is nonzero, and those `t` form
an unbounded set. This is why `colBound_timeKernel2` is stated with a `T`-independent right-hand
side — the `Ici 0` column bound has to come from that uniformity through a monotone limit in `T`, and
cannot come from a support argument. -/
theorem timeKernel2_ne_zero_of_mem (P : LDParameters d) (has : P.a < P.s)
    (w : EuclideanSpace ℝ (Fin d)) {t tau : ℝ} (h0 : 0 ≤ tau) (hlt : 2 * tau < t) (h2 : 2 < t) :
    timeKernel2 P w t tau ≠ 0 := by
  rw [timeKernel2, if_pos ⟨h0, hlt, h2⟩]
  have hCg : (0 : ℝ) < Cgap P := Cgap_pos P has
  have hw : (0 : ℝ) < jbr w ^ (P.s * alphaP11 P) := Real.rpow_pos_of_pos (jbr_pos w) _
  have ht : (0 : ℝ) < jbr t ^ (-2 : ℝ) := Real.rpow_pos_of_pos (jbr_pos t) _
  have htau : (0 : ℝ) < jbr tau ^ (-(nuP P)) := Real.rpow_pos_of_pos (jbr_pos tau) _
  positivity

/-- `N₁`'s column direction, by contrast, **is** compactly supported: its indicator forces
`τ ≤ t ≤ max (2τ) 2`. This is why `colBound_timeKernel1` is a slice-length computation while
`colBound_timeKernel2` is a decay computation — `sec:P11-machine`(5) calls the two "genuinely
different mechanisms", and this is that difference in its sharpest form. -/
theorem timeKernel1_eq_zero_of_time_large (P : LDParameters d) {t tau : ℝ}
    (h : max (2 * tau) 2 < t) : timeKernel1 P t tau = 0 := by
  rw [timeKernel1, if_neg]
  rintro ⟨-, -, hor⟩
  rcases hor with h1 | h1
  · exact absurd h1 (not_le.mpr (lt_of_le_of_lt (le_max_left _ _) h))
  · exact absurd h1 (not_le.mpr (lt_of_le_of_lt (le_max_right _ _) h))

/-! ## The two scalar time integrals, on `[0,∞)` and in `ℝ≥0∞`

`SchurTest`'s `RowBound`/`ColBound` are `lintegral`s over `Ici 0`; item 21's four suprema are
Bochner integrals over `Ioc 0 T`. Both crossings are made here, and both are exact rather than
approximate: `Ioi 0 =ᵐ Ici 0` kills the endpoint, and each majorant is genuinely integrable on
`(0,∞)`, so `ofReal_integral_eq_lintegral_ofReal` converts the value without loss.

The `π/2` of `N₂`'s column bound is the improper `∫_0^∞(1+t²)^{-1}dt` and is quoted from Mathlib
(`integral_Ioi_inv_one_add_sq`), **not** obtained as a limit of the `Ioc 0 T` values — which is why
the "genuine seam" of the blueprint's §Risks 5 costs nothing here either. -/

/-- `volume.restrict (Ici 0) = volume.restrict (Ioi 0)`: the endpoint is null. -/
theorem restrict_Ici_eq_Ioi :
    (volume.restrict (Set.Ici (0 : ℝ))) = volume.restrict (Set.Ioi (0 : ℝ)) :=
  (Measure.restrict_congr_set Ioi_ae_eq_Ici).symm

/-- `∫⁻_{[0,∞)} ⟨τ⟩^{-ν} dτ = c_ν`, the row constant, in `ℝ≥0∞`. -/
theorem lintegral_jbr_rpow_neg_nuP (P : LDParameters d) :
    (∫⁻ tau in Set.Ici (0 : ℝ), ENNReal.ofReal (jbr tau ^ (-(nuP P))))
      = ENNReal.ofReal (cnu P) := by
  rw [restrict_Ici_eq_Ioi, cnu]
  refine (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrableOn_jbr_rpow_neg_nuP P)
    (Filter.Eventually.of_forall fun tau => Real.rpow_nonneg (jbr_pos tau).le _)).symm

/-- `⟨t⟩^{-2} = (1+t²)⁻¹`. -/
theorem jbr_rpow_neg_two_eq (t : ℝ) : jbr t ^ (-2 : ℝ) = (1 + t ^ 2)⁻¹ := by
  rw [FieldTrace.jbr_rpow_eq, Real.norm_eq_abs, sq_abs,
    show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

/-- `∫⁻_{[0,∞)} ⟨t⟩^{-2} dt = π/2`, the constant of `N₂`'s column bound, in `ℝ≥0∞`.

The improper value is Mathlib's `integral_Ioi_inv_one_add_sq`; no monotone limit in `T` is needed,
which is the sharpest form of the correction to §Risks 5 recorded above. -/
theorem lintegral_jbr_rpow_neg_two :
    (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (jbr t ^ (-2 : ℝ)))
      = ENNReal.ofReal (Real.pi / 2) := by
  have hint : IntegrableOn (fun t : ℝ => jbr t ^ (-2 : ℝ)) (Set.Ioi 0) := by
    refine (integrable_inv_one_add_sq.integrableOn (s := Set.Ioi (0 : ℝ))).congr_fun
      (fun t _ => (jbr_rpow_neg_two_eq t).symm) measurableSet_Ioi
  have hval : ∫ t in Set.Ioi (0 : ℝ), jbr t ^ (-2 : ℝ) = Real.pi / 2 := by
    rw [MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun t => jbr_rpow_neg_two_eq t), integral_Ioi_inv_one_add_sq,
      Real.arctan_zero, sub_zero]
  rw [restrict_Ici_eq_Ioi]
  rw [← hval]
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => Real.rpow_nonneg (jbr_pos t).le _)).symm

/-- `c_ν > 0`: the integrand is everywhere positive and integrable on a set of infinite measure. -/
theorem cnu_pos (P : LDParameters d) : 0 < cnu P := by
  rw [cnu]
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun tau => Real.rpow_nonneg (jbr_pos tau).le _)
    (integrableOn_jbr_rpow_neg_nuP P)).mpr ?_
  have hsupp : (Function.support fun tau : ℝ => jbr tau ^ (-(nuP P))) = Set.univ := by
    ext tau
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (Real.rpow_pos_of_pos (jbr_pos tau) _).ne'
  rw [hsupp, Set.univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-! ## The four Schur bounds, on `[0,∞)` and in `ℝ≥0∞`

Stated at `timeKernel1` and at `tk2base` — `N₂` with its single `w`-factor `⟨w⟩^{sα}` already
stripped (`timeKernel2_eq_base`), because that factor belongs to the heat-kernel integral of item 8,
not to the Schur constant. The two `√(A·B)` that come out are exactly the two summands of
`eq:P11-Cnl`: `√(5^{b/2}c_ν · 2·5^{b/2}) = 5^{b/2}√(2c_ν)` and
`√(C_gap c_ν · (π/2)C_gap) = C_gap√(πc_ν/2)`. -/

/-- **Row bound for `N₁`, on `[0,∞)`**: `∫⁻_τ N₁(t,τ) ≤ 5^{b/2}·c_ν`, for every `t`. -/
theorem rowBoundE_timeKernel1 (P : LDParameters d) (t : ℝ) :
    (∫⁻ tau in Set.Ici (0 : ℝ), ENNReal.ofReal (timeKernel1 P t tau))
      ≤ ENNReal.ofReal (5 ^ (P.b / 2) * cnu P) := by
  have h5 : (0 : ℝ) ≤ (5 : ℝ) ^ (P.b / 2) := Real.rpow_nonneg (by norm_num) _
  have hpt : ∀ tau : ℝ, ENNReal.ofReal (timeKernel1 P t tau)
      ≤ ENNReal.ofReal (5 ^ (P.b / 2)) * ENNReal.ofReal (jbr tau ^ (-(nuP P))) := by
    intro tau
    rw [← ENNReal.ofReal_mul h5]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [timeKernel1]
    split
    · exact le_rfl
    · exact mul_nonneg h5 (Real.rpow_nonneg (jbr_pos tau).le _)
  calc (∫⁻ tau in Set.Ici (0 : ℝ), ENNReal.ofReal (timeKernel1 P t tau))
      ≤ ∫⁻ tau in Set.Ici (0 : ℝ),
          ENNReal.ofReal (5 ^ (P.b / 2)) * ENNReal.ofReal (jbr tau ^ (-(nuP P))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (5 ^ (P.b / 2))
          * ∫⁻ tau in Set.Ici (0 : ℝ), ENNReal.ofReal (jbr tau ^ (-(nuP P))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (5 ^ (P.b / 2) * cnu P) := by
        rw [lintegral_jbr_rpow_neg_nuP, ← ENNReal.ofReal_mul h5]

/-- **Row bound for `Ñ₂`, on `[0,∞)`**: `∫⁻_τ Ñ₂(t,τ) ≤ C_gap·c_ν`, for every `t`.
The kernel's `⟨t⟩^{-2} ≤ 1` is discarded here and kept by the column bound. -/
theorem rowBoundE_tk2base (P : LDParameters d) (has : P.a < P.s) (t : ℝ) :
    (∫⁻ tau in Set.Ici (0 : ℝ), ENNReal.ofReal (tk2base P t tau))
      ≤ ENNReal.ofReal (Cgap P * cnu P) := by
  have hCg : (0 : ℝ) ≤ Cgap P := (Cgap_pos P has).le
  have hpt : ∀ tau : ℝ, ENNReal.ofReal (tk2base P t tau)
      ≤ ENNReal.ofReal (Cgap P) * ENNReal.ofReal (jbr tau ^ (-(nuP P))) := by
    intro tau
    have htau : (0 : ℝ) ≤ jbr tau ^ (-(nuP P)) := Real.rpow_nonneg (jbr_pos tau).le _
    rw [← ENNReal.ofReal_mul hCg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tk2base]
    split
    · have ht2 : jbr t ^ (-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_jbr t) (by norm_num)
      have ht2nn : (0 : ℝ) ≤ jbr t ^ (-2 : ℝ) := Real.rpow_nonneg (jbr_pos t).le _
      nlinarith [mul_nonneg hCg htau]
    · exact mul_nonneg hCg htau
  calc (∫⁻ tau in Set.Ici (0 : ℝ), ENNReal.ofReal (tk2base P t tau))
      ≤ ∫⁻ tau in Set.Ici (0 : ℝ),
          ENNReal.ofReal (Cgap P) * ENNReal.ofReal (jbr tau ^ (-(nuP P))) := lintegral_mono hpt
    _ = ENNReal.ofReal (Cgap P)
          * ∫⁻ tau in Set.Ici (0 : ℝ), ENNReal.ofReal (jbr tau ^ (-(nuP P))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Cgap P * cnu P) := by
        rw [lintegral_jbr_rpow_neg_nuP, ← ENNReal.ofReal_mul hCg]

/-- **Column bound for `Ñ₂`, on `[0,∞)`**: `∫⁻_t Ñ₂(t,τ) ≤ (π/2)·C_gap`, for every `τ`.
No slice is needed: `⟨t⟩^{-2}` is integrable in `t` by itself, and `⟨τ⟩^{-ν} ≤ 1` is discarded. -/
theorem colBoundE_tk2base (P : LDParameters d) (has : P.a < P.s) (tau : ℝ) :
    (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (tk2base P t tau))
      ≤ ENNReal.ofReal (Real.pi / 2 * Cgap P) := by
  have hCg : (0 : ℝ) ≤ Cgap P := (Cgap_pos P has).le
  have hpt : ∀ t : ℝ, ENNReal.ofReal (tk2base P t tau)
      ≤ ENNReal.ofReal (Cgap P) * ENNReal.ofReal (jbr t ^ (-2 : ℝ)) := by
    intro t
    have ht2 : (0 : ℝ) ≤ jbr t ^ (-2 : ℝ) := Real.rpow_nonneg (jbr_pos t).le _
    rw [← ENNReal.ofReal_mul hCg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tk2base]
    split
    · have htau1 : jbr tau ^ (-(nuP P)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_jbr tau) (by linarith [one_lt_nuP P])
      have htaunn : (0 : ℝ) ≤ jbr tau ^ (-(nuP P)) := Real.rpow_nonneg (jbr_pos tau).le _
      nlinarith [mul_nonneg hCg ht2]
    · exact mul_nonneg hCg ht2
  calc (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (tk2base P t tau))
      ≤ ∫⁻ t in Set.Ici (0 : ℝ),
          ENNReal.ofReal (Cgap P) * ENNReal.ofReal (jbr t ^ (-2 : ℝ)) := lintegral_mono hpt
    _ = ENNReal.ofReal (Cgap P) * ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (jbr t ^ (-2 : ℝ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.pi / 2 * Cgap P) := by
        rw [lintegral_jbr_rpow_neg_two, ← ENNReal.ofReal_mul hCg, mul_comm]

/-- **Column bound for `N₁`, on `[0,∞)`**: `∫⁻_t N₁(t,τ) ≤ 2·5^{b/2}`, for every `τ`.

The **slice-length** half, in `ℝ≥0∞`: for fixed `τ ≥ 0` the kernel is a constant in `t` supported on
`[τ, max(2τ,2)]`, whose length is at most `2⟨τ⟩`, and the constant's own `⟨τ⟩^{-ν}` absorbs it —
which is where `ν ≥ 1` is spent. At `τ < 0` the kernel vanishes identically. -/
theorem colBoundE_timeKernel1 (P : LDParameters d) (tau : ℝ) :
    (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (timeKernel1 P t tau))
      ≤ ENNReal.ofReal (2 * 5 ^ (P.b / 2)) := by
  have h5 : (0 : ℝ) ≤ (5 : ℝ) ^ (P.b / 2) := Real.rpow_nonneg (by norm_num) _
  rcases lt_or_ge tau 0 with hneg | h0
  · have hz : ∀ t : ℝ, ENNReal.ofReal (timeKernel1 P t tau) = 0 := by
      intro t
      rw [timeKernel1, if_neg (by rintro ⟨h, -, -⟩; linarith), ENNReal.ofReal_zero]
    simp only [hz]
    simp
  · set C : ℝ := 5 ^ (P.b / 2) * jbr tau ^ (-(nuP P)) with hCdef
    have hjt : (0 : ℝ) < jbr tau := jbr_pos tau
    have hCnn : (0 : ℝ) ≤ C := mul_nonneg h5 (Real.rpow_nonneg hjt.le _)
    have hpt : ∀ t : ℝ, ENNReal.ofReal (timeKernel1 P t tau)
        ≤ Set.indicator (Set.Icc tau (max (2 * tau) 2))
            (fun _ => ENNReal.ofReal C) t := by
      intro t
      rw [timeKernel1]
      split
      · rename_i hcond
        obtain ⟨-, hτt, hbr⟩ := hcond
        have hmem : t ∈ Set.Icc tau (max (2 * tau) 2) := by
          refine ⟨hτt, ?_⟩
          rcases hbr with h | h
          · exact le_trans h (le_max_left _ _)
          · exact le_trans h (le_max_right _ _)
        rw [Set.indicator_of_mem hmem, hCdef]
      · rw [ENNReal.ofReal_zero]
        exact zero_le
    have hstep : (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (timeKernel1 P t tau))
        ≤ ENNReal.ofReal C * volume (Set.Icc tau (max (2 * tau) 2)) := by
      refine le_trans (lintegral_mono' Measure.restrict_le_self hpt) (le_of_eq ?_)
      exact lintegral_indicator_const measurableSet_Icc _
    refine le_trans hstep ?_
    have hab : tau ≤ max (2 * tau) 2 := le_trans (by linarith) (le_max_left _ _)
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul hCnn]
    refine ENNReal.ofReal_le_ofReal ?_
    -- `C · (max(2τ,2) − τ) ≤ 2·5^{b/2}`
    have hlen : max (2 * tau) 2 - tau ≤ 2 * jbr tau := by
      have := max_two_mul_le tau h0
      linarith
    have habs : jbr tau ^ (-(nuP P)) * jbr tau ≤ 1 := by
      have hcollect : jbr tau ^ (-(nuP P)) * jbr tau = jbr tau ^ (1 - nuP P) := by
        rw [show (1 : ℝ) - nuP P = -(nuP P) + 1 by ring, Real.rpow_add hjt, Real.rpow_one]
      rw [hcollect]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_jbr tau) (by linarith [one_lt_nuP P])
    calc C * (max (2 * tau) 2 - tau)
        ≤ C * (2 * jbr tau) := mul_le_mul_of_nonneg_left hlen hCnn
      _ = 2 * 5 ^ (P.b / 2) * (jbr tau ^ (-(nuP P)) * jbr tau) := by rw [hCdef]; ring
      _ ≤ 2 * 5 ^ (P.b / 2) * 1 := by
          refine mul_le_mul_of_nonneg_left habs ?_
          positivity
      _ = 2 * 5 ^ (P.b / 2) := by ring

/-! ## Joint measurability of the two kernels -/

theorem measurable_uncurry_timeKernel1 (P : LDParameters d) :
    Measurable (Function.uncurry (timeKernel1 P)) := by
  have hset : MeasurableSet
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ (p.1 ≤ 2 * p.2 ∨ p.1 ≤ 2)} := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} :=
      measurableSet_le measurable_const measurable_snd
    have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 2 * p.2} :=
      measurableSet_le measurable_fst (measurable_const.mul measurable_snd)
    have h4 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 2} :=
      measurableSet_le measurable_fst measurable_const
    simp only [Set.setOf_and, Set.setOf_or]
    exact h1.inter (h2.inter (h3.union h4))
  have hfun : Function.uncurry (timeKernel1 P)
      = fun p : ℝ × ℝ =>
          if p ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ (q.1 ≤ 2 * q.2 ∨ q.1 ≤ 2)}
            then 5 ^ (P.b / 2) * jbr p.2 ^ (-(nuP P)) else 0 := by
    funext p
    change timeKernel1 P p.1 p.2 = _
    rw [timeKernel1]
    rfl
  rw [hfun]
  exact Measurable.ite hset
    (measurable_const.mul ((measurable_jbr_rpow (-(nuP P))).comp measurable_snd)) measurable_const

theorem measurable_uncurry_tk2base (P : LDParameters d) :
    Measurable (Function.uncurry (tk2base P)) := by
  have hset : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ 2 * p.2 < p.1 ∧ 2 < p.1} := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} :=
      measurableSet_le measurable_const measurable_snd
    have h2 : MeasurableSet {p : ℝ × ℝ | 2 * p.2 < p.1} :=
      measurableSet_lt (measurable_const.mul measurable_snd) measurable_fst
    have h3 : MeasurableSet {p : ℝ × ℝ | 2 < p.1} :=
      measurableSet_lt measurable_const measurable_fst
    simp only [Set.setOf_and]
    exact h1.inter (h2.inter h3)
  have hfun : Function.uncurry (tk2base P)
      = fun p : ℝ × ℝ =>
          if p ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ 2 * q.2 < q.1 ∧ 2 < q.1}
            then Cgap P * jbr p.1 ^ (-2 : ℝ) * jbr p.2 ^ (-(nuP P)) else 0 := by
    funext p
    change tk2base P p.1 p.2 = _
    rw [tk2base]
    rfl
  rw [hfun]
  refine Measurable.ite hset ?_ measurable_const
  exact (measurable_const.mul ((measurable_jbr_rpow (-2 : ℝ)).comp measurable_fst)).mul
    ((measurable_jbr_rpow (-(nuP P))).comp measurable_snd)

end LandauDamping.Density
