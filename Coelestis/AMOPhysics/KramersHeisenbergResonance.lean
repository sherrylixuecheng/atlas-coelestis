import Coelestis.AMOPhysics.KramersHeisenberg
import Mathlib.Tactic

/-!
# AM-22 · Second-order scattering amplitude on resonance

`tendsto_secondOrderAmplitude_kramersHeisenberg` divides the second-order amplitude by `t` and
assumes that no intermediate state is resonant. On the energy shell and without that assumption the
amplitude divided by `t²` tends to `−R/2`, where `R` is the sum of the dipole products over the
resonant intermediate states. If `R ≠ 0` the amplitude divided by `t` has no limit. A two-level
atom with unit gap, `ω = ω' = 1` and off-diagonal dipole has `R = 1`.

Setting: finite atomic basis, one photon in and one photon out, `ħ = 1`, sharp levels.
Not covered: linewidths, wave packets, higher orders of the Dyson series.

Proof sketch: the time-ordered kernel with gap `b` is `−t²/2` for `b = 0` and is bounded by
`(2/|b|) t` for `b ≠ 0`.

Catalogue id: AM-22. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of the dipole products over the resonant intermediate atomic states. -/
noncomputable def khResonantWeight (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i f : ι) (ω ω' : ℝ) : ℂ :=
  ∑ n, ((if e i + ω = e n then D' f n * D n i else 0) +
    (if e i - ω' = e n then D f n * D' n i else 0))

private noncomputable def resonanceKernel (b t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, (-Complex.I * Complex.exp (Complex.I * ((-b * s : ℝ) : ℂ))) *
    ∫ r in (0 : ℝ)..s, (-Complex.I * Complex.exp (Complex.I * ((b * r : ℝ) : ℂ)))

private theorem resonanceKernel_zero (t : ℝ) :
    resonanceKernel 0 t = ((-(t ^ 2 / 2) : ℝ) : ℂ) := by
  have hInner : ∀ s : ℝ, (∫ r in (0 : ℝ)..s,
      (-Complex.I * Complex.exp (Complex.I * ((0 * r : ℝ) : ℂ)))) = (s : ℂ) * -Complex.I := by
    intro s
    have hConst : (fun r : ℝ => -Complex.I * Complex.exp (Complex.I * ((0 * r : ℝ) : ℂ))) =
        fun _ => -Complex.I := by
      funext r
      simp
    rw [hConst, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have hIntegrand : (fun s : ℝ =>
      (-Complex.I * Complex.exp (Complex.I * ((-0 * s : ℝ) : ℂ))) *
        ∫ r in (0 : ℝ)..s, (-Complex.I * Complex.exp (Complex.I * ((0 * r : ℝ) : ℂ)))) =
      fun s : ℝ => ((-s : ℝ) : ℂ) := by
    funext s
    have hOuter : -Complex.I * Complex.exp (Complex.I * ((-0 * s : ℝ) : ℂ)) = -Complex.I := by
      simp
    rw [hInner s, hOuter]
    push_cast
    linear_combination (s : ℂ) * Complex.I_mul_I
  unfold resonanceKernel
  rw [hIntegrand, intervalIntegral.integral_ofReal, intervalIntegral.integral_neg, integral_id]
  congr 1
  ring

private theorem resonanceKernel_norm_le (b t : ℝ) (hb : b ≠ 0) (ht : 0 ≤ t) :
    ‖resonanceKernel b t‖ ≤ 2 / |b| * t := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hIb : Complex.I * b ≠ 0 := mul_ne_zero Complex.I_ne_zero hbC
  have hUnit : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
    intro x
    rw [Complex.norm_exp]
    simp
  have hInner : ∀ s : ℝ, ‖∫ r in (0 : ℝ)..s,
      (-Complex.I * Complex.exp (Complex.I * ((b * r : ℝ) : ℂ)))‖ ≤ 2 / |b| := by
    intro s
    have hEval : (∫ r in (0 : ℝ)..s,
        (-Complex.I * Complex.exp (Complex.I * ((b * r : ℝ) : ℂ)))) =
        -Complex.I * ((Complex.exp (Complex.I * ((b * s : ℝ) : ℂ)) - 1) / (Complex.I * b)) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have h := integral_exp_mul_complex (a := 0) (b := s) hIb
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
      have hArg : Complex.I * ((b * s : ℝ) : ℂ) = Complex.I * b * s := by push_cast; ring
      rw [hArg, ← h]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [Complex.ofReal_mul]
      ring_nf
    have hNum : ‖Complex.exp (Complex.I * ((b * s : ℝ) : ℂ)) - 1‖ ≤ 2 := by
      calc
        _ ≤ ‖Complex.exp (Complex.I * ((b * s : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hUnit]; norm_num
    have hDen : ‖Complex.I * (b : ℂ)‖ = |b| := by simp
    rw [hEval, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, hDen]
    exact div_le_div_of_nonneg_right hNum (abs_nonneg b)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 2 / |b|)
    (f := fun s : ℝ => (-Complex.I * Complex.exp (Complex.I * ((-b * s : ℝ) : ℂ))) *
      ∫ r in (0 : ℝ)..s, (-Complex.I * Complex.exp (Complex.I * ((b * r : ℝ) : ℂ))))
    (fun s _ => by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, hUnit, one_mul, one_mul]
      exact hInner s)
  rw [sub_zero, abs_of_nonneg ht] at h
  exact h

private theorem resonanceKernel_div_sq (b : ℝ) :
    Tendsto (fun t : ℝ => resonanceKernel b t / (t : ℂ) ^ 2) atTop
      (𝓝 (if b = 0 then -(1 / 2 : ℂ) else 0)) := by
  by_cases hb : b = 0
  · subst hb
    rw [if_pos rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [resonanceKernel_zero, eq_div_iff (pow_ne_zero 2 htC)]
    push_cast
    ring
  · rw [if_neg hb]
    have hLimit : Tendsto (fun t : ℝ => 2 / |b| / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hLimit
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      div_le_iff₀ (pow_pos ht 2)]
    calc
      _ ≤ 2 / |b| * t := resonanceKernel_norm_le b t hb ht.le
      _ = 2 / |b| / t * t ^ 2 := by
        rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ ht.ne']

private theorem resonanceEntry_intervalIntegral {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℝ → Matrix κ κ ℂ) (hM : Continuous M) (a b : ℝ) (x y : κ) :
    (∫ s in a..b, M s) x y = ∫ s in a..b, M s x y := by
  let L₀ : Matrix κ κ ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun N => N x y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h := (LinearMap.toContinuousLinearMap L₀).intervalIntegral_comp_comm
    (hM.intervalIntegrable (μ := MeasureTheory.volume) a b)
  exact h.symm

private theorem resonancePair (x y : ℂ) (β γ t : ℝ) (h : β = -γ) :
    (∫ s in (0 : ℝ)..t, (-Complex.I * Complex.exp (Complex.I * ((β * s : ℝ) : ℂ)) * x) *
      ∫ r in (0 : ℝ)..s, (-Complex.I * Complex.exp (Complex.I * ((γ * r : ℝ) : ℂ)) * y)) =
      x * y * resonanceKernel γ t := by
  subst h
  unfold resonanceKernel
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [intervalIntegral.integral_mul_const]
  ring

/-- On the energy shell the second-order amplitude grows as `−(R/2) t²`, with `R` the resonant
dipole weight. No nonresonance condition is assumed. -/
theorem tendsto_secondOrderAmplitude_div_sq (e : ι → ℝ) (D D' : Matrix ι ι ℂ)
    (i f : ι) (ω ω' : ℝ) (hEnergy : ω' = ω + e i - e f) :
    Tendsto (fun t : ℝ =>
        QuantumDynamics.dysonOrderedTerm (khInteraction e D D' ω ω') 2 t
          (f, false, true) (i, true, false) / (t : ℂ) ^ 2) atTop
      (𝓝 (-(1 / 2) * khResonantWeight e D D' i f ω ω')) := by
  set E := khFreeEnergy e ω ω' with hE
  set V := khPhotonCoupling D D' with hV
  set A := khInteraction e D D' ω ω' with hA
  have hEntry : ∀ s u v, A s u v = -Complex.I *
      Complex.exp (Complex.I * (((E u - E v) * s : ℝ) : ℂ)) * V u v := fun _ _ _ => rfl
  have hCont : Continuous A := by
    refine continuous_matrix fun u v => ?_
    simp only [hEntry]
    fun_prop
  have hShell : E (f, false, true) = E (i, true, false) := by
    simp only [hE, khFreeEnergy]
    simp
    rw [hEnergy]
    ring
  have hFirst : ∀ s, QuantumDynamics.dysonOrderedTerm A 1 s = ∫ r in (0 : ℝ)..s, A r := by
    intro s
    simp [QuantumDynamics.dysonOrderedTerm]
  have hFirstCont := QuantumDynamics.continuous_dysonOrderedTerm A hCont 1
  have hSecond : ∀ t : ℝ,
      QuantumDynamics.dysonOrderedTerm A 2 t (f, false, true) (i, true, false) =
        ∑ r, V (f, false, true) r * V r (i, true, false) *
          resonanceKernel (E r - E (i, true, false)) t := by
    intro t
    change (∫ s in (0 : ℝ)..t, A s * QuantumDynamics.dysonOrderedTerm A 1 s)
      (f, false, true) (i, true, false) = _
    rw [resonanceEntry_intervalIntegral (fun s => A s * QuantumDynamics.dysonOrderedTerm A 1 s)
      (hCont.mul hFirstCont)]
    simp_rw [Matrix.mul_apply]
    have hInt : ∀ r ∈ (Finset.univ : Finset (KHState ι)), IntervalIntegrable
        (fun s => A s (f, false, true) r * QuantumDynamics.dysonOrderedTerm A 1 s r
          (i, true, false)) MeasureTheory.volume 0 t := fun r _ =>
      (Continuous.mul (hCont.matrix_elem (f, false, true) r)
        (hFirstCont.matrix_elem r (i, true, false))).intervalIntegrable 0 t
    rw [intervalIntegral.integral_finsetSum hInt]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [hFirst, resonanceEntry_intervalIntegral _ hCont, hEntry]
    exact resonancePair _ _ _ _ t (by rw [hShell]; ring)
  let c : KHState ι → ℂ := fun r => if E r - E (i, true, false) = 0 then -(1 / 2 : ℂ) else 0
  have hTerm : ∀ r, Tendsto (fun t : ℝ => V (f, false, true) r * V r (i, true, false) *
      resonanceKernel (E r - E (i, true, false)) t / (t : ℂ) ^ 2) atTop
      (𝓝 (V (f, false, true) r * V r (i, true, false) * c r)) := by
    intro r
    simp_rw [mul_div_assoc]
    exact (resonanceKernel_div_sq _).const_mul _
  have hSum := tendsto_finsetSum Finset.univ fun r _ => hTerm r
  have hFun : (fun t : ℝ => QuantumDynamics.dysonOrderedTerm A 2 t (f, false, true)
      (i, true, false) / (t : ℂ) ^ 2) = fun t : ℝ => ∑ r, V (f, false, true) r *
        V r (i, true, false) * resonanceKernel (E r - E (i, true, false)) t / (t : ℂ) ^ 2 := by
    funext t
    rw [hSecond, Finset.sum_div]
  have hValue : ∑ r, V (f, false, true) r * V r (i, true, false) * c r =
      -(1 / 2) * khResonantWeight e D D' i f ω ω' := by
    have hPaths : ∀ (n : ι) (d : KHState ι → ℂ),
        (∑ q : Bool × Bool, V (f, false, true) (n, q) * V (n, q) (i, true, false) * d (n, q)) =
          D' f n * D n i * d (n, false, false) + D f n * D' n i * d (n, true, true) := by
      intro n d
      simp [Fintype.sum_prod_type, hV, khPhotonCoupling, add_comm]
    have hAbs : ∀ n, (E (n, false, false) - E (i, true, false) = 0) ↔ e i + ω = e n := by
      intro n
      simp only [hE, khFreeEnergy, Bool.false_eq_true, if_false, if_true, add_zero]
      constructor <;> intro h <;> linarith
    have hEm : ∀ n, (E (n, true, true) - E (i, true, false) = 0) ↔ e i - ω' = e n := by
      intro n
      simp only [hE, khFreeEnergy, Bool.false_eq_true, if_false, if_true, add_zero]
      constructor <;> intro h <;> linarith
    rw [Fintype.sum_prod_type, khResonantWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hPaths n c]
    simp only [c, hAbs, hEm]
    split_ifs <;> ring
  rw [hFun, ← hValue]
  exact hSum

/-- With nonzero resonant weight the amplitude divided by `t` has no limit. -/
theorem secondOrderAmplitude_div_not_tendsto (e : ι → ℝ) (D D' : Matrix ι ι ℂ)
    (i f : ι) (ω ω' : ℝ) (hEnergy : ω' = ω + e i - e f)
    (hWeight : khResonantWeight e D D' i f ω ω' ≠ 0) :
    ¬ ∃ L : ℂ, Tendsto (fun t : ℝ =>
        QuantumDynamics.dysonOrderedTerm (khInteraction e D D' ω ω') 2 t
          (f, false, true) (i, true, false) / (t : ℂ)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hInv : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa using h
  have hProduct := hL.mul hInv
  rw [mul_zero] at hProduct
  have hSame : (fun t : ℝ => QuantumDynamics.dysonOrderedTerm (khInteraction e D D' ω ω') 2 t
      (f, false, true) (i, true, false) / (t : ℂ) * ((t⁻¹ : ℝ) : ℂ)) =
      fun t : ℝ => QuantumDynamics.dysonOrderedTerm (khInteraction e D D' ω ω') 2 t
        (f, false, true) (i, true, false) / (t : ℂ) ^ 2 := by
    funext t
    rw [Complex.ofReal_inv, ← div_eq_mul_inv, div_div, ← pow_two]
  rw [hSame] at hProduct
  have hEq := tendsto_nhds_unique hProduct
    (tendsto_secondOrderAmplitude_div_sq e D D' i f ω ω' hEnergy)
  exact mul_ne_zero (by norm_num) hWeight hEq.symm

/-- Counterexample to dropping the nonresonance condition: a two-level atom of unit gap driven at
its transition frequency. -/
theorem kramersHeisenberg_resonant_two_level :
    ¬ ∃ L : ℂ, Tendsto (fun t : ℝ =>
        QuantumDynamics.dysonOrderedTerm
          (khInteraction (![0, 1] : Fin 2 → ℝ) !![0, 1; 1, 0] !![0, 1; 1, 0] 1 1) 2 t
          ((0 : Fin 2), false, true) ((0 : Fin 2), true, false) / (t : ℂ)) atTop (𝓝 L) := by
  refine secondOrderAmplitude_div_not_tendsto _ _ _ 0 0 1 1 (by ring) ?_
  have hWeight : khResonantWeight (![0, 1] : Fin 2 → ℝ) !![0, 1; 1, 0] !![0, 1; 1, 0] 0 0 1 1 =
      1 := by
    norm_num [khResonantWeight, Fin.sum_univ_two]
  rw [hWeight]
  exact one_ne_zero

end Coelestis.AMOPhysics
