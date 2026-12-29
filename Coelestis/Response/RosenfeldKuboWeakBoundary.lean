import Coelestis.Response.RosenfeldKuboResponse
import Coelestis.AMOPhysics.FanoBandBoundary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# RS-14 · Complex detector-band boundary of the switched microscopic response

Use the actual complex quadrature trace of a finite Hamiltonian with
Hermitian dipoles. A continuous real detector weights the trace on a finite
band containing both frequencies of each transition. Assume a common
bounded secant slope at those frequencies. After the infinite-window limit,
the positive-switch response tested on the band converges to the two
phase-sensitive complex boundary values. They combine the real
pole-deleted band principal value and the signed point mass. The proof
transports the AM-52 scalar Cauchy boundary through conjugation and the
finite spectral sum. The pole-deleted limit uses the subtracted detector
and the logarithmic antiderivative of the constant contribution.

Catalogue ID RS-14. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BigOperators ComplexConjugate

namespace Coelestis.Response

open Coelestis.AMOPhysics

/-- The equal-radius pole-deleted detector integral has the AM-52 shift
with denominator c − ω. -/
theorem rosenfeld_bandShift_pole_deleted
    (a b c L : ℝ) (φ : ℝ → ℝ) (ha : a < c) (hb : c < b)
    (hφ : Continuous φ) (hL : 0 ≤ L)
    (hSecant : ∀ ω ∈ Icc a b, |φ ω - φ c| ≤ L * |c - ω|) :
    Tendsto (fun ε : ℝ =>
      (∫ ω in a..c - ε, φ ω / (c - ω)) +
        ∫ ω in c + ε..b, φ ω / (c - ω)) (𝓝[>] (0 : ℝ))
      (𝓝 (fanoBandShift a b c φ)) := by
  let rem (ω : ℝ) := (φ ω - φ c) / (c - ω)
  have hab : a ≤ b := (ha.trans hb).le
  have hRem : IntegrableOn rem (Icc a b) := by
    apply (integrableOn_const (C := L) measure_Icc_lt_top.ne).mono'
    · exact ((hφ.sub continuous_const).measurable.div
        (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc :
        MeasurableSet (Icc a b))] with ω hω
      by_cases heq : ω = c
      · subst ω
        simpa [rem] using hL
      · rw [Real.norm_eq_abs, show rem ω = (φ ω - φ c) / (c - ω) from rfl, abs_div,
          div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm heq)))]
        exact hSecant ω hω
  have hFull : IntegrableOn rem (uIcc a b) := by simpa only [uIcc_of_le hab] using hRem
  have hc : c ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨ha.le, hb.le⟩
  have hcN : uIcc a b ∈ 𝓝 c := by rw [uIcc_of_le hab]; exact Icc_mem_nhds ha hb
  have hLeft := ((intervalIntegral.continuousOn_primitive_interval hFull) c hc).continuousAt hcN
  have hRight := ((intervalIntegral.continuousOn_primitive_interval_left hFull) c hc).continuousAt hcN
  have hMinus : Tendsto (fun ε : ℝ => c - ε) (𝓝[>] 0) (𝓝 c) := by
    have hContinuous : Continuous (fun ε : ℝ => c - ε) := by fun_prop
    simpa only [sub_zero] using (hContinuous.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hPlus : Tendsto (fun ε : ℝ => c + ε) (𝓝[>] 0) (𝓝 c) := by
    have hContinuous : Continuous (fun ε : ℝ => c + ε) := by fun_prop
    simpa only [add_zero] using (hContinuous.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hLim := (hLeft.tendsto.comp hMinus).add (hRight.tendsto.comp hPlus)
  have hac : IntervalIntegrable rem volume a c := hFull.intervalIntegrable.mono_set
    (by rw [uIcc_of_le ha.le, uIcc_of_le hab]; exact Icc_subset_Icc_right hb.le)
  have hcb : IntervalIntegrable rem volume c b := hFull.intervalIntegrable.mono_set
    (by rw [uIcc_of_le hb.le, uIcc_of_le hab]; exact Icc_subset_Icc_left ha.le)
  rw [intervalIntegral.integral_add_adjacent_intervals hac hcb] at hLim
  have hBase := (tendsto_const_nhds (x := fanoFlatShift a b (φ c) c)
    (f := 𝓝[>] (0 : ℝ))).add hLim
  change Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (fanoBandShift a b c φ)) at hBase
  refine hBase.congr' ?_
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < min (c - a) (b - c) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)))
  filter_upwards [self_mem_nhdsWithin, hSmall] with ε hε hsmall
  change 0 < ε at hε
  have hCutL : a ≤ c - ε := by linarith [lt_min_iff.mp hsmall |>.1]
  have hCutR : c + ε ≤ b := by linarith [lt_min_iff.mp hsmall |>.2]
  have hSplit (u v : ℝ) (hSubset : uIcc u v ⊆ uIcc a b)
      (hAvoid : c ∉ uIcc u v) :
      (∫ ω in u..v, φ ω / (c - ω)) = (∫ ω in u..v, rem ω) +
        φ c * ∫ ω in u..v, (c - ω)⁻¹ := by
    have hConst : ContinuousOn (fun ω : ℝ => (c - ω)⁻¹) (uIcc u v) :=
      (continuous_const.sub continuous_id).continuousOn.inv₀ (fun ω hω hZero =>
        hAvoid ((sub_eq_zero.mp hZero).symm ▸ hω))
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hFull.intervalIntegrable.mono_set hSubset)
        ((hConst.const_mul (φ c)).intervalIntegrable)]
    apply intervalIntegral.integral_congr
    intro ω _
    dsimp [rem]
    simp only [div_eq_mul_inv]
    ring
  have hSubL : uIcc a (c - ε) ⊆ uIcc a b := by
    rw [uIcc_of_le hCutL, uIcc_of_le hab]
    exact Icc_subset_Icc_right (by linarith)
  have hSubR : uIcc (c + ε) b ⊆ uIcc a b := by
    rw [uIcc_of_le hCutR, uIcc_of_le hab]
    exact Icc_subset_Icc_left (by linarith)
  have hAvoidL : c ∉ uIcc a (c - ε) := by
    rw [uIcc_of_le hCutL]
    exact fun hc' => (not_le_of_gt (by linarith : c - ε < c)) hc'.2
  have hAvoidR : c ∉ uIcc (c + ε) b := by
    rw [uIcc_of_le hCutR]
    exact fun hc' => (not_le_of_gt (by linarith : c < c + ε)) hc'.1
  have hLogL :
      (∫ ω in a..c - ε, (c - ω)⁻¹) = Real.log (c - a) - Real.log ε := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x⁻¹)]
    have hEnd : c - (c - ε) = ε := by ring
    rw [hEnd, integral_inv_of_pos hε (sub_pos.mpr ha),
      Real.log_div (sub_pos.mpr ha).ne' hε.ne']
  have hLogR :
      (∫ ω in c + ε..b, (c - ω)⁻¹) = Real.log ε - Real.log (b - c) := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x⁻¹)]
    have hEnd : c - (c + ε) = -ε := by ring
    rw [hEnd, integral_inv_of_neg (sub_neg.mpr hb) (neg_neg_of_pos hε),
      Real.log_div (neg_ne_zero.mpr hε.ne') (sub_neg.mpr hb).ne,
      Real.log_neg_eq_log, ← neg_sub b c, Real.log_neg_eq_log]
  change fanoFlatShift a b (φ c) c +
      ((∫ ω in a..c - ε, rem ω) + ∫ ω in c + ε..b, rem ω) = _
  rw [hSplit a (c - ε) hSubL hAvoidL, hSplit (c + ε) b hSubR hAvoidR, hLogL, hLogR,
    fanoFlatShift]
  ring

private noncomputable def lowerBandKernel (φ : ℝ → ℝ) (c η ω : ℝ) : ℂ :=
  (φ ω : ℂ) / Complex.mk (c - ω) (-η)

private theorem lowerBandKernel_continuous (φ : ℝ → ℝ) (hφ : Continuous φ)
    (c η : ℝ) (hη : 0 < η) : Continuous (lowerBandKernel φ c η) := by
  unfold lowerBandKernel
  refine (Complex.continuous_ofReal.comp hφ).div ?_ ?_
  · have hEq :
        (fun ω : ℝ => Complex.mk (c - ω) (-η)) =
          (fun ω : ℝ => (c : ℂ) - ω - (η : ℂ) * Complex.I) := by
      funext ω
      apply Complex.ext <;> simp
    rw [hEq]
    fun_prop
  · intro ω hZero
    have hIm := congrArg Complex.im hZero
    change -η = 0 at hIm
    exact hη.ne' (neg_eq_zero.mp hIm)

private theorem lower_band_boundary
    (a b c L : ℝ) (φ : ℝ → ℝ) (ha : a < c) (hb : c < b)
    (hφ : Continuous φ) (hL : 0 ≤ L)
    (hSecant : ∀ ω ∈ Icc a b, |φ ω - φ c| ≤ L * |c - ω|) :
    Tendsto (fun η => ∫ ω in a..b, lowerBandKernel φ c η ω) (𝓝[>] (0 : ℝ))
      (𝓝 ((fanoBandShift a b c φ : ℂ) + (Real.pi * φ c : ℝ) * Complex.I)) := by
  let upper (η ω : ℝ) := (φ ω : ℂ) / ((c : ℂ) + (η : ℂ) * Complex.I - ω)
  have hUpper (η ω : ℝ) :
      (c : ℂ) + (η : ℂ) * Complex.I - ω = Complex.mk (c - ω) η := by
    apply Complex.ext <;> simp
  have hConjugate (η ω : ℝ) : conj (upper η ω) = lowerBandKernel φ c η ω := by
    dsimp only [upper, lowerBandKernel]
    rw [hUpper, map_div₀, Complex.conj_ofReal]
    congr 1
  have hUpperContinuous (η : ℝ) (hη : 0 < η) : Continuous (upper η) :=
    (Complex.continuous_ofReal.comp hφ).div (by fun_prop)
      (fun ω hZero => by
        rw [hUpper] at hZero
        exact hη.ne' (congrArg Complex.im hZero))
  have hLimit := fano_band_boundary a b c L φ ha hb hφ hL hSecant
  have hConjLimit := (Complex.conjCLE.continuous.tendsto _).comp hLimit
  change Tendsto (fun η => conj (∫ ω in a..b, upper η ω)) (𝓝[>] (0 : ℝ))
    (𝓝 (conj ((fanoBandShift a b c φ : ℂ) - (Real.pi * φ c : ℝ) * Complex.I)))
    at hConjLimit
  rw [map_sub, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, sub_neg_eq_add] at hConjLimit
  refine hConjLimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  change 0 < η at hη
  calc
    conj (∫ ω in a..b, upper η ω) = ∫ ω in a..b, conj (upper η ω) :=
      (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        ((hUpperContinuous η hη).intervalIntegrable a b)).symm
    _ = ∫ ω in a..b, lowerBandKernel φ c η ω := by simp_rw [hConjugate]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive-switch limit of the actual complex long-window trace,
integrated against a real detector on the band. Both transition frequencies
use the principal value with denominator c − ω. -/
theorem rosenfeld_switched_trace_band_boundary
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (hμ : ∀ j, (μ j).IsHermitian) (hm : ∀ j, (m j).IsHermitian)
    (a b L : ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) (hL : 0 ≤ L)
    (hPoles : ∀ n ≠ g, e n - e g ∈ Ioo a b ∧ -(e n - e g) ∈ Ioo a b)
    (hSecant : ∀ n ≠ g, ∀ ω ∈ Icc a b,
      |φ ω - φ (e n - e g)| ≤ L * |e n - e g - ω| ∧
        |φ ω - φ (-(e n - e g))| ≤ L * |-(e n - e g) - ω|) :
    (∀ η > 0, ∀ ω : ℝ,
      Tendsto (rosenfeldSwitchedTrace e μ m g η ω) atTop
        (𝓝 (rosenfeldDampedTrace e μ m g η ω))) ∧
    Tendsto (fun η => ∫ ω in a..b, (φ ω : ℂ) * rosenfeldDampedTrace e μ m g η ω)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ n ∈ Finset.univ.erase g,
        let q : ℂ := ∑ j, μ j g n * m j n g
        let d := e n - e g
        q * ((fanoBandShift a b d φ : ℂ) + (Real.pi * φ d : ℝ) * Complex.I) -
          conj q * ((fanoBandShift a b (-d) φ : ℂ) + (Real.pi * φ (-d) : ℝ) * Complex.I))) := by
  refine ⟨fun η hη ω => rosenfeld_switchedTrace_tendsto_atTop e μ m g η ω hη, ?_⟩
  let q (n : ι) : ℂ := ∑ j, μ j g n * m j n g
  let d (n : ι) : ℝ := e n - e g
  let R (n : ι) (η ω : ℝ) :=
    q n * lowerBandKernel φ (d n) η ω - conj (q n) * lowerBandKernel φ (-(d n)) η ω
  have hIntegrable (n : ι) (η : ℝ) (hη : 0 < η) : IntervalIntegrable (R n η) volume a b :=
    (((lowerBandKernel_continuous φ hφ (d n) η hη).const_mul (q n)).sub
      ((lowerBandKernel_continuous φ hφ (-(d n)) η hη).const_mul (conj (q n)))).intervalIntegrable a b
  have hWeighted (η ω : ℝ) :
      (φ ω : ℂ) * rosenfeldDampedTrace e μ m g η ω =
        ∑ n ∈ Finset.univ.erase g, R n η ω := by
    rw [rosenfeldDampedTrace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have hConj : (∑ j, μ j n g * m j g n) = conj (q n) := by
      unfold q
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul]
      exact congrArg₂ (· * ·) ((hμ j).apply n g).symm ((hm j).apply g n).symm
    have hDen : Complex.mk (d n + ω) η = -Complex.mk (-d n - ω) (-η) := by
      apply Complex.ext
      · change d n + ω = -(-d n - ω)
        ring
      · change η = - -η
        simp
    change (φ ω : ℂ) *
        (q n / Complex.mk (d n - ω) (-η) + _ / Complex.mk (d n + ω) η) = R n η ω
    rw [hConj, hDen, div_neg]
    dsimp only [R, lowerBandKernel]
    simp only [div_eq_mul_inv]
    ring
  have hMode (n : ι) (hn : n ∈ Finset.univ.erase g) :
      Tendsto (fun η => ∫ ω in a..b, R n η ω) (𝓝[>] (0 : ℝ))
        (𝓝 (q n * ((fanoBandShift a b (d n) φ : ℂ) + (Real.pi * φ (d n) : ℝ) * Complex.I) -
          conj (q n) *
            ((fanoBandShift a b (-(d n)) φ : ℂ) + (Real.pi * φ (-(d n)) : ℝ) * Complex.I))) := by
    have hn' := (Finset.mem_erase.mp hn).1
    have hd := hPoles n hn'
    have hPos := lower_band_boundary a b (d n) L φ hd.1.1 hd.1.2 hφ hL
      (fun ω hω => (hSecant n hn' ω hω).1)
    have hNeg := lower_band_boundary a b (-(d n)) L φ hd.2.1 hd.2.2 hφ hL
      (fun ω hω => (hSecant n hn' ω hω).2)
    refine ((hPos.const_mul (q n)).sub (hNeg.const_mul (conj (q n)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    change 0 < η at hη
    dsimp only [R]
    rw [intervalIntegral.integral_sub
      (((lowerBandKernel_continuous φ hφ (d n) η hη).const_mul (q n)).intervalIntegrable a b)
      (((lowerBandKernel_continuous φ hφ (-(d n)) η hη).const_mul (conj (q n))).intervalIntegrable a b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine (tendsto_finsetSum (Finset.univ.erase g) hMode).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  change 0 < η at hη
  simp_rw [hWeighted]
  rw [intervalIntegral.integral_finsetSum (fun n _ => hIntegrable n η hη)]

end Coelestis.Response
