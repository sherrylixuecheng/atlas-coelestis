import Coelestis.SolidElectronic.WannierStripOverlap
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib

/-!
# BS-15 · Normalization of a varying analytic Bloch section

For a periodic vector holomorphic near the real momentum circle and
nonzero there, complex conjugation at reflected momentum gives a
holomorphic extension of its real-axis squared norm. Compactness gives
a uniform strip in the right half-plane of that extension. Its principal
square root then normalizes the section on the real axis. This works
with a varying projected seed, including when no fixed orbital suffices.
The approximate analytic seed and the higher-dimensional Chern
classification are outside this line-section result.
-/

set_option autoImplicit false
open Complex
open scoped BigOperators ComplexConjugate Matrix

namespace Coelestis.SolidElectronic

noncomputable def wannierReflectedNormSq {ι : Type*} [Fintype ι]
    (v : ℂ → ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, conj (v (conj z) i) * v z i

noncomputable def wannierSectionNormalized {ι : Type*} [Fintype ι]
    (v : ℂ → ι → ℂ) (z : ℂ) (i : ι) : ℂ :=
  v z i / Complex.sqrt (wannierReflectedNormSq v z)

theorem wannier_normalized_section_strip {ι : Type*} [Fintype ι]
    (v : ℂ → ι → ℂ) (T b : ℝ) (hT : 0 < T) (hb : 0 < b)
    (hCont : ∀ i, Continuous (fun z => v z i))
    (hPer : Function.Periodic v (T : ℂ))
    (hHol : ∀ i z, |z.im| < b → DifferentiableAt ℂ (fun w => v w i) z)
    (hNonzero : ∀ x : ℝ, ∃ i, v x i ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧
      Function.Periodic (wannierSectionNormalized v) (T : ℂ) ∧
      (∀ i, DifferentiableOn ℂ (fun z => wannierSectionNormalized v z i)
        {z : ℂ | |z.im| ≤ a}) ∧
      ∀ x : ℝ, ∑ i, ‖wannierSectionNormalized v x i‖ ^ 2 = 1 := by
  have hcontinuous : Continuous (wannierReflectedNormSq v) := by
    unfold wannierReflectedNormSq
    exact continuous_finsetSum _ fun i _ =>
      (continuous_conj.comp ((hCont i).comp continuous_conj)).mul (hCont i)
  have hperiodic : Function.Periodic (wannierReflectedNormSq v) (T : ℂ) := by
    intro z
    simp only [wannierReflectedNormSq, map_add, Complex.conj_ofReal, hPer (conj z), hPer z]
  have hreal (x : ℝ) :
      wannierReflectedNormSq v x = ((∑ i, ‖v x i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [wannierReflectedNormSq, Complex.conj_ofReal, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  have hpos (x : ℝ) : 0 < ∑ i, ‖v x i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := hNonzero x
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖v x j‖) (Finset.mem_univ i))
  obtain ⟨a₀, δ, ha₀, hδ, hStrip⟩ := wannier_overlap_uniform_strip
    (wannierReflectedNormSq v) T hT hcontinuous hperiodic
    (fun x => by rw [hreal, Complex.ofReal_re]; exact hpos x)
  let a := min a₀ (b / 2)
  have ha : 0 < a := lt_min ha₀ (half_pos hb)
  have hab : a < b := (min_le_right _ _).trans_lt (by linarith)
  have hHolNorm (z : ℂ) (hz : |z.im| ≤ a) :
      DifferentiableAt ℂ (wannierReflectedNormSq v) z := by
    unfold wannierReflectedNormSq
    apply DifferentiableAt.fun_sum
    intro i _
    have hzc : |(conj z).im| < b := by simpa using hz.trans_lt hab
    have href : DifferentiableAt ℂ (fun w => conj (v (conj w) i)) z := by
      simpa [Function.comp_def] using (hHol i (conj z) hzc).conj_conj
    exact href.mul (hHol i z (hz.trans_lt hab))
  refine ⟨a, ha, hab, ?_, ?_, ?_⟩
  · intro z
    funext i
    simp only [wannierSectionNormalized, hPer z, hperiodic z]
  · intro i z hz
    have hp : 0 < (wannierReflectedNormSq v z).re :=
      hδ.trans_le (hStrip z (hz.trans (min_le_left _ _)))
    have hSqrt := (Complex.differentiableAt_sqrt (mem_slitPlane_iff.mpr (Or.inl hp))).comp z
      (hHolNorm z hz)
    have hNe : Complex.sqrt (wannierReflectedNormSq v z) ≠ 0 := by
      rw [Complex.sqrt]
      exact Complex.cpow_ne_zero_iff.mpr
        (Or.inl (norm_pos_iff.mp (hp.trans_le (Complex.re_le_norm _))))
    exact ((hHol i z (hz.trans_lt hab)).div hSqrt hNe).differentiableWithinAt
  · intro x
    have hn :
        ‖Complex.sqrt (wannierReflectedNormSq v x)‖ = Real.sqrt (∑ i, ‖v x i‖ ^ 2) := by
      rw [Complex.sqrt, Real.sqrt_eq_rpow]
      have hpow := Complex.norm_cpow_inv_nat (wannierReflectedNormSq v x) 2
      simp only [Nat.cast_ofNat] at hpow
      rw [hpow, hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos x), one_div]
    simp_rw [wannierSectionNormalized, norm_div, div_pow]
    rw [← Finset.sum_div, hn, Real.sq_sqrt (hpos x).le, div_self (hpos x).ne']

theorem wannier_normalized_section_in_range {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℂ) (v : ℂ → ι → ℂ) (z : ℂ) (hfix : P *ᵥ v z = v z) :
    P *ᵥ wannierSectionNormalized v z = wannierSectionNormalized v z := by
  funext i
  have h := congrFun hfix i
  simp only [Matrix.mulVec, dotProduct] at h
  simp only [wannierSectionNormalized, Matrix.mulVec, dotProduct, ← mul_div_assoc,
    ← Finset.sum_div, h]

end Coelestis.SolidElectronic
