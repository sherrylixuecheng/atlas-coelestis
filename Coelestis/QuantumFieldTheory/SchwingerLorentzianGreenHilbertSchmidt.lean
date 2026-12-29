import Coelestis.QuantumFieldTheory.SchwingerLorentzianBoundaryGreen
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Ops
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Hilbert–Schmidt realization of the finite-time Dirac Green kernel

A bounded measurable scalar kernel on a finite measure space acts
on actual L² classes. Pairing a source with the conjugate kernel row
identifies its integral, and finite Bessel bounds on the rows prove
Hilbert–Schmidt membership. The spinor kernel is encoded on time
times the two-component counting space.

Gesztesy and Makarov, arXiv:math/0312267, use the semi-separable
Hilbert–Schmidt kernels underlying modified Fredholm determinants.
This file establishes the operator-ideal input. It does not invoke
a global modified determinant or an integrated variational identity.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set Asymptotics
open scoped BigOperators InnerProductSpace Matrix Topology Interval

namespace Coelestis.QuantumFieldTheory

/-- Restricted Lebesgue time measure times the two-component counting
measure. Endpoints carry zero Lebesgue mass. -/
noncomputable def schwingerDiracTimeMeasure (T : ℝ) : Measure (ℝ × Fin 2) :=
  (volume.restrict (Set.Ioc 0 T)).prod Measure.count

/-- The two homogeneous columns in the Dirac Green solution. -/
def schwingerDiracGreenFrame (u v : ℝ → ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(u t), -star (v t); (v t), star (u t)]

/-- Coordinates of a source in the evolving Dirac frame. -/
def schwingerDiracGreenFrameAdjoint (u v : ℝ → ℂ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star (u s), star (v s); -v s, u s]

/-- The mixed Green kernel: the forward Cauchy response minus the
homogeneous correction that sets the outgoing boundary value to zero. -/
noncomputable def schwingerDiracMixedKernel
    (u v : ℝ → ℂ) (α β : ℂ) (t s : ℝ) (i j : Fin 2) : ℂ :=
  (if s ≤ t then (schwingerDiracGreenFrame u v t * schwingerDiracGreenFrameAdjoint u v s) i j
    else 0) -
    schwingerDiracGreenFrame u v t i 0 *
      ((α * schwingerDiracGreenFrameAdjoint u v s 0 j +
        β * schwingerDiracGreenFrameAdjoint u v s 1 j) / α)

/-- The mixed Green kernel followed by pointwise bulk multiplication,
written on the scalar time-component product space. -/
noncomputable def schwingerDiracMixedPerturbationKernel
    (u v : ℝ → ℂ) (α β : ℂ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (z : (ℝ × Fin 2) × (ℝ × Fin 2)) : ℂ :=
  ∑ j : Fin 2, schwingerDiracMixedKernel u v α β z.1.1 z.2.1 z.1.2 j * Q z.2.1 j z.2.2

private theorem schwinger_lp_two_norm_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  calc
    ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
    _ = ∫ x, ⟪f x, f x⟫_ℂ ∂μ := L2.inner_def f f
    _ = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change ⟪f x, f x⟫_ℂ = (↑(‖f x‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.ofReal_pow]
        exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)
    _ = _ := integral_complex_ofReal

/-- A bounded measurable kernel on a finite measure space determines a
bounded Hilbert–Schmidt map of genuine L² equivalence classes. -/
theorem schwinger_bounded_kernel_hilbert_schmidt_norm
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : X × X → ℂ) (hK : Measurable K) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x y, ‖K (x, y)‖ ≤ C) :
    ∃ (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : A.IsHilbertSchmidt),
      (∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * f y ∂μ) ∧
      hA.normSq ≤ C ^ 2 * (μ.real Set.univ) ^ 2 ∧
      ‖A‖ ≤ C * μ.real Set.univ := by
  classical
  let H := Lp ℂ 2 μ
  let V := μ.real Set.univ
  let D := Real.sqrt (C ^ 2 * V)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hDsq : D ^ 2 = C ^ 2 * V := Real.sq_sqrt (by positivity)
  have sqIntegral (f : H) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ :=
    schwinger_lp_two_norm_sq μ f
  have sqIntegrable (f : H) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hRowMeas (x : X) : Measurable (fun y => star (K (x, y))) :=
    Complex.continuous_conj.measurable.comp (hK.comp (measurable_prodMk_left (x := x)))
  let rowMeasure (x : X) : MemLp (fun y => star (K (x, y))) 2 μ :=
    MemLp.of_bound (hRowMeas x).aestronglyMeasurable C
      (Eventually.of_forall fun y => by simpa only [norm_star] using hBound x y)
  let row (x : X) : H := (rowMeasure x).toLp _
  have hRow (x : X) : ‖row x‖ ≤ D := by
    have hSq : ‖row x‖ ^ 2 ≤ D ^ 2 := by
      rw [sqIntegral, hDsq]
      calc
        _ ≤ ∫ _ : X, C ^ 2 ∂μ := by
          apply integral_mono_ae (sqIntegrable (row x)) (integrable_const _)
          filter_upwards [(rowMeasure x).coeFn_toLp] with y hy
          rw [hy, norm_star]
          exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (hBound x y)
        _ = C ^ 2 * V := by rw [integral_const, smul_eq_mul, mul_comm]
    exact (sq_le_sq₀ (norm_nonneg _) hD).mp hSq
  let out (f : H) (x : X) := ⟪row x, f⟫_ℂ
  have hOut (f : H) (x : X) : out f x = ∫ y, K (x, y) * f y ∂μ := by
    rw [show out f x = ⟪row x, f⟫_ℂ from rfl, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(rowMeasure x).coeFn_toLp] with y hy
    rw [RCLike.inner_apply', hy]
    simp [Complex.star_def]
  have hMeas (f : H) : AEStronglyMeasurable (out f) μ := by
    let hf := Lp.aestronglyMeasurable f
    let g := hf.mk f
    have hg : Measurable g := hf.stronglyMeasurable_mk.measurable
    have hKg : Measurable (fun z : X × X => K z * g z.2) :=
      hK.mul (hg.comp measurable_snd)
    have hInt : StronglyMeasurable (fun x => ∫ y, K (x, y) * g y ∂μ) :=
      hKg.stronglyMeasurable.integral_prod_right' (ν := μ)
    apply hInt.aestronglyMeasurable.congr
    exact Eventually.of_forall fun x => by
      rw [hOut]
      exact integral_congr_ae (hf.ae_eq_mk.symm.mono fun y hy => by simp only [g, hy])
  have hOutBound (f : H) (x : X) : ‖out f x‖ ≤ D * ‖f‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hRow x) (norm_nonneg f))
  let outLp (f : H) : MemLp (out f) 2 μ :=
    MemLp.of_bound (hMeas f) (D * ‖f‖) (Eventually.of_forall (hOutBound f))
  let A₀ : H →ₗ[ℂ] H :=
    { toFun := fun f => (outLp f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(outLp (f + g)).coeFn_toLp, (outLp f).coeFn_toLp,
          (outLp g).coeFn_toLp, Lp.coeFn_add ((outLp f).toLp _) ((outLp g).toLp _)]
          with x hfg hf hg hadd
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        exact inner_add_right _ _ _
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(outLp (c • f)).coeFn_toLp, (outLp f).coeFn_toLp,
          Lp.coeFn_smul c ((outLp f).toLp _)] with x hcf hf hsmul
        simp only [RingHom.id_apply]
        rw [hcf, hsmul, Pi.smul_apply, hf]
        exact inner_smul_right _ _ _ }
  have hOp (f : H) : ‖A₀ f‖ ≤ D * Real.sqrt V * ‖f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [sqIntegral]
    calc
      _ ≤ ∫ _ : X, (D * ‖f‖) ^ 2 ∂μ := by
        apply integral_mono_ae (sqIntegrable (A₀ f)) (integrable_const _)
        filter_upwards [(outLp f).coeFn_toLp] with x hx
        change ((outLp f).toLp (out f)) x = out f x at hx
        change ‖((outLp f).toLp (out f)) x‖ ^ 2 ≤ _
        rw [hx]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hOutBound f x)
      _ = (D * Real.sqrt V * ‖f‖) ^ 2 := by
        rw [integral_const, smul_eq_mul, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hV]
        ring
  let A : H →L[ℂ] H := A₀.mkContinuous (D * Real.sqrt V) hOp
  have hApply (f : H) : (A f : X → ℂ) =ᵐ[μ] out f :=
    (outLp f).coeFn_toLp
  obtain ⟨ι, basis, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  let q (i : ι) (x : X) := ‖out (basis i) x‖ ^ 2
  have hq (i : ι) : Integrable (q i) μ :=
    (sqIntegrable (A (basis i))).congr ((hApply (basis i)).mono fun x hx => by
      simp only [q, hx])
  have hqNorm (i : ι) : ‖A (basis i)‖ ^ 2 = ∫ x, q i x ∂μ := by
    rw [sqIntegral]
    exact integral_congr_ae ((hApply (basis i)).mono fun x hx => by simp only [q, hx])
  have hFinite (s : Finset ι) : (∑ i ∈ s, ‖A (basis i)‖ ^ 2) ≤ C ^ 2 * V ^ 2 := by
    simp_rw [hqNorm]
    rw [← integral_finsetSum s (fun i _ => hq i)]
    calc
      _ ≤ ∫ _ : X, D ^ 2 ∂μ := by
        apply integral_mono (integrable_finsetSum s fun i _ => hq i)
          (integrable_const _)
        intro x
        have hTerms : ∀ i : ι, q i x = ‖⟪basis i, row x⟫_ℂ‖ ^ 2 := by
          intro i
          exact congrArg (fun r : ℝ => r ^ 2) (norm_inner_symm (row x) (basis i))
        simp_rw [hTerms]
        have hp := basis.hasSum_norm_inner_sq (row x)
        exact ((hp.summable.sum_le_tsum s (fun i _ => sq_nonneg _)).trans_eq hp.tsum_eq).trans
          ((sq_le_sq₀ (norm_nonneg _) hD).mpr (hRow x))
      _ = C ^ 2 * V ^ 2 := by rw [integral_const, smul_eq_mul, hDsq]; ring
  have hS : Summable (fun i => ‖A (basis i)‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hFinite
  have hA : A.IsHilbertSchmidt := ⟨ι, basis, hS⟩
  refine ⟨A, hA, fun f => (hApply f).trans (Eventually.of_forall (hOut f)), ?_, ?_⟩
  · rw [← (hA.hasSum_norm_sq_apply basis).tsum_eq]
    exact hS.tsum_le_of_sum_le hFinite
  · have hDC : D = C * Real.sqrt V := by
      dsimp only [D]
      rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
    calc
      ‖A‖ ≤ D * Real.sqrt V := LinearMap.mkContinuous_norm_le A₀ (by positivity) hOp
      _ = C * V := by rw [hDC, mul_assoc, ← pow_two, Real.sq_sqrt hV]

/-- A bounded measurable kernel on a finite measure space determines a
bounded Hilbert–Schmidt map of genuine L² equivalence classes. -/
theorem schwinger_bounded_kernel_hilbert_schmidt
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : X × X → ℂ) (hK : Measurable K) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x y, ‖K (x, y)‖ ≤ C) :
    ∃ (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : A.IsHilbertSchmidt),
      (∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * f y ∂μ) ∧
      hA.normSq ≤ C ^ 2 * (μ.real Set.univ) ^ 2 := by
  obtain ⟨A, hA, hRep, hHS, _⟩ := schwinger_bounded_kernel_hilbert_schmidt_norm μ K hK C hC hBound
  exact ⟨A, hA, hRep, hHS⟩

set_option maxHeartbeats 400000 in
/-- The fixed-row Green kernel composed with a bounded bulk
multiplier is measurable and has a uniform scalar component bound. -/
theorem schwinger_fixed_row_green_kernel_bound
    (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (α β : ℂ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hQ : ∀ i j, Measurable (fun s => Q s i j))
    (B : ℝ) (hB : 0 ≤ B) (hQB : ∀ s i j, ‖Q s i j‖ ≤ B) :
    let K := schwingerDiracMixedPerturbationKernel u v α β Q
    Measurable K ∧ ∀ x y, ‖K (x, y)‖ ≤ 2 * (2 + (‖α‖ + ‖β‖) / ‖α‖) * B := by
  classical
  dsimp only
  let U := schwingerDiracGreenFrame u v
  let W := schwingerDiracGreenFrameAdjoint u v
  let G := schwingerDiracMixedKernel u v α β
  let K := schwingerDiracMixedPerturbationKernel u v α β Q
  let C := 2 + (‖α‖ + ‖β‖) / ‖α‖
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hu₁ (t : ℝ) : ‖u t‖ ≤ 1 := by
    have h := hNorm t
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    nlinarith [sq_nonneg ‖v t‖, norm_nonneg (u t)]
  have hv₁ (t : ℝ) : ‖v t‖ ≤ 1 := by
    have h := hNorm t
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    nlinarith [sq_nonneg ‖u t‖, norm_nonneg (v t)]
  have hU (t : ℝ) (i j : Fin 2) : ‖U t i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;>
      simp [U, schwingerDiracGreenFrame, norm_star, hu₁ t, hv₁ t]
  have hW (s : ℝ) (i j : Fin 2) : ‖W s i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;>
      simp [W, schwingerDiracGreenFrameAdjoint, norm_star, hu₁ s, hv₁ s]
  have hEntryU (i j : Fin 2) : Continuous fun t => U t i j := by
    fin_cases i <;> fin_cases j
    · exact hu
    · exact hv.star.neg
    · exact hv
    · exact hu.star
  have hEntryW (i j : Fin 2) : Continuous fun s => W s i j := by
    fin_cases i <;> fin_cases j
    · exact hu.star
    · exact hv.star
    · exact hv.neg
    · exact hu
  have hGMeas (i j : Fin 2) : Measurable (fun z : ℝ × ℝ => G z.1 z.2 i j) := by
    have hBulk : Measurable (fun z : ℝ × ℝ => (U z.1 * W z.2) i j) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact (((hEntryU i 0).measurable.comp measurable_fst).mul
        ((hEntryW 0 j).measurable.comp measurable_snd)).add
        (((hEntryU i 1).measurable.comp measurable_fst).mul
          ((hEntryW 1 j).measurable.comp measurable_snd))
    have hRow : Measurable fun s => α * W s 0 j + β * W s 1 j :=
      (measurable_const.mul (hEntryW 0 j).measurable).add
        (measurable_const.mul (hEntryW 1 j).measurable)
    exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst) hBulk measurable_const).sub
      (((hEntryU i 0).measurable.comp measurable_fst).mul
        ((hRow.comp measurable_snd).div measurable_const))
  have hGBound (t s : ℝ) (i j : Fin 2) : ‖G t s i j‖ ≤ C := by
    have hBulk : ‖(U t * W s) i j‖ ≤ 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      calc
        _ ≤ (1 : ℝ) * 1 + 1 * 1 := add_le_add
          (mul_le_mul (hU t i 0) (hW s 0 j) (norm_nonneg _) zero_le_one)
          (mul_le_mul (hU t i 1) (hW s 1 j) (norm_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    have hCut : ‖(if s ≤ t then (U t * W s) i j else 0)‖ ≤ 2 := by
      by_cases h : s ≤ t <;> simp [h, hBulk]
    have hNumerator : ‖α * W s 0 j + β * W s 1 j‖ ≤ ‖α‖ + ‖β‖ := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      exact add_le_add (mul_le_of_le_one_right (norm_nonneg α) (hW s 0 j))
        (mul_le_of_le_one_right (norm_nonneg β) (hW s 1 j))
    have hCorrection :
        ‖U t i 0 * ((α * W s 0 j + β * W s 1 j) / α)‖ ≤ (‖α‖ + ‖β‖) / ‖α‖ := by
      rw [norm_mul, norm_div]
      refine (mul_le_mul_of_nonneg_right (hU t i 0) (by positivity)).trans ?_
      rw [one_mul]
      exact div_le_div_of_nonneg_right hNumerator (norm_nonneg α)
    exact (norm_sub_le _ _).trans (add_le_add hCut hCorrection)
  have hK : Measurable K := by
    let K' (z : (ℝ × ℝ) × (Fin 2 × Fin 2)) :=
      ∑ j : Fin 2, G z.1.1 z.1.2 z.2.1 j * Q z.1.2 j z.2.2
    have hK' : Measurable K' := by
      apply measurable_from_prod_countable_left
      intro i
      simp only [K', Fin.sum_univ_two]
      exact ((hGMeas i.1 0).mul ((hQ 0 i.2).comp measurable_snd)).add
        ((hGMeas i.1 1).mul ((hQ 1 i.2).comp measurable_snd))
    have hMap : Measurable (fun z : (ℝ × Fin 2) × (ℝ × Fin 2) =>
        ((z.1.1, z.2.1), (z.1.2, z.2.2))) :=
      (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd)
    change Measurable (fun z : (ℝ × Fin 2) × (ℝ × Fin 2) =>
      K' ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    exact hK'.comp hMap
  have hBound (x y : ℝ × Fin 2) : ‖K (x, y)‖ ≤ 2 * C * B := by
    simp only [K, schwingerDiracMixedPerturbationKernel, Fin.sum_univ_two]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    have h := add_le_add
      (mul_le_mul (hGBound x.1 y.1 x.2 0) (hQB y.1 0 y.2) (norm_nonneg _) hC)
      (mul_le_mul (hGBound x.1 y.1 x.2 1) (hQB y.1 1 y.2) (norm_nonneg _) hC)
    exact h.trans_eq (by ring)
  exact ⟨hK, hBound⟩

/-- The finite-time mixed Dirac Green response followed by a bounded
bulk perturbation is realized by a genuine Hilbert–Schmidt operator on
the finite-interval spinor L² space. -/
theorem schwinger_dirac_mixed_perturbation_hilbert_schmidt
    (b k M T : ℝ) (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (hα : schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T) ≠ 0)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hQ : ∀ i j, Measurable (fun s => Q s i j))
    (B : ℝ) (hB : 0 ≤ B) (hQB : ∀ s i j, ‖Q s i j‖ ≤ B) :
    let μ := schwingerDiracTimeMeasure T
    let α := schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T)
    let β := schwingerNegativeBandAmplitude (k + b * T) M (-star (v T)) (star (u T))
    let K := schwingerDiracMixedPerturbationKernel u v α β Q
    ∃ (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : A.IsHilbertSchmidt),
      (∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * f y ∂μ) ∧
      hA.normSq ≤ (2 * (2 + (‖α‖ + ‖β‖) / ‖α‖) * B) ^ 2 * (μ.real Set.univ) ^ 2 := by

  classical
  dsimp only
  let ν := volume.restrict (Set.Ioc (0 : ℝ) T)
  letI : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let α := schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T)
  let β := schwingerNegativeBandAmplitude (k + b * T) M (-star (v T)) (star (u T))
  let K := schwingerDiracMixedPerturbationKernel u v α β Q
  let C := 2 + (‖α‖ + ‖β‖) / ‖α‖
  have hu := continuous_iff_continuousAt.mpr fun t => (hMode t).1.continuousAt
  have hv := continuous_iff_continuousAt.mpr fun t => (hMode t).2.continuousAt
  obtain ⟨hK, hBound⟩ := schwinger_fixed_row_green_kernel_bound u v hu hv hNorm α β Q hQ B hB hQB
  exact schwinger_bounded_kernel_hilbert_schmidt
    (ν.prod (Measure.count : Measure (Fin 2))) K hK (2 * C * B) (by positivity) hBound

/-- On a continuous source the time-component Green kernel gives
the previously constructed forced solution with both mixed
boundary data zero. The scalar time integration uses the same
two-component sum as counting measure on `Fin 2`. -/
theorem schwinger_dirac_mixed_kernel_recovers_green
    (b k M T : ℝ) (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hα : schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T) ≠ 0)
    (f g : C(ℝ, ℂ)) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (i : Fin 2) :
    let p := k + b * T
    let α := schwingerNegativeBandAmplitude p M (u T) (v T)
    let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
    let F := fun s : ℝ => ![f s, g s]
    let source : SchwingerDiracBoundaryData := ((f, g), (0, 0))
    let G := schwingerDiracCauchyGreen u v (schwingerDiracBoundaryPullback p M T u v source) t
    (∫ s in 0..T, ∑ j : Fin 2, schwingerDiracMixedKernel u v α β t s i j * F s j) =
      ![G.1, G.2] i := by
  classical
  dsimp only
  let p := k + b * T
  let α := schwingerNegativeBandAmplitude p M (u T) (v T)
  let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
  let U := schwingerDiracGreenFrame u v
  let A (s : ℝ) := (schwingerDiracFrameCoordinates (u s) (v s) (f s) (g s)).1
  let B (s : ℝ) := (schwingerDiracFrameCoordinates (u s) (v s) (f s) (g s)).2
  let a (s : ℝ) := ∫ q in 0..s, A q
  let c (s : ℝ) := ∫ q in 0..s, B q
  let F (s : ℝ) := U t i 0 * A s + U t i 1 * B s
  let R (s : ℝ) := U t i 0 * ((α * A s + β * B s) / α)
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hu := continuous_iff_continuousAt.mpr fun s => (hMode s).1.continuousAt
  have hv := continuous_iff_continuousAt.mpr fun s => (hMode s).2.continuousAt
  have hA : Continuous A := (hu.star.mul f.continuous).add (hv.star.mul g.continuous)
  have hB : Continuous B := (hv.neg.mul f.continuous).add (hu.mul g.continuous)
  have hFA : Continuous (fun s => U t i 0 * A s) := continuous_const.mul hA
  have hFB : Continuous (fun s => U t i 1 * B s) := continuous_const.mul hB
  have hF : Continuous F := hFA.add hFB
  have hN₁ : Continuous (fun s => α * A s) := continuous_const.mul hA
  have hN₂ : Continuous (fun s => β * B s) := continuous_const.mul hB
  have hR : Continuous R := continuous_const.mul ((hN₁.add hN₂).div_const α)
  have hPoint (s : ℝ) :
      (∑ j : Fin 2, schwingerDiracMixedKernel u v α β t s i j * ![f s, g s] j) =
        (Set.Iic t).indicator F s - R s := by
    by_cases hs : s ≤ t
    all_goals
      fin_cases i <;>
        simp [schwingerDiracMixedKernel, Matrix.mul_apply, Fin.sum_univ_two, hs,
          F, R, A, B, U, schwingerDiracGreenFrame, schwingerDiracGreenFrameAdjoint,
          schwingerDiracFrameCoordinates, Set.indicator, div_eq_mul_inv] <;> ring
  have hSmall : Set.Iic t ∩ Set.Ioc (0 : ℝ) T = Set.Ioc 0 t := by
    ext s
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
  have hFI : IntervalIntegrable ((Set.Iic t).indicator F) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (hF.intervalIntegrable 0 T)).indicator measurableSet_Iic
  have hIndicator : (∫ s in 0..T, (Set.Iic t).indicator F s) = ∫ s in 0..t, F s := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le ht.1,
      integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hSmall]
  have hIntF : (∫ s in 0..t, F s) = U t i 0 * a t + U t i 1 * c t := by
    change (∫ s in 0..t, U t i 0 * A s + U t i 1 * B s) = _
    rw [intervalIntegral.integral_add (hFA.intervalIntegrable 0 t) (hFB.intervalIntegrable 0 t)]
    exact congrArg₂ HAdd.hAdd (intervalIntegral.integral_smul (U t i 0) A)
      (intervalIntegral.integral_smul (U t i 1) B)
  have hIntR : (∫ s in 0..T, R s) = U t i 0 * ((α * a T + β * c T) / α) := by
    change (∫ s in 0..T, U t i 0 • ((α * A s + β * B s) / α)) = _
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_div,
      intervalIntegral.integral_add (hN₁.intervalIntegrable 0 T) (hN₂.intervalIntegrable 0 T)]
    have h₁ : (∫ s in 0..T, α * A s) = α * a T := intervalIntegral.integral_smul α A
    have h₂ : (∫ s in 0..T, β * B s) = β * c T := intervalIntegral.integral_smul β B
    rw [h₁, h₂] <;> rfl
  have hEqIntegral := intervalIntegral.integral_congr (μ := volume)
    (a := 0) (b := T) (fun s _ => hPoint s)
  rw [hEqIntegral]
  rw [intervalIntegral.integral_sub hFI (hR.intervalIntegrable 0 T), hIndicator, hIntF, hIntR]
  let source : SchwingerDiracBoundaryData := ((f, g), (0, 0))
  have hOut : (schwingerDiracMixedBoundaryUpdate p M T u v source).2.1 =
      α * a T + β * c T := by
    dsimp only [schwingerDiracMixedBoundaryUpdate, schwingerDiracCauchyGreen, source]
    simp only [zero_add]
    change schwingerNegativeBandAmplitude p M
      (u T * a T - star (v T) * c T) (v T * a T + star (u T) * c T) = _
    unfold α β schwingerNegativeBandAmplitude
    ring
  have hPull : schwingerDiracBoundaryPullback p M T u v source =
      ((f, g), (-(α * a T + β * c T) / α, 0)) := by
    unfold schwingerDiracBoundaryPullback
    change ((f, g), ((0 - (schwingerDiracMixedBoundaryUpdate p M T u v source).2.1) / α, 0)) = _
    rw [hOut, zero_sub]
  change _ = ![(schwingerDiracCauchyGreen u v (schwingerDiracBoundaryPullback p M T u v source) t).1,
    (schwingerDiracCauchyGreen u v (schwingerDiracBoundaryPullback p M T u v source) t).2] i
  rw [hPull]
  dsimp only [schwingerDiracCauchyGreen]
  change _ = ![u t * (-(α * a T + β * c T) / α + a t) - star (v t) * (0 + c t),
    v t * (-(α * a T + β * c T) / α + a t) + star (u t) * (0 + c t)] i
  fin_cases i <;> simp [U, schwingerDiracGreenFrame, div_eq_mul_inv] <;> ring

section LocalModifiedDeterminant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The local logarithm of the two-modified determinant of `1 - z A`.
The linear trace is subtracted, so only trace-class powers occur. -/
noncomputable def schwingerLocalModifiedFredholmLog (A : H →L[ℂ] H)
    (hSquare : (A * A).IsTraceClass) (z : ℂ) : ℂ :=
  -(∑' n : ℕ, z ^ (n + 2) * hSquare.tracePairing (A ^ n) / (n + 2 : ℂ))

/-- Restore a prescribed linear trace counterterm, then exponentiate
the local modified determinant logarithm. -/
noncomputable def schwingerLocalRegularizedDet (A : H →L[ℂ] H)
    (hSquare : (A * A).IsTraceClass) (counterterm z : ℂ) : ℂ :=
  Complex.exp (counterterm * z + schwingerLocalModifiedFredholmLog A hSquare z)

/-- The square of the Hilbert–Schmidt Green perturbation is trace class. -/
theorem schwinger_hilbert_schmidt_square_trace_class (A : H →L[ℂ] H)
    (hA : A.IsHilbertSchmidt) : (A * A).IsTraceClass := by

  apply ContinuousLinearMap.isTraceClass_iff_exists_hilbertSchmidt_factorization.mpr
  exact ⟨star A, A, (ContinuousLinearMap.isHilbertSchmidt_adjoint hA), hA, by rw [star_star]⟩

/-- Absolute convergence of the trace series on a uniform operator-norm
disk, with an explicit quadratic bound. -/
theorem schwinger_local_modified_fredholm_log_bound (A : H →L[ℂ] H)
    (hSquare : (A * A).IsTraceClass) (z : ℂ) (hz : ‖z‖ * ‖A‖ ≤ 1 / 2) :
    Summable (fun n : ℕ => ‖z ^ (n + 2) * hSquare.tracePairing (A ^ n) / (n + 2 : ℂ)‖) ∧
    ‖schwingerLocalModifiedFredholmLog A hSquare z‖ ≤ 2 * hSquare.traceNorm * ‖z‖ ^ 2 := by
  let f (n : ℕ) := z ^ (n + 2) * hSquare.tracePairing (A ^ n) / (n + 2 : ℂ)
  let C := hSquare.traceNorm * ‖z‖ ^ 2
  have hC : 0 ≤ C := mul_nonneg hSquare.traceNorm_nonneg (sq_nonneg _)
  have hTerm (n : ℕ) : ‖f n‖ ≤ C * (1 / 2 : ℝ) ^ n := by
    have hTrace : ‖hSquare.tracePairing (A ^ n)‖ ≤ ‖A‖ ^ n * hSquare.traceNorm := by
      have hPow : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
        cases n with
        | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
        | succ n => exact norm_pow_le' A (Nat.succ_pos n)
      change ‖(hSquare.comp_right (A ^ n)).trace‖ ≤ _
      exact (hSquare.norm_trace_comp_right_le (A ^ n)).trans
        (mul_le_mul_of_nonneg_right hPow hSquare.traceNorm_nonneg)
    have hn : (1 : ℝ) ≤ ‖(n + 2 : ℂ)‖ := by
      have hCast : (n + 2 : ℂ) = ((n + 2 : ℕ) : ℂ) := by norm_num [Nat.cast_add]
      rw [hCast, Complex.norm_natCast]
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [f]
    rw [norm_div, norm_mul, norm_pow]
    calc
      _ ≤ ‖z‖ ^ (n + 2) * ‖hSquare.tracePairing (A ^ n)‖ :=
        div_le_self (by positivity) hn
      _ ≤ ‖z‖ ^ (n + 2) * (‖A‖ ^ n * hSquare.traceNorm) :=
        mul_le_mul_of_nonneg_left hTrace (by positivity)
      _ = C * (‖z‖ * ‖A‖) ^ n := by
        dsimp only [C]
        rw [pow_add, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hz n) hC
  have hGeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hSum : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm (hGeom.mul_left C)
  refine ⟨hSum, ?_⟩
  unfold schwingerLocalModifiedFredholmLog
  rw [norm_neg]
  calc
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hSum
    _ ≤ ∑' n, C * (1 / 2 : ℝ) ^ n := hSum.tsum_le_tsum hTerm (hGeom.mul_left C)
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      dsimp only [C]
      ring_nf

/-- The restored local determinant is unity at zero coupling and has
derivative equal to the linear trace counterterm. -/
theorem schwinger_local_regularized_det_derivative (A : H →L[ℂ] H)
    (hSquare : (A * A).IsTraceClass) (c : ℂ) :
    schwingerLocalRegularizedDet A hSquare c 0 = 1 ∧
      HasDerivAt (schwingerLocalRegularizedDet A hSquare c) c 0 := by
  have h0 : schwingerLocalModifiedFredholmLog A hSquare 0 = 0 := by
    simp [schwingerLocalModifiedFredholmLog]
  have hBig : schwingerLocalModifiedFredholmLog A hSquare =O[𝓝 (0 : ℂ)] fun z => z ^ 2 := by
    apply isBigO_iff.mpr
    refine ⟨2 * hSquare.traceNorm, ?_⟩
    have hN : Continuous (fun z : ℂ => ‖z‖ * ‖A‖) := continuous_norm.mul continuous_const
    have hEv : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ * ‖A‖ < (1 / 2 : ℝ) := by
      apply hN.continuousAt.tendsto.eventually_lt_const
      simp
    exact hEv.mono fun z hz => by
      rw [norm_pow]
      exact (schwinger_local_modified_fredholm_log_bound A hSquare z hz.le).2
  have hLittle : schwingerLocalModifiedFredholmLog A hSquare =o[𝓝 (0 : ℂ)] fun z => z := by
    apply hBig.trans_isLittleO
    simpa only [pow_one] using (isLittleO_pow_pow (𝕜 := ℂ) (m := 1) (n := 2) (by decide))
  have hDeriv : HasDerivAt (schwingerLocalModifiedFredholmLog A hSquare) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa only [h0, zero_add, sub_zero, smul_zero] using hLittle
  refine ⟨by simp [schwingerLocalRegularizedDet, h0], ?_⟩
  have h := (((hasDerivAt_id' (0 : ℂ)).const_mul c).add hDeriv).cexp
  change HasDerivAt (fun w => Complex.exp (c * w + schwingerLocalModifiedFredholmLog A hSquare w))
    c 0
  simpa only [h0, mul_zero, zero_add, add_zero, Complex.exp_zero, mul_one, one_mul,
    id_eq, Pi.add_apply] using h

end LocalModifiedDeterminant

/-- The independently defined local bulk determinant uses the
Hilbert–Schmidt realization of the mixed Green response. Its linear
trace counterterm gives precisely the outgoing first-variation
quotient for a trace-free perturbation. -/
theorem schwinger_dirac_local_bulk_det_first_variation
    (b k M T : ℝ) (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hTrace : ∀ t, Matrix.trace (Q t) = 0)
    (hQ : ∀ i j, Measurable (fun s => Q s i j))
    (B : ℝ) (hB : 0 ≤ B) (hQB : ∀ s i j, ‖Q s i j‖ ≤ B)
    (f g : C(ℝ, ℂ)) (hSource : ∀ t,
      f t = Q t 0 0 * u t + Q t 0 1 * v t ∧
      g t = Q t 1 0 * u t + Q t 1 1 * v t)
    (x y : ℝ → ℂ) (hVariation : IsSchwingerForcedDiracMode b k M f g x y)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hα : schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T) ≠ 0) :
    let μ := schwingerDiracTimeMeasure T
    let p := k + b * T
    let α := schwingerNegativeBandAmplitude p M (u T) (v T)
    let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
    let K := schwingerDiracMixedPerturbationKernel u v α β Q
    let c := -(∫ t in 0..T, Matrix.trace (schwingerDiracGreenCoincidence u v α β t * Q t))
    ∃ (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (_hA : A.IsHilbertSchmidt)
      (hSquare : (A * A).IsTraceClass),
      (∀ a : Lp ℂ 2 μ, ((A a : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
        fun s => ∫ t, K (s, t) * a t ∂μ) ∧
      HasDerivAt (schwingerLocalRegularizedDet A hSquare c)
        (schwingerNegativeBandAmplitude p M (x T) (y T) / α) 0 := by

  dsimp only
  obtain ⟨A, hA, hRep, _⟩ := schwinger_dirac_mixed_perturbation_hilbert_schmidt
    b k M T u v hMode hNorm hα Q hQ B hB hQB
  let hSquare := schwinger_hilbert_schmidt_square_trace_class A hA
  refine ⟨A, hA, hSquare, hRep, ?_⟩
  rw [schwinger_dirac_green_trace_variation b k M T u v hMode hNorm Q hTrace
    f g hSource x y hVariation hx0 hy0 hα]
  exact (schwinger_local_regularized_det_derivative A hSquare _).2

/-- The adjoint of the bounded L² kernel operator has the conjugate
transposed kernel. The equality is on L² equivalence classes. -/
theorem schwinger_kernel_adjoint_representation
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : X × X → ℂ) (hK : Measurable K) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x y, ‖K (x, y)‖ ≤ C)
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hA : ∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, K (x, y) * f y ∂μ) :
    ∀ f : Lp ℂ 2 μ, ((star A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, star (K (y, x)) * f y ∂μ := by

  let Kstar (z : X × X) := star (K (z.2, z.1))
  have hKstar : Measurable Kstar := Complex.continuous_conj.measurable.comp (hK.comp measurable_swap)
  obtain ⟨S, _, hS, _⟩ := schwinger_bounded_kernel_hilbert_schmidt μ Kstar hKstar C hC
    (fun x y => by simpa only [Kstar, norm_star] using hBound y x)
  have hEq : S = star A := by
    ext f : 1
    apply ext_inner_right ℂ
    intro g
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    let F (z : X × X) := star (f z.1) * K z * g z.2
    have hf : Integrable (fun x => f x) μ :=
      memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
    have hg : Integrable (fun x => g x) μ :=
      memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num))
    have hDom : Integrable (fun z : X × X => C * (‖f z.1‖ * ‖g z.2‖)) (μ.prod μ) :=
      (hf.norm.mul_prod hg.norm).const_mul C
    have hFI : Integrable F (μ.prod μ) := by
      apply hDom.mono'
      · exact ((Lp.aestronglyMeasurable f).comp_fst.star.mul hK.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable g).comp_snd
      · refine Eventually.of_forall fun z => ?_
        dsimp only [F]
        simp only [norm_mul, norm_star]
        calc
          _ ≤ ‖f z.1‖ * C * ‖g z.2‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hBound z.1 z.2) (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by ring
    rw [L2.inner_def, L2.inner_def]
    calc
      (∫ x, ⟪(S f) x, g x⟫_ℂ ∂μ) = ∫ x, ∫ y, F (y, x) ∂μ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hS f] with x hx
        rw [RCLike.inner_apply', hx]
        change star (∫ y, star (K (y, x)) * f y ∂μ) * g x = _
        have hStar : star (∫ y, star (K (y, x)) * f y ∂μ) =
            ∫ y, K (y, x) * star (f y) ∂μ := by
          rw [Complex.star_def, ← integral_conj]
          simp only [map_mul, Complex.star_def, Complex.conj_conj]
        rw [hStar, ← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only [F]; ring)
      _ = ∫ z, F z ∂(μ.prod μ) := (integral_prod_symm F hFI).symm
      _ = ∫ x, ∫ y, F (x, y) ∂μ ∂μ := integral_prod F hFI
      _ = ∫ x, ⟪f x, (A g) x⟫_ℂ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hA g] with x hx
        rw [RCLike.inner_apply', hx]
        change _ = star (f x) * ∫ y, K (x, y) * g y ∂μ
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only [F]; ring)
  rw [← hEq]
  exact hS

/-- The product of two bounded measurable Hilbert–Schmidt kernels has
trace equal to the integral of its composed kernel on the diagonal.
The trace-class proof is by Hilbert–Schmidt factorization. Unlike the
individual Green kernels, the product contributes no diagonal jump
convention to the trace. -/
theorem schwinger_green_kernel_product_trace
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (K L : X × X → ℂ) (hK : Measurable K) (hL : Measurable L)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBoundK : ∀ x y, ‖K (x, y)‖ ≤ C) (hBoundL : ∀ x y, ‖L (x, y)‖ ≤ D)
    (A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt)
    (hRepA : ∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, K (x, y) * f y ∂μ)
    (hRepB : ∀ f : Lp ℂ 2 μ, ((B f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, L (x, y) * f y ∂μ) :
    ∃ hAB : (A * B).IsTraceClass,
      hAB.trace = ∫ x, ∫ y, K (x, y) * L (y, x) ∂μ ∂μ := by

  classical
  let H := Lp ℂ 2 μ
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  letI : TopologicalSpace.SeparableSpace H := inferInstance
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  letI : Countable ι := by
    have hSep : Pairwise fun i j : ι => Disjoint (Metric.ball (e i) (1 / 2))
        (Metric.ball (e j) (1 / 2)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hx hy
      have heq : dist (e i) (e j) ^ 2 = 2 := by
        rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ),
          e.orthonormal.norm_eq_one i, e.orthonormal.norm_eq_one j]
        have h0 := (orthonormal_iff_ite.mp e.orthonormal i j)
        simp [hij] at h0
        rw [h0]
        norm_num
      have hdist : 1 ≤ dist (e i) (e j) := by
        by_contra! h
        have hsq := (sq_lt_sq₀ (dist_nonneg (x := e i) (y := e j)) zero_le_one).mpr h
        linarith only [hsq, heq]
      have htri := dist_triangle (e i) x (e j)
      rw [dist_comm (e i) x] at htri
      exact (not_lt_of_ge hdist) (htri.trans_lt (by
        have hx' := Metric.mem_ball.mp hx
        have hy' := Metric.mem_ball.mp hy
        linarith only [hx', hy']))
    exact hSep.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
      (fun i => ⟨e i, Metric.mem_ball_self (by norm_num)⟩)
  have hAB : (A * B).IsTraceClass :=
    ContinuousLinearMap.isTraceClass_iff_exists_hilbertSchmidt_factorization.mpr
      ⟨star A, B, (ContinuousLinearMap.isHilbertSchmidt_adjoint hA), hB, by rw [star_star]⟩
  refine ⟨hAB, ?_⟩
  let U := star A
  let F (i : ι) (x : X) := ⟪(U (e i)) x, (B (e i)) x⟫_ℂ
  have hIntegrable (i : ι) : Integrable (F i) μ := L2.integrable_inner _ _
  have hSqI (f : H) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hSq (f : H) : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 :=
    (schwinger_lp_two_norm_sq μ f).symm
  have hSumBound (i : ι) : (∫ x, ‖F i x‖ ∂μ) ≤
      (‖U (e i)‖ ^ 2 + ‖B (e i)‖ ^ 2) / 2 := by
    calc
      _ ≤ ∫ x, (‖(U (e i)) x‖ ^ 2 + ‖(B (e i)) x‖ ^ 2) / 2 ∂μ := by
        apply integral_mono (hIntegrable i).norm
          (((hSqI (U (e i))).add (hSqI (B (e i)))).div_const 2)
        intro x
        have hh := norm_inner_le_norm (𝕜 := ℂ) ((U (e i)) x) ((B (e i)) x)
        simp only [F, Pi.add_apply]
        nlinarith only [hh, sq_nonneg (‖(U (e i)) x‖ - ‖(B (e i)) x‖)]
      _ = _ := by
        rw [integral_div, integral_add (hSqI _) (hSqI _), hSq, hSq]
  have hSum : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg (fun x => norm_nonneg (F i x)))
      hSumBound ((((ContinuousLinearMap.isHilbertSchmidt_adjoint hA).hasSum_norm_sq_apply e).summable.add
        (hB.hasSum_norm_sq_apply e).summable).div_const 2)
  have hDiagonal (i : ι) : ⟪e i, (A * B) (e i)⟫_ℂ = ∫ x, F i x ∂μ := by
    change ⟪e i, A (B (e i))⟫_ℂ = _
    rw [← A.adjoint_inner_left]
    exact L2.inner_def _ _
  have hAdj := schwinger_kernel_adjoint_representation μ K hK C hC hBoundK A hRepA
  let kRow (x : X) :
      MemLp (fun y => K (y, x)) 2 μ :=
    MemLp.of_bound ((hK.comp measurable_prodMk_right).aestronglyMeasurable) C
      (Eventually.of_forall fun y => hBoundK y x)
  have hLRowMeas (x : X) : Measurable (fun y => star (L (x, y))) :=
    Complex.continuous_conj.measurable.comp (hL.comp (measurable_prodMk_left (x := x)))
  let lRow (x : X) :
      MemLp (fun y => star (L (x, y))) 2 μ :=
    MemLp.of_bound (hLRowMeas x).aestronglyMeasurable D
      (Eventually.of_forall fun y => by simpa only [norm_star] using hBoundL x y)
  let R (x : X) : H := (kRow x).toLp _
  let S (x : X) : H := (lRow x).toLp _
  have hR (x : X) (f : H) : ⟪R x, f⟫_ℂ = ∫ y, star (K (y, x)) * f y ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(kRow x).coeFn_toLp] with y hy
    rw [RCLike.inner_apply', hy]
    rfl
  have hS (x : X) (f : H) : ⟪S x, f⟫_ℂ = ∫ y, L (x, y) * f y ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(lRow x).coeFn_toLp] with y hy
    rw [RCLike.inner_apply', hy]
    simp [Complex.star_def]
  have hPoint : (fun x => ∑' i, F i x) =ᵐ[μ]
      fun x => ∫ y, L (x, y) * K (y, x) ∂μ := by
    filter_upwards [ae_all_iff.mpr fun i => hAdj (e i), ae_all_iff.mpr fun i => hRepB (e i)]
      with x hk hl
    have he (i : ι) : F i x = ⟪S x, e i⟫_ℂ * ⟪e i, R x⟫_ℂ := by
      have hconj : star ⟪R x, e i⟫_ℂ = ⟪e i, R x⟫_ℂ := inner_conj_symm _ _
      rw [show F i x = star ((U (e i)) x) * (B (e i)) x from RCLike.inner_apply' _ _,
        hk i, hl i, ← hR, ← hS, hconj, mul_comm]
    simp_rw [he]
    rw [e.tsum_inner_mul_inner]
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(lRow x).coeFn_toLp, (kRow x).coeFn_toLp] with y hy hz
    rw [RCLike.inner_apply', hy, hz]
    simp [Complex.star_def]
  have hProd : Integrable (fun z : X × X => L z * K (z.2, z.1)) (μ.prod μ) := by
    apply (integrable_const (D * C)).mono'
      ((hL.mul (hK.comp measurable_swap)).aestronglyMeasurable)
    exact Eventually.of_forall fun z => by
      change ‖L z * K (z.2, z.1)‖ ≤ D * C
      rw [norm_mul]
      exact mul_le_mul (hBoundL z.1 z.2) (hBoundK z.2 z.1) (norm_nonneg _) hD
  calc
    hAB.trace = ∑' i, ∫ x, F i x ∂μ := by
      rw [← (hAB.hasSum_trace e).tsum_eq]
      simp_rw [hDiagonal]
    _ = ∫ x, ∑' i, F i x ∂μ := integral_tsum_of_summable_integral_norm hIntegrable hSum
    _ = ∫ x, ∫ y, L (x, y) * K (y, x) ∂μ ∂μ := integral_congr_ae hPoint
    _ = ∫ z, L z * K (z.2, z.1) ∂(μ.prod μ) := (integral_prod _ hProd).symm
    _ = ∫ x, ∫ y, K (x, y) * L (y, x) ∂μ ∂μ := by
      rw [integral_prod_symm _ hProd]
      simp_rw [mul_comm]

section LocalResolventDerivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Neumann resolvent of `1 - z A` on its operator-norm disk. -/
noncomputable def schwingerLocalNeumannResolvent (A : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  ∑' n : ℕ, (z • A) ^ n

/-- Termwise differentiation of the trace-power logarithm identifies
the full local derivative with the trace pairing against the
Neumann resolvent. -/
theorem schwinger_local_modified_log_resolvent_derivative (A : H →L[ℂ] H)
    (hSquare : (A * A).IsTraceClass) (z : ℂ) (hz : ‖z‖ < 1 / (1 + ‖A‖)) :
    HasDerivAt (schwingerLocalModifiedFredholmLog A hSquare)
      (-z * hSquare.tracePairing (schwingerLocalNeumannResolvent A z)) z := by

  let r := 1 / (1 + ‖A‖)
  let q := r * ‖A‖
  let c (n : ℕ) := hSquare.tracePairing (A ^ n)
  let f (n : ℕ) (w : ℂ) := w ^ (n + 2) * c n / (n + 2 : ℂ)
  let df (n : ℕ) (w : ℂ) := w ^ (n + 1) * c n
  have hDen : 0 < 1 + ‖A‖ := by positivity
  have hr : 0 < r := div_pos zero_lt_one hDen
  have hq0 : 0 ≤ q := mul_nonneg hr.le (norm_nonneg _)
  have hq : q < 1 := by
    dsimp only [q, r]
    rw [div_mul_eq_mul_div, one_mul, div_lt_one₀ hDen]
    linarith
  have hC (n : ℕ) : ‖c n‖ ≤ ‖A‖ ^ n * hSquare.traceNorm := by
    have hPow : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
      cases n with
      | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
      | succ n => exact norm_pow_le' A (Nat.succ_pos n)
    change ‖(hSquare.comp_right (A ^ n)).trace‖ ≤ _
    exact (hSquare.norm_trace_comp_right_le (A ^ n)).trans
      (mul_le_mul_of_nonneg_right hPow hSquare.traceNorm_nonneg)
  have hf (n : ℕ) (w : ℂ) : HasDerivAt (f n) (df n w) w := by
    have hn : (n + 2 : ℂ) ≠ 0 := by
      have H : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : (n + 2 : ℕ) ≠ 0)
      push_cast at H
      exact H
    refine ((((hasDerivAt_id' w).pow (n + 2)).mul_const (c n)).div_const (n + 2 : ℂ)).congr_deriv ?_
    dsimp only [df]
    rw [show n + 2 - 1 = n + 1 by omega]
    push_cast
    field_simp [hn] <;> ring
  have hdf (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) r) :
      ‖df n w‖ ≤ (r * hSquare.traceNorm) * q ^ n := by
    have hw' : ‖w‖ ≤ r := (mem_ball_zero_iff.mp hw).le
    dsimp only [df]
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖w‖ ^ (n + 1) * (‖A‖ ^ n * hSquare.traceNorm) :=
        mul_le_mul_of_nonneg_left (hC n) (by positivity)
      _ ≤ r ^ (n + 1) * (‖A‖ ^ n * hSquare.traceNorm) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw' _)
          (mul_nonneg (pow_nonneg (norm_nonneg A) n) hSquare.traceNorm_nonneg)
      _ = _ := by
        dsimp only [q]
        rw [pow_succ, mul_pow]
        ring
  have hSum := (summable_geometric_of_lt_one hq0 hq).mul_left (r * hSquare.traceNorm)
  have hz' : z ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr hz
  have ht : HasDerivAt (fun w => ∑' n, f n w) (∑' n, df n z) z := by
    apply hasDerivAt_tsum_of_isPreconnected hSum Metric.isOpen_ball
      (convex_ball (0 : ℂ) r).isPreconnected (fun n w _ => hf n w) hdf
      (Metric.mem_ball_self hr) _ hz'
    simp [f]
  have hnorm : ‖z • A‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hz.le (norm_nonneg A)).trans_lt hq
  have hGeom := summable_geometric_of_norm_lt_one hnorm
  have hEq : (∑' n, df n z) = z * hSquare.tracePairing (schwingerLocalNeumannResolvent A z) := by
    rw [schwingerLocalNeumannResolvent, hSquare.tracePairing.map_tsum hGeom, ← tsum_mul_left]
    congr 1
    funext n
    rw [smul_pow, map_smul]
    simp only [df, c, pow_succ, smul_eq_mul]
    ring
  rw [hEq] at ht
  have hNeg := ht.neg
  change HasDerivAt (fun w => -(∑' n, f n w))
    (-(z * hSquare.tracePairing (schwingerLocalNeumannResolvent A z))) z at hNeg
  rw [neg_mul]
  change HasDerivAt (fun w => -(∑' n, f n w))
    (-(z * hSquare.tracePairing (schwingerLocalNeumannResolvent A z))) z
  exact hNeg

/-- The trace-pairing derivative is the trace of the actual resolvent
difference. This uses the Neumann inverse identity, with no trace
assigned to the individual Hilbert–Schmidt terms. -/
theorem schwinger_local_resolvent_trace_difference (A : H →L[ℂ] H)
    (hSquare : (A * A).IsTraceClass) (z : ℂ) (hz : ‖z • A‖ < 1) :
    let R := schwingerLocalNeumannResolvent A z
    ∃ hDiff : (A * R - A).IsTraceClass,
      hDiff.trace = z * hSquare.tracePairing R := by
  let R := schwingerLocalNeumannResolvent A z
  have hR : (1 - z • A) * R = 1 := mul_neg_geom_series _ hz
  have hA : A * R - A = z • ((A * A) * R) := by
    rw [sub_mul, one_mul, smul_mul_assoc] at hR
    have h := congrArg (fun T : H →L[ℂ] H => A * T) hR
    rw [mul_sub, mul_smul_comm, ← mul_assoc, mul_one] at h
    exact (congrArg (fun x => A * R - x) h.symm).trans (by abel)
  have hZ : (z • ((A * A) * R)).IsTraceClass :=
    (ContinuousLinearMap.traceClassSubmodule (H := H)).smul_mem z (hSquare.comp_right R)
  have hT : (A * R - A).IsTraceClass := hA.symm ▸ hZ
  refine ⟨hT, ?_⟩
  let W : ContinuousLinearMap.traceClassSubmodule (H := H) := ⟨(A * A) * R, hSquare.comp_right R⟩
  have hEq : (⟨A * R - A, hT⟩ : ContinuousLinearMap.traceClassSubmodule (H := H)) = z • W :=
    Subtype.ext hA
  exact (congrArg (ContinuousLinearMap.traceClassTrace (H := H)) hEq).trans
    (ContinuousLinearMap.traceClassTrace.map_smul z W)

end LocalResolventDerivative

/-- When the perturbed Green response represents the Neumann
resolvent composition, the bulk logarithmic derivative is the
linear counterterm minus the composed kernel's diagonal trace.
Only the Hilbert–Schmidt product contributes the second term. -/
theorem schwinger_local_green_resolvent_log_derivative
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (μ : Measure X) [IsFiniteMeasure μ] (K L : X × X → ℂ) (hK : Measurable K) (hL : Measurable L)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBoundK : ∀ x y, ‖K (x, y)‖ ≤ C) (hBoundL : ∀ x y, ‖L (x, y)‖ ≤ D)
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : A.IsHilbertSchmidt)
    (hSquare : (A * A).IsTraceClass)
    (z c : ℂ) (hz : ‖z‖ < 1 / (1 + ‖A‖))
    (hRepK : ∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, K (x, y) * f y ∂μ)
    (hRepL : ∀ f : Lp ℂ 2 μ,
      (((A * schwingerLocalNeumannResolvent A z) f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        fun x => ∫ y, L (x, y) * f y ∂μ) :
    HasDerivAt (fun w : ℂ => c * w + schwingerLocalModifiedFredholmLog A hSquare w)
      (c - z * ∫ x, ∫ y, K (x, y) * L (y, x) ∂μ ∂μ) z := by

  let R := schwingerLocalNeumannResolvent A z
  obtain ⟨hP, hTrace⟩ := schwinger_green_kernel_product_trace μ K L hK hL C D hC hD
    hBoundK hBoundL A (A * R) hA (ContinuousLinearMap.isHilbertSchmidt_comp_right hA R) hRepK hRepL
  have hEq : hSquare.tracePairing R = ∫ x, ∫ y, K (x, y) * L (y, x) ∂μ ∂μ := by
    change (hSquare.comp_right R).trace = _
    have hT : (A * A) * R = A * (A * R) := mul_assoc A A R
    have heq : (⟨(A * A) * R, hSquare.comp_right R⟩ :
        ContinuousLinearMap.traceClassSubmodule (H := Lp ℂ 2 μ)) = ⟨A * (A * R), hP⟩ :=
      Subtype.ext hT
    exact (congrArg ContinuousLinearMap.traceClassTrace heq).trans hTrace
  have h := ((hasDerivAt_id' z).const_mul c).add
    (schwinger_local_modified_log_resolvent_derivative A hSquare z hz)
  change hSquare.tracePairing (schwingerLocalNeumannResolvent A z) = _ at hEq
  change HasDerivAt ((fun w : ℂ => c * w) + schwingerLocalModifiedFredholmLog A hSquare)
    (c - z * ∫ x, ∫ y, K (x, y) * L (y, x) ∂μ ∂μ) z
  simpa only [hEq, mul_one, id_eq, sub_eq_add_neg, neg_mul] using h

/-- Two bounded continuous kernels for the same L² operator agree
pointwise on the closure of the measured open interior. This
promotes the equality of a continuous Green-kernel difference and
a composed resolvent kernel to their diagonal values. -/
theorem schwinger_continuous_kernels_eq_on_closure
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    (s : Set X) [IsFiniteMeasure (μ.restrict s)]
    (K L : X × X → ℂ) (hK : Continuous K) (hL : Continuous L)
    (C : ℝ) (hC : 0 ≤ C) (hKB : ∀ x y, ‖K (x, y)‖ ≤ C)
    (hLB : ∀ x y, ‖L (x, y)‖ ≤ C)
    (A : Lp ℂ 2 (μ.restrict s) →L[ℂ] Lp ℂ 2 (μ.restrict s))
    (hRepK : ∀ f : Lp ℂ 2 (μ.restrict s), ((A f : Lp ℂ 2 (μ.restrict s)) : X → ℂ) =ᵐ[μ.restrict s]
      fun x => ∫ y in s, K (x, y) * f y ∂μ)
    (hRepL : ∀ f : Lp ℂ 2 (μ.restrict s), ((A f : Lp ℂ 2 (μ.restrict s)) : X → ℂ) =ᵐ[μ.restrict s]
      fun x => ∫ y in s, L (x, y) * f y ∂μ) :
    ∀ x ∈ closure (interior s), ∀ y ∈ closure (interior s), K (x, y) = L (x, y) := by

  classical
  intro x hx y hy
  let ν := μ.restrict s
  let D (z : X × X) := K z - L z
  have hD : Continuous D := hK.sub hL
  have hDB (a b : X) : ‖D (a, b)‖ ≤ 2 * C := by
    have h := (norm_sub_le (K (a, b)) (L (a, b))).trans (add_le_add (hKB a b) (hLB a b))
    simpa only [D, two_mul] using h
  let f (b : X) := star (D (x, b))
  have hfc : Continuous f := (hD.comp (continuous_const.prodMk continuous_id)).star
  have hfB (b : X) : ‖f b‖ ≤ 2 * C := by simpa only [f, norm_star] using hDB x b
  have hf : MemLp f 2 ν :=
    MemLp.of_bound hfc.measurable.aestronglyMeasurable (2 * C) (Eventually.of_forall hfB)
  let f₂ := hf.toLp f
  let U (a : X) := ∫ b, D (a, b) * f b ∂ν
  have hU : Continuous U := by
    apply continuous_iff_continuousAt.mpr
    intro a
    change Tendsto U (𝓝 a) (𝓝 (U a))
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * C) ^ 2)
    · exact Eventually.of_forall fun r =>
        ((hD.comp (continuous_const.prodMk continuous_id)).mul hfc).measurable.aestronglyMeasurable
    · exact Eventually.of_forall fun r => Eventually.of_forall fun b => by
        rw [norm_mul, pow_two]
        exact mul_le_mul (hDB r b) (hfB b) (norm_nonneg _) (by positivity)
    · exact integrable_const _
    · exact Eventually.of_forall fun b =>
        (((hD.comp (continuous_id.prodMk continuous_const)).mul continuous_const).tendsto a)
  have hAe : U =ᵐ[ν] 0 := by
    filter_upwards [hRepK f₂, hRepL f₂] with a haK haL
    have h₁ : Integrable (fun b => K (a, b) * f b) ν := by
      apply (integrable_const (C * (2 * C))).mono'
      · exact ((hK.comp (continuous_const.prodMk continuous_id)).mul hfc).measurable.aestronglyMeasurable
      · exact Eventually.of_forall fun b => by
          rw [norm_mul]
          exact mul_le_mul (hKB a b) (hfB b) (norm_nonneg _) hC
    have h₂ : Integrable (fun b => L (a, b) * f b) ν := by
      apply (integrable_const (C * (2 * C))).mono'
      · exact ((hL.comp (continuous_const.prodMk continuous_id)).mul hfc).measurable.aestronglyMeasurable
      · exact Eventually.of_forall fun b => by
          rw [norm_mul]
          exact mul_le_mul (hLB a b) (hfB b) (norm_nonneg _) hC
    have hh : (∫ b, K (a, b) * f b ∂ν) = ∫ b, L (a, b) * f b ∂ν := by
      calc
        _ = ∫ b, K (a, b) * f₂ b ∂ν := integral_congr_ae
          (hf.coeFn_toLp.symm.mono fun b hb => by simpa only [f₂, hb])
        _ = ∫ b, L (a, b) * f₂ b ∂ν := haK.symm.trans haL
        _ = _ := integral_congr_ae (hf.coeFn_toLp.mono fun b hb => by simpa only [f₂, hb])
    change (∫ b, D (a, b) * f b ∂ν) = 0
    simp only [D, sub_mul]
    rw [integral_sub h₁ h₂, hh, sub_self]
  have hEqU : EqOn U (fun _ => (0 : ℂ)) (closure (interior s)) :=
    (Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset hAe)
      isOpen_interior hU.continuousOn continuous_const.continuousOn).closure hU continuous_const
  let N (b : X) := Complex.normSq (D (x, b))
  have hNc : Continuous N :=
    Complex.continuous_normSq.comp (hD.comp (continuous_const.prodMk continuous_id))
  have hN : Integrable N ν := by
    apply (integrable_const ((2 * C) ^ 2)).mono'
    · exact hNc.measurable.aestronglyMeasurable
    · exact Eventually.of_forall fun b => by
        dsimp only [N]
        rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hDB x b)
  have hInt : (∫ b, N b ∂ν) = 0 := by
    apply Complex.ofReal_injective
    have hUx : U x = 0 := hEqU hx
    rw [← integral_complex_ofReal (f := N), Complex.ofReal_zero, ← hUx]
    exact integral_congr_ae (Eventually.of_forall fun b => by
      simpa only [N, f, Complex.star_def] using (Complex.mul_conj (D (x, b))).symm)
  have hNAe : N =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => Complex.normSq_nonneg _) hN).mp hInt
  have hEqN : EqOn N (fun _ => (0 : ℝ)) (closure (interior s)) :=
    (Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset hNAe)
      isOpen_interior hNc.continuousOn continuous_const.continuousOn).closure hNc continuous_const
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hEqN hy))

end Coelestis.QuantumFieldTheory
