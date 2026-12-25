import CoelestisShared.Physlib.Mechanics
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import AnalysisBase.HarmonicAnalysis.FourierPlancherelL1L2
import Physlib.Mathematics.InnerProductSpace.Gaussian
import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.RealAnalytic

/-!
# QA-19 · Planar Landau modes: sheared Hermite products, planar modes and the Schwartz tensor

Shared, fully proved definitions and lemmas for QA-19 (Landau levels on the plane), imported by
both `Coelestis.AdvancedQuantum.LandauPlanarCompleteness`/`LandauPlanarBasis`/`LandauSchwartzCore`
and their `CoelestisStatements` twins.

They live here because contract definitions of QA-19 carry their proofs: `shearedHermite_memLp`
and `planarMode_memLp` inside `(h : MemLp …).toLp` in the basis statements,
`planarMode_orthonormal` and `planarMode_complete` inside the `HilbertBasis.mk` of
`landauPlanarBasis`, and `schwartzTensor_decay` as the `decay'` field of `schwartzTensor`. The
comparator compares such embedded proofs constant by constant, so they and their proof closure
must be one copy on both sides. Names, statements and definitions are unchanged from the reviewed
statement files.

Contents (setting and assumptions as in `LandauPlanarCompleteness` and `LandauPlanarBasis`):

* Integral-form Plancherel on `ℝ` for `L¹ ∩ L²` functions; completeness of products of Hermite
  functions in `L²(ℝ²)`.
* The shear `(u, k) ↦ (u + c k, k)` and the sheared Hermite products `φₙ(x − c k) χⱼ(k)`: square
  integrable, orthonormal and complete in `L²(ℝ²)`.
* Fourier analysis on `ℝ` for `L¹ ∩ L²` functions (inverse transform in `L²`, Parseval,
  multiplication formula, norm identities), oscillator eigenfunctions as Schwartz maps.
* Planar modes `Ψ(x, y) = ∫ e^{2πiky} φₙ(x − c k) χⱼ(k) dk`: square integrable, orthonormal and
  complete in `L²(ℝ²)`.
* The tensor product of two Schwartz functions on `ℝ` as a Schwartz function on `ℝ²`.

Proof sketch: as in the source files (slice-wise Plancherel and Fubini; Parseval via simple
functions; Leibniz rule for the tensor decay).

Catalogue id: QA-19. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Complex SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace Nat

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension Constants
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics

/-- Plancherel on `ℝ` for the integral Fourier transform of an `L¹ ∩ L²` function. -/
theorem real_plancherel_integral {f : ℝ → ℂ} (hInt : Integrable f volume) (hL2 : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  have hcoe : ((𝓕 (hL2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f :=
    FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hInt hL2
  have hF : eLpNorm (𝓕 f) 2 volume =
      eLpNorm ((𝓕 (hL2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) 2 volume :=
    eLpNorm_congr_ae hcoe.symm
  rw [hF, ← Lp.eNorm_def, ← ofReal_norm, Lp.norm_fourier_eq, ofReal_norm,
    Lp.eNorm_def]
  exact eLpNorm_congr_ae hL2.coeFn_toLp

private lemma ae_zero_of_integral_orthogonal (Q : HarmonicOscillator) {g : ℝ → ℂ}
    (hg : MemLp g 2 volume)
    (hOrth : ∀ n, ∫ x, starRingEnd ℂ (Q.eigenfunction n x) * g x = 0) :
    g =ᵐ[volume] 0 := by
  have hg' : QuantumMechanics.OneDimension.HilbertSpace.MemHS g := hg
  have h := Q.zero_of_orthogonal_mk g hg'
    (fun n => by rw [QuantumMechanics.OneDimension.HilbertSpace.inner_mk_mk]; exact hOrth n)
    (fun hInt hL2 => real_plancherel_integral hInt hL2)
  have hc := QuantumMechanics.OneDimension.HilbertSpace.coe_mk_ae hg'
  rw [h] at hc
  exact hc.symm.trans (Lp.coeFn_zero _ _ _)

private lemma memLp_two_hermite_prod (Q Q' : HarmonicOscillator) (n j : ℕ) :
    MemLp (fun p : ℝ × ℝ => starRingEnd ℂ (Q.eigenfunction n p.1 * Q'.eigenfunction j p.2)) 2
      (volume : Measure (ℝ × ℝ)) := by
  have hMeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => starRingEnd ℂ (Q.eigenfunction n p.1 * Q'.eigenfunction j p.2))
      (volume : Measure (ℝ × ℝ)) :=
    (Complex.continuous_conj.comp (((Q.eigenfunction_continuous n).comp continuous_fst).mul
      ((Q'.eigenfunction_continuous j).comp continuous_snd))).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hMeas).2 ?_
  have hProd := (Q.eigenfunction_square_integrable n).mul_prod
    (Q'.eigenfunction_square_integrable j)
  rw [Measure.volume_eq_prod]
  refine hProd.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [RCLike.norm_conj, norm_mul, mul_pow]

/-- Products of Hermite functions in two variables are complete in `L²(ℝ²)`. -/
theorem ae_zero_of_orthogonal_hermite_prod (Q Q' : HarmonicOscillator) {f : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 (volume : Measure (ℝ × ℝ)))
    (hOrth : ∀ n j, ∫ p : ℝ × ℝ,
      starRingEnd ℂ (Q.eigenfunction n p.1 * Q'.eigenfunction j p.2) * f p = 0) :
    f =ᵐ[volume] 0 := by
  have hSq : Integrable (fun p => ‖f p‖ ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hfm : AEStronglyMeasurable f (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hf.aestronglyMeasurable
  have hSec : ∀ᵐ x : ℝ, MemLp (fun y => f (x, y)) 2 volume := by
    filter_upwards [hSq.prod_right_ae, hfm.prodMk_left] with x h1 h2
    exact (memLp_two_iff_integrable_sq_norm h2).2 h1
  let g : ℕ → ℝ → ℂ := fun j x => ∫ y, starRingEnd ℂ (Q'.eigenfunction j y) * f (x, y)
  have hgMeas (j : ℕ) : AEStronglyMeasurable (g j) volume := by
    have : AEStronglyMeasurable
        (fun p : ℝ × ℝ => starRingEnd ℂ (Q'.eigenfunction j p.2) * f p) (volume.prod volume) :=
      ((Complex.continuous_conj.comp ((Q'.eigenfunction_continuous j).comp
        continuous_snd)).aestronglyMeasurable).mul hfm
    exact this.integral_prod_right'
  have hgBound (j : ℕ) : ∀ᵐ x : ℝ, ‖‖g j x‖ ^ 2‖ ≤ ∫ y, ‖f (x, y)‖ ^ 2 := by
    filter_upwards [hSec] with x hx0
    have hx : QuantumMechanics.OneDimension.HilbertSpace.MemHS (fun y => f (x, y)) := hx0
    let a := QuantumMechanics.OneDimension.HilbertSpace.mk (Q'.eigenfunction_memHS j)
    let b := QuantumMechanics.OneDimension.HilbertSpace.mk (f := fun y => f (x, y)) hx
    have hab : g j x = ⟪a, b⟫_ℂ := by
      simp only [a, b, g]
      rw [QuantumMechanics.OneDimension.HilbertSpace.inner_mk_mk]
    have ha : ‖a‖ = 1 := (Q'.eigenfunction_orthonormal).1 j
    have hbb : ‖b‖ ^ 2 = ∫ y, ‖f (x, y)‖ ^ 2 := by
      have hre := (@norm_sq_eq_re_inner ℂ _ _ _ _ b)
      rw [hre]
      simp only [b]
      rw [QuantumMechanics.OneDimension.HilbertSpace.inner_mk_mk]
      have hpt : (fun y => starRingEnd ℂ (f (x, y)) * f (x, y)) =
          fun y => ((‖f (x, y)‖ ^ 2 : ℝ) : ℂ) := by
        funext y; rw [Complex.conj_mul']; push_cast; rfl
      rw [hpt, integral_complex_ofReal]
      simp
    have hle : ‖g j x‖ ≤ ‖b‖ := by
      rw [hab]; simpa [ha] using norm_inner_le_norm (𝕜 := ℂ) a b
    rw [norm_pow, norm_norm, ← hbb]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hgL2 (j : ℕ) : MemLp (g j) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm (hgMeas j)).2 ?_
    exact Integrable.mono' hSq.integral_prod_left ((hgMeas j).norm.pow 2) (hgBound j)
  have hgOrth (j n : ℕ) : ∫ x, starRingEnd ℂ (Q.eigenfunction n x) * g j x = 0 := by
    have hInt : Integrable
        (fun p : ℝ × ℝ => starRingEnd ℂ (Q.eigenfunction n p.1 * Q'.eigenfunction j p.2) * f p)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (memLp_two_hermite_prod Q Q' n j).integrable_mul hf
    have hEq := integral_prod _ hInt
    rw [← Measure.volume_eq_prod, hOrth n j] at hEq
    rw [hEq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [g, ← integral_const_mul, map_mul, mul_assoc]
  have hgZero : ∀ᵐ x : ℝ, ∀ j, g j x = 0 := by
    rw [ae_all_iff]
    intro j
    exact ae_zero_of_integral_orthogonal Q (hgL2 j) (hgOrth j)
  have hSlice : ∀ᵐ x : ℝ, ∫ y, ‖f (x, y)‖ ^ 2 = 0 := by
    filter_upwards [hSec, hgZero] with x hx hz
    have h0 := ae_zero_of_integral_orthogonal Q' hx (fun j => hz j)
    have hc : (fun y => ‖f (x, y)‖ ^ 2) =ᵐ[volume] fun _ => (0 : ℝ) :=
      h0.mono fun y hy => by simp only [Pi.zero_apply] at hy; simp [hy]
    rw [integral_congr_ae hc]
    simp
  have hTot : ∫ p, ‖f p‖ ^ 2 ∂(volume.prod volume) = 0 := by
    rw [integral_prod _ hSq, integral_congr_ae hSlice]
    simp
  have hZ := (integral_eq_zero_iff_of_nonneg (fun p => by positivity) hSq).1 hTot
  rw [Measure.volume_eq_prod]
  exact hZ.mono fun p hp => by simpa using hp


/-- The shear `(u, k) ↦ (u + c k, k)` of the plane, as a measurable equivalence. -/
noncomputable def landauShear (c : ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 + c * p.2, p.2)
  invFun p := (p.1 - c * p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    show Measurable (fun p : ℝ × ℝ => (p.1 + c * p.2, p.2)); fun_prop
  measurable_invFun := by
    show Measurable (fun p : ℝ × ℝ => (p.1 - c * p.2, p.2)); fun_prop

private lemma landauShear_measurePreserving (c : ℝ) :
    MeasurePreserving (landauShear c) (volume : Measure (ℝ × ℝ)) volume := by
  have hSkew : MeasurePreserving (fun p : ℝ × ℝ => (id p.1, p.2 + c * p.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun k u => u + c * k) (by fun_prop)
      (Filter.Eventually.of_forall fun k => (measurePreserving_add_right volume (c * k)).map_eq)
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).comp
    (hSkew.comp (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)))
  rw [Measure.volume_eq_prod]
  convert h using 1
  funext p
  rfl

private lemma inner_toLp_eq_integral {f g : ℝ × ℝ → ℂ} (hf : MemLp f 2 (volume : Measure (ℝ × ℝ)))
    (hg : MemLp g 2 (volume : Measure (ℝ × ℝ))) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ p, starRingEnd ℂ (f p) * g p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p hfp hgp
  simp [hfp, hgp, mul_comm]

/-- Sheared Hermite products `φₙ(x − c k) χⱼ(k)` on the plane. -/
noncomputable def shearedHermite (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) : ℝ × ℝ → ℂ :=
  fun p => Q.eigenfunction n (p.1 - c * p.2) * Q'.eigenfunction j p.2

private lemma shearedHermite_comp (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) (p : ℝ × ℝ) :
    shearedHermite Q Q' c n j (landauShear c p) = Q.eigenfunction n p.1 * Q'.eigenfunction j p.2 := by
  simp [shearedHermite, landauShear]

/-- Sheared Hermite products are square integrable on the plane. -/
theorem shearedHermite_memLp (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) :
    MemLp (shearedHermite Q Q' c n j) 2 (volume : Measure (ℝ × ℝ)) := by
  have hS := (landauShear_measurePreserving c).symm
  have h0 := (memLp_two_hermite_prod Q Q' n j).star
  have h1 := h0.comp_measurePreserving hS
  refine h1.ae_eq (Filter.Eventually.of_forall fun p => ?_)
  have hp : landauShear c ((landauShear c).symm p) = p := (landauShear c).apply_symm_apply p
  rw [← hp, shearedHermite_comp]
  simp

private lemma integral_shearedHermite (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ)
    (f : ℝ × ℝ → ℂ) :
    ∫ p, starRingEnd ℂ (shearedHermite Q Q' c n j p) * f p =
      ∫ p, starRingEnd ℂ (Q.eigenfunction n p.1 * Q'.eigenfunction j p.2) *
        f (landauShear c p) := by
  rw [← (landauShear_measurePreserving c).integral_comp']
  simp_rw [shearedHermite_comp]

/-- Sheared Hermite products are orthonormal in `L²(ℝ²)`. -/
theorem shearedHermite_orthonormal (Q Q' : HarmonicOscillator) (c : ℝ) :
    Orthonormal ℂ (fun i : ℕ × ℕ => (shearedHermite_memLp Q Q' c i.1 i.2).toLp _) := by
  rw [orthonormal_iff_ite]
  rintro ⟨n, j⟩ ⟨n', j'⟩
  rw [inner_toLp_eq_integral, integral_shearedHermite]
  have hpt : (fun p : ℝ × ℝ => starRingEnd ℂ (Q.eigenfunction n p.1 * Q'.eigenfunction j p.2) *
        shearedHermite Q Q' c n' j' (landauShear c p)) =
      fun p => (starRingEnd ℂ (Q.eigenfunction n p.1) * Q.eigenfunction n' p.1) *
        (starRingEnd ℂ (Q'.eigenfunction j p.2) * Q'.eigenfunction j' p.2) := by
    funext p; rw [shearedHermite_comp, map_mul]; ring
  rw [hpt, Measure.volume_eq_prod,
    integral_prod_mul (fun x => starRingEnd ℂ (Q.eigenfunction n x) * Q.eigenfunction n' x)
      (fun k => starRingEnd ℂ (Q'.eigenfunction j k) * Q'.eigenfunction j' k)]
  have hQ := orthonormal_iff_ite.mp Q.eigenfunction_orthonormal n n'
  have hQ' := orthonormal_iff_ite.mp Q'.eigenfunction_orthonormal j j'
  rw [QuantumMechanics.OneDimension.HilbertSpace.inner_mk_mk] at hQ hQ'
  rw [hQ, hQ']
  by_cases hn : n = n' <;> by_cases hj : j = j' <;> simp [hn, hj]

/-- Sheared Hermite products have dense span in `L²(ℝ²)`. -/
theorem shearedHermite_complete (Q Q' : HarmonicOscillator) (c : ℝ) :
    (Submodule.span ℂ (range (fun i : ℕ × ℕ =>
      (shearedHermite_memLp Q Q' c i.1 i.2).toLp _))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro F hF
  have hFm : MemLp (F : ℝ × ℝ → ℂ) 2 (volume : Measure (ℝ × ℝ)) := Lp.memLp F
  have hOrth (n j : ℕ) : ∫ p, starRingEnd ℂ (shearedHermite Q Q' c n j p) * F p = 0 := by
    have hm : (shearedHermite_memLp Q Q' c n j).toLp _ ∈
        Submodule.span ℂ (range (fun i : ℕ × ℕ => (shearedHermite_memLp Q Q' c i.1 i.2).toLp _)) :=
      Submodule.subset_span ⟨(n, j), rfl⟩
    have hz := (Submodule.mem_orthogonal' _ F).mp hF _ hm
    rw [← inner_conj_symm, ← Lp.toLp_coeFn F hFm, inner_toLp_eq_integral] at hz
    · simpa using hz
  have hS := landauShear_measurePreserving c
  have hComp : MemLp (fun p => F (landauShear c p)) 2 (volume : Measure (ℝ × ℝ)) :=
    hFm.comp_measurePreserving hS
  have hZ := ae_zero_of_orthogonal_hermite_prod Q Q' hComp
    (fun n j => by rw [← integral_shearedHermite]; exact hOrth n j)
  have hZ' := hS.symm.quasiMeasurePreserving.ae_eq_comp hZ
  have hF0 : (F : ℝ × ℝ → ℂ) =ᵐ[volume] 0 := by
    refine hZ'.mono fun p hp => ?_
    simpa [Function.comp_def] using hp
  exact (Lp.eq_zero_iff_ae_eq_zero).2 hF0


/-- The `n`-th oscillator eigenfunction as a Schwartz map. -/
noncomputable def eigenSchwartz (Q : HarmonicOscillator) (n : ℕ) : 𝓢(ℝ, ℂ) :=
  smulLeftCLM ℂ (fun x : ℝ => ((1/√(2 ^ n * n !) * (1/ √(√Real.pi * Q.ξ)) *
      (Polynomial.aeval ((Q.ξ)⁻¹ * x) (Polynomial.physHermite n) : ℝ) : ℝ) : ℂ))
    (InnerProductSpace.gaussian ℂ
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 Q.ξ Q.ξ_pos.ne')) 0)

theorem eigenSchwartz_apply (Q : HarmonicOscillator) (n : ℕ) (x : ℝ) :
    eigenSchwartz Q n x = Q.eigenfunction n x := by
  rw [eigenSchwartz, smulLeftCLM_apply_apply (by fun_prop)]
  rw [HarmonicOscillator.eigenfunction_eq]
  simp
  have h1 : Q.ξ⁻¹ * x = x / Q.ξ := by ring
  have h2 : ((|x| : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
    rw [← ofReal_pow, sq_abs, ofReal_pow]
  have hξ : (Q.ξ : ℂ) ≠ 0 := ofReal_ne_zero.mpr Q.ξ_pos.ne'
  have hP : ((Polynomial.aeval (x / Q.ξ) (Polynomial.physHermite n) : ℝ) : ℂ) =
      ((Polynomial.physHermite n (x / Q.ξ) : ℝ) : ℂ) := rfl
  have hE : cexp (-(2⁻¹ * (((|x| : ℝ) : ℂ) * (Q.ξ : ℂ)⁻¹) ^ 2)) =
      cexp (-(x : ℂ) ^ 2 / (2 * (Q.ξ : ℂ) ^ 2)) := by
    congr 1
    rw [mul_pow, h2]
    field_simp
  rw [h1, hP, hE]
  ring


/-- Oscillator eigenfunctions are bounded. -/
theorem eigenfunction_bounded (Q : HarmonicOscillator) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖Q.eigenfunction n t‖ ≤ C :=
  ⟨SchwartzMap.seminorm ℂ 0 0 (eigenSchwartz Q n), apply_nonneg _ _, fun t => by
    rw [← eigenSchwartz_apply]; exact norm_le_seminorm ℂ _ t⟩

private lemma inner_toLp_eq_integral' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ p, starRingEnd ℂ (f p) * g p ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p hfp hgp
  simp [hfp, hgp, mul_comm]

theorem fourier_memLp_two {a : ℝ → ℂ} (hInt : Integrable a) (hL2 : MemLp a 2) :
    MemLp (𝓕 a) 2 :=
  (Lp.memLp _).ae_eq (FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hInt hL2)

private lemma toLp_fourier {a : ℝ → ℂ} (hInt : Integrable a) (hL2 : MemLp a 2) :
    (fourier_memLp_two hInt hL2).toLp (𝓕 a) = 𝓕 (hL2.toLp a) := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (fourier_memLp_two hInt hL2),
    FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hInt hL2] with y h1 h2
  rw [h1, h2]

/-- Inner-product Plancherel identity for the integral Fourier transform on `L¹ ∩ L²`. -/
theorem integral_conj_fourier_mul {a b : ℝ → ℂ} (ha : Integrable a) (ha2 : MemLp a 2)
    (hb : Integrable b) (hb2 : MemLp b 2) :
    ∫ y, starRingEnd ℂ (𝓕 a y) * 𝓕 b y = ∫ y, starRingEnd ℂ (a y) * b y := by
  have h := Lp.inner_fourier_eq (ha2.toLp a) (hb2.toLp b)
  rw [← toLp_fourier ha ha2, ← toLp_fourier hb hb2, inner_toLp_eq_integral',
    inner_toLp_eq_integral'] at h
  exact h

private lemma intNeg {a : ℝ → ℂ} (ha : Integrable a)
    (hn : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume) :
    Integrable (fun x => a (-x)) :=
  memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 ha).comp_measurePreserving hn)

private lemma integral_comp_neg' (f : ℝ → ℂ) : ∫ y, f (-y) = ∫ y, f y :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding f

/-- Inner-product Plancherel identity for the inverse integral Fourier transform. -/
theorem integral_conj_fourierInv_mul {a b : ℝ → ℂ} (ha : Integrable a) (ha2 : MemLp a 2)
    (hb : Integrable b) (hb2 : MemLp b 2) :
    ∫ y, starRingEnd ℂ (𝓕⁻ a y) * 𝓕⁻ b y = ∫ y, starRingEnd ℂ (a y) * b y := by
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  rw [Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_comp_neg,
    integral_conj_fourier_mul (intNeg ha hn) (ha2.comp_measurePreserving hn)
      (intNeg hb hn) (hb2.comp_measurePreserving hn)]
  exact integral_comp_neg' (fun y => starRingEnd ℂ (a y) * b y)

theorem fourierInv_memLp_two {a : ℝ → ℂ} (hInt : Integrable a) (hL2 : MemLp a 2) :
    MemLp (𝓕⁻ a) 2 := by
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact fourier_memLp_two (intNeg hInt hn) (hL2.comp_measurePreserving hn)

private lemma conj_fourierInv (a : ℝ → ℂ) (y : ℝ) :
    starRingEnd ℂ (𝓕⁻ a y) = 𝓕 (fun k => starRingEnd ℂ (a k)) y := by
  rw [Real.fourierInv_eq', Real.fourier_eq', ← integral_conj]
  congr 1
  funext k
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 2
  push_cast
  ring

/-- Multiplication formula: pairing an inverse transform with an integrable function. -/
theorem integral_conj_fourierInv_mul_eq {a g : ℝ → ℂ} (ha : Integrable a) (hg : Integrable g) :
    ∫ y, starRingEnd ℂ (𝓕⁻ a y) * g y = ∫ k, starRingEnd ℂ (a k) * 𝓕 g k := by
  simp_rw [conj_fourierInv]
  have hLcont : Continuous fun p : ℝ × ℝ => (innerₗ ℝ) p.1 p.2 := by
    simp only [innerₗ_apply_apply]; exact continuous_inner
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (L := innerₗ ℝ)
    (f := fun k => starRingEnd ℂ (a k)) (g := g) Real.continuous_fourierChar hLcont
    (by simpa using Complex.conjCLE.toContinuousLinearMap.integrable_comp ha) hg
  rw [flip_innerₗ] at h
  exact h

private lemma integral_norm_sq_of_conj (f : ℝ → ℂ) :
    ∫ y, starRingEnd ℂ (f y) * f y = ((∫ y, ‖f y‖ ^ 2 : ℝ) : ℂ) := by
  have e : ∀ z : ℂ, starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.conj_mul']; push_cast; rfl
  simp_rw [e]
  exact integral_complex_ofReal

theorem integral_norm_sq_fourierInv {a : ℝ → ℂ} (ha : Integrable a) (ha2 : MemLp a 2) :
    ∫ y, ‖𝓕⁻ a y‖ ^ 2 = ∫ k, ‖a k‖ ^ 2 := by
  have h := integral_conj_fourierInv_mul ha ha2 ha ha2
  rw [integral_norm_sq_of_conj, integral_norm_sq_of_conj] at h
  exact_mod_cast h

theorem integral_norm_sq_fourier {a : ℝ → ℂ} (ha : Integrable a) (ha2 : MemLp a 2) :
    ∫ y, ‖𝓕 a y‖ ^ 2 = ∫ k, ‖a k‖ ^ 2 := by
  have h := integral_conj_fourier_mul ha ha2 ha ha2
  rw [integral_norm_sq_of_conj, integral_norm_sq_of_conj] at h
  exact_mod_cast h

theorem continuous_shearedHermite (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) :
    Continuous (shearedHermite Q Q' c n j) :=
  ((Q.eigenfunction_continuous n).comp
    (continuous_fst.sub (continuous_const.mul continuous_snd))).mul
    ((Q'.eigenfunction_continuous j).comp continuous_snd)

theorem shearedHermite_slice_integrable (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) (x : ℝ) :
    Integrable (fun k => shearedHermite Q Q' c n j (x, k)) := by
  obtain ⟨C, -, hC⟩ := eigenfunction_bounded Q n
  refine Integrable.mono' ((Q'.eigenfunction_integrable j).norm.const_mul C)
    ((continuous_shearedHermite Q Q' c n j).comp (Continuous.prodMk_right x)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => ?_)
  simp only [shearedHermite, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

theorem shearedHermite_slice_memLp (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) (x : ℝ) :
    MemLp (fun k => shearedHermite Q Q' c n j (x, k)) 2 := by
  obtain ⟨C, hC0, hC⟩ := eigenfunction_bounded Q n
  have hg : MemLp (fun k => (C : ℂ) * Q'.eigenfunction j k) 2 :=
    (Q'.eigenfunction_memHS j).const_mul (C : ℂ)
  refine hg.of_le
    ((continuous_shearedHermite Q Q' c n j).comp (Continuous.prodMk_right x)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => ?_)
  simp only [shearedHermite, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC0]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

/-- Planar mode: the inverse Fourier transform in the momentum label of a sheared Hermite product,
`Ψ(x, y) = ∫ e^{2πiky} φₙ(x − c k) χⱼ(k) dk`. -/
noncomputable def planarMode (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) : ℝ × ℝ → ℂ :=
  fun p => 𝓕⁻ (fun k => shearedHermite Q Q' c n j (p.1, k)) p.2

theorem planarMode_apply (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) (x y : ℝ) :
    planarMode Q Q' c n j (x, y) = 𝓕⁻ (fun k => shearedHermite Q Q' c n j (x, k)) y := rfl

private lemma stronglyMeasurable_planarMode (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) :
    StronglyMeasurable (planarMode Q Q' c n j) := by
  have hF : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      (Real.fourierChar (inner ℝ q.2 q.1.2)) • shearedHermite Q Q' c n j (q.1.1, q.2)) := by
    refine (Real.continuous_fourierChar.comp
      (continuous_snd.inner (continuous_snd.comp continuous_fst))).smul ?_
    exact (continuous_shearedHermite Q Q' c n j).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h := hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  convert h using 1
  funext p
  simp only [planarMode, Real.fourierInv_eq]

private lemma integrable_sq_prod {F : ℝ × ℝ → ℂ} {G : ℝ × ℝ → ℂ}
    (hFm : AEStronglyMeasurable F (volume.prod volume))
    (hSlice : ∀ᵐ x : ℝ, Integrable (fun y => ‖F (x, y)‖ ^ 2))
    (hG : Integrable (fun p => ‖G p‖ ^ 2) (volume.prod volume))
    (hEq : ∀ᵐ x : ℝ, ∫ y, ‖F (x, y)‖ ^ 2 = ∫ k, ‖G (x, k)‖ ^ 2) :
    Integrable (fun p => ‖F p‖ ^ 2) (volume.prod volume) := by
  refine (integrable_prod_iff (hFm.norm.pow 2)).2 ⟨hSlice, ?_⟩
  refine hG.integral_prod_left.congr ?_
  filter_upwards [hEq] with x hx
  simpa using hx.symm

theorem planarMode_memLp (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) :
    MemLp (planarMode Q Q' c n j) 2 (volume : Measure (ℝ × ℝ)) := by
  have hm := (stronglyMeasurable_planarMode Q Q' c n j).aestronglyMeasurable
    (μ := (volume : Measure (ℝ × ℝ)))
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have hΦ := (memLp_two_iff_integrable_sq_norm
    (shearedHermite_memLp Q Q' c n j).aestronglyMeasurable).1
    (shearedHermite_memLp Q Q' c n j)
  rw [Measure.volume_eq_prod] at hm hΦ ⊢
  refine integrable_sq_prod hm (Filter.Eventually.of_forall fun x => ?_) hΦ
    (Filter.Eventually.of_forall fun x => ?_)
  · have h := fourierInv_memLp_two (shearedHermite_slice_integrable Q Q' c n j x)
      (shearedHermite_slice_memLp Q Q' c n j x)
    simp only [planarMode_apply]
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  · simp only [planarMode_apply]
    exact integral_norm_sq_fourierInv (shearedHermite_slice_integrable Q Q' c n j x)
      (shearedHermite_slice_memLp Q Q' c n j x)

set_option maxHeartbeats 600000 in
theorem planarMode_orthonormal (Q Q' : HarmonicOscillator) (c : ℝ) :
    Orthonormal ℂ (fun i : ℕ × ℕ => (planarMode_memLp Q Q' c i.1 i.2).toLp _) := by
  rw [orthonormal_iff_ite]
  rintro ⟨n, j⟩ ⟨n', j'⟩
  have hΦ := orthonormal_iff_ite.mp (shearedHermite_orthonormal Q Q' c) (n, j) (n', j')
  rw [inner_toLp_eq_integral'] at hΦ ⊢
  rw [← hΦ]
  have hP1 := planarMode_memLp Q Q' c n j
  have hP2 := planarMode_memLp Q Q' c n' j'
  have hS1 := shearedHermite_memLp Q Q' c n j
  have hS2 := shearedHermite_memLp Q Q' c n' j'
  have hI1 : Integrable (fun p => starRingEnd ℂ (planarMode Q Q' c n j p) *
      planarMode Q Q' c n' j' p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hP1.star.integrable_mul hP2).congr (Filter.Eventually.of_forall fun p => rfl)
  have hI2 : Integrable (fun p => starRingEnd ℂ (shearedHermite Q Q' c n j p) *
      shearedHermite Q Q' c n' j' p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hS1.star.integrable_mul hS2).congr (Filter.Eventually.of_forall fun p => rfl)
  show ∫ p, starRingEnd ℂ (planarMode Q Q' c n j p) * planarMode Q Q' c n' j' p =
    ∫ p, starRingEnd ℂ (shearedHermite Q Q' c n j p) * shearedHermite Q Q' c n' j' p
  rw [Measure.volume_eq_prod, integral_prod _ hI1, integral_prod _ hI2]
  congr 1
  funext x
  simp only [planarMode_apply]
  exact integral_conj_fourierInv_mul (shearedHermite_slice_integrable Q Q' c n j x)
    (shearedHermite_slice_memLp Q Q' c n j x) (shearedHermite_slice_integrable Q Q' c n' j' x)
    (shearedHermite_slice_memLp Q Q' c n' j' x)

/-- Fourier transform in the second variable, slice by slice. -/
noncomputable def partialFourier (g : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  fun p => 𝓕 (fun y => g (p.1, y)) p.2

theorem partialFourier_apply (g : ℝ × ℝ → ℂ) (x k : ℝ) :
    partialFourier g (x, k) = 𝓕 (fun y => g (x, y)) k := rfl

private lemma stronglyMeasurable_partialFourier {g : ℝ × ℝ → ℂ} (hg : StronglyMeasurable g) :
    StronglyMeasurable (partialFourier g) := by
  have hF : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
      (Real.fourierChar (-inner ℝ q.2 q.1.2)) • g (q.1.1, q.2)) := by
    refine ((Real.continuous_fourierChar.comp
      (continuous_snd.inner (continuous_snd.comp continuous_fst)).neg).stronglyMeasurable).smul ?_
    exact hg.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h := hF.integral_prod_right' (ν := (volume : Measure ℝ))
  convert h using 1
  funext p
  simp only [partialFourier, Real.fourier_eq]

private lemma slices_of {g : ℝ × ℝ → ℂ} (hgm : StronglyMeasurable g)
    (hgi : Integrable g (volume : Measure (ℝ × ℝ))) (hg2 : MemLp g 2 (volume : Measure (ℝ × ℝ))) :
    ∀ᵐ x : ℝ, Integrable (fun y => g (x, y)) ∧ MemLp (fun y => g (x, y)) 2 := by
  have hSq := (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).1 hg2
  rw [Measure.volume_eq_prod] at hgi hSq
  filter_upwards [hgi.prod_right_ae, hSq.prod_right_ae] with x h1 h2
  exact ⟨h1, (memLp_two_iff_integrable_sq_norm
    (hgm.comp_measurable measurable_prodMk_left).aestronglyMeasurable).2 h2⟩

private lemma partialFourier_memLp {g : ℝ × ℝ → ℂ} (hgm : StronglyMeasurable g)
    (hgi : Integrable g (volume : Measure (ℝ × ℝ))) (hg2 : MemLp g 2 (volume : Measure (ℝ × ℝ))) :
    MemLp (partialFourier g) 2 (volume : Measure (ℝ × ℝ)) := by
  have hm := (stronglyMeasurable_partialFourier hgm).aestronglyMeasurable
    (μ := (volume : Measure (ℝ × ℝ)))
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have hSq := (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).1 hg2
  have hS := slices_of hgm hgi hg2
  rw [Measure.volume_eq_prod] at hm hSq ⊢
  refine integrable_sq_prod hm ?_ hSq ?_
  · filter_upwards [hS] with x hx
    have h := fourier_memLp_two hx.1 hx.2
    simp only [partialFourier_apply]
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  · filter_upwards [hS] with x hx
    simp only [partialFourier_apply]
    exact integral_norm_sq_fourier hx.1 hx.2

private lemma integral_norm_sq_partialFourier {g : ℝ × ℝ → ℂ} (hgm : StronglyMeasurable g)
    (hgi : Integrable g (volume : Measure (ℝ × ℝ))) (hg2 : MemLp g 2 (volume : Measure (ℝ × ℝ))) :
    ∫ p, ‖partialFourier g p‖ ^ 2 = ∫ p, ‖g p‖ ^ 2 := by
  have hG := partialFourier_memLp hgm hgi hg2
  have h1 := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have h2 := (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).1 hg2
  have hS := slices_of hgm hgi hg2
  rw [Measure.volume_eq_prod] at h1 h2 ⊢
  rw [integral_prod _ h1, integral_prod _ h2]
  apply integral_congr_ae
  filter_upwards [hS] with x hx
  simp only [partialFourier_apply]
  exact integral_norm_sq_fourier hx.1 hx.2

private lemma inner_planarMode_eq {g : ℝ × ℝ → ℂ} (hgm : StronglyMeasurable g)
    (hgi : Integrable g (volume : Measure (ℝ × ℝ))) (hg2 : MemLp g 2 (volume : Measure (ℝ × ℝ)))
    (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) :
    ∫ p, starRingEnd ℂ (planarMode Q Q' c n j p) * g p =
      ∫ p, starRingEnd ℂ (shearedHermite Q Q' c n j p) * partialFourier g p := by
  have hI1 := (planarMode_memLp Q Q' c n j).star.integrable_mul hg2
  have hI2 := (shearedHermite_memLp Q Q' c n j).star.integrable_mul
    (partialFourier_memLp hgm hgi hg2)
  have hS := slices_of hgm hgi hg2
  have hI1' : Integrable (fun p => starRingEnd ℂ (planarMode Q Q' c n j p) * g p)
      (volume.prod volume) := by rw [← Measure.volume_eq_prod]; exact hI1
  have hI2' : Integrable (fun p => starRingEnd ℂ (shearedHermite Q Q' c n j p) *
      partialFourier g p) (volume.prod volume) := by rw [← Measure.volume_eq_prod]; exact hI2
  rw [Measure.volume_eq_prod, integral_prod _ hI1', integral_prod _ hI2']
  apply integral_congr_ae
  filter_upwards [hS] with x hx
  simp only [planarMode_apply, partialFourier_apply]
  exact integral_conj_fourierInv_mul_eq (shearedHermite_slice_integrable Q Q' c n j x) hx.1

private lemma norm_sq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂μ := by
  have h := inner_toLp_eq_integral' hf hf
  have e : ∀ z : ℂ, starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.conj_mul']; push_cast; rfl
  simp_rw [e] at h
  rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast Complex.ofReal_injective (by push_cast; exact h)

private lemma hilbertBasis_parseval {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (b : HilbertBasis ι ℂ E) (v : E) :
    ∑' i, ‖⟪b i, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 := by
  have h := b.tsum_inner_mul_inner v v
  have e : ∀ i, ⟪v, b i⟫_ℂ * ⟪b i, v⟫_ℂ = ((‖⟪b i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [← inner_conj_symm, Complex.conj_mul']; push_cast; rfl
  simp_rw [e] at h
  rw [← Complex.ofReal_tsum, inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (h.trans (Complex.ofReal_pow _ _).symm)

theorem planarMode_complete (Q Q' : HarmonicOscillator) (c : ℝ) :
    (Submodule.span ℂ (range (fun i : ℕ × ℕ =>
      (planarMode_memLp Q Q' c i.1 i.2).toLp _))).topologicalClosure = ⊤ := by
  set Ψ := fun i : ℕ × ℕ => (planarMode_memLp Q Q' c i.1 i.2).toLp (planarMode Q Q' c i.1 i.2)
    with hΨ
  let b := HilbertBasis.mk (shearedHermite_orthonormal Q Q' c) (shearedHermite_complete Q Q' c).ge
  have hb : ∀ i, b i = (shearedHermite_memLp Q Q' c i.1 i.2).toLp _ := fun i =>
    congrFun (HilbertBasis.coe_mk (shearedHermite_orthonormal Q Q' c)
      (shearedHermite_complete Q Q' c).ge) i
  have hPars : ∀ s : Lp.simpleFunc ℂ 2 (volume : Measure (ℝ × ℝ)),
      ∑' i, ‖⟪Ψ i, (s : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))⟫_ℂ‖ ^ 2 =
        ‖(s : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))‖ ^ 2 := by
    intro s
    have hg2 := Lp.simpleFunc.memLp s
    have hgi : Integrable (Lp.simpleFunc.toSimpleFunc s) (volume : Measure (ℝ × ℝ)) :=
      (SimpleFunc.memLp_iff_integrable (by norm_num)).1 hg2
    have hgm := (Lp.simpleFunc.toSimpleFunc s).stronglyMeasurable
    have hs : (s : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) = hg2.toLp _ := by
      apply Lp.ext
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun s, hg2.coeFn_toLp] with p h1 h2
      rw [h2, h1]
    have hG := partialFourier_memLp hgm hgi hg2
    have hcoef : ∀ i, ⟪Ψ i, (s : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))⟫_ℂ = ⟪b i, hG.toLp _⟫_ℂ := by
      intro i
      rw [hs, hb, hΨ]
      dsimp only
      rw [inner_toLp_eq_integral', inner_toLp_eq_integral']
      exact inner_planarMode_eq hgm hgi hg2 Q Q' c i.1 i.2
    simp_rw [hcoef, hilbertBasis_parseval]
    rw [hs, norm_sq_toLp, norm_sq_toLp]
    exact integral_norm_sq_partialFourier hgm hgi hg2
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  have hOrth : ∀ i, ⟪Ψ i, f⟫_ℂ = 0 := fun i =>
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ f).mp hf _ (Submodule.subset_span ⟨i, rfl⟩))
  have hKey : ∀ s : Lp.simpleFunc ℂ 2 (volume : Measure (ℝ × ℝ)),
      ‖(s : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))‖ ≤
        ‖(s : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) - f‖ := by
    intro s
    have h2 : ∑' i, ‖⟪Ψ i, (s : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) - f⟫_ℂ‖ ^ 2 ≤
        ‖(s : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) - f‖ ^ 2 :=
      (planarMode_orthonormal Q Q' c).tsum_inner_products_le _
    have h3 : ∀ i, ⟪Ψ i, (s : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) - f⟫_ℂ =
        ⟪Ψ i, (s : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))⟫_ℂ := fun i => by
      rw [inner_sub_right, hOrth i, sub_zero]
    simp_rw [h3] at h2
    rw [hPars s] at h2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  by_contra hne
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hne
  obtain ⟨s, hs⟩ := Metric.denseRange_iff.1
    (Lp.simpleFunc.denseRange (E := ℂ) (μ := (volume : Measure (ℝ × ℝ))) (p := 2)
      ENNReal.ofNat_ne_top) f (‖f‖ / 3) (by positivity)
  rw [dist_eq_norm] at hs
  have h1 := hKey s
  have h2 : ‖f‖ ≤ ‖(s : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))‖ +
      ‖f - (s : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))‖ := norm_le_insert' _ _
  rw [norm_sub_rev (s : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) f] at h1
  linarith

private lemma norm_iteratedFDeriv_comp_fst_le (f : 𝓢(ℝ, ℂ)) (i : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => f q.1) p‖ ≤ ‖iteratedFDeriv ℝ i f p.1‖ := by
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right (f.smooth ⊤) p
    (i := i) (mod_cast le_top)
  change ‖iteratedFDeriv ℝ i (f ∘ (ContinuousLinearMap.fst ℝ ℝ ℝ)) p‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)

private lemma norm_iteratedFDeriv_comp_snd_le (f : 𝓢(ℝ, ℂ)) (i : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => f q.2) p‖ ≤ ‖iteratedFDeriv ℝ i f p.2‖ := by
  have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right (f.smooth ⊤) p
    (i := i) (mod_cast le_top)
  change ‖iteratedFDeriv ℝ i (f ∘ (ContinuousLinearMap.snd ℝ ℝ ℝ)) p‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)

private lemma norm_pow_le_add (p : ℝ × ℝ) (k : ℕ) : ‖p‖ ^ k ≤ ‖p.1‖ ^ k + ‖p.2‖ ^ k := by
  rw [Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

/-- Schwartz decay of the tensor product `(ξ, k) ↦ f ξ g k` of two Schwartz functions on `ℝ`. -/
theorem schwartzTensor_decay (f g : 𝓢(ℝ, ℂ)) (k n : ℕ) : ∃ C : ℝ, ∀ p : ℝ × ℝ,
    ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => f q.1 * g q.2) p‖ ≤ C := by
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    (SchwartzMap.seminorm ℝ k i f * SchwartzMap.seminorm ℝ 0 (n - i) g +
     SchwartzMap.seminorm ℝ 0 i f * SchwartzMap.seminorm ℝ k (n - i) g), fun p => ?_⟩
  have hL := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ((⊤ : ℕ∞) : WithTop ℕ∞))
    ((f.smooth ⊤).comp contDiff_fst) ((g.smooth ⊤).comp contDiff_snd) p (n := n)
    (mod_cast le_top)
  calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => f q.1 * g q.2) p‖
      ≤ (‖p.1‖ ^ k + ‖p.2‖ ^ k) * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => f q.1) p‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun q : ℝ × ℝ => g q.2) p‖ :=
        mul_le_mul (norm_pow_le_add p k) hL (norm_nonneg _) (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ((‖p.1‖ ^ k * ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => f q.1) p‖) *
            ‖iteratedFDeriv ℝ (n - i) (fun q : ℝ × ℝ => g q.2) p‖ +
           ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => f q.1) p‖ *
            (‖p.2‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (fun q : ℝ × ℝ => g q.2) p‖)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have a1 := norm_iteratedFDeriv_comp_fst_le f i p
        have a2 := norm_iteratedFDeriv_comp_snd_le g (n - i) p
        have b1 := SchwartzMap.le_seminorm ℝ k i f p.1
        have b2 := SchwartzMap.le_seminorm ℝ k (n - i) g p.2
        have c1 := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f i p.1
        have c2 := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g (n - i) p.2
        refine add_le_add ?_ ?_
        · refine mul_le_mul ((mul_le_mul_of_nonneg_left a1 (by positivity)).trans b1)
            (a2.trans c2) (norm_nonneg _) (apply_nonneg _ _)
        · refine mul_le_mul (a1.trans c1)
            ((mul_le_mul_of_nonneg_left a2 (by positivity)).trans b2) (by positivity)
            (apply_nonneg _ _)

/-- The tensor product `(ξ, k) ↦ f ξ g k` of two Schwartz functions on `ℝ`, a Schwartz function
on `ℝ × ℝ`. -/
noncomputable def schwartzTensor (f g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ × ℝ, ℂ) where
  toFun p := f p.1 * g p.2
  smooth' := (f.smooth'.comp contDiff_fst).mul (g.smooth'.comp contDiff_snd)
  decay' := schwartzTensor_decay f g

end Coelestis.AdvancedQuantum
