import LandauDamping.Book.Independent.ScatteringProfile
import LandauDamping.Book.Independent.FiniteSynthesisLp
import AnalysisBase.LinearAlgebra.MultilinearBasisBounds
import AnalysisBase.Analysis.PolyExpSharp
import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.MixedHomogeneity

/-!
# Derivative `L²` infrastructure for finite Gevrey synthesis

The first step in upgrading scalar synthesis `L²` control to the full physical Sobolev class is
a finite-coordinate control of the norm of every iterated derivative.  It is stated for an
arbitrary finite-dimensional real inner-product space and an arbitrary orthonormal basis.
-/

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace MeasureTheory Filter
open scoped BigOperators ContDiff FourierTransform

noncomputable section

/-- The physical position-velocity product space. -/
abbrev PhysicalPhaseSpace (d : ℕ) := (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)

/-- A fixed orthonormal basis of the finite-dimensional physical phase space. -/
noncomputable def physicalPhaseBasis (d : ℕ) :
    Module.Basis (Fin (Module.finrank ℝ (PhysicalPhaseSpace d))) ℝ (PhysicalPhaseSpace d) :=
  Module.finBasis ℝ (PhysicalPhaseSpace d)

/-- The full norm of a physical `n`-linear derivative is controlled by its finitely many fixed
basis evaluations. -/
theorem physicalDerivativeNorm_le_basisNormSum {d n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => PhysicalPhaseSpace d) ℂ) :
    ‖A‖ ≤ ContinuousMultilinearMap.finiteBasisNormSum (physicalPhaseBasis d) n A :=
  ContinuousMultilinearMap.opNorm_le_finiteBasisNormSum (physicalPhaseBasis d) n A

private theorem bracket_eq_mixedBracket_deriv {d : ℕ} (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin d)) : bracket k eta = mixedBracket k eta := by
  simp only [bracket, mixedBracket, freqSq, latticeNorm_sq]

/-- A measurable polynomially bounded multiplier preserves finite weighted coefficient energy
after losing half of a positive Gevrey radius. -/
theorem FiniteGevreyCoeff.of_norm_le_poly_mul
    {d n : ℕ} {lam s C : ℝ}
    {b c : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hb : FiniteGevreyCoeff lam s b) (hlam : 0 < lam) (hs : 0 < s)
    (hC : 0 ≤ C)
    (hcmeas : AEStronglyMeasurable (Function.uncurry c) (Measure.count.prod volume))
    (hc : ∀ k eta, ‖c k eta‖ ≤ C * mixedBracket k eta ^ (n : ℝ) * ‖b k eta‖) :
    FiniteGevreyCoeff (lam / 2) s c := by
  refine ⟨hcmeas, ?_⟩
  let K : ℝ := (((n : ℝ) / s / (lam / 2)) ^ ((n : ℝ) / s)) *
    Real.exp (-((n : ℝ) / s))
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.exp_pos _).le
  have hpoint : ∀ p : CoeffIndex d d,
      gevWeight (lam / 2) s p.1 p.2 * ‖c p.1 p.2‖ ≤
        (C * K) * (gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖) := by
    intro p
    let X : ℝ := mixedBracket p.1 p.2
    have hX : 0 ≤ X := mixedBracket_nonneg _ _
    have habsorb : X ^ (n : ℝ) * Real.exp (-((lam / 2) * X ^ s)) ≤ K := by
      exact Analysis.rpow_mul_exp_neg_rpow_le (p := (n : ℝ)) (lam := lam / 2)
        (s := s) (u := X) (by positivity) (by positivity) hs hX
    simp only [gevWeight, bracket_eq_mixedBracket_deriv]
    change Real.exp ((lam / 2) * X ^ s) * ‖c p.1 p.2‖ ≤
      (C * K) * (Real.exp (lam * X ^ s) * ‖b p.1 p.2‖)
    have hexp : Real.exp ((lam / 2) * X ^ s) =
        Real.exp (-((lam / 2) * X ^ s)) * Real.exp (lam * X ^ s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp ((lam / 2) * X ^ s) * ‖c p.1 p.2‖
          ≤ Real.exp ((lam / 2) * X ^ s) *
              (C * X ^ (n : ℝ) * ‖b p.1 p.2‖) := by
            gcongr
            exact hc p.1 p.2
      _ = C * (X ^ (n : ℝ) * Real.exp (-((lam / 2) * X ^ s))) *
            (Real.exp (lam * X ^ s) * ‖b p.1 p.2‖) := by
            rw [hexp]
            ring
      _ ≤ (C * K) * (Real.exp (lam * X ^ s) * ‖b p.1 p.2‖) := by
            gcongr
  have hsq : ∀ p : CoeffIndex d d,
      ENNReal.ofReal ((gevWeight (lam / 2) s p.1 p.2 * ‖c p.1 p.2‖) ^ 2) ≤
        ENNReal.ofReal ((C * K) ^ 2) *
          ENNReal.ofReal ((gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖) ^ 2) := by
    intro p
    rw [← ENNReal.ofReal_mul (sq_nonneg (C * K))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_pow] using pow_le_pow_left₀
      (mul_nonneg (gevWeight_pos _ _ _ _).le (norm_nonneg _)) (hpoint p) 2
  have hle : (∫⁻ p, ENNReal.ofReal
      ((gevWeight (lam / 2) s p.1 p.2 * ‖c p.1 p.2‖) ^ 2)
      ∂(Measure.count.prod volume)) ≤
      ENNReal.ofReal ((C * K) ^ 2) *
        (∫⁻ p, ENNReal.ofReal
          ((gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖) ^ 2)
          ∂(Measure.count.prod volume)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hsq
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.2) hle

/-- The exact mixed-frequency coefficient produced by evaluating the `n`th Fourier derivative
on fixed physical directions. -/
noncomputable def fixedDirectionDerivCoeff {d n : ℕ}
    (b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (w : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (-((2 * Real.pi : ℂ) * Complex.I)) ^ n *
    (∏ i, (sourceSynthesisPairing (d := d) (mixedFreqEmbed (k, eta)) (w i) : ℂ)) * b k eta

theorem norm_fixedDirectionDerivCoeff_le {d n : ℕ}
    (b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (w : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖fixedDirectionDerivCoeff b w k eta‖ ≤
      ((2 * Real.pi * ‖sourceSynthesisPairing (d := d)‖) ^ n * ∏ i, ‖w i‖) *
        mixedBracket k eta ^ (n : ℝ) * ‖b k eta‖ := by
  have hconst : ‖-((2 * Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one]
    norm_num [Complex.norm_def, abs_of_nonneg Real.pi_nonneg]
  rw [fixedDirectionDerivCoeff, norm_mul, norm_mul, norm_pow, hconst]
  have hpair : ∀ i, ‖(sourceSynthesisPairing (d := d)
      (mixedFreqEmbed (k, eta)) (w i) : ℂ)‖ ≤
      ‖sourceSynthesisPairing (d := d)‖ * mixedBracket k eta * ‖w i‖ := by
    intro i
    rw [Complex.norm_real]
    exact (sourceSynthesisPairing (d := d)).le_opNorm₂ _ _ |>.trans (by
      gcongr
      exact norm_mixedFreqEmbed_le (k, eta))
  have hprod : ‖∏ i, (sourceSynthesisPairing (d := d)
      (mixedFreqEmbed (k, eta)) (w i) : ℂ)‖ ≤
      ∏ i, (‖sourceSynthesisPairing (d := d)‖ * mixedBracket k eta * ‖w i‖) := by
    exact (Finset.norm_prod_le Finset.univ fun i =>
      (sourceSynthesisPairing (d := d) (mixedFreqEmbed (k, eta)) (w i) : ℂ)).trans
        (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hpair i))
  calc
    (2 * Real.pi) ^ n * ‖∏ i, (sourceSynthesisPairing (d := d)
        (mixedFreqEmbed (k, eta)) (w i) : ℂ)‖ * ‖b k eta‖
        ≤ (2 * Real.pi) ^ n *
            (∏ i, (‖sourceSynthesisPairing (d := d)‖ * mixedBracket k eta * ‖w i‖)) *
              ‖b k eta‖ := by
          gcongr
    _ = ((2 * Real.pi * ‖sourceSynthesisPairing (d := d)‖) ^ n * ∏ i, ‖w i‖) *
          mixedBracket k eta ^ (n : ℝ) * ‖b k eta‖ := by
          rw [Real.rpow_natCast]
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          ring

/-- The explicit finite cost of absorbing an order-`n` polynomial multiplier while losing half
of a positive Gevrey radius. -/
noncomputable def fixedDirectionGevreyAbsorbConst (n : ℕ) (lam s : ℝ) : ℝ :=
  (((n : ℝ) / s / (lam / 2)) ^ ((n : ℝ) / s)) * Real.exp (-((n : ℝ) / s))

theorem fixedDirectionGevreyAbsorbConst_nonneg (n : ℕ) {lam s : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) :
    0 ≤ fixedDirectionGevreyAbsorbConst n lam s := by
  unfold fixedDirectionGevreyAbsorbConst
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

/-- Quantitative half-radius estimate for a fixed-direction derivative multiplier. -/
theorem ennMixedL2_fixedDirectionDerivCoeff_le {d n : ℕ} {lam s : ℝ}
    (b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hlam : 0 < lam) (hs : 0 < s)
    (w : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    ennMixedL2 (fun k eta => ENNReal.ofReal (gevWeight (lam / 2) s k eta) *
        ‖fixedDirectionDerivCoeff b w k eta‖ₑ) ≤
      ENNReal.ofReal
          (((2 * Real.pi * ‖sourceSynthesisPairing (d := d)‖) ^ n * ∏ i, ‖w i‖) *
            fixedDirectionGevreyAbsorbConst n lam s) *
        ennMixedL2 (fun k eta => ENNReal.ofReal (gevWeight lam s k eta) * ‖b k eta‖ₑ) := by
  let C : ℝ := (2 * Real.pi * ‖sourceSynthesisPairing (d := d)‖) ^ n * ∏ i, ‖w i‖
  let K : ℝ := fixedDirectionGevreyAbsorbConst n lam s
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (by positivity) _)
    (Finset.prod_nonneg fun i _ => norm_nonneg (w i))
  have hK : 0 ≤ K := fixedDirectionGevreyAbsorbConst_nonneg n hlam hs
  have hpoint : ∀ k eta,
      ENNReal.ofReal (gevWeight (lam / 2) s k eta) *
          ‖fixedDirectionDerivCoeff b w k eta‖ₑ ≤
        ENNReal.ofReal (C * K) *
          (ENNReal.ofReal (gevWeight lam s k eta) * ‖b k eta‖ₑ) := by
    intro k eta
    let X : ℝ := mixedBracket k eta
    have hX : 0 ≤ X := mixedBracket_nonneg _ _
    have habsorb : X ^ (n : ℝ) * Real.exp (-((lam / 2) * X ^ s)) ≤ K := by
      exact Analysis.rpow_mul_exp_neg_rpow_le (p := (n : ℝ)) (lam := lam / 2)
        (s := s) (u := X) (by positivity) (by positivity) hs hX
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
    rw [← ENNReal.ofReal_mul (gevWeight_pos _ _ _ _).le,
      ← ENNReal.ofReal_mul (gevWeight_pos _ _ _ _).le,
      ← ENNReal.ofReal_mul (mul_nonneg hC hK)]
    apply ENNReal.ofReal_le_ofReal
    simp only [gevWeight, bracket_eq_mixedBracket_deriv]
    change Real.exp ((lam / 2) * X ^ s) * ‖fixedDirectionDerivCoeff b w k eta‖ ≤
      C * K * (Real.exp (lam * X ^ s) * ‖b k eta‖)
    have hexp : Real.exp ((lam / 2) * X ^ s) =
        Real.exp (-((lam / 2) * X ^ s)) * Real.exp (lam * X ^ s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ Real.exp ((lam / 2) * X ^ s) * (C * X ^ (n : ℝ) * ‖b k eta‖) := by
        gcongr
        exact norm_fixedDirectionDerivCoeff_le b w k eta
      _ = C * (X ^ (n : ℝ) * Real.exp (-((lam / 2) * X ^ s))) *
          (Real.exp (lam * X ^ s) * ‖b k eta‖) := by rw [hexp]; ring
      _ ≤ C * K * (Real.exp (lam * X ^ s) * ‖b k eta‖) := by gcongr
  calc
    _ ≤ ennMixedL2 (fun k eta => ENNReal.ofReal (C * K) *
        (ENNReal.ofReal (gevWeight lam s k eta) * ‖b k eta‖ₑ)) := ennMixedL2_mono hpoint
    _ = ENNReal.ofReal (C * K) *
        ennMixedL2 (fun k eta => ENNReal.ofReal (gevWeight lam s k eta) * ‖b k eta‖ₑ) :=
      CylinderFourier.ennMixedL2_const_mul_of_ne_top ENNReal.ofReal_ne_top _
    _ = _ := rfl

/-- Fixed-direction Fourier derivative coefficients retain finite Gevrey energy at half radius. -/
theorem FiniteGevreyCoeff.fixedDirectionDerivCoeff {d n : ℕ} {lam s : ℝ}
    {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hb : FiniteGevreyCoeff lam s b) (hlam : 0 < lam) (hs : 0 < s)
    (w : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    FiniteGevreyCoeff (lam / 2) s (fixedDirectionDerivCoeff b w) := by
  let C : ℝ := (2 * Real.pi * ‖sourceSynthesisPairing (d := d)‖) ^ n * ∏ i, ‖w i‖
  refine FiniteGevreyCoeff.of_norm_le_poly_mul (n := n) (C := C) hb hlam hs ?_ ?_ ?_
  · dsimp [C]
    exact mul_nonneg (pow_nonneg (by positivity) _)
      (Finset.prod_nonneg fun i _ => norm_nonneg (w i))
  · apply AEStronglyMeasurable.mul _ hb.1
    apply AEStronglyMeasurable.const_mul
    have hi : ∀ i : Fin n, AEStronglyMeasurable
        (fun p : CoeffIndex d d =>
          ((sourceSynthesisPairing (d := d) (mixedFreqEmbed p) (w i) : ℝ) : ℂ))
        (Measure.count.prod volume) := by
      intro i
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((sourceSynthesisPairing (d := d)).continuous₂.comp_aestronglyMeasurable₂
          (measurableEmbedding_mixedFreqEmbed (d := d)).measurable.aestronglyMeasurable
          aestronglyMeasurable_const)
    have hp := (Finset.univ : Finset (Fin n)).aestronglyMeasurable_prod fun i _ => hi i
    exact hp.congr (Filter.Eventually.of_forall fun p => by
      simp only [Finset.prod_apply])
  · exact norm_fixedDirectionDerivCoeff_le b w

/-- Half-radius weighted coefficient convergence is preserved by every fixed-direction
derivative multiplier. -/
theorem tendsto_ennMixedL2_fixedDirectionDerivCoeff {I : Type*} {l : Filter I}
    [Filter.NeBot l] {d n : ℕ} {lam s : ℝ}
    (b : I → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hlam : 0 < lam) (hs : 0 < s)
    (hfin : ∀ i, FiniteGevreyCoeff lam s (b i))
    (w : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (ht : Filter.Tendsto (fun i =>
      (ennMixedL2 (fun k eta => ENNReal.ofReal (gevWeight lam s k eta) *
        ‖b i k eta‖ₑ)).toReal) l (nhds 0)) :
    Filter.Tendsto (fun i =>
      (ennMixedL2 (fun k eta => ENNReal.ofReal (gevWeight (lam / 2) s k eta) *
        ‖fixedDirectionDerivCoeff (b i) w k eta‖ₑ)).toReal) l (nhds 0) := by
  let R : ENNReal := ENNReal.ofReal
    (((2 * Real.pi * ‖sourceSynthesisPairing (d := d)‖) ^ n * ∏ i, ‖w i‖) *
      fixedDirectionGevreyAbsorbConst n lam s)
  refine squeeze_zero' (g := fun i => R.toReal *
      (ennMixedL2 (fun k eta => ENNReal.ofReal (gevWeight lam s k eta) *
        ‖b i k eta‖ₑ)).toReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ ?_
  · exact Filter.Eventually.of_forall fun i => by
      obtain ⟨_hle, _hmajor, hbase⟩ :=
        (hfin i).lintegral_eLpNorm_fibre_le_weighted_and_ne_top hlam hs
      have hR : R ≠ ⊤ := ENNReal.ofReal_ne_top
      have hbound := ennMixedL2_fixedDirectionDerivCoeff_le (b i) hlam hs w
      have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hR hbase) hbound
      simpa only [R, ENNReal.toReal_mul] using hr
  · simpa using tendsto_const_nhds.mul ht

/-- Evaluating the `n`th derivative of the transported Fourier integral on fixed directions is
the Fourier integral of the exact direction-product multiplier. -/
theorem iteratedFDeriv_mixedFourierIntegral_apply {d n : ℕ} {lam s : ℝ}
    {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hb : FiniteGevreyCoeff lam s b) (hlam : 0 < lam) (hs : 0 < s)
    (w : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n (mixedFourierIntegral b) z w =
      mixedFourierIntegral (fixedDirectionDerivCoeff b w) z := by
  have hpoly : ∀ r : ℕ, Integrable (fun p : CoeffIndex d d =>
      mixedBracket p.1 p.2 ^ (r : ℝ) * ‖b p.1 p.2‖) (coeffMeasure d d) :=
    fun r => hb.integrable_poly_mul hlam hs r
  have hmom : ∀ r : ℕ, Integrable (fun y => ‖y‖ ^ r * ‖mixedCoeffExtend b y‖)
      (mixedFreqMeasure (d := d)) := fun r =>
    integrable_mixedCoeffExtend_moment r hb.1 (hpoly r)
  have hder := congrFun (VectorFourier.iteratedFDeriv_fourierIntegral
    (N := (⊤ : ℕ∞)) (sourceSynthesisPairing (d := d))
    (fun r _ => hmom r) (aestronglyMeasurable_mixedCoeffExtend hb.1)
    (n := n) (by simp)) z
  rw [mixedFourierIntegral]
  change (iteratedFDeriv ℝ n
      (VectorFourier.fourierIntegral 𝐞 (mixedFreqMeasure (d := d))
        (sourceSynthesisPairing (d := d)).toLinearMap₁₂ (mixedCoeffExtend b)) z) w = _
  rw [hder]
  have hint : Integrable (fun y => VectorFourier.fourierPowSMulRight
      (sourceSynthesisPairing (d := d)) (mixedCoeffExtend b) y n)
      (mixedFreqMeasure (d := d)) :=
    VectorFourier.integrable_fourierPowSMulRight _ (hmom n)
      (aestronglyMeasurable_mixedCoeffExtend hb.1)
  rw [Real.fourierIntegral_continuousMultilinearMap_apply' hint]
  rw [VectorFourier.fourierIntegral, integral_mixedFreqMeasure]
  rw [VectorFourier.fourierIntegral, integral_mixedFreqMeasure]
  apply integral_congr_ae
  filter_upwards [] with p
  simp only [VectorFourier.fourierPowSMulRight_apply, mixedCoeffExtend_embed,
    fixedDirectionDerivCoeff]
  congr 1
  have hrs : (∏ i, sourceSynthesisPairing (d := d) (mixedFreqEmbed p) (w i)) • b p.1 p.2 =
      ((∏ i, sourceSynthesisPairing (d := d) (mixedFreqEmbed p) (w i) : ℝ) : ℂ) *
        b p.1 p.2 :=
    Complex.real_smul
  calc
    (-((2 * Real.pi : ℂ) * Complex.I)) ^ n •
          (∏ i, sourceSynthesisPairing (d := d) (mixedFreqEmbed p) (w i)) • b p.1 p.2
        = (-((2 * Real.pi : ℂ) * Complex.I)) ^ n •
          (((∏ i, sourceSynthesisPairing (d := d) (mixedFreqEmbed p) (w i) : ℝ) : ℂ) *
            b p.1 p.2) := congrArg _ hrs
    _ = _ := by
      simp only [smul_eq_mul]
      push_cast
      ring

/-- The fixed-direction `n`th derivative of `synth b` is synthesized by the exact
direction-product Fourier multiplier. -/
theorem isMixedSynthesis_iteratedFDeriv_synth_fixedDirections
    {d n : ℕ} {lam s : ℝ}
    {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hb : FiniteGevreyCoeff lam s b) (hlam : 0 < lam) (hs : 0 < s)
    (w : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsMixedSynthesis (fixedDirectionDerivCoeff b w)
      (fun x v => iteratedFDeriv ℝ n
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          synth b (fun i => z.1 i) z.2) (xToEuclidean x, v) w) := by
  let c : ℂ := ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ)
  have hpoly : ∀ r : ℕ, Integrable (fun p : CoeffIndex d d =>
      mixedBracket p.1 p.2 ^ (r : ℝ) * ‖b p.1 p.2‖) (coeffMeasure d d) :=
    fun r => hb.integrable_poly_mul hlam hs r
  have hnorm : Integrable (fun p : CoeffIndex d d => ‖b p.1 p.2‖)
      (coeffMeasure d d) := by simpa using hpoly 0
  have hmom : ∀ r : ℕ, Integrable (fun z => ‖z‖ ^ r * ‖mixedCoeffExtend b z‖)
      (mixedFreqMeasure (d := d)) := fun r =>
    integrable_mixedCoeffExtend_moment r hb.1 (hpoly r)
  have hfourier : ContDiff ℝ ∞ (mixedFourierIntegral b) :=
    VectorFourier.contDiff_fourierIntegral (L := sourceSynthesisPairing (d := d))
      (fun r _ => hmom r)
  have hrecon : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      synth b (fun i => z.1 i) z.2) = fun z => c * mixedFourierIntegral b z := by
    funext z
    rw [mixedFourierIntegral_eq_tsum hb.1 hnorm z.1 z.2]
    rfl
  have hcfin := hb.fixedDirectionDerivCoeff hlam hs w
  have hcint : Integrable (Function.uncurry (fixedDirectionDerivCoeff b w))
      (coeffMeasure d d) := hcfin.integrable (by positivity) hs
  intro x v
  rw [hrecon]
  change (iteratedFDeriv ℝ n (fun z => c • mixedFourierIntegral b z)
      (xToEuclidean x, v)) w = _
  rw [iteratedFDeriv_const_smul_apply'
    ((hfourier.of_le (by exact_mod_cast le_top)).contDiffAt)]
  change c • (iteratedFDeriv ℝ n (mixedFourierIntegral b) (xToEuclidean x, v) w) = _
  rw [iteratedFDeriv_mixedFourierIntegral_apply hb hlam hs w]
  rw [mixedFourierIntegral_eq_tsum hcfin.1
    (hcint.norm.congr (Filter.Eventually.of_forall fun _ => rfl))
    (xToEuclidean x) v]
  have hx : (fun i => (xToEuclidean x) i) = x := rfl
  rw [hx]
  dsimp [c]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  ring

end

end LandauDamping.IndepMV
