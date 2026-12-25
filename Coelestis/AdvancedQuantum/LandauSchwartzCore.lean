import Coelestis.AdvancedQuantum.LandauPlanarBasis
import Coelestis.AdvancedQuantum.LandauMagneticTranslation

/-!
# QA-19 · Landau levels on the plane: the differential Hamiltonian on Schwartz space and its closure

Spinless particle of charge `e > 0` and mass `m > 0` in the plane, uniform field `B > 0`, Landau
gauge `A = (0, B x)` (QA-37 conventions, `α = 0`). `LandauPlanarBasis` defines
`landauPlanarHamiltonian`, the operator defined diagonal in the planar Landau basis `Ψ_{n,j}` on its
algebraic span. This file identifies its closure with the closure of the differential operator on
Schwartz space. The headline result of QA-19 is `landauSchwartzHamiltonian_spectral`. Statements, assumptions and
what is not covered are in `CoelestisStatements/AdvancedQuantum/LandauSchwartzCore.lean`.

**Proof sketch.**
* Each `Ψ_{n,j}(x, y) = ∫ e^{2πiky} φₙ(x − ck) χⱼ(k) dk` is a Schwartz function on `ℝ²`. It is the
  two-dimensional inverse Fourier transform of `e^{−2πicξk} φ̂ₙ(ξ) χⱼ(k)`. The tensor product of
  two one-dimensional Schwartz functions is Schwartz (Leibniz bound on iterated derivatives). The
  chirp has temperate growth. Mathlib's Fourier transform on `𝓢(ℂ, ℂ)` with `ℂ ≅ ℝ²`, Fubini and
  one-dimensional Fourier inversion recover the wave-packet integral.
* `Πₓ = −iħ∂ₓ`, `Π_y = −iħ∂_y − eBx` and `H = (Πₓ² + Π_y²)/(2m)` are continuous linear maps on
  `𝓢(ℝ², ℂ)` that agree pointwise with `magneticHamiltonian 0 m e B`. `Πₓ` and `Π_y` are symmetric
  for the `L²` pairing by Mathlib's Schwartz integration by parts, hence so is `H`.
* The Schwartz-space operator `L` on `L²(ℝ²)` is densely defined and symmetric. It extends the
  diagonal operator `D`, because each `Ψ_{n,j}` is Schwartz and `L Ψ_{n,j} = ħω_c(n + 1/2) Ψ_{n,j}`.
  Then `D̄ ≤ L̄ ≤ L̄† ≤ D̄† = D̄`, since `D` is essentially self-adjoint, so `L̄ = D̄`.
* Magnetic translates of `Ψ_{n,j}`: the magnetic translations are those of QA-46
  (`LandauMagneticTranslation`, gauge `α = 0`); its commutation `[H, T] = 0` on `C²` functions,
  applied to the Schwartz function `Ψ_{n,j}`, gives the eigen-equation at the same energy.

`schwartzTensor` and `schwartzTensor_decay` are in
`CoelestisShared.AdvancedQuantum.LandauPlanarModes`, one copy for both trees.

Catalogue: QA-19 (proposed propositions in the round report).
-/

set_option autoImplicit false

open MeasureTheory Set Complex SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace Nat

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension Constants

@[simp]
theorem schwartzTensor_apply (f g : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) :
    schwartzTensor f g p = f p.1 * g p.2 := rfl

/-- The chirp `(ξ, k) ↦ e^{−2πi c ξ k}`. -/
noncomputable def chirp (c : ℝ) (p : ℝ × ℝ) : ℂ :=
  cexp (((-2 * Real.pi * c * (p.1 * p.2) : ℝ) : ℂ) * I)

/-- The chirp has temperate growth, so multiplication by it preserves Schwartz space. -/
theorem chirp_hasTemperateGrowth (c : ℝ) : (chirp c).HasTemperateGrowth := by
  have hfst : (fun p : ℝ × ℝ => p.1).HasTemperateGrowth :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth
  have hsnd : (fun p : ℝ × ℝ => p.2).HasTemperateGrowth :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth
  have hq : (fun p : ℝ × ℝ => -2 * Real.pi * c * (p.1 * p.2)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (-2 * Real.pi * c)).mul (hfst.mul hsnd)
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hq

/-- The planar wave packet `(x, y) ↦ ∫ e^{2πiky} u(x − c k) w(k) dk` as a Schwartz function on
the plane: the two-dimensional inverse Fourier transform of `e^{−2πicξk} û(ξ) w(k)`. -/
noncomputable def wavePacketSchwartz (c : ℝ) (u w : 𝓢(ℝ, ℂ)) : 𝓢(ℝ × ℝ, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ Complex.equivRealProdCLM.symm
    (𝓕⁻ (compCLMOfContinuousLinearEquiv ℂ Complex.equivRealProdCLM
      (smulLeftCLM ℂ (chirp c) (schwartzTensor (𝓕 u) w))))

theorem wavePacketSchwartz_apply (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (x y : ℝ) :
    wavePacketSchwartz c u w (x, y) = kInt c u w 0 x y := by
  set H : 𝓢(ℝ × ℝ, ℂ) := smulLeftCLM ℂ (chirp c) (schwartzTensor (𝓕 u) w) with hH
  have hHapp : ∀ p, H p = chirp c p * ((𝓕 u) p.1 * w p.2) := fun p => by
    rw [hH, smulLeftCLM_apply_apply (chirp_hasTemperateGrowth c), schwartzTensor_apply,
      smul_eq_mul]
  have h1 : wavePacketSchwartz c u w (x, y) =
      𝓕⁻ (fun v : ℂ => H (Complex.equivRealProdCLM v)) (x + y * I) := by
    simp only [wavePacketSchwartz, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      fourierInv_coe, Complex.equivRealProdCLM_symm_apply]
    rfl
  rw [h1, Real.fourierInv_eq']
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).integral_comp']
  -- integrand on `ℝ × ℝ`
  have h2 : ∀ p : ℝ × ℝ,
      cexp (↑(2 * Real.pi * ⟪Complex.measurableEquivRealProd.symm p, (x : ℂ) + y * I⟫_ℝ) * I) •
        H (Complex.equivRealProdCLM (Complex.measurableEquivRealProd.symm p)) =
      cexp (2 * Real.pi * I * p.2 * y) * w p.2 *
        (cexp (↑(2 * Real.pi * (p.1 * (x - c * p.2))) * I) * (𝓕 u) p.1) := by
    intro p
    have hp : Complex.equivRealProdCLM (Complex.measurableEquivRealProd.symm p) = p := by
      ext <;> simp
    rw [hp, hHapp, smul_eq_mul, chirp]
    have hin : ⟪Complex.measurableEquivRealProd.symm p, (x : ℂ) + y * I⟫_ℝ = p.1 * x + p.2 * y := by
      rw [Complex.inner]; simp; ring
    rw [hin]
    have : ∀ a b : ℂ, cexp a * (cexp b * ((𝓕 u) p.1 * w p.2)) =
        cexp (a + b) * ((𝓕 u) p.1 * w p.2) := fun a b => by rw [Complex.exp_add]; ring
    rw [this]
    have hsplit : cexp (2 * Real.pi * I * p.2 * y) * w p.2 *
        (cexp (↑(2 * Real.pi * (p.1 * (x - c * p.2))) * I) * (𝓕 u) p.1) =
        cexp (2 * Real.pi * I * p.2 * y + ↑(2 * Real.pi * (p.1 * (x - c * p.2))) * I) *
          ((𝓕 u) p.1 * w p.2) := by rw [Complex.exp_add]; ring
    rw [hsplit]
    congr 2
    push_cast; ring
  simp_rw [h2]
  have hint : Integrable (fun p : ℝ × ℝ => cexp (2 * Real.pi * I * p.2 * y) * w p.2 *
      (cexp (↑(2 * Real.pi * (p.1 * (x - c * p.2))) * I) * (𝓕 u) p.1)) := by
    refine H.integrable.mono ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have c1 : Continuous fun p : ℝ × ℝ => cexp (2 * Real.pi * I * p.2 * y) := by fun_prop
      have c2 : Continuous fun p : ℝ × ℝ =>
          cexp (↑(2 * Real.pi * (p.1 * (x - c * p.2))) * I) := by fun_prop
      have c3 : Continuous fun p : ℝ × ℝ => w p.2 := w.continuous.comp continuous_snd
      have c4 : Continuous fun p : ℝ × ℝ => (𝓕 u) p.1 := (𝓕 u).continuous.comp continuous_fst
      exact ((c1.mul c3).mul (c2.mul c4)).aestronglyMeasurable
    · rw [hHapp, chirp]
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I]
      have e1 : ‖cexp (2 * Real.pi * I * p.2 * y)‖ = 1 := by
        have : (2 * Real.pi * I * p.2 * y : ℂ) = ((2 * Real.pi * p.2 * y : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [e1]; ring_nf; exact le_rfl
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint, kInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only
  rw [integral_const_mul]
  have hinv : ∫ ξ : ℝ, cexp (↑(2 * Real.pi * (ξ * (x - c * k))) * I) * (𝓕 u) ξ =
      u (x - c * k) := by
    have := congrArg (fun F : 𝓢(ℝ, ℂ) => F (x - c * k)) (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) u)
    rw [← this]
    change _ = 𝓕⁻ (𝓕 u : 𝓢(ℝ, ℂ)) (x - c * k)
    rw [fourierInv_coe, Real.fourierInv_eq']
    simp only [Real.inner_apply, smul_eq_mul]
  rw [hinv]
  simp only [pow_zero, mul_one]
  ring

/-! ### Planar Landau modes are Schwartz functions -/

/-- The planar Landau mode `Ψ_{n,j}` as a Schwartz function on the plane. -/
noncomputable def landauModeSchwartz (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) : 𝓢(ℝ × ℝ, ℂ) :=
  wavePacketSchwartz (planarSlope e B)
    (eigenSchwartz (cyclotronOscillator m e B hMass hCharge hField) n) (eigenSchwartz Q' j)

theorem landauModeSchwartz_apply (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) (p : ℝ × ℝ) :
    landauModeSchwartz m e B hMass hCharge hField Q' n j p =
      landauPlanarMode m e B hMass hCharge hField Q' n j p := by
  obtain ⟨x, y⟩ := p
  rw [landauModeSchwartz, wavePacketSchwartz_apply, landauPlanarMode, planarMode_eq_kInt]

/-! ### The differential Landau Hamiltonian on Schwartz space -/

/-- Directional derivative `∂ᵥ` on `𝓢(ℝ², ℂ)`. -/
noncomputable def schwartzPartial (v : ℝ × ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  SchwartzMap.evalCLM ℂ (ℝ × ℝ) ℂ v ∘L SchwartzMap.fderivCLM ℂ (ℝ × ℝ) ℂ

theorem schwartzPartial_apply (v : ℝ × ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    schwartzPartial v s p = fderiv ℝ s p v := rfl

private lemma hasTemperateGrowth_mulX (a : ℝ) :
    (fun p : ℝ × ℝ => ((a * p.1 : ℝ) : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp ((Function.HasTemperateGrowth.const a).mul
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth)

/-- Kinetic momentum `Πₓ = −iħ∂ₓ` (Landau gauge) on Schwartz space. -/
noncomputable def schwartzKineticX : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (-(I * ((ℏ : ℝ) : ℂ))) • schwartzPartial (1, 0)

/-- Kinetic momentum `Π_y = −iħ∂_y − eBx` (Landau gauge) on Schwartz space. -/
noncomputable def schwartzKineticY (e B : ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (-(I * ((ℏ : ℝ) : ℂ))) • schwartzPartial (0, 1) +
    smulLeftCLM ℂ (fun p : ℝ × ℝ => ((-(e * B) * p.1 : ℝ) : ℂ))

/-- The Landau Hamiltonian `(Πₓ² + Π_y²)/(2m)` as a continuous linear map on `𝓢(ℝ², ℂ)`. -/
noncomputable def schwartzLandauOp (m e B : ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ((1 / (2 * m) : ℝ) : ℂ) • (schwartzKineticX ∘L schwartzKineticX +
    schwartzKineticY e B ∘L schwartzKineticY e B)

private lemma deriv_slice_x (s : 𝓢(ℝ × ℝ, ℂ)) (x y : ℝ) :
    deriv (fun x' => s (x', y)) x = fderiv ℝ s (x, y) (1, 0) := by
  have h1 : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact ((s.hasFDerivAt (x, y)).comp_hasDerivAt x h1).deriv

private lemma deriv_slice_y (s : 𝓢(ℝ × ℝ, ℂ)) (x y : ℝ) :
    deriv (fun y' => s (x, y')) y = fderiv ℝ s (x, y) (0, 1) := by
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact ((s.hasFDerivAt (x, y)).comp_hasDerivAt y h1).deriv

private lemma kineticX_schwartz (e B : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) :
    kineticX 0 e B (fun x y => s (x, y)) = fun x y => schwartzKineticX s (x, y) := by
  funext x y
  simp only [kineticX, partialX, deriv_slice_x, schwartzKineticX, smul_apply,
    smul_apply, schwartzPartial_apply, smul_eq_mul]
  simp

private lemma kineticY_schwartz (e B : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) :
    kineticY 0 e B (fun x y => s (x, y)) = fun x y => schwartzKineticY e B s (x, y) := by
  funext x y
  simp only [kineticY, partialY, deriv_slice_y, schwartzKineticY, add_apply,
    smul_apply, add_apply, smul_apply,
    schwartzPartial_apply, smul_eq_mul, smulLeftCLM_apply_apply (hasTemperateGrowth_mulX _)]
  push_cast
  ring

/-- On Schwartz functions the operator is the magnetic Schrödinger operator of QA-37 in the Landau
gauge, acting pointwise. -/
theorem schwartzLandauOp_apply (m e B : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) (x y : ℝ) :
    schwartzLandauOp m e B s (x, y) =
      magneticHamiltonian 0 m e B (fun x' y' => s (x', y')) x y := by
  simp only [magneticHamiltonian, kineticX_schwartz, kineticY_schwartz]
  simp only [schwartzLandauOp, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, smul_apply, add_apply, smul_eq_mul]
  push_cast
  ring

/-! ### Symmetry on Schwartz space -/

/-- Symmetry of a Schwartz-space operator with respect to the `L²` pairing. -/
def SchwartzSymmetric (A : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ)) : Prop :=
  ∀ s t : 𝓢(ℝ × ℝ, ℂ), ∫ p, starRingEnd ℂ (A s p) * t p = ∫ p, starRingEnd ℂ (s p) * A t p

/-! ### The Schwartz-space Hamiltonian on `L²(ℝ²)` and its closure -/

/-- The inclusion of `𝓢(ℝ², ℂ)` into `L²(ℝ²)`. -/
noncomputable def schwartzL2 : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  toLpCLM ℂ ℂ 2 volume

/-- `𝓢(ℝ², ℂ)` is linearly equivalent to its image in `L²(ℝ²)`. -/
noncomputable def schwartzL2Equiv : 𝓢(ℝ × ℝ, ℂ) ≃ₗ[ℂ] schwartzL2.range :=
  LinearEquiv.ofInjective schwartzL2.toLinearMap (injective_toLp two_ne_zero volume)

private lemma schwartzL2Equiv_coe (s : 𝓢(ℝ × ℝ, ℂ)) :
    (schwartzL2Equiv s : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) = schwartzL2 s := rfl

private lemma schwartzL2_coeFn (s : 𝓢(ℝ × ℝ, ℂ)) :
    (schwartzL2 s : ℝ × ℝ → ℂ) =ᵐ[volume] s :=
  s.coeFn_toLp two_ne_zero volume

private lemma inner_schwartzL2 (f g : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪schwartzL2 f, schwartzL2 g⟫_ℂ = ∫ p, starRingEnd ℂ (f p) * g p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [schwartzL2_coeFn f, schwartzL2_coeFn g] with p hf hg
  simp [hf, hg, mul_comm]

/-- **Landau Hamiltonian on Schwartz space.** The magnetic Schrödinger operator
`H = (Πₓ² + Π_y²)/(2m)` of QA-37 in the Landau gauge, as an unbounded operator on `L²(ℝ²)` with
domain the Schwartz functions. -/
noncomputable def landauSchwartzHamiltonian (m e B : ℝ) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  domain := schwartzL2.range
  toFun := schwartzL2.toLinearMap ∘ₗ (schwartzLandauOp m e B).toLinearMap ∘ₗ
    schwartzL2Equiv.symm.toLinearMap

/-! ### Symmetry of the Schwartz-space operator

`cmul` is a proof-only definition, so it comes after the last contract definition: placed earlier,
its auxiliary proof lemmas would be reused by `schwartzL2Equiv`, whose compiled value would then
differ from the statement file's. -/

private noncomputable def cmul : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap

private lemma cmul_apply (a b : ℂ) : cmul a b = starRingEnd ℂ a * b := rfl

private lemma integrable_conj_mul (f g : 𝓢(ℝ × ℝ, ℂ)) :
    Integrable (fun p => starRingEnd ℂ (f p) * g p) := by
  have h := (bilinLeftCLM cmul g.hasTemperateGrowth f).integrable (μ := volume)
  simpa only [bilinLeftCLM_apply, cmul_apply] using h

private lemma symm_momentum (v : ℝ × ℝ) :
    SchwartzSymmetric ((-(I * ((ℏ : ℝ) : ℂ))) • schwartzPartial v) := by
  intro s t
  have h := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) s t cmul v
  simp only [lineDerivOp_apply_eq_fderiv, cmul_apply] at h
  simp only [smul_apply, smul_apply, schwartzPartial_apply,
    smul_eq_mul]
  have e1 : (fun p => starRingEnd ℂ (-(I * ((ℏ : ℝ) : ℂ)) * fderiv ℝ s p v) * t p) =
      fun p => (I * ((ℏ : ℝ) : ℂ)) * (starRingEnd ℂ (fderiv ℝ s p v) * t p) := by
    funext p; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  have e2 : (fun p => starRingEnd ℂ (s p) * (-(I * ((ℏ : ℝ) : ℂ)) * fderiv ℝ t p v)) =
      fun p => (-(I * ((ℏ : ℝ) : ℂ))) * (starRingEnd ℂ (s p) * fderiv ℝ t p v) := by
    funext p; ring
  rw [e1, e2, integral_const_mul, integral_const_mul, h]
  ring

private lemma symm_mulReal (a : ℝ) :
    SchwartzSymmetric (smulLeftCLM ℂ (fun p : ℝ × ℝ => ((a * p.1 : ℝ) : ℂ))) := by
  intro s t
  congr 1
  funext p
  simp only [smulLeftCLM_apply_apply (hasTemperateGrowth_mulX a), smul_eq_mul, map_mul,
    Complex.conj_ofReal]
  ring

private lemma symm_add {A A' : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ)} (hA : SchwartzSymmetric A)
    (hA' : SchwartzSymmetric A') : SchwartzSymmetric (A + A') := by
  intro s t
  simp only [add_apply, add_apply, map_add, add_mul, mul_add]
  rw [integral_add (integrable_conj_mul _ _) (integrable_conj_mul _ _),
    integral_add (integrable_conj_mul _ _) (integrable_conj_mul _ _), hA, hA']

private lemma symm_comp_self {A : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ)} (hA : SchwartzSymmetric A) :
    SchwartzSymmetric (A ∘L A) := by
  intro s t
  simp only [ContinuousLinearMap.comp_apply]
  rw [hA, hA]

private lemma symm_realSmul (r : ℝ) {A : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ)}
    (hA : SchwartzSymmetric A) : SchwartzSymmetric ((r : ℂ) • A) := by
  intro s t
  simp only [smul_apply, smul_apply, smul_eq_mul]
  have e1 : (fun p => starRingEnd ℂ ((r : ℂ) * A s p) * t p) =
      fun p => (r : ℂ) * (starRingEnd ℂ (A s p) * t p) := by
    funext p; simp only [map_mul, Complex.conj_ofReal]; ring
  have e2 : (fun p => starRingEnd ℂ (s p) * ((r : ℂ) * A t p)) =
      fun p => (r : ℂ) * (starRingEnd ℂ (s p) * A t p) := by
    funext p; ring
  rw [e1, e2, integral_const_mul, integral_const_mul, hA]

/-- The Schwartz-space Landau Hamiltonian is symmetric for the `L²` pairing (integration by
parts). -/
theorem schwartzLandauOp_symmetric (m e B : ℝ) : SchwartzSymmetric (schwartzLandauOp m e B) := by
  have hX : SchwartzSymmetric schwartzKineticX := symm_momentum (1, 0)
  have hY : SchwartzSymmetric (schwartzKineticY e B) :=
    symm_add (symm_momentum (0, 1)) (symm_mulReal _)
  exact symm_realSmul _ (symm_add (symm_comp_self hX) (symm_comp_self hY))

theorem landauSchwartzHamiltonian_domain (m e B : ℝ) :
    (landauSchwartzHamiltonian m e B).domain = schwartzL2.range := rfl

private lemma landauSchwartzHamiltonian_equiv (m e B : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) :
    landauSchwartzHamiltonian m e B (schwartzL2Equiv s) = schwartzL2 (schwartzLandauOp m e B s) := by
  change schwartzL2 (schwartzLandauOp m e B (schwartzL2Equiv.symm (schwartzL2Equiv s))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- On the class of a Schwartz function `s`, the operator acts as the differential expression
`magneticHamiltonian 0 m e B` applied to `s` pointwise. -/
theorem landauSchwartzHamiltonian_apply_ae (m e B : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) :
    (landauSchwartzHamiltonian m e B (schwartzL2Equiv s) : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticHamiltonian 0 m e B (fun x y => s (x, y)) p.1 p.2 := by
  rw [landauSchwartzHamiltonian_equiv]
  filter_upwards [schwartzL2_coeFn (schwartzLandauOp m e B s)] with p hp
  rw [hp]
  exact schwartzLandauOp_apply m e B s p.1 p.2

/-- The Schwartz domain is dense in `L²(ℝ²)`. -/
theorem landauSchwartzHamiltonian_hasDenseDomain (m e B : ℝ) :
    (landauSchwartzHamiltonian m e B).HasDenseDomain :=
  denseRange_toLpCLM ENNReal.top_ne_ofNat.symm

/-- The Schwartz-space Landau Hamiltonian is symmetric. -/
theorem landauSchwartzHamiltonian_isSymmetric (m e B : ℝ) :
    (landauSchwartzHamiltonian m e B).IsSymmetric := by
  intro a b
  obtain ⟨f, rfl⟩ := schwartzL2Equiv.surjective a
  obtain ⟨g, rfl⟩ := schwartzL2Equiv.surjective b
  rw [landauSchwartzHamiltonian_equiv, landauSchwartzHamiltonian_equiv, schwartzL2Equiv_coe,
    schwartzL2Equiv_coe, inner_schwartzL2, inner_schwartzL2]
  exact schwartzLandauOp_symmetric m e B f g

/-- Each planar Landau mode is an eigenvector of the Schwartz-space operator. -/
theorem schwartzLandauOp_landauModeSchwartz (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) :
    schwartzLandauOp m e B (landauModeSchwartz m e B hMass hCharge hField Q' n j) =
      (landauLevel m e B n : ℂ) • landauModeSchwartz m e B hMass hCharge hField Q' n j := by
  ext ⟨x, y⟩
  rw [schwartzLandauOp_apply, smul_apply, smul_eq_mul]
  have hfun : (fun x' y' => landauModeSchwartz m e B hMass hCharge hField Q' n j (x', y')) =
      fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' n j (x', y') := by
    funext x' y'; exact landauModeSchwartz_apply m e B hMass hCharge hField Q' n j (x', y')
  rw [hfun, landauPlanarMode_equation, landauModeSchwartz_apply]

/-- Each planar Landau basis vector is the `L²` class of the Schwartz function `Ψ_{n,j}`. -/
theorem landauPlanarBasis_eq_schwartzL2 (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (i : ℕ × ℕ) :
    landauPlanarBasis m e B hMass hCharge hField Q' i =
      schwartzL2 (landauModeSchwartz m e B hMass hCharge hField Q' i.1 i.2) := by
  apply Lp.ext
  filter_upwards [landauPlanarBasis_ae_eq m e B hMass hCharge hField Q' i,
    schwartzL2_coeFn (landauModeSchwartz m e B hMass hCharge hField Q' i.1 i.2)] with p h1 h2
  rw [h1, h2, landauModeSchwartz_apply]

/-- Every planar Landau basis vector lies in the Schwartz domain and is an eigenvector of the
Schwartz-space operator at its Landau energy. -/
theorem landauSchwartzHamiltonian_basis (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (i : ℕ × ℕ) :
    ∃ hDom : landauPlanarBasis m e B hMass hCharge hField Q' i ∈
        (landauSchwartzHamiltonian m e B).domain,
      landauSchwartzHamiltonian m e B ⟨_, hDom⟩ =
        (landauLevel m e B i.1 : ℂ) • landauPlanarBasis m e B hMass hCharge hField Q' i := by
  have hb := landauPlanarBasis_eq_schwartzL2 m e B hMass hCharge hField Q' i
  refine ⟨⟨landauModeSchwartz m e B hMass hCharge hField Q' i.1 i.2, hb.symm⟩, ?_⟩
  have hsub : (⟨landauPlanarBasis m e B hMass hCharge hField Q' i,
      ⟨landauModeSchwartz m e B hMass hCharge hField Q' i.1 i.2, hb.symm⟩⟩ :
      (landauSchwartzHamiltonian m e B).domain) =
      schwartzL2Equiv (landauModeSchwartz m e B hMass hCharge hField Q' i.1 i.2) :=
    Subtype.ext hb
  rw [hsub, landauSchwartzHamiltonian_equiv, schwartzLandauOp_landauModeSchwartz, map_smul, ← hb]

/-- The Schwartz-space operator extends the operator diagonal in the planar Landau basis. -/
theorem landauPlanarHamiltonian_le_schwartz (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    landauPlanarHamiltonian m e B hMass hCharge hField Q' ≤ landauSchwartzHamiltonian m e B := by
  apply LinearPMap.le_of_eqLocus_ge
  change Submodule.span ℂ (Set.range (landauPlanarBasis m e B hMass hCharge hField Q')) ≤ _
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨hDom, hEq⟩ := landauSchwartzHamiltonian_basis m e B hMass hCharge hField Q' i
  refine ⟨Submodule.subset_span ⟨i, rfl⟩, hDom, ?_⟩
  rw [hEq]
  exact diagonalOperator_apply_basis _ _ i

/-- **Closure identification.** The closure of the differential Landau Hamiltonian on the
Schwartz space equals the closure of the operator diagonal in the planar Landau basis, for every
auxiliary oscillator `Q'` labelling the degeneracy index. -/
theorem landauSchwartzHamiltonian_closure_eq (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    (landauSchwartzHamiltonian m e B).closure =
      (landauPlanarHamiltonian m e B hMass hCharge hField Q').closure := by
  set L := landauSchwartzHamiltonian m e B
  set D := landauPlanarHamiltonian m e B hMass hCharge hField Q'
  have hDL : D ≤ L := landauPlanarHamiltonian_le_schwartz m e B hMass hCharge hField Q'
  have hLsym : L.IsSymmetric := landauSchwartzHamiltonian_isSymmetric m e B
  have hLd : L.HasDenseDomain := landauSchwartzHamiltonian_hasDenseDomain m e B
  have hD : D.IsEssentiallySelfAdjoint := diagonalOperator_isEssentiallySelfAdjoint _ _
  have h1 : D.closure ≤ L.closure := (hLsym.isClosable hLd).closure_mono hDL
  have h2 : L.closure ≤ L.closure.adjoint := (hLsym.closure hLd).le_adjoint hLd.closure
  have hDd : D.closure.HasDenseDomain := hD.hasDenseDomain.closure
  have h3 : L.closure.adjoint ≤ D.closure.adjoint := LinearPMap.adjoint_antitone (Or.inl hDd) h1
  have h4 : D.closure.adjoint = D.closure := hD
  exact le_antisymm (h2.trans (h4 ▸ h3)) h1

/-- **Essential self-adjointness on Schwartz space.** The differential Landau Hamiltonian with
domain `𝓢(ℝ², ℂ)` is essentially self-adjoint. -/
theorem landauSchwartzHamiltonian_isEssentiallySelfAdjoint (m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) :
    (landauSchwartzHamiltonian m e B).IsEssentiallySelfAdjoint := by
  have hD := diagonalOperator_isEssentiallySelfAdjoint
    (landauPlanarBasis m e B hMass hCharge hField (cyclotronOscillator m e B hMass hCharge hField))
    (fun i => landauLevel m e B i.1)
  change IsSelfAdjoint _
  rw [landauSchwartzHamiltonian_closure_eq m e B hMass hCharge hField
    (cyclotronOscillator m e B hMass hCharge hField)]
  exact hD

/-- **Landau Hamiltonian on Schwartz space, operator form (QA-19 headline).** The differential
operator on `𝓢(ℝ², ℂ)` is essentially self-adjoint, its closure is the closure of the operator
defined diagonal in the planar Landau basis (for any auxiliary oscillator `Q'`), and every basis vector `Ψ_{n,j}` lies
in its domain with eigenvalue `ħω_c(n + 1/2)`. -/
theorem landauSchwartzHamiltonian_spectral (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    (landauSchwartzHamiltonian m e B).IsEssentiallySelfAdjoint ∧
    (landauSchwartzHamiltonian m e B).closure =
      (landauPlanarHamiltonian m e B hMass hCharge hField Q').closure ∧
    ∀ i : ℕ × ℕ, ∃ hDom : landauPlanarBasis m e B hMass hCharge hField Q' i ∈
        (landauSchwartzHamiltonian m e B).domain,
      landauSchwartzHamiltonian m e B ⟨_, hDom⟩ =
        (landauLevel m e B i.1 : ℂ) • landauPlanarBasis m e B hMass hCharge hField Q' i :=
  ⟨landauSchwartzHamiltonian_isEssentiallySelfAdjoint m e B hMass hCharge hField,
    landauSchwartzHamiltonian_closure_eq m e B hMass hCharge hField Q',
    landauSchwartzHamiltonian_basis m e B hMass hCharge hField Q'⟩

/-! ### Magnetic translations of the Landau modes

Magnetic translations and their algebra are QA-46 (`LandauMagneticTranslation`), used here in the
Landau gauge `α = 0`: `magneticTranslation 0 e B a b ψ (x, y) = e^{ieBay/ħ} ψ(x − a, y − b)`.
Their commutation with `Πₓ`, `Π_y` and `H` is QA-46.1, QA-46.2 and QA-46.5; the translation
algebra is QA-46.9 and QA-46.10. -/

/-- Every magnetic translate of a planar Landau mode solves the magnetic Schrödinger equation
pointwise at the same Landau energy: each level is invariant under the magnetic translations of
QA-46 (Landau gauge `α = 0`). -/
theorem magneticTranslation_landauPlanarMode (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) (a b x y : ℝ) :
    magneticHamiltonian 0 m e B (magneticTranslation 0 e B a b
        (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' n j (x', y'))) x y =
      landauLevel m e B n * magneticTranslation 0 e B a b
        (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' n j (x', y')) x y := by
  set s := landauModeSchwartz m e B hMass hCharge hField Q' n j
  have hfun : (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' n j (x', y')) =
      fun x' y' => s (x', y') := by
    funext x' y'; exact (landauModeSchwartz_apply m e B hMass hCharge hField Q' n j (x', y')).symm
  have hC : ContDiff ℝ 2 (Function.uncurry fun x' y' => s (x', y')) := by
    have h := s.smooth 2
    exact_mod_cast h
  rw [hfun, magneticHamiltonian_magneticTranslation m hC]
  simp only [magneticTranslation]
  rw [← schwartzLandauOp_apply, schwartzLandauOp_landauModeSchwartz, smul_apply, smul_eq_mul]
  ring

end Coelestis.AdvancedQuantum
