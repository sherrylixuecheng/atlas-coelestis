import Coelestis.Spectroscopy.HarmonicFiniteMomentumResponse
import Physlib.Mathematics.InnerProductSpace.Gaussian
import Physlib.QuantumMechanics.Operators.OneDimension.Momentum
import Physlib.QuantumMechanics.Operators.OneDimension.Position
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# SP-06 · Exact finite-wave-number f-sum in every oscillator eigenstate

Multiplication by exp(i q x) preserves the native Schwartz core and extends
unitarily to the one-dimensional oscillator Hilbert space. On that common
core, the oscillator Hamiltonian is constructed from the native momentum and
position operators. Conjugation by the kick shifts the momentum by ℏq and
therefore adds (ℏq/m)P and the recoil energy ℏ²q²/(2m) to the Hamiltonian.

Every normalized Hermite eigenstate has zero momentum expectation by parity.
The native complete eigenbasis expands the kicked state and its Hamiltonian
image, giving the full signed energy-weighted spectral series from any
reference level. Downward transitions contribute with negative energy gaps.
No explicit formula for all excited-state line weights is used.

Catalogue id: SP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open QuantumMechanics QuantumMechanics.OneDimension Constants MeasureTheory SchwartzMap

namespace Coelestis.Spectroscopy

/-- Positive-phase momentum kick on the native Schwartz core. -/
def harmonicReferenceSchwartzKick (q : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)))

/-- Native harmonic Hamiltonian on the common position and momentum Schwartz core. -/
def harmonicReferenceCoreHamiltonian (Q : HarmonicOscillator) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (((1 : ℝ) / (2 * Q.m)) : ℂ) • (momentumOperatorSchwartz ∘L momentumOperatorSchwartz) +
    ((Q.m * Q.ω ^ 2 / 2 : ℝ) : ℂ) • (positionOperatorSchwartz ∘L positionOperatorSchwartz)

/-- The actual native position-space matrix element from reference n to target k. -/
def harmonicReferenceKickFormFactor (Q : HarmonicOscillator) (q : ℝ) (n k : ℕ) : ℂ :=
  ∫ x : ℝ, starRingEnd ℂ (Q.eigenfunction k x) *
    (Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) * Q.eigenfunction n x)

/-- The actual transition weight, including downward and elastic channels. -/
def harmonicReferenceKickProbability (Q : HarmonicOscillator) (q : ℝ) (n k : ℕ) : ℝ :=
  ‖harmonicReferenceKickFormFactor Q q n k‖ ^ 2

open Complex InnerProductSpace Polynomial

private theorem harmonic_reference_phase_temperate (q : ℝ) :
    (fun x : ℝ => Complex.exp (Complex.I * ((q * x : ℝ) : ℂ))).HasTemperateGrowth := by
  have hLinear : (fun x : ℝ => q * x).HasTemperateGrowth := by fun_prop
  simpa only [Function.comp_def, mul_comm Complex.I] using
    Complex.hasTemperateGrowth_exp_mul_I.comp hLinear

private theorem harmonic_reference_kick_apply (q : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    harmonicReferenceSchwartzKick q ψ x =
      Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) * ψ x := by
  rw [harmonicReferenceSchwartzKick, SchwartzMap.smulLeftCLM_apply_apply
    (harmonic_reference_phase_temperate q), smul_eq_mul]

private theorem harmonic_reference_kick_inverse (q : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    harmonicReferenceSchwartzKick (-q) (harmonicReferenceSchwartzKick q ψ) = ψ := by
  ext x
  simp only [harmonic_reference_kick_apply, ← mul_assoc, ← Complex.exp_add]
  rw [show Complex.I * (((-q * x : ℝ)) : ℂ) + Complex.I * ((q * x : ℝ) : ℂ) = 0 by
    push_cast
    ring, Complex.exp_zero, one_mul]

private theorem harmonic_reference_kick_inner (q : ℝ) (ψ φ : 𝓢(ℝ, ℂ)) :
    inner ℂ (OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceSchwartzKick q ψ))
      (OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceSchwartzKick q φ)) =
    inner ℂ (OneDimension.HilbertSpace.schwartzIncl ψ) (OneDimension.HilbertSpace.schwartzIncl φ) := by
  rw [OneDimension.HilbertSpace.schwartzIncl_inner, OneDimension.HilbertSpace.schwartzIncl_inner]
  apply integral_congr_ae
  filter_upwards with x
  simp only [harmonic_reference_kick_apply, map_mul]
  let z := Complex.exp (Complex.I * ((q * x : ℝ) : ℂ))
  have hz : ‖z‖ = 1 := by
    dsimp [z]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hProd : starRingEnd ℂ z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  change (starRingEnd ℂ z * starRingEnd ℂ (ψ x)) * (z * φ x) = _
  calc
    _ = (starRingEnd ℂ z * z) * (starRingEnd ℂ (ψ x) * φ x) := by ring
    _ = _ := by rw [hProd, one_mul]

/-- The momentum kick has an actual unitary extension with the correct forward
and inverse Schwartz actions. -/
theorem harmonic_reference_kick_unitary (q : ℝ) :
    (∀ (ψ : 𝓢(ℝ, ℂ)) (x : ℝ), harmonicReferenceSchwartzKick q ψ x =
      Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) * ψ x) ∧
    ∃ U : OneDimension.HilbertSpace ≃ₗᵢ[ℂ] OneDimension.HilbertSpace,
      (∀ ψ, U (OneDimension.HilbertSpace.schwartzIncl ψ) =
        OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceSchwartzKick q ψ)) ∧
      (∀ ψ, U.symm (OneDimension.HilbertSpace.schwartzIncl ψ) =
        OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceSchwartzKick (-q) ψ)) := by
  let S : 𝓢(ℝ, ℂ) ≃ₗ[ℂ] 𝓢(ℝ, ℂ) :=
    { (harmonicReferenceSchwartzKick q).toLinearMap with
      invFun := harmonicReferenceSchwartzKick (-q)
      left_inv := harmonic_reference_kick_inverse q
      right_inv := by
        intro ψ
        change harmonicReferenceSchwartzKick q (harmonicReferenceSchwartzKick (-q) ψ) = ψ
        simpa only [neg_neg] using harmonic_reference_kick_inverse (-q) ψ }
  let J := OneDimension.HilbertSpace.schwartzIncl.toLinearMap
  have hDense : DenseRange J :=
    SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
  have hNorm (ψ : 𝓢(ℝ, ℂ)) : ‖J (S ψ)‖ = ‖J ψ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg Complex.re (harmonic_reference_kick_inner q ψ ψ)
  let U := S.extendOfIsometry J J hDense hDense hNorm
  have hF (ψ : 𝓢(ℝ, ℂ)) : U (J ψ) = J (S ψ) := by
    change (S.extendOfIsometry J J hDense hDense hNorm) (J ψ) = J (S ψ)
    rw [LinearEquiv.extendOfIsometry_apply]
    exact LinearMap.extendOfNorm_eq hDense ⟨1, fun χ => by
      change ‖J (S χ)‖ ≤ 1 * ‖J χ‖
      rw [hNorm, one_mul]⟩ ψ
  refine ⟨harmonic_reference_kick_apply q, U, hF, ?_⟩
  intro ψ
  apply U.injective
  rw [U.apply_symm_apply]
  have h := hF (harmonicReferenceSchwartzKick (-q) ψ)
  change U (J (harmonicReferenceSchwartzKick (-q) ψ)) =
    J (harmonicReferenceSchwartzKick q (harmonicReferenceSchwartzKick (-q) ψ)) at h
  rw [show harmonicReferenceSchwartzKick q (harmonicReferenceSchwartzKick (-q) ψ) = ψ
    from by simpa only [neg_neg] using harmonic_reference_kick_inverse (-q) ψ] at h
  exact h.symm

private theorem harmonic_reference_schwartz_eigenfunction (Q : HarmonicOscillator) (n : ℕ) :
    ∃ ψ : 𝓢(ℝ, ℂ), (ψ : ℝ → ℂ) = Q.eigenfunction n := by
  let B : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ Q.ξ Q.ξ_pos.ne').toContinuousLinearEquiv
  let G : 𝓢(ℝ, ℂ) := gaussian₀ ℂ B
  let p (x : ℝ) : ℂ := (Polynomial.physHermite n (x / Q.ξ) : ℝ)
  let c : ℂ := (1 / Real.sqrt (2 ^ n * (n.factorial : ℝ)) *
    (1 / Real.sqrt (Real.sqrt Real.pi * Q.ξ)) : ℝ)
  have hScale : (fun x : ℝ => x / Q.ξ).HasTemperateGrowth := by
    have hLinear : (fun x : ℝ => Q.ξ⁻¹ * x).HasTemperateGrowth := by fun_prop
    simpa only [div_eq_mul_inv, mul_comm] using hLinear
  have hp : p.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp ((Polynomial.physHermite_hasTemperateGrowth n).comp hScale)
  refine ⟨c • SchwartzMap.smulLeftCLM ℂ p G, ?_⟩
  funext x
  have hB : B.symm x = x / Q.ξ := by
    apply B.injective
    rw [B.apply_symm_apply]
    change x = Q.ξ * (x / Q.ξ)
    field_simp [Q.ξ_pos.ne']
    <;> ring
  have hG : G x = (Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2)) : ℂ) := by
    change gaussian₀ ℂ B x = _
    rw [gaussian_apply, sub_zero, hB, Real.norm_eq_abs, sq_abs, div_pow]
    congr 2
    ring
  rw [Q.eigenfunction_eq]
  change c * (SchwartzMap.smulLeftCLM ℂ p G x) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hp, smul_eq_mul, hG]
  dsimp [p, c]
  push_cast
  ring

private theorem harmonic_reference_incl_eq_native (Q : HarmonicOscillator) (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : (ψ : ℝ → ℂ) = Q.eigenfunction n) :
    OneDimension.HilbertSpace.schwartzIncl ψ = OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n) := by
  apply Lp.ext
  filter_upwards [OneDimension.HilbertSpace.schwartzIncl_coe_ae ψ,
    OneDimension.HilbertSpace.coe_mk_ae (Q.eigenfunction_memHS n)] with x h₁ h₂
  change (OneDimension.HilbertSpace.schwartzIncl ψ) x =
    (OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n)) x
  rw [← h₁, h₂]
  exact congrFun hψ x

private theorem harmonic_reference_core_apply (Q : HarmonicOscillator)
    (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    harmonicReferenceCoreHamiltonian Q ψ x = Q.schrodingerOperator ψ x := by
  have hD : Differentiable ℝ (deriv ψ) := by
    have hEq : ⇑(SchwartzMap.derivCLM ℂ ℂ ψ) = deriv ψ :=
      funext (SchwartzMap.derivCLM_apply ℂ ψ)
    rw [← hEq]
    exact SchwartzMap.differentiable _
  have hP : ⇑(momentumOperatorSchwartz ψ) =
      fun t => (-Complex.I * (ℏ : ℝ)) * deriv ψ t := funext (momentumOperatorSchwartz_apply ψ)
  have hDeriv : deriv (momentumOperatorSchwartz ψ) x =
      (-Complex.I * (ℏ : ℝ)) * deriv (deriv ψ) x := by
    rw [hP]
    exact ((hD x).hasDerivAt.const_mul _).deriv
  simp only [harmonicReferenceCoreHamiltonian, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, SchwartzMap.add_apply,
    SchwartzMap.smul_apply, smul_eq_mul, momentumOperatorSchwartz_apply,
    positionOperatorSchwartz_apply, hDeriv, HarmonicOscillator.schrodingerOperator]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Q.m_ne_zero]
  ring_nf
  simp [Complex.I_sq]

private theorem harmonic_reference_core_symmetric (Q : HarmonicOscillator)
    (ψ φ : 𝓢(ℝ, ℂ)) :
    inner ℂ (OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceCoreHamiltonian Q ψ))
      (OneDimension.HilbertSpace.schwartzIncl φ) =
    inner ℂ (OneDimension.HilbertSpace.schwartzIncl ψ)
      (OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceCoreHamiltonian Q φ)) := by
  have hP (f g : 𝓢(ℝ, ℂ)) :
      inner ℂ (OneDimension.HilbertSpace.schwartzIncl (momentumOperatorSchwartz f)) (OneDimension.HilbertSpace.schwartzIncl g) =
        inner ℂ (OneDimension.HilbertSpace.schwartzIncl f) (OneDimension.HilbertSpace.schwartzIncl (momentumOperatorSchwartz g)) :=
    momentumOperatorUnbounded_isSymmetric f g
  have hX (f g : 𝓢(ℝ, ℂ)) :
      inner ℂ (OneDimension.HilbertSpace.schwartzIncl (positionOperatorSchwartz f)) (OneDimension.HilbertSpace.schwartzIncl g) =
        inner ℂ (OneDimension.HilbertSpace.schwartzIncl f) (OneDimension.HilbertSpace.schwartzIncl (positionOperatorSchwartz g)) :=
    positionOperatorUnbounded_isSymmetric f g
  have hPP := (hP (momentumOperatorSchwartz ψ) φ).trans (hP ψ (momentumOperatorSchwartz φ))
  have hXX := (hX (positionOperatorSchwartz ψ) φ).trans (hX ψ (positionOperatorSchwartz φ))
  simp only [harmonicReferenceCoreHamiltonian, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    map_div₀, map_mul, map_ofNat, hPP, hXX]

/-- The core Hamiltonian realizes the native differential operator, is symmetric, and
contains the actual native oscillator eigenfunctions with their exact eigenvalues. -/
theorem harmonic_reference_core_realization (Q : HarmonicOscillator) :
    (∀ (ψ : 𝓢(ℝ, ℂ)) (x : ℝ),
      harmonicReferenceCoreHamiltonian Q ψ x = Q.schrodingerOperator ψ x) ∧
    (∀ ψ φ : 𝓢(ℝ, ℂ),
      inner ℂ (OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceCoreHamiltonian Q ψ))
        (OneDimension.HilbertSpace.schwartzIncl φ) =
      inner ℂ (OneDimension.HilbertSpace.schwartzIncl ψ)
        (OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceCoreHamiltonian Q φ))) ∧
    ∀ n : ℕ, ∃ ψ : 𝓢(ℝ, ℂ), (ψ : ℝ → ℂ) = Q.eigenfunction n ∧
      OneDimension.HilbertSpace.schwartzIncl ψ = OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n) ∧
      harmonicReferenceCoreHamiltonian Q ψ = (Q.eigenValue n : ℂ) • ψ := by
  refine ⟨harmonic_reference_core_apply Q, harmonic_reference_core_symmetric Q, ?_⟩
  intro n
  obtain ⟨ψ, hψ⟩ := harmonic_reference_schwartz_eigenfunction Q n
  refine ⟨ψ, hψ, harmonic_reference_incl_eq_native Q n ψ hψ, ?_⟩
  ext x
  rw [harmonic_reference_core_apply, hψ, Q.schrodingerOperator_eigenfunction]
  simp only [SchwartzMap.smul_apply, smul_eq_mul, hψ]

private theorem harmonic_reference_momentum_kick (q : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    momentumOperatorSchwartz (harmonicReferenceSchwartzKick q ψ) =
      harmonicReferenceSchwartzKick q (momentumOperatorSchwartz ψ + (((ℏ : ℝ) * q : ℝ) : ℂ) • ψ) := by
  let e (x : ℝ) := Complex.exp (Complex.I * ((q * x : ℝ) : ℂ))
  have he (x : ℝ) : HasDerivAt e (e x * (Complex.I * (q : ℂ))) x := by
    have hReal : HasDerivAt (fun x : ℝ => q * x) q x := by
      simpa using (hasDerivAt_id x).const_mul q
    have hComplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hReal
    exact (hComplex.const_mul Complex.I).cexp
  have hFn : ⇑(harmonicReferenceSchwartzKick q ψ) = fun x => e x * ψ x :=
    funext (harmonic_reference_kick_apply q ψ)
  ext x
  have hDx : deriv (fun y : ℝ => e y * ψ y) x =
      (e x * (Complex.I * (q : ℂ))) * ψ x + e x * deriv ψ x :=
    ((he x).mul (SchwartzMap.hasDerivAt ψ x)).deriv
  rw [momentumOperatorSchwartz_apply, hFn, hDx, harmonic_reference_kick_apply]
  change -Complex.I * (ℏ : ℝ) * ((e x * (Complex.I * (q : ℂ))) * ψ x +
    e x * deriv ψ x) = e x * (momentumOperatorSchwartz ψ + (((ℏ : ℝ) * q : ℝ) : ℂ) • ψ) x
  simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul,
    momentumOperatorSchwartz_apply, Complex.ofReal_mul]
  linear_combination (-((ℏ : ℝ) : ℂ) * (q : ℂ) * e x * ψ x) * Complex.I_sq

private theorem harmonic_reference_position_kick (q : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    positionOperatorSchwartz (harmonicReferenceSchwartzKick q ψ) =
      harmonicReferenceSchwartzKick q (positionOperatorSchwartz ψ) := by
  ext x
  simp only [positionOperatorSchwartz_apply, harmonic_reference_kick_apply]
  ring

/-- The actual conjugated Hamiltonian, including the linear momentum term and quadratic recoil. -/
theorem harmonic_reference_kick_conjugation (Q : HarmonicOscillator) (q : ℝ)
    (ψ : 𝓢(ℝ, ℂ)) :
    harmonicReferenceSchwartzKick (-q)
      (harmonicReferenceCoreHamiltonian Q (harmonicReferenceSchwartzKick q ψ)) =
      harmonicReferenceCoreHamiltonian Q ψ +
        (((ℏ : ℝ) * q / Q.m : ℝ) : ℂ) • momentumOperatorSchwartz ψ +
        (((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m) : ℝ) : ℂ) • ψ := by
  let c : ℂ := (((ℏ : ℝ) * q : ℝ) : ℂ)
  have hPP :
      momentumOperatorSchwartz (momentumOperatorSchwartz (harmonicReferenceSchwartzKick q ψ)) =
        harmonicReferenceSchwartzKick q
          (momentumOperatorSchwartz (momentumOperatorSchwartz ψ) +
            (2 * c) • momentumOperatorSchwartz ψ + (c ^ 2) • ψ) := by
    rw [harmonic_reference_momentum_kick, harmonic_reference_momentum_kick]
    change harmonicReferenceSchwartzKick q (momentumOperatorSchwartz
      (momentumOperatorSchwartz ψ + c • ψ) + c • (momentumOperatorSchwartz ψ + c • ψ)) = _
    congr 1
    simp only [map_add, map_smul, smul_add, smul_smul, pow_two, two_mul, add_smul]
    abel
  have hXX : positionOperatorSchwartz (positionOperatorSchwartz (harmonicReferenceSchwartzKick q ψ)) =
      harmonicReferenceSchwartzKick q (positionOperatorSchwartz (positionOperatorSchwartz ψ)) := by
    rw [harmonic_reference_position_kick, harmonic_reference_position_kick]
  have hH : harmonicReferenceCoreHamiltonian Q (harmonicReferenceSchwartzKick q ψ) =
      harmonicReferenceSchwartzKick q
        (harmonicReferenceCoreHamiltonian Q ψ +
          (((ℏ : ℝ) * q / Q.m : ℝ) : ℂ) • momentumOperatorSchwartz ψ +
          (((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m) : ℝ) : ℂ) • ψ) := by
    simp only [harmonicReferenceCoreHamiltonian, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, hPP, hXX,
      ← (harmonicReferenceSchwartzKick q).map_smul, ← (harmonicReferenceSchwartzKick q).map_add]
    congr 1
    ext x
    simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul, c]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Q.m_ne_zero]
    <;> ring
  rw [hH, harmonic_reference_kick_inverse]

/-- The native momentum expectation vanishes on every Hermite eigenfunction in the core. -/
theorem harmonic_reference_momentum_expectation (Q : HarmonicOscillator) (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : (ψ : ℝ → ℂ) = Q.eigenfunction n) :
    inner ℂ (OneDimension.HilbertSpace.schwartzIncl ψ)
      (OneDimension.HilbertSpace.schwartzIncl (momentumOperatorSchwartz ψ)) = 0 := by
  let a : ℂ := (-1 : ℂ) ^ n
  let f (x : ℝ) := starRingEnd ℂ (ψ x) * (momentumOperatorSchwartz ψ) x
  have hParity (x : ℝ) : ψ (-x) = a * ψ x := by
    have h := congrFun (Q.eigenfunction_parity n) x
    change Q.eigenfunction n (-x) = a * Q.eigenfunction n x at h
    simpa only [hψ] using h
  have hParityFn : (fun x : ℝ => ψ (-x)) = fun x => a * ψ x := funext hParity
  have hDeriv (x : ℝ) : deriv ψ (-x) = -(a * deriv ψ x) := by
    have h := congrFun (congrArg deriv hParityFn) x
    rw [deriv_comp_neg] at h
    rw [show deriv (fun t : ℝ => a * ψ t) x = a * deriv ψ x from
      (((SchwartzMap.differentiable ψ) x).hasDerivAt.const_mul a).deriv] at h
    linear_combination -h
  have ha : starRingEnd ℂ a * a = 1 := by
    dsimp [a]
    simp only [map_pow, map_neg, map_one, ← mul_pow]
    norm_num
  have hOdd (x : ℝ) : f (-x) = -f x := by
    dsimp [f]
    rw [hParity, momentumOperatorSchwartz_apply, momentumOperatorSchwartz_apply, hDeriv, map_mul]
    calc
      _ = (starRingEnd ℂ a * a) * -(starRingEnd ℂ (ψ x) *
          ((-Complex.I * (ℏ : ℝ)) * deriv ψ x)) := by ring
      _ = _ := by rw [ha, one_mul]
  have hChange : (∫ x, f (-x)) = ∫ x, f x := by
    simpa using Measure.integral_comp_mul_left f (-1 : ℝ)
  have hNeg : (∫ x, f (-x)) = -(∫ x, f x) := by
    simp_rw [hOdd, integral_neg]
  rw [OneDimension.HilbertSpace.schwartzIncl_inner]
  change (∫ x, f x) = 0
  linear_combination (1 / 2 : ℂ) * (hChange.symm.trans hNeg)

private theorem harmonic_reference_form_factor_native {Q : HarmonicOscillator} {n k : ℕ}
    (q : ℝ) {ψ φ : 𝓢(ℝ, ℂ)} (hψ : (ψ : ℝ → ℂ) = Q.eigenfunction n)
    (hφ : (φ : ℝ → ℂ) = Q.eigenfunction k) :
    inner ℂ (OneDimension.HilbertSpace.schwartzIncl φ)
      (OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceSchwartzKick q ψ)) =
      harmonicReferenceKickFormFactor Q q n k := by
  rw [OneDimension.HilbertSpace.schwartzIncl_inner, harmonicReferenceKickFormFactor]
  apply integral_congr_ae
  filter_upwards with x
  rw [harmonic_reference_kick_apply, congrFun hψ x, congrFun hφ x]

/-- All native transition lines have total weight one and their signed first energy moment
equals the physical recoil energy for every reference eigenstate. -/
theorem harmonic_reference_kick_spectral_f_sum (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) :
    HasSum (harmonicReferenceKickProbability Q q n) 1 ∧
    HasSum (fun k => (Q.eigenValue k - Q.eigenValue n) *
      harmonicReferenceKickProbability Q q n k) ((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)) := by
  let J := OneDimension.HilbertSpace.schwartzIncl
  let H := harmonicReferenceCoreHamiltonian Q
  let K := harmonicReferenceSchwartzKick q
  let A := harmonicReferenceKickFormFactor Q q n
  let b₀ (k : ℕ) : OneDimension.HilbertSpace := OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS k)
  have hDense : ⊤ ≤ (Submodule.span ℂ (Set.range b₀)).topologicalClosure :=
    (harmonic_kick_native_completeness Q).ge
  let b := HilbertBasis.mk Q.eigenfunction_orthonormal hDense
  have hb (k : ℕ) : b k = b₀ k := congrFun (HilbertBasis.coe_mk Q.eigenfunction_orthonormal hDense) k
  have hCore := harmonic_reference_core_realization Q
  obtain ⟨ψ, hψ, hψIncl, hψH⟩ := hCore.2.2 n
  let v := J (K ψ)
  let Hv := J (H (K ψ))
  let E₀ := Q.eigenValue n
  let recoil := (ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)
  let a := (ℏ : ℝ) * q / Q.m
  have hCoeff (k : ℕ) : inner ℂ (b k) v = A k := by
    obtain ⟨φ, hφ, hφIncl, _⟩ := hCore.2.2 k
    rw [hb k]
    change inner ℂ (OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS k)) v = A k
    rw [← hφIncl]
    exact harmonic_reference_form_factor_native q hψ hφ
  have hHCoeff (k : ℕ) : inner ℂ (b k) Hv = (Q.eigenValue k : ℂ) * A k := by
    obtain ⟨φ, _, hφIncl, hφH⟩ := hCore.2.2 k
    have hId : b k = J φ := (hb k).trans hφIncl.symm
    rw [hId]
    change inner ℂ (J φ) (J (H (K ψ))) = _
    rw [← hCore.2.1 φ (K ψ)]
    change inner ℂ (J (harmonicReferenceCoreHamiltonian Q φ)) v = _
    rw [hφH, map_smul, inner_smul_left, Complex.conj_ofReal, ← hId, hCoeff]
  have hUnit : inner ℂ v v = 1 := by
    change inner ℂ (J (K ψ)) (J (K ψ)) = 1
    rw [harmonic_reference_kick_inner, hψIncl]
    exact Q.eigenfunction_normalized n
  have hLift : H (K ψ) = K (H ψ + (a : ℂ) • momentumOperatorSchwartz ψ + (recoil : ℂ) • ψ) := by
    have hReverse (χ : 𝓢(ℝ, ℂ)) : K (harmonicReferenceSchwartzKick (-q) χ) = χ := by
      simpa only [K, neg_neg] using harmonic_reference_kick_inverse (-q) χ
    have h := congrArg K (harmonic_reference_kick_conjugation Q q ψ)
    rw [hReverse] at h
    exact h
  have hMomentum := harmonic_reference_momentum_expectation Q n ψ hψ
  have hExpectation : inner ℂ v Hv = (E₀ : ℂ) + (recoil : ℂ) := by
    change inner ℂ (J (K ψ)) (J (H (K ψ))) = _
    rw [hLift, harmonic_reference_kick_inner]
    change inner ℂ (J ψ) (J (harmonicReferenceCoreHamiltonian Q ψ +
      (a : ℂ) • momentumOperatorSchwartz ψ + (recoil : ℂ) • ψ)) = _
    rw [hψH]
    simp only [map_add, map_smul, inner_add_right, inner_smul_right]
    rw [hMomentum, hψIncl, Q.eigenfunction_normalized]
    ring
  have hNormSq (z : ℂ) : starRingEnd ℂ z * z = (‖z‖ ^ 2 : ℝ) :=
    (Complex.normSq_eq_conj_mul_self (z := z)).symm.trans (by rw [Complex.normSq_eq_norm_sq])
  have hProb (k : ℕ) : (inner ℂ v (b k) * inner ℂ (b k) v).re =
      harmonicReferenceKickProbability Q q n k := by
    rw [← inner_conj_symm (𝕜 := ℂ) v (b k), hCoeff, hNormSq, Complex.ofReal_re] <;> rfl
  have hWeighted (k : ℕ) :
      (inner ℂ v (b k) * inner ℂ (b k) (Hv - (E₀ : ℂ) • v)).re =
        (Q.eigenValue k - Q.eigenValue n) * harmonicReferenceKickProbability Q q n k := by
    rw [inner_sub_right, inner_smul_right, hHCoeff, ← inner_conj_symm (𝕜 := ℂ) v (b k), hCoeff,
      ← sub_mul, mul_left_comm, hNormSq, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Complex.ofReal_re] <;> rfl
  have hShift : (inner ℂ v (Hv - (E₀ : ℂ) • v)).re = recoil := by
    rw [inner_sub_right, inner_smul_right, hExpectation, hUnit, mul_one, add_sub_cancel_left,
      Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner v v)
    simpa only [Complex.reCLM_apply, hProb, hUnit, Complex.one_re] using h
  · have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner v (Hv - (E₀ : ℂ) • v))
    simpa only [Complex.reCLM_apply, hWeighted, hShift, recoil] using h

end Coelestis.Spectroscopy
