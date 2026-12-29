import Coelestis.SolidElectronic.EffectiveMassContinuumScaling
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.L2Space

/-!
# BS-09 · Time propagation of a continuum effective-mass quasimode

For a bounded symmetric Hamiltonian, comparison of the unitary evolution
of a quasimode with its scalar phase gives a norm error bounded by elapsed
time times the stationary residual norm. On a shrinking momentum window,
the projected residual estimate supplies the L² residual bound. The
Hamiltonian's continuum action and the isolated-band data are supplied.
Reconstruction of general microscopic wave packets and unbounded
Hamiltonians are separate. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open NormedSpace MeasureTheory Set
open scoped InnerProductSpace

namespace Coelestis.SolidElectronic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded-Hamiltonian Schrödinger flow with ℏ = 1. -/
noncomputable def effectiveMassSchrodingerFlow (A : H →L[ℂ] H) (t : ℝ) (f : H) : H :=
  exp (t • ((-Complex.I) • A)) f

/-- A stationary quasimode follows its scalar phase up to elapsed time times the residual norm. -/
theorem effectiveMass_quasimode_time_error (A : H →L[ℂ] H)
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (f : H) (energy t : ℝ) (ht : 0 ≤ t) :
    ‖effectiveMassSchrodingerFlow A t f -
        (Complex.exp ((t : ℂ) * (-Complex.I * (energy : ℂ)))) • f‖ ≤
      t * ‖A f - (energy : ℂ) • f‖ := by
  let G : H →L[ℂ] H := (-Complex.I) • A
  let σ (s : ℝ) : ℂ := exp (s • (-Complex.I * (energy : ℂ)))
  let U (s : ℝ) : H →L[ℂ] H := exp ((t - s) • G)
  let X (s : ℝ) := U s (σ s • f)
  let r := A f - (energy : ℂ) • f
  have hG : G ∈ skewAdjoint (H →L[ℂ] H) :=
    hA.isSelfAdjoint.smul_mem_skewAdjoint (by simp : star (-Complex.I) = -(-Complex.I))
  have hNormU (s : ℝ) (v : H) : ‖U s v‖ = ‖v‖ := by
    let Z := (t - s) • G
    have hZ : Z ∈ skewAdjoint (H →L[ℂ] H) := skewAdjoint.smul_mem (t - s) hG
    have hBall : Z ∈ Metric.eball (0 : H →L[ℂ] H) (expSeries ℝ (H →L[ℂ] H)).radius := by
      rw [expSeries_radius_eq_top]
      exact edist_lt_top _ _
    have hUnit : exp Z ∈ unitary (H →L[ℂ] H) := by
      rw [Unitary.mem_iff, star_exp, skewAdjoint.mem_iff.mp hZ]
      exact ⟨(invertibleExpOfMemBall hBall).invOf_mul_self,
        (invertibleExpOfMemBall hBall).mul_invOf_self⟩
    exact ContinuousLinearMap.norm_map_of_mem_unitary hUnit v
  have hNormPhase (s : ℝ) : ‖σ s‖ = 1 := by
    have hArg : s • (-Complex.I * (energy : ℂ)) = ((-(s * energy) : ℝ) : ℂ) * Complex.I := by
      simp [Algebra.smul_def]
      ring
    change ‖exp (s • (-Complex.I * (energy : ℂ)))‖ = 1
    rw [hArg, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp_ofReal_mul_I]
  have hDeriv (s : ℝ) : HasDerivAt X (U s ((Complex.I * σ s) • r)) s := by
    have hS : HasDerivAt (fun x : ℝ => t - x) (-1) s := by
      exact (hasDerivAt_id s).const_sub t
    have hU : HasDerivAt U (-(U s * G)) s := by
      simpa [U, Function.comp_def] using
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) G (t - s)).scomp s hS
    have hσ : HasDerivAt σ (σ s * (-Complex.I * (energy : ℂ))) s :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Complex.I * (energy : ℂ)) s
    have hPhase := hσ.smul_const f
    let restrict := ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ
    have hUr : HasDerivAt (fun x => (U x).restrictScalars ℝ) ((-(U s * G)).restrictScalars ℝ) s :=
      restrict.hasFDerivAt.comp_hasDerivAt s hU
    have hD := hUr.clm_apply hPhase
    have hVec : -(G (σ s • f)) + (σ s * (-Complex.I * (energy : ℂ))) • f =
        (Complex.I * σ s) • r := by
      simp only [G, r, smul_apply, map_smul, smul_sub, smul_smul]
      module
    refine hD.congr_deriv ?_
    change -(U s (G (σ s • f))) + U s ((σ s * (-Complex.I * (energy : ℂ))) • f) =
      U s ((Complex.I * σ s) • r)
    rw [← map_neg, ← map_add, hVec]
  have hDerivBound (s : ℝ) : ‖U s ((Complex.I * σ s) • r)‖ ≤ ‖r‖ := by
    rw [hNormU, norm_smul, norm_mul, Complex.norm_I, hNormPhase, one_mul, one_mul]
  have hEstimate := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := X) (a := 0) (b := t) (fun s _ => (hDeriv s).hasDerivWithinAt)
    (fun s _ => hDerivBound s) t ⟨ht, le_rfl⟩
  have hXzero : X 0 = effectiveMassSchrodingerFlow A t f := by
    simp [X, U, σ, effectiveMassSchrodingerFlow, G]
  have hXt : X t = (Complex.exp ((t : ℂ) * (-Complex.I * (energy : ℂ)))) • f := by
    simp only [X, U, sub_self, zero_smul, exp_zero, one_apply_eq_self, σ]
    rw [Complex.exp_eq_exp_ℂ]
    rfl
  rw [hXt, hXzero, norm_sub_rev, sub_zero] at hEstimate
  simpa only [r, mul_comm] using hEstimate

/-- Scalar momentum amplitudes on the compact continuum window. -/
noncomputable abbrev EffectiveMassWindowL2 (δ : ℝ) :=
  Lp ℂ 2 (volume.restrict (Icc (-δ) δ))

/-- Propagation of the projected Bloch quasimode under a supplied bounded symmetric
realization of the continuum quadratic envelope action. -/
theorem effectiveMass_continuum_time_error
    (ε : ℝ → ℝ) (V : ℝ → ℝ → ℂ) (u : ℝ → H) (ψ : ℝ → ℝ → H)
    (energy : ℝ → ℝ) (A : ℝ → H →ₗ[ℂ] H)
    (g M K C : ℝ) (hg : 0 < g) (hM : 0 ≤ M) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hV : ∀ δ, Continuous (V δ)) (hψ : ∀ δ, Continuous (ψ δ))
    (hu : ∀ q, ‖u q‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ t ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 3 ε t| ≤ M)
    (hAsymmetric : ∀ p, (A p).IsSymmetric)
    (hband : ∀ p, A p (u p) = (ε p : ℂ) • u p)
    (hgap : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-δ) δ, ∀ v : H,
      ⟪u p, v⟫_ℂ = 0 → g * ‖v‖ ≤ ‖A p v - (energy δ : ℂ) • v‖)
    (hkernel : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ k ∈ Icc (-(2 * δ)) (2 * δ), ‖V δ k‖ ≤ K * δ)
    (hbound : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ q ∈ Icc (-δ) δ, ‖ψ δ q‖ ≤ C)
    (hEq : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-δ) δ,
      A p (ψ δ p) + (∫ q in Icc (-δ) δ, V δ (p - q) • ψ δ q) = (energy δ : ℂ) • ψ δ p)
    (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (B : EffectiveMassWindowL2 δ →L[ℂ] EffectiveMassWindowL2 δ)
    (hB : (B : EffectiveMassWindowL2 δ →ₗ[ℂ] EffectiveMassWindowL2 δ).IsSymmetric)
    (f : EffectiveMassWindowL2 δ)
    (hf : ⇑f =ᵐ[volume.restrict (Icc (-δ) δ)] fun q => ⟪u q, ψ δ q⟫_ℂ)
    (hAction : ∀ (φ : ℝ → ℂ), Continuous φ → ∀ ξ : EffectiveMassWindowL2 δ,
      (⇑ξ =ᵐ[volume.restrict (Icc (-δ) δ)] φ) →
        ⇑(B ξ) =ᵐ[volume.restrict (Icc (-δ) δ)]
          continuumEnvelopeAction (-δ) δ (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0))
            (V δ) φ)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖effectiveMassSchrodingerFlow B t f -
        (Complex.exp ((t : ℂ) * (-Complex.I * (energy δ : ℂ)))) • f‖ ≤
      t * (Real.sqrt (2 * δ) * ((M * C / 6 + 4 * K * (L : ℝ) * C +
        4 * K ^ 2 * C / g) * δ ^ 3)) := by
  let m : Measure ℝ := volume.restrict (Icc (-δ) δ)
  let φ := fun q => ⟪u q, ψ δ q⟫_ℂ
  let D := envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0)
  let R := M * C / 6 + 4 * K * (L : ℝ) * C + 4 * K ^ 2 * C / g
  have hδpos : 0 < δ := hδ.1
  have hφ : Continuous φ := hLip.continuous.inner (hψ δ)
  have hBF := hAction φ hφ f hf
  have hPoint := (effective_mass_continuum_scaled_residual ε V u ψ energy A g M K C
    hg hM hK hC hV hψ hu hLip hsmooth hstationary hthird hAsymmetric hband hgap hkernel hbound
    hEq).1 δ hδ
  have hPoint' (p : ℝ) (hp : p ∈ Icc (-δ) δ) :
      ‖continuumEnvelopeAction (-δ) δ D (V δ) φ p - (energy δ : ℂ) * φ p‖ ≤ R * δ ^ 3 := by
    have h := hPoint p hp
    change ‖continuumEnvelopeAction (-δ) δ D (V δ) φ p - (energy δ : ℂ) * φ p‖ / δ ^ 2 ≤ R * δ at h
    rw [div_le_iff₀ (sq_pos_of_pos hδpos)] at h
    convert h using 1
    ring
  have hAe : ∀ᵐ p ∂m, ‖(B f - (energy δ : ℂ) • f) p‖ ≤ R * δ ^ 3 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (-δ) δ) measurableSet_Icc,
      Lp.coeFn_sub (B f) ((energy δ : ℂ) • f),
      Lp.coeFn_smul (energy δ : ℂ) f, hBF, hf] with p hp hSub hSmul hpBF hfp
    simpa only [hSub, Pi.sub_apply, hSmul, Pi.smul_apply, hpBF, hfp, smul_eq_mul] using hPoint' p hp
  have hR : 0 ≤ R * δ ^ 3 := by dsimp [R]; positivity
  have hL2 := Lp.norm_le_of_ae_bound hR hAe
  have hVolume : (measureUnivNNReal m : ℝ) = 2 * δ := by
    change m.real univ = _
    dsimp [m]
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hResidual : ‖B f - (energy δ : ℂ) • f‖ ≤ Real.sqrt (2 * δ) * (R * δ ^ 3) := by
    rw [Real.sqrt_eq_rpow]
    simpa [← hVolume] using hL2
  exact (effectiveMass_quasimode_time_error B hB f (energy δ) t ht).trans
    (mul_le_mul_of_nonneg_left hResidual ht)

end Coelestis.SolidElectronic
