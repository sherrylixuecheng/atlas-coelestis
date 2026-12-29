import Coelestis.SolidElectronic.QuantumStressPulayFrame
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# BS-66 · Sharp normal-velocity bound for the Pulay stress

The ambient residual of the projected eigenbranch is orthogonal to the
reference trial space. The Pulay stress therefore pairs it only with the
orthogonal component of the frozen-coefficient basis velocity. The norm of
that component is the best approximation error by a trial-space vector.
A moving rank-one Ritz problem with a constant ambient Hamiltonian attains
the stress bound and has a nonzero tangential basis velocity. Written by
GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter ContinuousLinearMap InnerProductSpace
open scoped InnerProduct InnerProductSpace Topology

namespace Coelestis.SolidElectronic

variable {C V : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ C] [FiniteDimensional ℂ V]

local instance pulayBoundCompleteCoeff : CompleteSpace C := FiniteDimensional.completeSpace ℂ C
local instance pulayBoundCompleteAmbient : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

/-- The stress error from omitting the Pulay term is its normal residual pairing.
The normal velocity norm is the metric distance to the reference trial space. -/
theorem nm_moving_basis_pulay_normal_bound
    (A : NMStrain → V →L[ℂ] V) (B : NMStrain → C →L[ℂ] V)
    (Ev : NMStrain → ℝ) (c : NMStrain → C)
    (DA : NMStrain →L[ℝ] V →L[ℂ] V) (DB : NMStrain →L[ℝ] C →L[ℂ] V)
    (hA : HasFDerivAt A DA 0) (hB : HasFDerivAt B DB 0) (hc : ContinuousAt c 0)
    (hSym : IsSelfAdjoint (A 0))
    (hNorm : ⟪B 0 (c 0), B 0 (c 0)⟫_ℂ = 1)
    (hEig : ∀ᶠ ε in 𝓝 0, ((B ε)†) (A ε (B ε (c ε))) =
      (Ev ε : ℂ) • ((B ε)†) (B ε (c ε)))
    (Ω : ℝ) (hΩ : 0 < Ω) (Δ : NMStrain) :
    let ψ := B 0 (c 0)
    let r := A 0 ψ - (Ev 0 : ℂ) • ψ
    let v := DB Δ (c 0)
    let S := (B 0).range
    let vNormal := Sᗮ.starProjection v
    let error := nmStress Ω Ev Δ - (⟪ψ, DA Δ ψ⟫_ℂ).re / Ω
    error = (2 / Ω) * (⟪vNormal, r⟫_ℂ).re ∧
      |error| ≤ (2 / Ω) * ‖vNormal‖ * ‖r‖ ∧
      ‖vNormal‖ = Metric.infDist v (S : Set V) := by
  let ψ := B 0 (c 0)
  let r := A 0 ψ - (Ev 0 : ℂ) • ψ
  let v := DB Δ (c 0)
  let S := (B 0).range
  let vNormal := Sᗮ.starProjection v
  have hTangent : ⟪S.starProjection v, r⟫_ℂ = 0 := by
    have hMem : S.starProjection v ∈ S := S.starProjection_apply_mem v
    obtain ⟨z, hz⟩ := hMem
    rw [← hz]
    exact nm_pulay_residual_orthogonal_to_basis (A 0) (B 0) (Ev 0) (c 0) z hEig.self_of_nhds
  have hPair : ⟪vNormal, r⟫_ℂ = ⟪v, r⟫_ℂ := by
    change ⟪Sᗮ.starProjection v, r⟫_ℂ = ⟪v, r⟫_ℂ
    rw [Submodule.starProjection_orthogonal_val, inner_sub_left, hTangent, sub_zero]
  have hStress := nm_moving_basis_pulay_stress A B Ev c DA DB hA hB hc hSym hNorm hEig Ω Δ
  change nmStress Ω Ev Δ = ((⟪ψ, DA Δ ψ⟫_ℂ).re + 2 * (⟪v, r⟫_ℂ).re) / Ω at hStress
  have hError : nmStress Ω Ev Δ - (⟪ψ, DA Δ ψ⟫_ℂ).re / Ω =
      (2 / Ω) * (⟪vNormal, r⟫_ℂ).re := by
    rw [hStress, hPair]
    ring
  refine ⟨hError, ?_, ?_⟩
  · rw [hError, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / Ω), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm vNormal r)) (by positivity)
  · change ‖Sᗮ.starProjection v‖ = Metric.infDist v (S : Set V)
    rw [Submodule.starProjection_orthogonal_val, ← dist_eq_norm]
    exact S.dist_starProjection_eq_infDist v

private def firstStrainComponent : NMStrain →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) 0)

/-- A constant two-level Hamiltonian and a rank-one moving trial space attain the normal
Pulay stress bound. The full basis velocity also has a nonzero tangential component, and its
norm would give a strictly larger bound. The construction works for any orthonormal pair. -/
theorem nm_pulay_normal_bound_attained (u w : V)
    (hu : ⟪u, u⟫_ℂ = 1) (hw : ⟪w, w⟫_ℂ = 1) (huw : ⟪u, w⟫_ℂ = 0)
    (Ω : ℝ) (hΩ : 0 < Ω) :
    ∃ (A : V →L[ℂ] V) (B : NMStrain → ℂ →L[ℂ] V) (Ev : NMStrain → ℝ)
      (DB : NMStrain →L[ℝ] ℂ →L[ℂ] V),
      IsSelfAdjoint A ∧ HasFDerivAt B DB 0 ∧
      (∀ᶠ ε in 𝓝 0, ((B ε)†) (A (B ε 1)) = (Ev ε : ℂ) • ((B ε)†) (B ε 1)) ∧
      B 0 1 = u ∧
      let r := A (B 0 1) - (Ev 0 : ℂ) • B 0 1
      let v := DB nmIdentityStrain 1
      let vNormal := (B 0).rangeᗮ.starProjection v
      r = w ∧ v = u + w ∧ vNormal = w ∧
        nmStress Ω Ev nmIdentityStrain = 2 / Ω ∧
        |nmStress Ω Ev nmIdentityStrain| = (2 / Ω) * ‖vNormal‖ * ‖r‖ ∧
        |nmStress Ω Ev nmIdentityStrain| < (2 / Ω) * ‖v‖ * ‖r‖ := by
  let A := rankOne ℂ w u + rankOne ℂ u w
  let D : ℂ →L[ℂ] V := toSpanSingleton ℂ (u + w)
  let DB := firstStrainComponent.smulRight D
  let B (ε : NMStrain) := toSpanSingleton ℂ u + DB ε
  let energy (s : ℝ) := 2 * (1 + s) * s / ((1 + s) ^ 2 + s ^ 2)
  let Ev (ε : NMStrain) := energy (firstStrainComponent ε)
  have hSym : IsSelfAdjoint A := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp only [A, map_add, adjoint_rankOne, add_comm]
  have hwu : ⟪w, u⟫_ℂ = 0 := inner_eq_zero_symm.mp huw
  have hAu : A u = w := by
    simp only [A, add_apply, rankOne_apply, hu, hwu, one_smul, zero_smul, add_zero]
  have hAw : A w = u := by
    simp only [A, add_apply, rankOne_apply, hw, huw, one_smul, zero_smul, zero_add]
  have hB : HasFDerivAt B DB 0 := DB.hasFDerivAt.const_add _
  have hB₀ : B 0 = toSpanSingleton ℂ u := by simp [B]
  have hState : B 0 1 = u := by rw [hB₀, toSpanSingleton_apply_one]
  have hBasis (ε : NMStrain) :
      B ε 1 = (1 + (firstStrainComponent ε : ℂ)) • u + (firstStrainComponent ε : ℂ) • w := by
    have hApply : B ε 1 = u + firstStrainComponent ε • (u + w) := by
      simp only [B, DB, add_apply, smulRight_apply, smul_apply, D, toSpanSingleton_apply_one]
    calc
      B ε 1 = u + firstStrainComponent ε • (u + w) := hApply
      _ = u + (firstStrainComponent ε : ℂ) • (u + w) :=
        congrArg (u + ·) (RCLike.real_smul_eq_coe_smul (K := ℂ) (firstStrainComponent ε) (u + w))
      _ = _ := by rw [smul_add, add_smul, one_smul, add_assoc]
  have hAdj (ε : NMStrain) (p : V) : ((B ε)†) p = ⟪B ε 1, p⟫_ℂ := by
    simpa [RCLike.inner_apply] using adjoint_inner_right (B ε) (1 : ℂ) p
  have hEig : ∀ᶠ ε in 𝓝 0,
      ((B ε)†) (A (B ε 1)) = (Ev ε : ℂ) • ((B ε)†) (B ε 1) := by
    exact Eventually.of_forall fun ε => by
      rw [hAdj, hAdj, hBasis, map_add, map_smul, map_smul, hAu, hAw]
      let s := firstStrainComponent ε
      have hPos : 0 < (1 + s) ^ 2 + s ^ 2 := by
        nlinarith [sq_nonneg (s + 1 / 2)]
      have hDen : ((1 : ℂ) + (s : ℂ)) ^ 2 + (s : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast hPos.ne'
      change ⟪(1 + (s : ℂ)) • u + (s : ℂ) • w, (1 + (s : ℂ)) • w + (s : ℂ) • u⟫_ℂ =
        (energy s : ℂ) • ⟪(1 + (s : ℂ)) • u + (s : ℂ) • w, (1 + (s : ℂ)) • u + (s : ℂ) • w⟫_ℂ
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        map_add, map_one, Complex.conj_ofReal, hu, hw, huw, hwu, mul_zero, mul_one, zero_add,
        add_zero, smul_eq_mul, energy, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
      field_simp [hDen]
      ring
  have hEval : firstStrainComponent nmIdentityStrain = 1 := by
    simp [firstStrainComponent, nmIdentityStrain]
  have hVel : DB nmIdentityStrain 1 = u + w := by
    simp only [DB, smulRight_apply, hEval, one_smul, D, toSpanSingleton_apply_one]
  have hEnergyZero : Ev 0 = 0 := by simp [Ev, energy]
  have hResidual : A (B 0 1) - (Ev 0 : ℂ) • B 0 1 = w := by
    rw [hState, hEnergyZero, Complex.ofReal_zero, zero_smul, sub_zero, hAu]
  have hNormal : (B 0).rangeᗮ.starProjection (DB nmIdentityStrain 1) = w := by
    have hMem : u ∈ (B 0).range := ⟨1, hState⟩
    have hOrth : w ∈ (B 0).rangeᗮ := by
      apply (Submodule.mem_orthogonal _ w).mpr
      rintro z ⟨c, rfl⟩
      change ⟪B 0 c, w⟫_ℂ = 0
      rw [hB₀, toSpanSingleton_apply, inner_smul_left, huw, mul_zero]
    rw [Submodule.starProjection_orthogonal_val, hVel,
      Submodule.eq_starProjection_of_mem_orthogonal' hMem hOrth rfl, add_sub_cancel_left]
  have hNorm : ⟪B 0 1, B 0 1⟫_ℂ = 1 := by rwa [hState]
  have hBound := nm_moving_basis_pulay_normal_bound (fun _ => A) B Ev (fun _ => (1 : ℂ))
    0 DB (hasFDerivAt_const _ _) hB continuousAt_const hSym hNorm hEig Ω hΩ nmIdentityStrain
  have hStress : nmStress Ω Ev nmIdentityStrain = 2 / Ω := by
    have h := hBound.1
    change nmStress Ω Ev nmIdentityStrain - (⟪B 0 1, (0 : NMStrain →L[ℝ] V →L[ℂ] V)
        nmIdentityStrain (B 0 1)⟫_ℂ).re / Ω =
      (2 / Ω) * (⟪(B 0).rangeᗮ.starProjection (DB nmIdentityStrain 1),
        A (B 0 1) - (Ev 0 : ℂ) • B 0 1⟫_ℂ).re at h
    simpa only [zero_apply, inner_zero_right, Complex.zero_re, zero_div, sub_zero,
      hNormal, hResidual, hw, Complex.one_re, mul_one] using h
  have hNormW : ‖w‖ = 1 := by
    have h : ‖w‖ ^ 2 = (1 : ℝ) ^ 2 := by
      simpa only [hw, RCLike.one_re, one_pow] using norm_sq_eq_re_inner (𝕜 := ℂ) w
    exact (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp h
  have hFull : 1 < ‖u + w‖ := by
    have hSq : ‖u + w‖ ^ 2 = 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      simp only [inner_add_left, inner_add_right, hu, hw, huw, hwu, add_zero, zero_add]
      change (1 + 1 : ℂ).re = 2
      norm_num [Complex.add_re]
    by_contra! hSmall
    have hUpper := pow_le_pow_left₀ (norm_nonneg (u + w)) hSmall 2
    rw [hSq] at hUpper
    norm_num at hUpper
  refine ⟨A, B, Ev, DB, hSym, hB, hEig, hState, hResidual, hVel, hNormal, hStress, ?_, ?_⟩
  · rw [hStress, hNormal, hResidual, hNormW, mul_one, mul_one, abs_of_nonneg (by positivity)]
  · rw [hStress, hVel, hResidual, hNormW, mul_one, abs_of_nonneg (by positivity)]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hFull (by positivity : 0 < 2 / Ω)

end Coelestis.SolidElectronic
