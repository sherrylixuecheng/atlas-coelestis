import Coelestis.SolidElectronic.SemiclassicalVelocity

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Filter
open scoped Topology Matrix

/-- The hypotheses of BS-29.2 hold together: a flat one-orbital band `H = 1`, `ψ = 1`, `E = 1`
in one dimension, with zero derivatives. -/
example (i : Fin 1) :
    HasDerivAt (fun t : ℝ => (fun _ : Fin 1 → ℝ => (1 : ℝ)) (0 + t • Pi.single i (1 : ℝ)))
      (star (fun _ : Fin 1 => (1 : ℂ)) ⬝ᵥ ((0 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ
        fun _ : Fin 1 => (1 : ℂ))).re 0 :=
  hasDerivAt_band_partial (H := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (dH := fun _ => 0) (ψ := fun _ _ => (1 : ℂ)) (dψ := fun _ _ => 0)
    (E := fun _ => (1 : ℝ)) (k := 0)
    (fun _ a b => hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 1) (Fin 1) ℂ) a b))
    (fun _ _ => hasDerivAt_const (0 : ℝ) (1 : ℂ))
    Matrix.isHermitian_one (by simp [dotProduct])
    (Eventually.of_forall fun _ => by simp) i

/-- Known answer: with `ħ = 1` the velocity operator is the derivative of the Hamiltonian. -/
example (M : Matrix (Fin 2) (Fin 2) ℂ) : velocityOperator 1 M = M := by
  simp [velocityOperator]

/-- Known answer: at `ka = π/2` the chain velocity is maximal, `ħ⁻¹ 2ta`. -/
example (hbar t a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun q : ℝ => hbar⁻¹ * (-2 * t * Real.cos (q * a)))
      (hbar⁻¹ * (2 * t * a)) (Real.pi / 2 / a) := by
  have hv := hasDerivAt_chainBandVelocity hbar t a (Real.pi / 2 / a)
  rwa [div_mul_cancel₀ _ ha, Real.sin_pi_div_two, mul_one] at hv

/-! ### A dispersing band: the chain dispersion `E(k) = −2 cos k` -/

/-- The one-orbital chain Bloch Hamiltonian `H(k) = −2 cos k` as a `1 × 1` matrix. -/
private noncomputable def chainMat (q : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ => ((-2 * Real.cos (q 0) : ℝ) : ℂ)

private theorem chain_hasDerivAt :
    HasDerivAt (fun t : ℝ => -2 * Real.cos (Real.pi / 2 + t)) 2 0 := by
  have h := ((Real.hasDerivAt_cos (Real.pi / 2 + 0)).comp 0
    ((hasDerivAt_id (0 : ℝ)).const_add (Real.pi / 2))).const_mul (-2)
  convert h using 1
  all_goals first | (funext t; simp) | simp

/-- BS-29.2 on a dispersing band: at `k = π/2` the chain band `E(k) = −2 cos k` has slope
`Re ⟨ψ, ∂H ψ⟩ = 2 sin(π/2) = 2`, with `ψ = 1` and `∂H = 2`. -/
example : HasDerivAt
      (fun t : ℝ => (fun q : Fin 1 → ℝ => -2 * Real.cos (q 0))
        ((fun _ => Real.pi / 2) + t • Pi.single 0 (1 : ℝ)))
      (star (fun _ : Fin 1 => (1 : ℂ)) ⬝ᵥ ((fun _ _ => (2 : ℂ) : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ
        fun _ : Fin 1 => (1 : ℂ))).re 0 :=
  hasDerivAt_band_partial (H := chainMat) (dH := fun _ _ _ => 2) (ψ := fun _ _ => (1 : ℂ))
    (dψ := fun _ _ => 0) (E := fun q => -2 * Real.cos (q 0)) (k := fun _ => Real.pi / 2)
    (fun i a b => by
      fin_cases i
      convert chain_hasDerivAt.ofReal_comp using 1
      all_goals first | (funext t; simp [chainMat]) | simp)
    (fun _ _ => hasDerivAt_const (0 : ℝ) (1 : ℂ))
    (by ext a b; fin_cases a; fin_cases b; simp [chainMat])
    (by simp [dotProduct])
    (Eventually.of_forall fun q => by
      ext a; fin_cases a; simp [chainMat, Matrix.mulVec, dotProduct]) 0

/-- The chain band as a scalar operator family on `ℂ`. -/
private noncomputable def chainOp (q : Fin 1 → ℝ) : ℂ →L[ℂ] ℂ :=
  ((-2 * Real.cos (q 0) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)

/-- BS-29.4/29.5 instantiated on the dispersing chain band: the scalar family `H(k) = −2 cos k` is
`C²` and self-adjoint, the branch `Ev(k) = −2 cos k` is continuous, and on `ℂ` every eigenvalue is
`Ev(k)` itself, so the gap condition holds with `g = 1`. -/
example := hasDerivAt_bandVelocity_of_gap (V := ℂ) (H := chainOp)
  (Ev := fun q => -2 * Real.cos (q 0)) (g := 1) (k := fun _ => Real.pi / 2) (u := 1) 1
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (Real.contDiff_cos.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff))).smul
    contDiff_const)
  (fun q => IsSelfAdjoint.smul (Complex.conj_ofReal _) (IsSelfAdjoint.one _))
  (continuous_const.mul (Real.continuous_cos.comp (continuous_apply 0))) one_pos
  (fun q e w hw h => by
    left
    have h' : (((-2 * Real.cos (q 0) : ℝ) : ℂ) - (e : ℂ)) * w = 0 := by
      simp only [chainOp, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
        smul_eq_mul] at h
      linear_combination h
    have := (mul_eq_zero.1 h').resolve_right hw
    exact_mod_cast (sub_eq_zero.1 this).symm)
  (by simp) (by simp [chainOp]) 0

end Coelestis.SolidElectronic
