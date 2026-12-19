import Coelestis.SolidElectronic.QuantumStress

/-!
# Tests for BS-20 · Nielsen–Martin quantum stress theorem

The tests use the one-dimensional Hilbert space `ℂ`, where an operator is multiplication by a
number, so every nonzero vector is an eigenvector and the isolated-level hypothesis holds trivially.

1. **The hypotheses can hold together** (the statements are not vacuous):
   * a toy dilated system `T = 1`, `V = c·1`, `k = −1`, with level
     `Ev(s) = e^{−2s} + c e^{−s}`, satisfies every hypothesis of `nm_dilation_pressure`;
   * a toy strained system `H(ε) = (1 + ε₀₀)·1`, `Ev(ε) = 1 + ε₀₀`, satisfies every hypothesis of
     `nm_stress_theorem`.
2. **Known answers.**
   * Unit strains: `(e₀₁ + e₁₀)/2` has entries `1/2` at `(0,1)` and `(1,0)`, `e₀₀` has `1` at `(0,0)`.
   * Dilation toy: `⟨T⟩ = 1`, `⟨V⟩ = c`, so the theorem gives `dEv/ds(0) = −2 − c`; this agrees
     with differentiating `e^{−2s} + c e^{−s}` directly. For `c = −2` (a hydrogen-like toy obeying
     the virial theorem `2⟨T⟩ = −⟨V⟩`) the derivative is `0`: zero pressure. For `c = −1` it gives
     `3PΩ = −dEv/ds(0) = 1 = 2⟨T⟩ + ⟨V⟩`.
-/

namespace Coelestis.SolidElectronic.QuantumStressTest

/-- Operators on the one-dimensional Hilbert space `ℂ`. -/
abbrev Op := ℂ →L[ℂ] ℂ

/-- Real multiples of the identity are self-adjoint. -/
theorem real_smul_one_selfAdjoint (c : ℝ) : IsSelfAdjoint (((c : ℝ) : ℂ) • (1 : Op)) := by
  have hc : IsSelfAdjoint ((c : ℂ)) := by
    rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]
  exact hc.smul (IsSelfAdjoint.one Op)

/-! ### Dilation toy -/

/-- The level `e^{−2s} + c e^{−s}` of the dilated toy `T = 1`, `V = c·1`, `k = −1`. -/
noncomputable def toyEv (c s : ℝ) : ℝ := Real.exp (-2 * s) + Real.exp (-1 * s) * c

theorem toy_apply (c s : ℝ) (v : ℂ) :
    nmDilatedHamiltonian (1 : Op) (((c : ℝ) : ℂ) • (1 : Op)) (-1) s v =
      ((toyEv c s : ℝ) : ℂ) • v := by
  simp [nmDilatedHamiltonian, toyEv] <;> ring

theorem toy_gap (c s e : ℝ) (v : ℂ) (hv : v ≠ 0)
    (h : nmDilatedHamiltonian (1 : Op) (((c : ℝ) : ℂ) • (1 : Op)) (-1) s v = (e : ℂ) • v) :
    e = toyEv c s := by
  rw [toy_apply] at h
  have h' : ((toyEv c s : ℝ) : ℂ) * v = (e : ℂ) * v := by simpa only [smul_eq_mul] using h
  exact_mod_cast (mul_right_cancel₀ hv h').symm

theorem toyEv_continuous (c : ℝ) : Continuous (toyEv c) := by
  show Continuous (fun s : ℝ => Real.exp (-2 * s) + Real.exp (-1 * s) * c)
  fun_prop

theorem toy_eig (c : ℝ) :
    ((1 : Op) + ((c : ℝ) : ℂ) • (1 : Op)) 1 = ((toyEv c 0 : ℝ) : ℂ) • (1 : ℂ) := by
  rw [← nm_dilatedHamiltonian_zero (1 : Op) (((c : ℝ) : ℂ) • (1 : Op)) (-1), toy_apply]

/-- Test 1a: all hypotheses of `nm_dilation_pressure` hold together for the dilation toy. -/
theorem toy_dilation (c : ℝ) :
    HasDerivAt (toyEv c) (-2 * (inner ℂ (1 : ℂ) ((1 : Op) 1)).re +
      (-1) * (inner ℂ (1 : ℂ) ((((c : ℝ) : ℂ) • (1 : Op)) 1)).re) 0 :=
  nm_dilation_pressure (IsSelfAdjoint.one Op) (real_smul_one_selfAdjoint c) one_pos
    (toyEv_continuous c).continuousOn one_pos
    (fun s _ e v hv h => Or.inl (toy_gap c s e v hv h)) (by simp) (toy_eig c)

/-- Test 2a (known answer): `⟨T⟩ = 1` and `⟨V⟩ = c`, so the stress expression is `−2 − c`. -/
theorem toy_value (c : ℝ) :
    -2 * (inner ℂ (1 : ℂ) ((1 : Op) 1)).re +
      (-1) * (inner ℂ (1 : ℂ) ((((c : ℝ) : ℂ) • (1 : Op)) 1)).re = -2 - c := by
  simp <;> ring

/-- Test 2b (known answer, direct): differentiating `e^{−2s} + c e^{−s}` gives `−2 − c` at `0`,
the value the theorem predicts. -/
example (c : ℝ) : HasDerivAt (toyEv c) (-2 - c) 0 := by
  have h := (((hasDerivAt_id' (x := (0 : ℝ))).const_mul (-2)).exp).add
    ((((hasDerivAt_id' (x := (0 : ℝ))).const_mul (-1)).exp).mul_const c)
  refine h.congr_deriv ?_
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one]
  ring

/-- Test 2c (known answer): for `c = −2` (virial equilibrium) the dilation derivative vanishes. -/
example : deriv (toyEv (-2)) 0 = 0 := by
  rw [(toy_dilation (-2)).deriv, toy_value]
  norm_num

/-- Test 2d (known answer): for `c = −1`, `3PΩ = −dEv/ds(0) = 1 = 2⟨T⟩ + ⟨V⟩`. -/
example : -deriv (toyEv (-1)) 0 = 1 := by
  rw [(toy_dilation (-1)).deriv, toy_value]
  norm_num

/-! ### Strain toy -/

/-- The strained toy Hamiltonian `(1 + ε₀₀)·1`. -/
noncomputable def toyStrainH (ε : NMStrain) : Op := ((1 + ε 0 0 : ℝ) : ℂ) • (1 : Op)

/-- Its level `1 + ε₀₀`. -/
noncomputable def toyStrainEv (ε : NMStrain) : ℝ := 1 + ε 0 0

theorem toyStrain_apply (ε : NMStrain) (v : ℂ) :
    toyStrainH ε v = ((toyStrainEv ε : ℝ) : ℂ) • v := by
  simp [toyStrainH, toyStrainEv]

theorem toyStrain_contDiff : ContDiff ℝ 2 toyStrainH := by
  have h0 : ContDiff ℝ 2 (fun ε : NMStrain => 1 + ε 0 0) := by fun_prop
  have h1 : ContDiff ℝ 2 (fun ε : NMStrain => ((1 + ε 0 0 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h0
  show ContDiff ℝ 2 (fun ε : NMStrain => ((1 + ε 0 0 : ℝ) : ℂ) • (1 : Op))
  first
  | exact h1.smul contDiff_const
  | fun_prop

theorem toyStrain_gap (ε : NMStrain) (e : ℝ) (v : ℂ) (hv : v ≠ 0)
    (h : toyStrainH ε v = (e : ℂ) • v) : e = toyStrainEv ε := by
  rw [toyStrain_apply] at h
  have h' : ((toyStrainEv ε : ℝ) : ℂ) * v = (e : ℂ) * v := by simpa only [smul_eq_mul] using h
  exact_mod_cast (mul_right_cancel₀ hv h').symm

theorem toyStrainEv_continuous : Continuous toyStrainEv := by
  show Continuous (fun ε : NMStrain => 1 + ε 0 0)
  fun_prop

/-- Test 1b: all hypotheses of `nm_stress_theorem` hold together for the strain toy. -/
example (Ω : ℝ) (Δ : NMStrain) :
    nmStress Ω toyStrainEv Δ = (inner ℂ (1 : ℂ) ((fderiv ℝ toyStrainH 0 Δ) 1)).re / Ω :=
  nm_stress_theorem one_pos toyStrain_contDiff.contDiffOn
    (fun ε _ => real_smul_one_selfAdjoint (1 + ε 0 0)) toyStrainEv_continuous.continuousOn one_pos
    (fun ε _ e v hv h => Or.inl (toyStrain_gap ε e v hv h)) (by simp) (toyStrain_apply 0 1) Ω Δ

/-! ### Unit strains -/

/-- Test 2e (known answer): the symmetric unit shear strain `(e₀₁ + e₁₀)/2`. -/
example : nmUnitStrain 0 1 0 1 = 1 / 2 ∧ nmUnitStrain 0 1 1 0 = 1 / 2 ∧
    nmUnitStrain 0 1 0 0 = 0 := by
  norm_num [nmUnitStrain]

/-- Test 2f (known answer): the diagonal unit strain `e₀₀` and the identity strain. -/
example : nmUnitStrain 0 0 0 0 = 1 ∧ nmUnitStrain 0 0 1 1 = 0 ∧ nmIdentityStrain 2 2 = 1 := by
  norm_num [nmUnitStrain, nmIdentityStrain]

end Coelestis.SolidElectronic.QuantumStressTest
