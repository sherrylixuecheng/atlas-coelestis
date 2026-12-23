import Coelestis.SolidElectronic.QuantumStress
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Tests for BS-19 · Nielsen–Martin quantum stress theorem

The tests use the one-dimensional Hilbert space `ℂ`, where an operator is multiplication by a
number, so every nonzero vector is an eigenvector and the isolated-level hypothesis holds trivially.
Section 3 adds a two-level system on `ℂ²` with a genuine spectral gap and a non-zero virial
commutator, which instantiates the dilation and zero-pressure virial theorems.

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

/-! ### A two-level dilation with a genuine gap and a non-zero virial commutator

The same design as the QM-05 two-level test: on `ℂ²` take `T = (σ_z − σ_x)/3`,
`V = (2σ_z + σ_x)/3` (so `T + V = σ_z`), `k = 1`, `W = V`, `D = −σ_y/2`, `ħ = 1`; then
`[T + V, D] = i σ_x = i (W − 2T) ≠ 0`. The dilated Hamiltonian is
`H(s) = e^{−2s} T + e^{s} V = a(s) σ_z + b(s) σ_x` with `a = (e^{−2s} + 2eˢ)/3`,
`b = (eˢ − e^{−2s})/3`; its eigenvalues are `±√(a² + b²)`. The upper branch
`Ev(s) = √(a² + b²)` is separated from the lower one by `2 Ev(s) ≥ 2/3` on `|s| < 1/2`, so the
isolated-level hypothesis is not vacuous. Known answers: `Ev(0) = 1`, `⟨T⟩ = 1/3`, `⟨V⟩ = 2/3`,
and both `nm_dilation_pressure` (`−2⟨T⟩ + ⟨V⟩ = 0`) and `nm_dilation_stationary_of_virial` give
`Ev'(0) = 0`. -/

/-- The two-level space. -/
abbrev C2 := EuclideanSpace ℂ (Fin 2)

/-- Matrices act on `ℂ²` as continuous linear maps (a star-algebra equivalence). -/
noncomputable abbrev toOp : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] (C2 →L[ℂ] C2) :=
  Matrix.toEuclideanCLM

/-- Kinetic part `(σ_z − σ_x)/3`. -/
noncomputable def Tm : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 3, -1 / 3; -1 / 3, -1 / 3]
/-- Potential part `(2σ_z + σ_x)/3`. -/
noncomputable def Vm : Matrix (Fin 2) (Fin 2) ℂ := !![2 / 3, 1 / 3; 1 / 3, -2 / 3]
/-- `T + V = σ_z`. -/
noncomputable def Hm : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
/-- Dilation generator `−σ_y/2`. -/
noncomputable def Dm : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I / 2; -Complex.I / 2, 0]

theorem Tm_add_Vm : Tm + Vm = Hm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Tm, Vm, Hm] <;> norm_num

theorem Tm_matrix_selfAdjoint : IsSelfAdjoint Tm := by
  rw [isSelfAdjoint_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Tm, Matrix.star_apply]

theorem Tm_selfAdjoint : IsSelfAdjoint (toOp Tm) := Tm_matrix_selfAdjoint.map toOp

theorem Vm_matrix_selfAdjoint : IsSelfAdjoint Vm := by
  rw [isSelfAdjoint_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Vm, Matrix.star_apply]

theorem Vm_selfAdjoint : IsSelfAdjoint (toOp Vm) := Vm_matrix_selfAdjoint.map toOp

theorem Hm_comm : Hm * Dm - Dm * Hm = Complex.I • (Vm - 2 • Tm) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Hm, Dm, Vm, Tm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The commutator is not zero (its `(0, 1)` entry is `i`). -/
example : Hm * Dm - Dm * Hm ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Hm, Dm, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem two_comm : ⁅toOp Tm + toOp Vm, toOp Dm⁆ =
    (((1 : ℝ) : ℂ) * Complex.I) • (toOp Vm - 2 • toOp Tm) := by
  rw [Ring.lie_def, ← map_add toOp, Tm_add_Vm, ← map_mul toOp, ← map_mul toOp, ← map_sub toOp,
    Hm_comm, map_smul, map_sub, map_nsmul]
  simp

/-- `a(s) = (e^{−2s} + 2eˢ)/3`. -/
noncomputable def twoA (s : ℝ) : ℝ := (Real.exp (-2 * s) + 2 * Real.exp (1 * s)) / 3
/-- `b(s) = (eˢ − e^{−2s})/3`. -/
noncomputable def twoB (s : ℝ) : ℝ := (Real.exp (1 * s) - Real.exp (-2 * s)) / 3
/-- The upper level `√(a² + b²)`. -/
noncomputable def twoEv (s : ℝ) : ℝ := Real.sqrt (twoA s ^ 2 + twoB s ^ 2)

theorem twoEv_continuous : Continuous twoEv := by
  unfold twoEv twoA twoB; fun_prop

theorem twoEv_zero : twoEv 0 = 1 := by
  simp [twoEv, twoA, twoB]; norm_num

theorem twoA_gt (s : ℝ) (hs : s ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) : 1 / 3 < twoA s := by
  have h1 := Real.add_one_le_exp (1 * s)
  have h2 := Real.exp_pos (-2 * s)
  unfold twoA; linarith [hs.1]

/-- Componentwise action of the dilated two-level Hamiltonian. -/
theorem two_apply (s : ℝ) (v : C2) (i : Fin 2) :
    (nmDilatedHamiltonian (toOp Tm) (toOp Vm) 1 s v) i =
      ((Real.exp (-2 * s) : ℝ) : ℂ) * ∑ j, Tm i j * v j +
        ((Real.exp (1 * s) : ℝ) : ℂ) * ∑ j, Vm i j * v j := by
  simp [nmDilatedHamiltonian, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

/-- Every real eigenvalue of `H(s)` is `±Ev(s)`, and `−Ev(s)` lies at distance `≥ 2/3`. -/
theorem two_gap : ∀ s ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), ∀ (e : ℝ) (v : C2), v ≠ 0 →
    nmDilatedHamiltonian (toOp Tm) (toOp Vm) 1 s v = (e : ℂ) • v →
      e = twoEv s ∨ 2 / 3 ≤ |e - twoEv s| := by
  intro s hs e v hv h
  have h0 := congrArg (fun w : C2 => w 0) h
  have h1 := congrArg (fun w : C2 => w 1) h
  simp only [two_apply, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul] at h0 h1
  simp only [Tm, Vm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one] at h0 h1
  set α : ℂ := ((Real.exp (-2 * s) : ℝ) : ℂ)
  set β : ℂ := ((Real.exp (1 * s) : ℝ) : ℂ)
  have hA : ((twoA s : ℝ) : ℂ) = (α + 2 * β) / 3 := by simp [twoA, α, β]
  have hB : ((twoB s : ℝ) : ℂ) = (β - α) / 3 := by simp [twoB, α, β]
  have hsq : ((twoA s ^ 2 + twoB s ^ 2 - e ^ 2 : ℝ) : ℂ) = 0 := by
    have k0 : ((twoA s ^ 2 + twoB s ^ 2 - e ^ 2 : ℝ) : ℂ) * v 0 = 0 := by
      push_cast; rw [hA, hB]
      linear_combination ((e : ℂ) + (α + 2 * β) / 3) * h0 + ((β - α) / 3) * h1
    have k1 : ((twoA s ^ 2 + twoB s ^ 2 - e ^ 2 : ℝ) : ℂ) * v 1 = 0 := by
      push_cast; rw [hA, hB]
      linear_combination ((β - α) / 3) * h0 + ((e : ℂ) - (α + 2 * β) / 3) * h1
    by_contra hne
    apply hv
    ext i; fin_cases i
    · simpa using (mul_eq_zero.mp k0).resolve_left hne
    · simpa using (mul_eq_zero.mp k1).resolve_left hne
  have hsq' : e ^ 2 = twoEv s ^ 2 := by
    have := Complex.ofReal_eq_zero.mp hsq
    rw [twoEv, Real.sq_sqrt (by positivity)]; linarith
  have hEvA : twoA s ≤ twoEv s := by
    rw [twoEv]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (twoB s)])
  have ha := twoA_gt s hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
  · exact Or.inl hpos
  · right
    rw [hneg, show -twoEv s - twoEv s = -(2 * twoEv s) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
    linarith

/-- `e₀` is the eigenvector of `T + V = σ_z` with eigenvalue `Ev(0) = 1`. -/
theorem two_eig : (toOp Tm + toOp Vm) (EuclideanSpace.single 0 1) =
    ((twoEv 0 : ℝ) : ℂ) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
  rw [twoEv_zero, ← map_add toOp, Tm_add_Vm]
  ext i; fin_cases i <;>
    simp [Hm, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The gap is not vacuous: `e₁` is an eigenvector of `H(0)` with the other eigenvalue `−1`,
at distance `2 ≥ 2/3` from `Ev(0) = 1`. -/
example : nmDilatedHamiltonian (toOp Tm) (toOp Vm) 1 0 (EuclideanSpace.single 1 1) =
      ((-1 : ℝ) : ℂ) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∧
    2 / 3 ≤ |(-1 : ℝ) - twoEv 0| := by
  refine ⟨?_, by rw [twoEv_zero]; norm_num⟩
  rw [nm_dilatedHamiltonian_zero, ← map_add toOp, Tm_add_Vm]
  ext i; fin_cases i <;>
    simp [Hm, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Test 3a: `nm_dilation_pressure` on the gapped two-level dilation; the predicted derivative
`−2⟨T⟩ + ⟨V⟩` is `−2/3 + 2/3 = 0` (known answer, evaluated directly). -/
example : HasDerivAt twoEv 0 0 := by
  have h := nm_dilation_pressure Tm_selfAdjoint Vm_selfAdjoint (δ := 1 / 2) (by norm_num)
    twoEv_continuous.continuousOn (g := 2 / 3) (by norm_num) (by simpa using two_gap)
    (by simp) two_eig
  have hT : (inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (toOp Tm (EuclideanSpace.single 0 1))).re = 1 / 3 := by
    simp [EuclideanSpace.inner_single_left, Tm, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hV : (inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (toOp Vm (EuclideanSpace.single 0 1))).re = 2 / 3 := by
    simp [EuclideanSpace.inner_single_left, Vm, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  rw [hT, hV] at h
  convert h using 1
  norm_num

/-- Test 3b: `nm_dilation_stationary_of_virial` with the non-zero commutator `[T + V, D] = iσ_x`
and `W = 1·V`: the isolated level of the dilated Hamiltonian is stationary at `s = 0`. -/
example : HasDerivAt twoEv 0 0 :=
  nm_dilation_stationary_of_virial Tm_selfAdjoint Vm_selfAdjoint (δ := 1 / 2) (by norm_num)
    twoEv_continuous.continuousOn (g := 2 / 3) (by norm_num) (by simpa using two_gap)
    (by simp) two_eig (toOp Dm) (toOp Vm) 1 one_ne_zero two_comm (by simp)

/-! ### The same two-level system as a strained family

`H(ε) = e^{−2σ} T + e^{σ} V` with the volumetric strain `σ(ε) = (ε₀₀ + ε₁₁ + ε₂₂)/3`, level
`Ev(ε) = √(a(σ)² + b(σ)²)`. Along the isotropic direction `σ(t·1) = t`, so the strain derivative
is `−2T + V`, and the virial commutator above makes the Nielsen–Martin pressure vanish. -/

/-- The volumetric strain `tr ε / 3`. -/
noncomputable def volStrain (ε : NMStrain) : ℝ := (ε 0 0 + ε 1 1 + ε 2 2) / 3

/-- The strained two-level Hamiltonian. -/
noncomputable def twoStrainH (ε : NMStrain) : C2 →L[ℂ] C2 :=
  nmDilatedHamiltonian (toOp Tm) (toOp Vm) 1 (volStrain ε)

theorem volStrain_mem {ε : NMStrain} (hε : ε ∈ Metric.ball (0 : NMStrain) (1 / 2)) :
    volStrain ε ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [Metric.mem_ball, dist_zero_right] at hε
  have hd (i : Fin 3) : |ε i i| ≤ ‖ε‖ :=
    (Real.norm_eq_abs (ε i i) ▸ norm_le_pi_norm (ε i) i).trans (norm_le_pi_norm ε i)
  have h0 := abs_le.mp (hd 0)
  have h1 := abs_le.mp (hd 1)
  have h2 := abs_le.mp (hd 2)
  constructor <;> unfold volStrain <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem volStrain_identity (t : ℝ) : volStrain (t • nmIdentityStrain) = t := by
  simp [volStrain, nmIdentityStrain]; ring

/-- Test 3c: `nm_pressure_zero_of_virial` on the strained two-level family (all hypotheses,
including the isolated level with gap `2/3` on the strain ball of radius `1/2`): `P = 0`. -/
example : nmPressure 1 (fun ε => twoEv (volStrain ε)) = 0 := by
  have h0 : volStrain 0 = 0 := by simp [volStrain]
  refine nm_pressure_zero_of_virial (H := twoStrainH) (δ := 1 / 2) (g := 2 / 3)
    (u := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (by norm_num) ?_ ?_ ?_ (by norm_num) ?_
    (by simp) ?_ (toOp Tm) (toOp Vm) 1 ?_ ?_ (toOp Dm) (toOp Vm) 1 one_ne_zero two_comm
    (by simp) one_ne_zero
  · exact ((nm_dilatedHamiltonian_contDiff _ _ _).comp
      (by unfold volStrain; fun_prop)).contDiffOn
  · exact fun ε _ => nm_dilatedHamiltonian_isSelfAdjoint Tm_selfAdjoint Vm_selfAdjoint _ _
  · exact (twoEv_continuous.comp (by unfold volStrain; fun_prop)).continuousOn
  · exact fun ε hε e v hv h => two_gap _ (volStrain_mem hε) e v hv h
  · rw [twoStrainH, h0, nm_dilatedHamiltonian_zero]
    exact two_eig
  · have hfun : (fun t : ℝ => twoStrainH (t • nmIdentityStrain)) =
        nmDilatedHamiltonian (toOp Tm) (toOp Vm) 1 := by
      funext t; rw [twoStrainH, volStrain_identity]
    rw [hfun]
    exact nm_dilatedHamiltonian_hasDerivAt _ _ _
  · rw [twoStrainH, h0, nm_dilatedHamiltonian_zero]

end Coelestis.SolidElectronic.QuantumStressTest
