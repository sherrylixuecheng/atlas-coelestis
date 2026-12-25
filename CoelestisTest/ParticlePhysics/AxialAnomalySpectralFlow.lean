import Coelestis.ParticlePhysics.AxialAnomalySpectralFlow
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Tests for the 1+1 axial anomaly by spectral flow (PP-10)

Known answers of the flux parameter and the level energies, a direct count of a half-quantum
flow (showing the zero-mode endpoint effect), and witnesses that the hypotheses of the
integer-flux, electric-field and Landau-sector theorems hold together; known answers and
witnesses for the regularized charges and the counted Landau degeneracy; and a Fock-space model
(number states in `ℓ²(ℕ)`) in which the ladder hypotheses `⟨a x, y⟩ = ⟨x, a† y⟩` and
`[a, a†] = 1` hold, used as witness for the lowest-Landau-level chirality theorems, and for the `Π`-algebra
(`Π_x = a + a†`, `Π_y = −i(a − a†)`, `eB = 2`) and the Landau-gauge commutator.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics MeasureTheory

private lemma twoPi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

/-- With `e = 1` and `L = 2π` the flux parameter equals `A`. -/
private lemma fluxPhase_unit (A : ℝ) : fluxPhase 1 (2 * Real.pi) A = A := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold fluxPhase
  field_simp

/-- Known answer: with `e = 1`, `L = 2π`, `A = 0` the right-moving energy of level `n` is `n`
and the left-moving energy is `−n`. -/
example (n : ℤ) : rightEnergy 1 (2 * Real.pi) 0 n = n ∧ leftEnergy 1 (2 * Real.pi) 0 n = -n := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold rightEnergy leftEnergy
  constructor <;> field_simp <;> ring

/-- Known answer: half a flux quantum, starting with a zero mode at `n = 0`. The right sector
gains a hole (`N_R = −1`) and the left sector is unchanged (`N_L = 0`). -/
example : flowNumber (rightEnergy 1 (2 * Real.pi)) 0 (1 / 2) = -1 ∧
    flowNumber (leftEnergy 1 (2 * Real.pi)) 0 (1 / 2) = 0 := by
  rw [right_spectral_flow twoPi_pos, left_spectral_flow twoPi_pos, fluxPhase_unit,
    fluxPhase_unit]
  norm_num [Int.ceil_eq_iff, Int.floor_eq_iff]

/-- Witness for the integer-flux theorem: two flux quanta give `N_R = −2`, `N_L = 2`. -/
example : flowNumber (rightEnergy 1 (2 * Real.pi)) 0 2 = -2 ∧
    flowNumber (leftEnergy 1 (2 * Real.pi)) 0 2 = 2 := by
  obtain ⟨hR, hL, -, -⟩ := axial_anomaly_integer_flux twoPi_pos 0 2 2
    (by rw [fluxPhase_unit, fluxPhase_unit]; norm_num)
  exact ⟨hR, hL⟩

/-- Witness for the electric-field theorem: constant field `E = 1`, `A(t) = −t` on `[0, 3]`
(three flux quanta) on a circle of length `2π` gives `ΔQ₅ = (1/π)·2π·3 = 6`. -/
example : ((flowNumber (rightEnergy 1 (2 * Real.pi)) (-0) (-3) -
    flowNumber (leftEnergy 1 (2 * Real.pi)) (-0) (-3) : ℤ) : ℝ) = 6 := by
  have h := (axial_anomaly_electric_field twoPi_pos (fun t => -t) (fun _ => 1) 0 3 (-3)
    (fun t => by simpa using hasDerivAt_neg t) intervalIntegrable_const
    (by rw [fluxPhase_unit, fluxPhase_unit]; norm_num)).1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [h]
  simp
  field_simp
  norm_num

/-- Witness for the Landau-sector theorem: `e = 1`, `B = 2π`, `Lₓ = L_y = 1` gives degeneracy
`D = 1`, and the hypotheses hold with the same field history. -/
example : ((1 : ℕ) : ℝ) * ((flowNumber (rightEnergy 1 (2 * Real.pi)) (-0) (-3) -
    flowNumber (leftEnergy 1 (2 * Real.pi)) (-0) (-3) : ℤ) : ℝ) =
      1 ^ 2 * (2 * Real.pi) * (1 * 1 * (2 * Real.pi)) / (2 * Real.pi ^ 2) *
        ∫ _ in (0 : ℝ)..3, (1 : ℝ) :=
  axial_anomaly_landau_sector twoPi_pos 1
    (by have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; push_cast; field_simp) (fun t => -t) (fun _ => 1) 0 3 (-3)
    (fun t => by simpa using hasDerivAt_neg t) intervalIntegrable_const
    (by rw [fluxPhase_unit, fluxPhase_unit]; norm_num)


/-! ### Regularized charges -/

open Filter Topology

private lemma gap_half (n : ℤ) : (n : ℝ) ≠ 1 / 2 := by
  intro h
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

private lemma gap_seven_quarters (n : ℤ) : (n : ℝ) ≠ 7 / 4 := by
  intro h
  have h2 : ((4 * n : ℤ) : ℝ) = 7 := by push_cast; linarith
  have h3 : 4 * n = 7 := by exact_mod_cast h2
  omega

/-- Known answer: at half a flux quantum the regularized vacuum axial charge `1 − 2{θ}` is `0`
(the sawtooth crosses zero midway between level crossings). -/
example : Tendsto (fun δ => regRightCharge 1 (2 * Real.pi) (1 / 2) (1 / 2) δ -
    regLeftCharge 1 (2 * Real.pi) (1 / 2) (1 / 2) δ) (𝓝[>] 0) (𝓝 0) := by
  have h := regularized_vacuum_axial_charge twoPi_pos (1 / 2)
    (by rw [fluxPhase_unit]; exact gap_half)
  have hfr : Int.fract (fluxPhase 1 (2 * Real.pi) (1 / 2)) = 1 / 2 := by
    rw [fluxPhase_unit, Int.fract_eq_iff]
    refine ⟨by norm_num, by norm_num, 0, by norm_num⟩
  rw [hfr] at h
  norm_num at h
  exact h

/-- Witness for the regularized anomaly with a non-integer flux change: `θ` goes from `1/2` to
`7/4` (one and a quarter quanta) and the regularized axial charge changes by `−5/2`. -/
example : Tendsto (regAxialChange 1 (2 * Real.pi) (1 / 2) (7 / 4)) (𝓝[>] 0) (𝓝 (-(5 / 2))) := by
  have h := regularized_axial_anomaly twoPi_pos (1 / 2) (7 / 4)
    (by rw [fluxPhase_unit]; exact gap_half) (by rw [fluxPhase_unit]; exact gap_seven_quarters)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hval : -(1 * (2 * Real.pi) * (7 / 4 - 1 / 2) / Real.pi) = -(5 / 2) := by
    field_simp
    ring
  rw [hval] at h
  exact h

/-! ### Landau degeneracy -/

/-- Known answer: with `eBL_y = 2π` (one flux quantum through a unit square) the guiding
centre of `j = 0` lies in `[0, 1)` and that of `j = 1` does not. -/
example : (0 : ℤ) ∈ landauGuidingCentres 1 (2 * Real.pi) 1 1 ∧
    (1 : ℤ) ∉ landauGuidingCentres 1 (2 * Real.pi) 1 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · simp [landauGuidingCentres]
  · simp only [landauGuidingCentres, Set.mem_ofPred_eq, not_and, not_lt]
    intro _
    field_simp
    norm_num

/-- Witness for the counted degeneracy: three flux quanta through `Lₓ = 2`, `L_y = 1` with
`e = 1`, `B = 3π` give exactly three lowest-Landau-level states. -/
example : (landauGuidingCentres 1 (3 * Real.pi) 2 1).ncard = 3 :=
  landau_degeneracy (by norm_num) 3 (by norm_num) (by ring)

/-! ### Ladder algebra: a Fock-space model -/

open scoped InnerProductSpace

/-- Number states `|n⟩` as unit vectors of `ℓ²(ℕ)`. -/
private noncomputable def fockVec (n : ℕ) : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 n (1 : ℂ)

private lemma fockVec_orthonormal : Orthonormal ℂ fockVec := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [fockVec, fockVec, lp.inner_single_left, lp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij, Pi.single_eq_of_ne hij]; simp

/-- The finite-particle Fock space: the span of the number states. -/
private noncomputable abbrev Fock : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) :=
  Submodule.span ℂ (Set.range fockVec)

private noncomputable def fockBasis : Module.Basis ℕ ℂ Fock :=
  Module.Basis.span fockVec_orthonormal.linearIndependent

private lemma fockBasis_inner' (i j : ℕ) :
    ⟪(fockBasis i : lp (fun _ : ℕ => ℂ) 2), (fockBasis j : lp (fun _ : ℕ => ℂ) 2)⟫_ℂ =
      if i = j then 1 else 0 := by
  rw [fockBasis, Module.Basis.coe_span_apply, Module.Basis.coe_span_apply]
  exact orthonormal_iff_ite.mp fockVec_orthonormal i j

/-- Annihilation operator `a|n⟩ = √n |n − 1⟩`. -/
private noncomputable def annih : Fock →ₗ[ℂ] Fock :=
  fockBasis.constr ℂ fun n => match n with
    | 0 => 0
    | k + 1 => ((Real.sqrt (k + 1) : ℝ) : ℂ) • fockBasis k

/-- Creation operator `a†|n⟩ = √(n + 1) |n + 1⟩`. -/
private noncomputable def creat : Fock →ₗ[ℂ] Fock :=
  fockBasis.constr ℂ fun n => ((Real.sqrt (n + 1) : ℝ) : ℂ) • fockBasis (n + 1)

private lemma sqrt_mul_self_complex (x : ℝ) (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private lemma fock_comm (v : Fock) : annih (creat v) - creat (annih v) = v := by
  have hL : annih.comp creat - creat.comp annih = LinearMap.id := by
    refine fockBasis.ext fun n => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, creat, annih,
      Module.Basis.constr_basis, map_smul, smul_smul]
    cases n with
    | zero => simp
    | succ k =>
      simp only [map_smul, Module.Basis.constr_basis, smul_smul]
      rw [sqrt_mul_self_complex _ (by positivity), sqrt_mul_self_complex _ (by positivity),
        ← sub_smul]
      push_cast
      ring_nf
      exact one_smul _ _
  exact LinearMap.congr_fun hL v

private lemma fock_adj (x y : Fock) : ⟪annih x, y⟫_ℂ = ⟪x, creat y⟫_ℂ := by
  have hL : (innerₛₗ ℂ).comp annih = (innerₛₗ ℂ).compl₂ creat := by
    refine fockBasis.ext fun m => fockBasis.ext fun n => ?_
    rw [LinearMap.comp_apply, LinearMap.compl₂_apply, innerₛₗ_apply_apply, innerₛₗ_apply_apply]
    unfold annih creat
    rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
    cases m with
    | zero =>
      simp only [Submodule.coe_inner, Submodule.coe_smul, inner_zero_left,
        inner_smul_right, fockBasis_inner']
      simp
    | succ k =>
      simp only [Submodule.coe_inner, Submodule.coe_smul, inner_smul_left, inner_smul_right,
        fockBasis_inner', Complex.conj_ofReal]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn]
  exact congrArg (fun f => f y) (LinearMap.congr_fun hL x)

/-- Witness: in the Fock space the vacuum `|0⟩` is a lowest-Landau-level state, and the
single-chirality theorem's hypotheses hold (`a`, `a†` adjoint, `[a, a†] = 1`). -/
example : weylLandauHamiltonian 2 1 annih creat (fockBasis 0, 0) = (2 : ℂ) • (fockBasis 0, (0 : Fock)) ∧
    (2 : ℂ) = ((2 : ℝ) : ℂ) ∧ annih (fockBasis 0) = 0 := by
  have hLLL : annih (fockBasis 0) = 0 := by simp [annih, Module.Basis.constr_basis]
  refine ⟨?_, by norm_num, hLLL⟩
  have h := weyl_lll_chiral_branch 2 1 annih creat (fockBasis 0) hLLL
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [h2] at h
  exact h

/-- Single-chirality classification holds in the Fock model (no `ε = −p_z` state). -/
example : ∀ ε : ℂ, weylLandauHamiltonian 2 1 annih creat (0, fockBasis 0) ≠
    ε • ((0 : Fock), fockBasis 0) := fun ε =>
  (weyl_single_chirality_only_lll 2 1 one_ne_zero annih creat fock_adj fock_comm).2 _ ε
    (fockBasis.ne_zero 0)

/-- Witness for the pairing theorem: at `p_z = 0`, `κ = 1` the state `(|1⟩, |0⟩)` has energy
`1`; the theorem then gives a partner at `−1` and `0 < 1`. -/
example : (0 : ℝ) ^ 2 < 1 ^ 2 ∧ ∃ χ : Fock × Fock, χ ≠ 0 ∧
    weylLandauHamiltonian 0 1 annih creat χ = ((-1 : ℝ) : ℂ) • χ := by
  have hEig : weylLandauHamiltonian 0 1 annih creat (fockBasis 1, fockBasis 0) =
      ((1 : ℝ) : ℂ) • (fockBasis 1, fockBasis 0) := by
    simp [weylLandauHamiltonian, annih, creat, Module.Basis.constr_basis]
  exact weyl_higher_levels_paired 0 1 one_ne_zero annih creat fock_adj fock_comm
    (fockBasis 1) (fockBasis 0) (fockBasis.ne_zero 1) (fockBasis.ne_zero 0) 1 hEig


/-! ### `Π`-algebra in the Fock model -/

private lemma fock_comm_op : annih * creat - creat * annih = 1 := by
  refine LinearMap.ext fun v => ?_
  simpa only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self] using fock_comm v

private lemma fock_adj' (x y : Fock) : ⟪creat x, y⟫_ℂ = ⟪x, annih y⟫_ℂ := by
  rw [← inner_conj_symm, ← fock_adj, inner_conj_symm]

/-- Kinetic momenta of the Fock model with `eB = 2`: `Π_x = a + a†`, `Π_y = −i(a − a†)`. -/
private noncomputable def fockPx : Fock →ₗ[ℂ] Fock := annih + creat

private noncomputable def fockPy : Fock →ₗ[ℂ] Fock := (-Complex.I) • (annih - creat)

private lemma fockPx_symm (u v : Fock) : ⟪fockPx u, v⟫_ℂ = ⟪u, fockPx v⟫_ℂ := by
  simp only [fockPx, LinearMap.add_apply, inner_add_left, inner_add_right, fock_adj, fock_adj']
  ring

private lemma fockPy_symm (u v : Fock) : ⟪fockPy u, v⟫_ℂ = ⟪u, fockPy v⟫_ℂ := by
  simp only [fockPy, LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, fock_adj, fock_adj', map_neg,
    Complex.conj_I, neg_neg]
  ring

private lemma ladder_pi_comm {W : Type*} [AddCommGroup W] [Module ℂ W] (a ad : Module.End ℂ W)
    (h : a * ad - ad * a = 1) :
    (a + ad) * ((-Complex.I) • (a - ad)) - ((-Complex.I) • (a - ad)) * (a + ad) =
      (Complex.I * (2 : ℝ)) • 1 := by
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  push_cast
  linear_combination (norm := module) (2 * Complex.I) • h

private lemma ladder_x_comm {W : Type*} [AddCommGroup W] [Module ℂ W] (a ad : Module.End ℂ W)
    (h : a * ad - ad * a = 1) :
    ((1 / 2 : ℂ) • (a + ad)) * ((-Complex.I) • (a - ad)) -
      ((-Complex.I) • (a - ad)) * ((1 / 2 : ℂ) • (a + ad)) = Complex.I • 1 := by
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) Complex.I • h

private lemma fockP_comm : fockPx * fockPy - fockPy * fockPx = (Complex.I * (2 : ℝ)) • 1 :=
  ladder_pi_comm annih creat fock_comm_op

/-- Witness for the `Π`-algebra theorems: in the Fock model `Π_x = a + a†`, `Π_y = −i(a − a†)`
are symmetric with `[Π_x, Π_y] = 2i` (`eB = 2`), so the ladder algebra and the
lowest-Landau-level chirality statements apply to `σ·Π` on the sector `Π_z = p_z`. -/
example (p : ℝ) :
    (∀ u v : Fock, ⟪ladderLower fockPx fockPy 2 u, v⟫_ℂ = ⟪u, ladderRaise fockPx fockPy 2 v⟫_ℂ) ∧
      (∀ v : Fock, pauliHamiltonian fockPx fockPy ((p : ℂ) • 1) (0, v) ≠ (p : ℂ) • ((0 : Fock), v) ∨
        v = 0) := by
  refine ⟨(pi_ladder_algebra fockPx fockPy 2 (by norm_num) fockPx_symm fockPy_symm
    fockP_comm).1, fun v => ?_⟩
  by_cases hv : v = 0
  · exact Or.inr hv
  · exact Or.inl ((pauli_landau_chirality fockPx fockPy ((p : ℂ) • 1) 2 p (by norm_num)
      (fun w => rfl) fockPx_symm fockPy_symm fockP_comm).2.1 v p hv)

/-- Witness for the Landau-gauge commutator: in the Fock model `x = (a + a†)/2`,
`p_x = −i(a − a†)`, `p_y = 0` satisfy the canonical commutators. -/
example : ((1 / 2 : ℂ) • (annih + creat)) * fockPy - fockPy * ((1 / 2 : ℂ) • (annih + creat)) =
    Complex.I • (1 : Module.End ℂ Fock) :=
  ladder_x_comm annih creat fock_comm_op

end CoelestisTest.ParticlePhysics
