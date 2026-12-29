import Coelestis.CriticalPhenomena.MerminWagnerOpenBoundaryResponseParent
import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialConjugation
import Mathlib.Analysis.CStarAlgebra.Exponential

/-!
# CP-11 · Global quarter-turns and Cartesian pressure

The actual tensor-product spin matrices transform under the exponentials
of total spin. Quarter-turns send the longitudinal spin to either transverse
component, leave isotropic exchange invariant, and identify the finite
Gibbs pressure for each Cartesian direction.
-/

set_option autoImplicit false
open Filter Set Matrix CertifiedGaps Coelestis.CondensedMatter NormedSpace
open scoped Matrix BigOperators Topology Matrix.Norms.L2Operator

namespace Coelestis.CriticalPhenomena

attribute [local instance] LieRing.ofAssociativeRing

/-- The three Cartesian components, in the order X, Y, Z. -/
noncomputable def mwCartesianSite {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (a : Fin 3) (x : V) : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  ![mwHigherSpinSite x (mwHigherSpinX q), mwHigherSpinSite x (mwHigherSpinY q),
    mwHigherSpinSite x (mwHigherSpinZ q)] a

/-- The signed total spin along a Cartesian direction. -/
noncomputable def mwCartesianObservable {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (σ : V → ℝ) (a : Fin 3) : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  ∑ x, (σ x : ℂ) • mwCartesianSite q a x

section Site
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

private theorem mw_rot_site_apply (j : V) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ)
    (σ τ : V → Fin (q + 1)) :
    mwHigherSpinSite j A σ τ =
      A (σ j) (τ j) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) (σ i) (τ i) := by
  rw [mwHigherSpinSite, piTensor_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ite_eq_left_of_eq_true _ _ (eq_self j)]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hi))]

private theorem mw_rot_site_sub (j : V) (A B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    mwHigherSpinSite j (A - B) = mwHigherSpinSite j A - mwHigherSpinSite j B := by
  ext σ τ
  simp only [mw_rot_site_apply, Matrix.sub_apply, sub_mul]

private theorem mw_rot_site_smul (j : V) (c : ℂ) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    mwHigherSpinSite j (c • A) = c • mwHigherSpinSite j A := by
  ext σ τ
  simp only [mw_rot_site_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

private theorem mw_rot_site_mul_same (j : V) (A B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    mwHigherSpinSite j A * mwHigherSpinSite j B = mwHigherSpinSite j (A * B) := by
  rw [mwHigherSpinSite, mwHigherSpinSite, mwHigherSpinSite, piTensor_mul]
  congr 1
  funext i
  split_ifs <;> simp

private theorem mw_rot_site_comm {i j : V} (hij : i ≠ j) (A B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    mwHigherSpinSite i A * mwHigherSpinSite j B = mwHigherSpinSite j B * mwHigherSpinSite i A := by
  rw [mwHigherSpinSite, mwHigherSpinSite, piTensor_mul, piTensor_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk
    simp [hij]
  · by_cases hk' : k = j
    · subst hk'
      simp [hk]
    · simp [hk, hk']

end Site

private theorem mw_rot_exp_plane {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (G P Q : A) (hp : G * P - P * G = Q) (hq : G * Q - Q * G = -P)
    (t : ℝ) :
    exp (t • G) * P * exp (-(t • G)) = Real.cos t • P + Real.sin t • Q := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let S (s : ℝ) := Real.cos s • P + Real.sin s • Q
  have hS (s : ℝ) : HasDerivAt S (G * S s - S s * G + 0) s := by
    have he (c d : ℝ) : G * (c • P + d • Q) - (c • P + d • Q) * G =
        c • (G * P - P * G) + d • (G * Q - Q * G) := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
    have hDeriv : G * S s - S s * G + 0 =
        (-Real.sin s) • P + Real.cos s • Q := by
      dsimp only [S]
      rw [he, hp, hq, add_zero, smul_neg, neg_smul, add_comm]
    rw [hDeriv]
    exact ((Real.hasDerivAt_cos s).smul_const P).add ((Real.hasDerivAt_sin s).smul_const Q)
  have h := exp_conjugate_eq_initial_add_integral_of_forced_commutator G S (fun _ => 0) 0 t hS
    (by simp)
  have hp' : exp (t • G) * exp (-(t • G)) = (1 : A) := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl (t • G)).neg_right, add_neg_cancel, exp_zero]
  have h' : exp (-(t • G)) * S t * exp (t • G) = P := by
    simpa [S, smul_neg] using h
  calc
    _ = exp (t • G) * (exp (-(t • G)) * S t * exp (t • G)) * exp (-(t • G)) := by rw [h']
    _ = (exp (t • G) * exp (-(t • G))) * S t * (exp (t • G) * exp (-(t • G))) := by
      simp only [mul_assoc]
    _ = _ := by rw [hp', one_mul, mul_one]

private theorem mw_rot_exp_fixed {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (G P : A) (hp : G * P - P * G = 0) (t : ℝ) :
    exp (t • G) * P * exp (-(t • G)) = P := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hc : Commute G P := sub_eq_zero.mp hp
  rw [(hc.smul_left t).exp_left.eq, mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.refl (t • G)).neg_right, add_neg_cancel, exp_zero, mul_one]

private theorem mw_rot_local_yz (q : ℕ) :
    ⁅mwHigherSpinY q, mwHigherSpinZ q⁆ = Complex.I • mwHigherSpinX q := by
  let P := mwHigherSpinPlus q
  let M := mwHigherSpinMinus q
  let Z := mwHigherSpinZ q
  let C := (algebraMap ℝ ℂ).mapMatrix (m := Fin (q + 1))
  have hZP : ⁅Z, P⁆ = P := by
    simpa only [P, Z, C, mwHigherSpinPlus, mwHigherSpinZ, Ring.lie_def, map_sub, map_mul]
      using congrArg C (spin_z_plus_commutator (q + 1))
  have hZM : ⁅Z, M⁆ = -M := by
    simpa only [M, Z, C, mwHigherSpinMinus, mwHigherSpinZ, Ring.lie_def, map_sub, map_mul, map_neg]
      using congrArg C (spin_z_minus_commutator (q + 1))
  have hMZ : ⁅M, Z⁆ = M := by rw [← lie_skew M Z, hZM, neg_neg]
  have hPZ : ⁅P, Z⁆ = -P := by rw [← lie_skew P Z, hZP]
  change ⁅(Complex.I / 2) • (M - P), Z⁆ = Complex.I • ((1 / 2 : ℂ) • (P + M))
  rw [smul_lie, sub_lie, hMZ, hPZ, sub_neg_eq_add, smul_smul, add_comm M P]
  congr 1
  ring

private theorem mw_rot_global_actions {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (x : V) :
    let X := mwCartesianSite (V := V) q 0
    let Y := mwCartesianSite (V := V) q 1
    let Z := mwCartesianSite (V := V) q 2
    let TX := mwCartesianObservable q (fun _ : V => 1) 0
    let TY := mwCartesianObservable q (fun _ : V => 1) 1
    (⁅TX, X x⁆ = 0 ∧ ⁅TX, Y x⁆ = Complex.I • Z x ∧ ⁅TX, Z x⁆ = (-Complex.I) • Y x) ∧
    (⁅TY, X x⁆ = (-Complex.I) • Z x ∧ ⁅TY, Y x⁆ = 0 ∧ ⁅TY, Z x⁆ = Complex.I • X x) := by
  obtain ⟨hS, hY, hZ, hCas⟩ := mw_higher_spin_tensor_sites (V := V) q
  have hX := mw_mode_actions hS (fun _ : V => (1 : ℂ)) x
  simp only [one_mul] at hX
  refine ⟨hX, ?_⟩
  let X := mwCartesianSite (V := V) q 0
  let Y := mwCartesianSite (V := V) q 1
  let Z := mwCartesianSite (V := V) q 2
  have hx (j : V) (hj : j ≠ x) : ⁅Y j, X x⁆ = 0 := by
    change mwHigherSpinSite j (mwHigherSpinY q) * mwHigherSpinSite x (mwHigherSpinX q) -
      mwHigherSpinSite x (mwHigherSpinX q) * mwHigherSpinSite j (mwHigherSpinY q) = 0
    rw [mw_rot_site_comm hj, sub_self]
  have hy (j : V) (hj : j ≠ x) : ⁅Y j, Y x⁆ = 0 := by
    change mwHigherSpinSite j (mwHigherSpinY q) * mwHigherSpinSite x (mwHigherSpinY q) -
      mwHigherSpinSite x (mwHigherSpinY q) * mwHigherSpinSite j (mwHigherSpinY q) = 0
    rw [mw_rot_site_comm hj, sub_self]
  have hz (j : V) (hj : j ≠ x) : ⁅Y j, Z x⁆ = 0 := by
    change mwHigherSpinSite j (mwHigherSpinY q) * mwHigherSpinSite x (mwHigherSpinZ q) -
      mwHigherSpinSite x (mwHigherSpinZ q) * mwHigherSpinSite j (mwHigherSpinY q) = 0
    rw [mw_rot_site_comm hj, sub_self]
  change ⁅mwSpinMode (fun _ : V => 1) Y, X x⁆ = _ ∧ _ ∧ _
  rw [mw_mode_site _ _ _ _ hx]
  change (1 : ℂ) • ⁅Y x, X x⁆ = (-Complex.I) • Z x ∧
    ⁅mwSpinMode (fun _ : V => 1) Y, Y x⁆ = 0 ∧
    ⁅mwSpinMode (fun _ : V => 1) Y, Z x⁆ = Complex.I • X x
  rw [mw_mode_site _ _ _ _ hy, mw_mode_site _ _ _ _ hz]
  simp only [one_smul, lie_self, true_and]
  constructor
  · have hh : ⁅X x, Y x⁆ = Complex.I • Z x := hS.xy x
    rw [← lie_skew (Y x) (X x), hh, neg_smul]
  · change mwHigherSpinSite x (mwHigherSpinY q) * mwHigherSpinSite x (mwHigherSpinZ q) -
      mwHigherSpinSite x (mwHigherSpinZ q) * mwHigherSpinSite x (mwHigherSpinY q) = _
    rw [mw_rot_site_mul_same, mw_rot_site_mul_same, ← mw_rot_site_sub]
    change mwHigherSpinSite x ⁅mwHigherSpinY q, mwHigherSpinZ q⁆ = _
    rw [mw_rot_local_yz, mw_rot_site_smul]
    rfl

private theorem mw_rot_observable_hermitian {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (σ : V → ℝ) (a : Fin 3) : (mwCartesianObservable q σ a).IsHermitian := by
  obtain ⟨hS, hY, hZ, _⟩ := mw_higher_spin_tensor_sites (V := V) q
  have h (i : V) : (mwCartesianSite q a i)ᴴ = mwCartesianSite q a i := by
    fin_cases a
    · exact hS.herm i
    · exact hY i
    · exact hZ i
  unfold Matrix.IsHermitian mwCartesianObservable
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h]

private theorem mw_rot_zero_field_decomp {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (s : V → D → V) (J : D → ℝ) (σ : V → ℝ) (b : ℝ) :
    mwFiniteRangeHamiltonian q s J σ b =
      mwFiniteRangeHamiltonian q s J σ 0 - (b : ℂ) • mwCartesianObservable q σ 2 := by
  unfold mwFiniteRangeHamiltonian mwWeightedSignedHamiltonian mwCartesianObservable
  simp only [zero_mul, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero, sub_eq_add_neg]
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_neg, Complex.ofReal_mul, smul_smul]
  rfl

/-- The two global quarter-turns, about Y and X respectively, are
exponentials of total spin and send Z to X and Y at every site. -/
theorem mw_global_spin_quarter_turns {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ) :
    let X (x : V) := mwCartesianSite q 0 x
    let Y (x : V) := mwCartesianSite q 1 x
    let Z (x : V) := mwCartesianSite q 2 x
    let M := Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ
    ∃ u v : unitary M,
      (u : M) = exp ((Real.pi / 2 : ℝ) • ((-Complex.I) • mwCartesianObservable q (fun _ : V => 1) 1)) ∧
      (v : M) = exp ((Real.pi / 2 : ℝ) • (Complex.I • mwCartesianObservable q (fun _ : V => 1) 0)) ∧
      (∀ x, Unitary.conjStarAlgAut ℂ M u (X x) = -Z x ∧
        Unitary.conjStarAlgAut ℂ M u (Y x) = Y x ∧ Unitary.conjStarAlgAut ℂ M u (Z x) = X x) ∧
      (∀ x, Unitary.conjStarAlgAut ℂ M v (X x) = X x ∧
        Unitary.conjStarAlgAut ℂ M v (Y x) = -Z x ∧ Unitary.conjStarAlgAut ℂ M v (Z x) = Y x) := by
  let M := Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ
  letI : NormedAlgebra ℝ M := NormedAlgebra.restrictScalars ℝ ℂ M
  letI : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℂ M
  let X := mwCartesianSite (V := V) q 0
  let Y := mwCartesianSite (V := V) q 1
  let Z := mwCartesianSite (V := V) q 2
  let TX := mwCartesianObservable q (fun _ : V => 1) 0
  let TY := mwCartesianObservable q (fun _ : V => 1) 1
  let G : M := (-Complex.I) • TY
  let K : M := Complex.I • TX
  let t := Real.pi / 2
  have hTY : star TY = TY := mw_rot_observable_hermitian q (fun _ : V => 1) 1
  have hTX : star TX = TX := mw_rot_observable_hermitian q (fun _ : V => 1) 0
  have hG : star (t • G) = -(t • G) := by
    simp only [G, star_smul, star_trivial, star_neg, Complex.star_def, Complex.conj_I, neg_neg, hTY]
    simp only [neg_smul, smul_neg, neg_neg]
  have hK : star (t • K) = -(t • K) := by
    simp only [K, star_smul, star_trivial, Complex.star_def, Complex.conj_I, hTX, neg_smul, smul_neg]
  let u : unitary M := ⟨exp (t • G), exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hG)⟩
  let v : unitary M := ⟨exp (t • K), exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hK)⟩
  have hU (A : M) : Unitary.conjStarAlgAut ℂ M u A = exp (t • G) * A * exp (-(t • G)) := by
    rw [Unitary.conjStarAlgAut_apply]
    change exp (t • G) * A * star (exp (t • G)) = _
    rw [star_exp, hG]
  have hV (A : M) : Unitary.conjStarAlgAut ℂ M v A = exp (t • K) * A * exp (-(t • K)) := by
    rw [Unitary.conjStarAlgAut_apply]
    change exp (t • K) * A * star (exp (t • K)) = _
    rw [star_exp, hK]
  have hPlane (A B C : M) (hA : ⁅A, B⁆ = C) (hB : ⁅A, C⁆ = -B) :
      exp (t • A) * B * exp (-(t • A)) = C := by
    simpa only [t, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add] using
      mw_rot_exp_plane A B C hA hB t
  refine ⟨u, v, rfl, rfl, ?_, ?_⟩
  · intro x
    obtain ⟨_, ⟨hyx, hyy, hyz⟩⟩ := mw_rot_global_actions q x
    change ⁅TY, X x⁆ = (-Complex.I) • Z x at hyx
    change ⁅TY, Y x⁆ = 0 at hyy
    change ⁅TY, Z x⁆ = Complex.I • X x at hyz
    have hGz : ⁅G, Z x⁆ = X x := by
      change ⁅(-Complex.I) • TY, Z x⁆ = X x
      rw [smul_lie, hyz, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    have hGx : ⁅G, X x⁆ = -Z x := by
      change ⁅(-Complex.I) • TY, X x⁆ = -Z x
      rw [smul_lie, hyx, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
    have hGy : ⁅G, Y x⁆ = 0 := by
      change ⁅(-Complex.I) • TY, Y x⁆ = 0
      rw [smul_lie, hyy, smul_zero]
    change (Unitary.conjStarAlgAut ℂ M u (X x) = -Z x) ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · rw [hU]
      exact hPlane G (X x) (-Z x) hGx (by rw [lie_neg, hGz])
    · rw [hU]
      exact mw_rot_exp_fixed G (Y x) hGy t
    · rw [hU]
      exact hPlane G (Z x) (X x) hGz hGx
  · intro x
    obtain ⟨⟨hxx, hxy, hxz⟩, _⟩ := mw_rot_global_actions q x
    change ⁅TX, X x⁆ = 0 at hxx
    change ⁅TX, Y x⁆ = Complex.I • Z x at hxy
    change ⁅TX, Z x⁆ = (-Complex.I) • Y x at hxz
    have hKz : ⁅K, Z x⁆ = Y x := by
      change ⁅Complex.I • TX, Z x⁆ = Y x
      rw [smul_lie, hxz, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    have hKy : ⁅K, Y x⁆ = -Z x := by
      change ⁅Complex.I • TX, Y x⁆ = -Z x
      rw [smul_lie, hxy, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hKx : ⁅K, X x⁆ = 0 := by
      change ⁅Complex.I • TX, X x⁆ = 0
      rw [smul_lie, hxx, smul_zero]
    change (Unitary.conjStarAlgAut ℂ M v (X x) = X x) ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · rw [hV]
      exact mw_rot_exp_fixed K (X x) hKx t
    · rw [hV]
      exact hPlane K (Y x) (-Z x) hKy (by rw [lie_neg, hKz])
    · rw [hV]
      exact hPlane K (Z x) (Y x) hKz hKy

/-- Isotropic exchange and a Cartesian source obtained from the longitudinal
source are related to the original Hamiltonian by unitary conjugation. -/
theorem mw_cartesian_hamiltonian_conjugate {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (s : V → D → V) (J : D → ℝ) (σ : V → ℝ) (a : Fin 3) :
    let M := Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ
    ∃ u : unitary M, ∀ b : ℝ,
      Unitary.conjStarAlgAut ℂ M u (mwFiniteRangeHamiltonian q s J σ b) =
        mwFiniteRangeHamiltonian q s J σ 0 - (b : ℂ) • mwCartesianObservable q σ a := by
  let M := Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ
  let H := mwFiniteRangeHamiltonian q s J σ 0
  let X := mwCartesianSite (V := V) q 0
  let Y := mwCartesianSite (V := V) q 1
  let Z := mwCartesianSite (V := V) q 2
  obtain ⟨u, v, _, _, hU, hV⟩ := mw_global_spin_quarter_turns (V := V) q
  let U := Unitary.conjStarAlgAut ℂ M u
  let W := Unitary.conjStarAlgAut ℂ M v
  have hObs (R : M ≃⋆ₐ[ℂ] M) (a : Fin 3) (hr : ∀ x, R (Z x) = mwCartesianSite q a x) :
      R (mwCartesianObservable q σ 2) = mwCartesianObservable q σ a := by
    unfold mwCartesianObservable
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl (fun x _ => congrArg ((σ x : ℂ) • ·) (hr x))
  have hBond (R : M ≃⋆ₐ[ℂ] M)
      (h : ∀ x y, R (X x * X y + Y x * Y y + Z x * Z y) =
        X x * X y + Y x * Y y + Z x * Z y) : R H = H := by
    dsimp only [H, mwFiniteRangeHamiltonian, mwWeightedSignedHamiltonian]
    simp only [zero_mul, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero,
      map_sum, map_smul, map_neg]
    apply Finset.sum_congr rfl
    intro e _
    exact congrArg (fun A : M => (J e.2 : ℂ) • (-A)) (h e.1 (s e.1 e.2))
  have hHu : U H = H := by
    apply hBond
    intro x y
    have ⟨hx, hy, hz⟩ := hU x
    have ⟨hx', hy', hz'⟩ := hU y
    change U (X x) = -Z x at hx
    change U (Y x) = Y x at hy
    change U (Z x) = X x at hz
    change U (X y) = -Z y at hx'
    change U (Y y) = Y y at hy'
    change U (Z y) = X y at hz'
    simp only [map_add, map_mul, hx, hy, hz, hx', hy', hz', neg_mul_neg]
    abel
  have hHv : W H = H := by
    apply hBond
    intro x y
    have ⟨hx, hy, hz⟩ := hV x
    have ⟨hx', hy', hz'⟩ := hV y
    change W (X x) = X x at hx
    change W (Y x) = -Z x at hy
    change W (Z x) = Y x at hz
    change W (X y) = X y at hx'
    change W (Y y) = -Z y at hy'
    change W (Z y) = Y y at hz'
    simp only [map_add, map_mul, hx, hy, hz, hx', hy', hz', neg_mul_neg]
    abel
  fin_cases a
  · refine ⟨u, fun b => ?_⟩
    change U (mwFiniteRangeHamiltonian q s J σ b) = _
    rw [mw_rot_zero_field_decomp, map_sub, map_smul, hHu, hObs U 0 (fun x => (hU x).2.2)]
    rfl
  · refine ⟨v, fun b => ?_⟩
    change W (mwFiniteRangeHamiltonian q s J σ b) = _
    rw [mw_rot_zero_field_decomp, map_sub, map_smul, hHv, hObs W 1 (fun x => (hV x).2.2)]
    rfl
  · refine ⟨1, fun b => ?_⟩
    rw [map_one, StarAlgEquiv.one_apply]
    exact mw_rot_zero_field_decomp q s J σ b

/-- Finite Hermitian Gibbs partitions are invariant under unitary conjugation. -/
theorem mw_unitary_gibbs_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (u : unitary (Matrix ι ι ℂ)) (hA : A.IsHermitian)
    (hU : (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u A).IsHermitian) (β : ℝ) :
    mwQuantumPartition hU β = mwQuantumPartition hA β := by
  let M := Matrix ι ι ℂ
  letI : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℂ M
  rw [← Complex.ofReal_inj, mw_quantum_partition_eq_trace_exp, mw_quantum_partition_eq_trace_exp]
  have hExp (X : M) :
      exp (Unitary.conjStarAlgAut ℂ M u X) = (u : M) * exp X * (star u : M) := by
    change exp ((u : M) * X * (star u : M)) = _
    exact NormedSpace.exp_units_conj (Unitary.toUnits u) X
  rw [← map_smul, hExp, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

/-- The actual finite pressure for any Cartesian source equals the original
longitudinal pressure. -/
theorem mw_cartesian_pressure_eq {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (s : V → D → V) (J : D → ℝ) (σ : V → ℝ) (a : Fin 3) (β b : ℝ)
    (h : (mwFiniteRangeHamiltonian q s J σ 0 - (b : ℂ) • mwCartesianObservable q σ a).IsHermitian) :
    Real.log (mwQuantumPartition h β) / (Fintype.card V : ℝ) =
      mwFiniteRangePressure q s J σ β b := by
  obtain ⟨u, hu⟩ := mw_cartesian_hamiltonian_conjugate q s J σ a
  have hRef := mw_finite_range_hermitian q s J σ b
  have hTrans : (Unitary.conjStarAlgAut ℂ (Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ)
      u (mwFiniteRangeHamiltonian q s J σ b)).IsHermitian := (hu b).symm ▸ h
  have hp := mw_unitary_gibbs_partition u hRef hTrans β
  unfold mwFiniteRangePressure
  have hCongr {A B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ}
      (e : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
      mwQuantumPartition hA β = mwQuantumPartition hB β := by subst B; rfl
  rw [(hCongr (hu b).symm h hTrans).trans hp]

end Coelestis.CriticalPhenomena
