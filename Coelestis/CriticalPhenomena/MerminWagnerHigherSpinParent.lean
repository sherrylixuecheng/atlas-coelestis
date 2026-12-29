import CertifiedGaps.Transfer.PiTensor
import Coelestis.CondensedMatter.LiebMattisSpinRepresentation
import Coelestis.CriticalPhenomena.MerminWagnerSignedGibbsBudget
import Coelestis.CriticalPhenomena.MerminWagnerSpinHalfRing
import Coelestis.CriticalPhenomena.MerminWagnerLineFixedField
import Coelestis.CriticalPhenomena.MerminWagnerSquareJointLimit
import Mathlib.Analysis.Matrix.Spectrum

/-!
# CP-11 · Isotropic Heisenberg exchange at general spin

The local dimension is `q + 1`, so the on-site spin is `q / 2` for an
arbitrary natural number `q`. The real ladder matrices of the existing
spin representation give Cartesian Hermitian operators on the complex
tensor product. Their Casimir controls the local second moments in the
finite Gibbs infrared argument.
-/

set_option autoImplicit false
open Matrix Filter CertifiedGaps
open scoped Matrix ComplexConjugate BigOperators Topology

namespace Coelestis.CriticalPhenomena

open Coelestis.CondensedMatter

/-- Positive ladder operator of spin `q / 2`, extended to complex coefficients. -/
noncomputable def mwHigherSpinPlus (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  (algebraMap ℝ ℂ).mapMatrix (spinPlus (q + 1))

/-- Negative ladder operator of spin `q / 2`, extended to complex coefficients. -/
noncomputable def mwHigherSpinMinus (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  (algebraMap ℝ ℂ).mapMatrix (spinMinus (q + 1))

/-- First Cartesian spin component. -/
noncomputable def mwHigherSpinX (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  (1 / 2 : ℂ) • (mwHigherSpinPlus q + mwHigherSpinMinus q)

/-- Second Cartesian spin component. -/
noncomputable def mwHigherSpinY (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  (Complex.I / 2) • (mwHigherSpinMinus q - mwHigherSpinPlus q)

/-- Third Cartesian spin component. -/
noncomputable def mwHigherSpinZ (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  (algebraMap ℝ ℂ).mapMatrix (spinZ (q + 1))

/-- The eigenvalue of the squared angular momentum in the spin-`q / 2` representation. -/
noncomputable def mwHigherSpinCasimir (q : ℕ) : ℝ := ((q : ℝ) / 2) * ((q : ℝ) / 2 + 1)

/-- Tensor lift of a single-site matrix in the product occupation basis. -/
noncomputable def mwHigherSpinSite {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (j : V) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  piTensor fun i => if i = j then A else 1


section Hamiltonian

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]

/-- The unit-coupling ferromagnetic Hamiltonian on a finite list of bonds with
uniform longitudinal field. One term is counted for each bond index. -/
noncomputable def mwHigherSpinHamiltonian (q : ℕ) (src dst : A → V) (b : ℝ) :
    Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  let X (i : V) := mwHigherSpinSite i (mwHigherSpinX q)
  let Y (i : V) := mwHigherSpinSite i (mwHigherSpinY q)
  let Z (i : V) := mwHigherSpinSite i (mwHigherSpinZ q)
  (∑ e, -(X (src e) * X (dst e) + Y (src e) * Y (dst e) + Z (src e) * Z (dst e))) +
    ∑ i, (b : ℂ) • (-Z i)

/-- Magnetization per site of the finite Gibbs state, computed in a Hermitian
spectral basis with weights proportional to `exp (-β E)`. -/
noncomputable def mwHigherSpinMagnetization (q : ℕ) (src dst : A → V) (β b : ℝ)
    (hH : (mwHigherSpinHamiltonian q src dst b).IsHermitian) : ℝ :=
  let c := (Unitary.conjStarAlgAut ℂ (Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ)
    hH.eigenvectorUnitary).symm
  let E := hH.eigenvalues
  let p := fun i => Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)
  (mwAverage p (c (∑ i, mwHigherSpinSite i (mwHigherSpinZ q)))).re / (Fintype.card V : ℝ)

end Hamiltonian

/-- The two outgoing square-torus bonds are enumerated by two copies of the site set. -/
def mwSquareBondSource {L : ℕ}
    (e : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)) : ZMod L × ZMod L :=
  e.elim id id

/-- The first copy lists horizontal bonds, the second copy vertical bonds. -/
def mwSquareBondTarget {L : ℕ}
    (e : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)) : ZMod L × ZMod L :=
  e.elim (fun x => x + (1, 0)) (fun x => x + (0, 1))

/-- Gibbs magnetization of the concrete higher-spin Heisenberg ring. -/
noncomputable def mwHigherSpinRingMagnetization {L : ℕ} [NeZero L] (q : ℕ) (β b : ℝ)
    (hH : (mwHigherSpinHamiltonian q (id : ZMod L → ZMod L) (fun x => x + 1) b).IsHermitian) : ℝ :=
  mwHigherSpinMagnetization q id (fun x => x + 1) β b hH

/-- Gibbs magnetization of the concrete higher-spin square torus. -/
noncomputable def mwHigherSpinSquareMagnetization {L : ℕ} [NeZero L] (q : ℕ) (β b : ℝ)
    (hH : (mwHigherSpinHamiltonian q (mwSquareBondSource (L := L)) mwSquareBondTarget b).IsHermitian) : ℝ :=
  mwHigherSpinMagnetization q mwSquareBondSource mwSquareBondTarget β b hH

private theorem mwHigherSpinPlus_adjoint (q : ℕ) :
    (mwHigherSpinPlus q)ᴴ = mwHigherSpinMinus q := by
  ext i j
  simp [mwHigherSpinPlus, mwHigherSpinMinus, spinMinus, Matrix.conjTranspose_apply,
    Complex.star_def]

/-- The Cartesian spin operators from the ladder representation are Hermitian and
satisfy the rotation identities and the Casimir bound used by the Gibbs argument. -/
theorem mw_higher_spin_cartesian (q : ℕ) :
    (mwHigherSpinX q)ᴴ = mwHigherSpinX q ∧
    (mwHigherSpinY q)ᴴ = mwHigherSpinY q ∧
    (mwHigherSpinZ q)ᴴ = mwHigherSpinZ q ∧
    ⁅mwHigherSpinX q, mwHigherSpinY q⁆ = Complex.I • mwHigherSpinZ q ∧
    ⁅mwHigherSpinX q, mwHigherSpinZ q⁆ = (-Complex.I) • mwHigherSpinY q ∧
    mwHigherSpinX q * mwHigherSpinX q + mwHigherSpinY q * mwHigherSpinY q +
      mwHigherSpinZ q * mwHigherSpinZ q = (mwHigherSpinCasimir q : ℂ) • 1 := by
  let P := mwHigherSpinPlus q
  let M := mwHigherSpinMinus q
  let Z := mwHigherSpinZ q
  let C := (algebraMap ℝ ℂ).mapMatrix (m := Fin (q + 1))
  have hScale (r : ℝ) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
      C (r • A) = (r : ℂ) • C A := by
    ext i j
    simp [C, Matrix.smul_apply, smul_eq_mul]
  have hPM : ⁅P, M⁆ = (2 : ℂ) • Z := by
    simpa only [P, M, Z, C, mwHigherSpinPlus, mwHigherSpinMinus, mwHigherSpinZ,
      Ring.lie_def, map_sub, map_mul, hScale, Complex.ofReal_ofNat]
      using congrArg C (spin_plus_minus_commutator (q + 1))
  have hZP : ⁅Z, P⁆ = P := by
    simpa only [P, Z, C, mwHigherSpinPlus, mwHigherSpinZ, Ring.lie_def, map_sub, map_mul]
      using congrArg C (spin_z_plus_commutator (q + 1))
  have hZM : ⁅Z, M⁆ = -M := by
    simpa only [M, Z, C, mwHigherSpinMinus, mwHigherSpinZ, Ring.lie_def, map_sub, map_mul,
      map_neg] using congrArg C (spin_z_minus_commutator (q + 1))
  have hPZ : P * Z - Z * P = -P := by
    calc
      _ = -(Z * P - P * Z) := by abel
      _ = _ := congrArg Neg.neg hZP
  have hMZ : M * Z - Z * M = M := by
    calc
      _ = -(Z * M - M * Z) := by abel
      _ = _ := by change -⁅Z, M⁆ = M; rw [hZM, neg_neg]
  have hSwap : P * M = M * P + (2 : ℂ) • Z := by
    have h : P * M - M * P = (2 : ℂ) • Z := hPM
    rw [← h]
    abel
  have hPadj : Pᴴ = M := mwHigherSpinPlus_adjoint q
  have hMadj : Mᴴ = P := by rw [← hPadj, Matrix.conjTranspose_conjTranspose]
  have hZadj : Zᴴ = Z := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Z, mwHigherSpinZ, spinZ, Matrix.conjTranspose_apply, Complex.star_def]
    · simp [Z, mwHigherSpinZ, spinZ, Matrix.conjTranspose_apply, Complex.star_def, hij, Ne.symm hij]
  refine ⟨?_, ?_, hZadj, ?_, ?_, ?_⟩
  · change ((1 / 2 : ℂ) • (P + M))ᴴ = _
    change _ = (1 / 2 : ℂ) • (P + M)
    simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hPadj, hMadj, add_comm,
      Complex.star_def]
  · change ((Complex.I / 2) • (M - P))ᴴ = (Complex.I / 2) • (M - P)
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hPadj, hMadj,
      Complex.star_def, map_div₀, Complex.conj_I, map_ofNat, neg_div]
    module
  · change ((1 / 2 : ℂ) • (P + M)) * ((Complex.I / 2) • (M - P)) -
        ((Complex.I / 2) • (M - P)) * ((1 / 2 : ℂ) • (P + M)) = Complex.I • Z
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, sub_mul, mul_sub, hSwap]
    module
  · change ⁅(1 / 2 : ℂ) • (P + M), Z⁆ = (-Complex.I) • ((Complex.I / 2) • (M - P))
    have hI : (-Complex.I) * (Complex.I / 2) = 1 / 2 := by
      rw [neg_mul, ← mul_div_assoc, Complex.I_mul_I]
      norm_num
    change ((1 / 2 : ℂ) • (P + M)) * Z - Z * ((1 / 2 : ℂ) • (P + M)) =
      (-Complex.I) • ((Complex.I / 2) • (M - P))
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, add_mul, mul_add, smul_smul, hI]
    congr 1
    calc
      _ = (M * Z - Z * M) + (P * Z - Z * P) := by abel
      _ = _ := by rw [hMZ, hPZ, sub_eq_add_neg]
  · have hCas : M * P + Z * (Z + 1) = (mwHigherSpinCasimir q : ℂ) • 1 := by
      have h := congrArg C (spin_casimir (q + 1))
      simp only [map_add, map_mul, map_one, hScale, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right] at h
      exact h
    have hSquares :
        mwHigherSpinX q * mwHigherSpinX q + mwHigherSpinY q * mwHigherSpinY q =
          (1 / 2 : ℂ) • (P * M + M * P) := by
      change ((1 / 2 : ℂ) • (P + M)) * ((1 / 2 : ℂ) • (P + M)) +
        ((Complex.I / 2) • (M - P)) * ((Complex.I / 2) • (M - P)) = _
      have hI : (Complex.I / 2) * (Complex.I / 2) = -(1 / 4 : ℂ) := by
        rw [div_mul_div_comm, Complex.I_mul_I]
        norm_num
      have hMul (a : ℂ) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
          (a • A) * (a • A) = (a * a) • (A * A) := by
        rw [smul_mul_assoc a A (a • A), mul_smul_comm a A A, smul_smul]
      rw [hMul (1 / 2) (P + M), hMul (Complex.I / 2) (M - P), hI]
      simp only [add_mul, mul_add, sub_mul, mul_sub]
      module
    rw [hSquares, ← hCas, mul_add, mul_one]
    rw [hSwap]
    module

section Tensor

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

private theorem mwHigherSpinSite_apply (j : V) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ)
    (σ τ : V → Fin (q + 1)) :
    mwHigherSpinSite j A σ τ =
      A (σ j) (τ j) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) (σ i) (τ i) := by
  rw [mwHigherSpinSite, piTensor_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ite_eq_left_of_eq_true _ _ (eq_self j)]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hi))]

private theorem mwHigherSpinSite_add (j : V) (A B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    mwHigherSpinSite j (A + B) = mwHigherSpinSite j A + mwHigherSpinSite j B := by
  ext σ τ
  simp only [mwHigherSpinSite_apply, Matrix.add_apply, add_mul]

private theorem mwHigherSpinSite_sub (j : V) (A B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    mwHigherSpinSite j (A - B) = mwHigherSpinSite j A - mwHigherSpinSite j B := by
  ext σ τ
  simp only [mwHigherSpinSite_apply, Matrix.sub_apply, sub_mul]

private theorem mwHigherSpinSite_smul (j : V) (c : ℂ) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    mwHigherSpinSite j (c • A) = c • mwHigherSpinSite j A := by
  ext σ τ
  simp only [mwHigherSpinSite_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

private theorem mwHigherSpinSite_one (j : V) :
    mwHigherSpinSite j (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) = 1 := by
  rw [mwHigherSpinSite]
  simp only [ite_self]
  exact piTensor_one

private theorem mwHigherSpinSite_mul_same (j : V) (A B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    mwHigherSpinSite j A * mwHigherSpinSite j B = mwHigherSpinSite j (A * B) := by
  rw [mwHigherSpinSite, mwHigherSpinSite, mwHigherSpinSite, piTensor_mul]
  congr 1
  funext i
  split_ifs <;> simp

/-- Higher-spin matrices embedded at different sites commute. -/
theorem mwHigherSpinSite_mul_comm_of_ne {i j : V} (hij : i ≠ j) (A B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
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

private theorem mwHigherSpinSite_comm_self (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) (i j : V) :
    mwHigherSpinSite i A * mwHigherSpinSite j A = mwHigherSpinSite j A * mwHigherSpinSite i A := by
  by_cases hij : i = j
  · rw [hij]
  · exact mwHigherSpinSite_mul_comm_of_ne hij A A

/-- The higher-spin site embedding commutes with conjugate transpose. -/
theorem mwHigherSpinSite_adjoint (j : V) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    (mwHigherSpinSite j A)ᴴ = mwHigherSpinSite j Aᴴ := by
  ext σ τ
  simp only [mwHigherSpinSite, piTensor_apply, conjTranspose_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · rw [← conjTranspose_apply, conjTranspose_one]

private theorem mwHigherSpinSite_lie (i j : V) (A B : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    ⁅mwHigherSpinSite i A, mwHigherSpinSite j B⁆ =
      if i = j then mwHigherSpinSite j (A * B - B * A) else 0 := by
  rw [Ring.lie_def]
  split_ifs with hij
  · rw [hij, mwHigherSpinSite_mul_same, mwHigherSpinSite_mul_same, mwHigherSpinSite_sub]
  · rw [mwHigherSpinSite_mul_comm_of_ne hij, sub_self]

end Tensor

/-- At arbitrary spin, the concrete tensor-product site spins obey the
finite-temperature Mermin–Wagner commutator laws and the local Casimir identity. -/
theorem mw_higher_spin_tensor_sites {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ) :
    let X (i : V) := mwHigherSpinSite i (mwHigherSpinX q)
    let Y (i : V) := mwHigherSpinSite i (mwHigherSpinY q)
    let Z (i : V) := mwHigherSpinSite i (mwHigherSpinZ q)
    MWSpinSites X Y Z ∧
    (∀ i, (Y i)ᴴ = Y i) ∧
    (∀ i, (Z i)ᴴ = Z i) ∧
    (∀ i, X i * X i + Y i * Y i + Z i * Z i = (mwHigherSpinCasimir q : ℂ) • 1) := by
  dsimp only
  obtain ⟨hX, hY, hZ, hXY, hXZ, hCasimir⟩ := mw_higher_spin_cartesian q
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [mwHigherSpinSite_adjoint, hX]
  · intro i j
    rw [Ring.lie_def, mwHigherSpinSite_comm_self, sub_self]
  · intro i
    rw [mwHigherSpinSite_lie, if_pos rfl, ← Ring.lie_def, hXY, mwHigherSpinSite_smul]
  · intro i
    rw [mwHigherSpinSite_lie, if_pos rfl, ← Ring.lie_def, hXZ, mwHigherSpinSite_smul]
  · intro i j hij
    rw [mwHigherSpinSite_lie, if_neg hij]
  · intro i j hij
    rw [mwHigherSpinSite_lie, if_neg hij]
  · intro i
    rw [mwHigherSpinSite_adjoint, hY]
  · intro i
    rw [mwHigherSpinSite_adjoint, hZ]
  · intro i
    simp only [mwHigherSpinSite_mul_same, ← mwHigherSpinSite_add, hCasimir,
      mwHigherSpinSite_smul, mwHigherSpinSite_one]

section Average

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def mwHigherRealAverage (p : ι → ℝ) : Matrix ι ι ℂ →ₗ[ℝ] ℝ where
  toFun A := (mwAverage p A).re
  map_add' A B := by
    simp only [mwAverage, Matrix.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]
  map_smul' t A := by
    simp only [mwAverage, Matrix.smul_apply, Complex.real_smul, Complex.re_sum,
      smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.re_ofReal_mul]
    congr 1
    ring

omit [DecidableEq ι] in
private theorem mw_higher_average_real_smul (p : ι → ℝ) (t : ℝ) (A : Matrix ι ι ℂ) :
    mwHigherRealAverage p ((t : ℂ) • A) = t * mwHigherRealAverage p A := by
  change mwHigherRealAverage p (t • A) = t • mwHigherRealAverage p A
  exact map_smul _ _ _

private theorem mw_higher_average_one (p : ι → ℝ) (hp : ∑ i, p i = 1) :
    mwHigherRealAverage p 1 = 1 := by
  simpa [mwHigherRealAverage, mwAverage, Complex.real_smul, Complex.re_sum] using hp

omit [DecidableEq ι] in
private theorem mw_higher_average_adjoint (p : ι → ℝ) (A : Matrix ι ι ℂ) :
    mwHigherRealAverage p Aᴴ = mwHigherRealAverage p A := by
  simp only [mwHigherRealAverage, LinearMap.coe_mk, AddHom.coe_mk, mwAverage, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_ofReal_mul, Complex.conj_re]

omit [DecidableEq ι] in
private theorem mw_higher_intensity_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A : Matrix ι ι ℂ) : 0 ≤ mwHigherRealAverage p (Aᴴ * A + A * Aᴴ) := by
  change 0 ≤ (mwAverage p (Aᴴ * A + A * Aᴴ)).re
  rw [mw_anticommutator]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (hp i) (hp j)) (sq_nonneg _)

private theorem mw_higher_average_square_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A : Matrix ι ι ℂ) (hA : Aᴴ = A) : 0 ≤ mwHigherRealAverage p (A * A) := by
  have h := mw_higher_intensity_nonneg p hp A
  rw [hA, map_add] at h
  linarith only [h]


private theorem mw_higher_product_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A B : Matrix ι ι ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) (c : ℝ)
    (hAA : mwHigherRealAverage p (A * A) ≤ c)
    (hBB : mwHigherRealAverage p (B * B) ≤ c) :
    mwHigherRealAverage p (A * B) ≤ c := by
  have hAB : mwHigherRealAverage p (B * A) = mwHigherRealAverage p (A * B) := by
    simpa [Matrix.conjTranspose_mul, hA, hB] using mw_higher_average_adjoint p (A * B)
  have h := mw_higher_average_square_nonneg p hp (A - B)
    (by rw [Matrix.conjTranspose_sub, hA, hB])
  rw [sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, hAB] at h
  linarith only [h, hAA, hBB]

private theorem mw_higher_field_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (A : Matrix ι ι ℂ) (hA : Aᴴ = A) (c : ℝ)
    (hAA : mwHigherRealAverage p (A * A) ≤ c) :
    mwHigherRealAverage p A ≤ 1 + c := by
  have h := mw_higher_average_square_nonneg p hp (A - 1)
    (by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA])
  rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul, map_sub, map_sub, map_sub,
    mw_higher_average_one p hs] at h
  have hTriple : 0 ≤ mwHigherRealAverage p (A * A) := mw_higher_average_square_nonneg p hp A hA
  linarith only [h, hAA, hTriple]

end Average

section FiniteGibbs

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]

/-- The concrete finite spin Hamiltonian is self-adjoint for every real field. -/
theorem mw_higher_spin_hamiltonian_hermitian (q : ℕ) (src dst : A → V) (b : ℝ) :
    (mwHigherSpinHamiltonian q src dst b).IsHermitian := by
  obtain ⟨hX, hY, hZ, _, _, _⟩ := mw_higher_spin_cartesian q
  have hBond (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) (hA : Aᴴ = A) (x y : V) :
      (mwHigherSpinSite x A * mwHigherSpinSite y A)ᴴ =
        mwHigherSpinSite x A * mwHigherSpinSite y A := by
    rw [Matrix.conjTranspose_mul, mwHigherSpinSite_adjoint, mwHigherSpinSite_adjoint,
      hA, mwHigherSpinSite_comm_self A y x]
  unfold Matrix.IsHermitian mwHigherSpinHamiltonian
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hBond _ hX, hBond _ hY,
    hBond _ hZ, mwHigherSpinSite_adjoint, hZ]

/-- Infrared budget for concrete higher-spin Gibbs magnetization. The only
mode-dependent inputs are unit modulus, orthogonality, and an upper bound
on the sum of squared differences across the finite exchange bonds. -/
theorem mw_higher_spin_finite_gibbs_budget [Nonempty V] {K : Type*} [Fintype K]
    (q : ℕ) (src dst : A → V) (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (hH : (mwHigherSpinHamiltonian q src dst b).IsHermitian)
    (u : K → V → ℂ) (hu : ∀ k i, ‖u k i‖ = 1)
    (horth : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (Fintype.card V : ℂ) else 0)
    (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hdisp : ∀ k, (∑ e, ‖u k (src e) - u k (dst e)‖ ^ 2) ≤ (Fintype.card V : ℝ) * a k) :
    (mwHigherSpinMagnetization q src dst β b hH) ^ 2 * (∑ k, (b + a k)⁻¹) ≤
      β * Fintype.card V * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  let X₀ (i : V) := mwHigherSpinSite i (mwHigherSpinX q)
  let Y₀ (i : V) := mwHigherSpinSite i (mwHigherSpinY q)
  let Z₀ (i : V) := mwHigherSpinSite i (mwHigherSpinZ q)
  let c := (Unitary.conjStarAlgAut ℂ (Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ)
    hH.eigenvectorUnitary).symm
  let X (i : V) := c (X₀ i)
  let Y (i : V) := c (Y₀ i)
  let Z (i : V) := c (Z₀ i)
  let E := hH.eigenvalues
  let partition := ∑ j, Real.exp (-β * E j)
  let p (i : V → Fin (q + 1)) := Real.exp (-β * E i) / partition
  let C := mwHigherSpinCasimir q
  let κ := 2 * (1 + C)
  let v : ℝ := Fintype.card V
  let F := mwHigherRealAverage p
  have hv : 0 < v := by
    change 0 < (Fintype.card V : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hC : 0 ≤ C := by dsimp [C, mwHigherSpinCasimir]; positivity
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hPartition : 0 < partition :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hp (i : V → Fin (q + 1)) : 0 < p i := div_pos (Real.exp_pos _) hPartition
  have hp0 (i : V → Fin (q + 1)) : 0 ≤ p i := (hp i).le
  have hpTotal : ∑ i, p i = 1 := by
    simp only [p]
    rw [← Finset.sum_div, div_self hPartition.ne']
  have hgibbs (i j : V → Fin (q + 1)) : Real.log (p i / p j) = β * (E j - E i) := by
    simp only [p]
    rw [div_div_div_cancel_right₀ hPartition.ne', ← Real.exp_sub, Real.log_exp]
    ring
  obtain ⟨hSites, hY₀, hZ₀, hCasimir₀⟩ := mw_higher_spin_tensor_sites (V := V) q
  have hHerm (B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ) (hB : Bᴴ = B) :
      (c B)ᴴ = c B := by
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, hB]
  have hLie (B D : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ) :
      ⁅c B, c D⁆ = c ⁅B, D⁆ := by
    rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
  have hs : MWSpinSites X Y Z :=
    { herm := fun i => hHerm _ (hSites.herm i)
      xx := fun i j => by dsimp [X]; rw [hLie, hSites.xx i j, map_zero]
      xy := fun i => by dsimp [X, Y, Z]; rw [hLie, hSites.xy i, map_smul]
      xz := fun i => by dsimp [X, Z, Y]; rw [hLie, hSites.xz i, map_smul]
      xy_off := fun i j hij => by dsimp [X, Y]; rw [hLie, hSites.xy_off i j hij, map_zero]
      xz_off := fun i j hij => by dsimp [X, Z]; rw [hLie, hSites.xz_off i j hij, map_zero] }
  have hY (i : V) : (Y i)ᴴ = Y i := hHerm _ (hY₀ i)
  have hZ (i : V) : (Z i)ᴴ = Z i := hHerm _ (hZ₀ i)
  have hCas (i : V) : X i * X i + Y i * Y i + Z i * Z i = (C : ℂ) • 1 := by
    simpa only [X, Y, Z, C, map_add, map_mul, map_smul, map_one] using congrArg c (hCasimir₀ i)
  have hLocalY (i : V) : F (Y i * Y i) ≤ C := by
    have hXpos := mw_higher_average_square_nonneg p hp0 _ (hs.herm i)
    have hZpos := mw_higher_average_square_nonneg p hp0 _ (hZ i)
    have heq := congrArg F (hCas i)
    rw [map_add, map_add, mw_higher_average_real_smul, mw_higher_average_one p hpTotal, mul_one] at heq
    linarith only [heq, hXpos, hZpos]
  have hLocalZ (i : V) : F (Z i * Z i) ≤ C := by
    have hXpos := mw_higher_average_square_nonneg p hp0 _ (hs.herm i)
    have hYpos := mw_higher_average_square_nonneg p hp0 _ (hY i)
    have heq := congrArg F (hCas i)
    rw [map_add, map_add, mw_higher_average_real_smul, mw_higher_average_one p hpTotal, mul_one] at heq
    linarith only [heq, hXpos, hYpos]
  have hBond (i j : V) : F (Y i * Y j + Z i * Z j) ≤ κ := by
    rw [map_add]
    have hy := mw_higher_product_bound p hp0 _ _ (hY i) (hY j) C (hLocalY i) (hLocalY j)
    have hz := mw_higher_product_bound p hp0 _ _ (hZ i) (hZ j) C (hLocalZ i) (hLocalZ j)
    dsimp [κ]
    change mwHigherRealAverage p (Y i * Y j) + mwHigherRealAverage p (Z i * Z j) ≤ _
    linarith only [hy, hz]
  have hField (i : V) : F (Z i) ≤ κ := by
    have h := mw_higher_field_bound p hp0 hpTotal _ (hZ i) C (hLocalZ i)
    dsimp [κ]
    change mwHigherRealAverage p (Z i) ≤ _
    linarith only [h, hC]
  have hEnergy :
      (∑ e, -(X (src e) * X (dst e) + Y (src e) * Y (dst e) + Z (src e) * Z (dst e))) +
        ∑ i, (b : ℂ) • (-Z i) = diagonal (fun i => (E i : ℂ)) := by
    calc
      _ = c (mwHigherSpinHamiltonian q src dst b) := by
        simp only [mwHigherSpinHamiltonian, X, Y, Z, X₀, Y₀, Z₀,
          map_add, map_sum, map_neg, map_mul, map_smul]
      _ = _ := (congrArg c hH.spectral_theorem).trans (StarAlgEquiv.symm_apply_apply _ _)
  let d (k : K) := v * κ * (b + a k)
  have hd (k : K) : 0 < d k := mul_pos (mul_pos hv hκ) (add_pos_of_pos_of_nonneg hb (ha k))
  have hDouble (k : K) : F ⁅mwSpinMode (u k) X,
      ⁅diagonal (fun i => (E i : ℂ)), (mwSpinMode (u k) X)ᴴ⁆⁆ ≤ d k := by
    rw [← hEnergy]
    have hex := mw_exchange_sum src dst (fun _ => 1) b hs (u k)
    dsimp only at hex
    simp only [Complex.ofReal_one, one_smul] at hex
    rw [hex]
    have hSmul (r : ℝ) (A : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ) :
        F ((r : ℂ) • A) = r * F A := mw_higher_average_real_smul p r A
    simp only [map_add, map_sum, hu k, one_pow, Complex.ofReal_one, one_smul,
      hSmul]
    calc
      _ ≤ (∑ e, ‖u k (src e) - u k (dst e)‖ ^ 2 * κ) + ∑ _ : V, b * κ :=
        add_le_add
          (Finset.sum_le_sum fun e _ => by
            have h := hBond (src e) (dst e)
            rw [map_add] at h
            exact mul_le_mul_of_nonneg_left h (sq_nonneg _))
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hField i) hb.le)
      _ ≤ d k := by
        rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h := mul_le_mul_of_nonneg_right (hdisp k) hκ.le
        dsimp [d, v] at *
        linarith only [h, show (Fintype.card V : ℝ) * a k * κ +
          (Fintype.card V : ℝ) * (b * κ) = (Fintype.card V : ℝ) * κ * (b + a k) by ring]
  have horthReal : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (v : ℂ) else 0 := by
    simpa [v] using horth
  have hBudget := mw_signed_gibbs_budget hs p E β hβ hp hgibbs (fun _ => 1)
    (fun _ => one_pow 2) u hu v C hv.le horthReal hY hLocalY d hd hDouble
  simp only [Complex.ofReal_one, one_smul] at hBudget
  let M := F (∑ i, Z i)
  let R := ∑ k, (b + a k)⁻¹
  have hScale : ∑ k, (d k)⁻¹ = (v * κ)⁻¹ * R := by
    simp only [d, R, mul_inv, Finset.mul_sum]
  have hm : mwHigherSpinMagnetization q src dst β b hH = M / v := by
    change (mwAverage p (c (∑ i, Z₀ i))).re / v = (mwAverage p (∑ i, Z i)).re / v
    rw [map_sum c]
  change M ^ 2 * (∑ k, (d k)⁻¹) ≤ β * v * Fintype.card V * C at hBudget
  rw [hScale] at hBudget
  rw [hm]
  change (M / v) ^ 2 * R ≤ β * v * κ * C
  have hFactor : ((M / v) ^ 2 * R) * (v / κ) = M ^ 2 * ((v * κ)⁻¹ * R) := by
    field_simp [hv.ne', hκ.ne']
    <;> ring
  apply le_of_mul_le_mul_right _ (div_pos hv hκ)
  rw [hFactor]
  calc
    _ ≤ β * v * v * C := hBudget
    _ = (β * v * κ * C) * (v / κ) := by field_simp [hκ.ne'] <;> ring

end FiniteGibbs

/-- The positive modes below the ring length contribute at most the full nonnegative sum. -/
theorem mw_ring_mode_sum_le {L : ℕ} [NeZero L] (N : ℕ) (hNL : N < L)
    (f : ZMod L → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ n ∈ Finset.Icc 1 N, f n) ≤ ∑ x, f x := by
  classical
  have hi : Set.InjOn (fun n : ℕ => (n : ZMod L)) (Finset.Icc 1 N : Set ℕ) := by
    intro x hx y hy h
    have hx' : x < L := lt_of_le_of_lt (Finset.mem_Icc.mp hx).2 hNL
    have hy' : y < L := lt_of_le_of_lt (Finset.mem_Icc.mp hy).2 hNL
    have h1 := congrArg ZMod.val h
    simp only [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at h1
    exact h1
  calc
    _ = ∑ k ∈ (Finset.Icc 1 N).image (fun n : ℕ => (n : ZMod L)), f k :=
      (Finset.sum_image hi).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hf k

/-- A triangle of distinct periodic modes contributes at most the full nonnegative sum. -/
theorem mw_torus_triangle_sum_le {L : ℕ} [NeZero L] (N : ℕ) (hNL : N < L)
    (f : (ZMod L × ZMod L) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range n, f (n, j)) ≤ ∑ x, f x := by
  classical
  let T := (Finset.Icc 1 N).sigma fun n => Finset.range n
  let φ : (Σ _ : ℕ, ℕ) → (ZMod L × ZMod L) := fun k => (k.1, k.2)
  have hmem (x : Σ _ : ℕ, ℕ) (hx : x ∈ T) : x.1 < L ∧ x.2 < L := by
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hx
    have h3 := (Finset.mem_Icc.mp h1).2
    have h4 := Finset.mem_range.mp h2
    exact ⟨by omega, by omega⟩
  have hi : Set.InjOn φ T := by
    intro x hx y hy h
    have h1 := congrArg (fun s : (ZMod L × ZMod L) => s.1.val) h
    have h2 := congrArg (fun s : (ZMod L × ZMod L) => s.2.val) h
    change ((x.1 : ZMod L).val : ℕ) = (y.1 : ZMod L).val at h1
    change ((x.2 : ZMod L).val : ℕ) = (y.2 : ZMod L).val at h2
    simp only [ZMod.val_natCast_of_lt (hmem x hx).1, ZMod.val_natCast_of_lt (hmem y hy).1] at h1
    simp only [ZMod.val_natCast_of_lt (hmem x hx).2, ZMod.val_natCast_of_lt (hmem y hy).2] at h2
    rcases x with ⟨x₁,x₂⟩
    rcases y with ⟨y₁,y₂⟩
    change x₁ = y₁ at h1
    change x₂ = y₂ at h2
    subst y₁
    subst y₂
    rfl
  calc
    _ = ∑ z ∈ T, f (φ z) := by simp [T, φ, Finset.sum_sigma]
    _ = ∑ k ∈ T.image φ, f k := (Finset.sum_image hi).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hf k

/-- The positive-field ring bound is uniform in the number of sites. -/
theorem mw_higher_spin_ring_finite {L : ℕ} [NeZero L] (q : ℕ) (β b : ℝ)
    (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L)
    (hH : (mwHigherSpinHamiltonian q (id : ZMod L → ZMod L) (fun x => x + 1) b).IsHermitian) :
    let a := 2 * Real.pi / (L : ℝ)
    (mwHigherSpinRingMagnetization q β b hH) ^ 2 * merminWagnerLineResolvent N a b ≤
      β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  let t := 2 * Real.pi / (L : ℝ)
  let w (n : ℕ) := 2 * (1 - Real.cos (t * n))
  let m := mwHigherSpinRingMagnetization q β b hH
  let f (k : ZMod L) := (b + w k.val)⁻¹
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have ht : 0 < t := div_pos (by positivity) hL
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; linarith [Real.cos_le_one (t * n)]
  have horth (i j : ZMod L) : ∑ k, conj (mwRingCharacter k i) * mwRingCharacter k j =
      if i = j then (Fintype.card (ZMod L) : ℂ) else 0 := by
    simpa [ZMod.card] using mw_ring_character_orthogonal i j
  have hDisp (k : ZMod L) :
      (∑ e : ZMod L, ‖mwRingCharacter k e - mwRingCharacter k (e + 1)‖ ^ 2) ≤
        Fintype.card (ZMod L) * w k.val := by
    have hweight (e : ZMod L) :
        ‖mwRingCharacter k e - mwRingCharacter k (e + 1)‖ ^ 2 = w k.val := by
      simpa only [w, t, Int.cast_natCast, div_mul_eq_mul_div₀] using
        mw_ring_shift_weight k e (k.val : ℤ) (by simp)
    simp [hweight, nsmul_eq_mul]
  have hBudget := mw_higher_spin_finite_gibbs_budget q (id : ZMod L → ZMod L) (fun x => x + 1)
    β b hβ hb hH mwRingCharacter mw_ring_character_norm horth (fun k => w k.val)
    (fun k => hw k.val) hDisp
  simp only [ZMod.card] at hBudget
  change m ^ 2 * (∑ k, f k) ≤ _ at hBudget
  have hSum : (∑ n ∈ Finset.Icc 1 N, (b + w n)⁻¹) ≤ ∑ k, f k := by
    refine le_trans ?_ (mw_ring_mode_sum_le N hNL f fun k => inv_nonneg.mpr
      (add_nonneg hb.le (hw k.val)))
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro n hn
    simp only [f, ZMod.val_natCast_of_lt ((Finset.mem_Icc.mp hn).2.trans_lt hNL)]
  change m ^ 2 * (t * ∑ n ∈ Finset.Icc 1 N, (b + w n)⁻¹) ≤ _
  rw [mul_left_comm (m ^ 2)]
  calc
    _ ≤ t * (β * L * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hSum (sq_nonneg _)).trans hBudget) ht.le
    _ = _ := by dsimp [t]; field_simp [hL.ne'] <;> ring

/-- The positive-field square-torus bound is uniform in side length. -/
theorem mw_higher_spin_square_finite {L : ℕ} [NeZero L] (q : ℕ) (β b : ℝ)
    (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L)
    (hH : (mwHigherSpinHamiltonian q (mwSquareBondSource (L := L)) mwSquareBondTarget b).IsHermitian) :
    let a := 2 * Real.pi / (L : ℝ)
    (mwHigherSpinSquareMagnetization q β b hH) ^ 2 * (a ^ 2 * merminWagnerSquareModes N a b) ≤
      β * (2 * Real.pi) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  let t := 2 * Real.pi / (L : ℝ)
  let w (n : ℕ) := 2 * (1 - Real.cos (t * n))
  let m := mwHigherSpinSquareMagnetization q β b hH
  let f (k : ZMod L × ZMod L) := (b + (w k.1.val + w k.2.val))⁻¹
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; linarith [Real.cos_le_one (t * n)]
  have horth (i j : ZMod L × ZMod L) : ∑ k, conj (mwTorusCharacter k i) * mwTorusCharacter k j =
      if i = j then (Fintype.card (ZMod L × ZMod L) : ℂ) else 0 := by
    simpa [Fintype.card_prod, ZMod.card, pow_two] using mw_torus_character_orthogonal i j
  have hDisp (k : ZMod L × ZMod L) :
      (∑ e, ‖mwTorusCharacter k (mwSquareBondSource e) -
          mwTorusCharacter k (mwSquareBondTarget e)‖ ^ 2) ≤
        Fintype.card (ZMod L × ZMod L) * (w k.1.val + w k.2.val) := by
    have hHorizontal (e : ZMod L × ZMod L) :
        ‖mwTorusCharacter k e - mwTorusCharacter k (e + (1, 0))‖ ^ 2 = w k.1.val := by
      simpa only [w, t, Int.cast_natCast, div_mul_eq_mul_div₀] using
        mw_torus_shift_weight k e (1, 0) (k.1.val : ℤ) (by simp)
    have hVertical (e : ZMod L × ZMod L) :
        ‖mwTorusCharacter k e - mwTorusCharacter k (e + (0, 1))‖ ^ 2 = w k.2.val := by
      simpa only [w, t, Int.cast_natCast, div_mul_eq_mul_div₀] using
        mw_torus_shift_weight k e (0, 1) (k.2.val : ℤ) (by simp)
    simp only [Fintype.sum_sum_type, mwSquareBondSource, mwSquareBondTarget, Sum.elim_inl,
      Sum.elim_inr, id_eq, hHorizontal, hVertical, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_add]
  have hBudget := mw_higher_spin_finite_gibbs_budget q mwSquareBondSource mwSquareBondTarget
    β b hβ hb hH mwTorusCharacter mw_torus_character_norm horth
    (fun k => w k.1.val + w k.2.val) (fun k => add_nonneg (hw k.1.val) (hw k.2.val)) hDisp
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← pow_two (L : ℝ)] at hBudget
  change m ^ 2 * (∑ k, f k) ≤ _ at hBudget
  have hSum : merminWagnerSquareModes N t b ≤ ∑ k, f k := by
    refine le_trans ?_ (mw_torus_triangle_sum_le N hNL f fun k => inv_nonneg.mpr
      (add_nonneg hb.le (add_nonneg (hw k.1.val) (hw k.2.val))))
    apply le_of_eq
    unfold merminWagnerSquareModes
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro j hj
    have hnL := (Finset.mem_Icc.mp hn).2.trans_lt hNL
    have hjL := (Finset.mem_range.mp hj).trans hnL
    simp only [f, Prod.fst, Prod.snd, ZMod.val_natCast_of_lt hnL, ZMod.val_natCast_of_lt hjL, w,
      ← add_assoc]
  change m ^ 2 * (t ^ 2 * merminWagnerSquareModes N t b) ≤ _
  rw [mul_left_comm (m ^ 2)]
  calc
    _ ≤ t ^ 2 * (β * (L : ℝ) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hSum (sq_nonneg _)).trans hBudget)
        (sq_nonneg _)
    _ = _ := by dsimp [t]; field_simp [hL.ne'] <;> ring


private theorem mw_higher_spin_ring_joint_bound (q n : ℕ) (β b : ℝ)
    (hβ : 0 < β) (hb : 0 < b) (hbOne : b ≤ 1) (hn : 2 ≤ n)
    (hH : (mwHigherSpinHamiltonian q (id : ZMod (n + 1) → ZMod (n + 1))
      (fun x => x + 1) b).IsHermitian) :
    let t := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
    let K := β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q
    (mwHigherSpinRingMagnetization q β b hH) ^ 2 ≤
      4 * K * max (Real.sqrt b) (2 * t) := by
  let K := β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q
  let t : ℝ := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
  let m := mwHigherSpinRingMagnetization q β b hH
  let s := max (Real.sqrt b) (2 * t)
  have hDen : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hq : 0 < t := div_pos (by positivity) hDen
  have hs : 0 < s := (Real.sqrt_pos.2 hb).trans_le (le_max_left _ _)
  have hMass : b ≤ s ^ 2 := by
    rw [← Real.sq_sqrt hb.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hCut : 1 ≤ t * n := by
    dsimp [t]
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ hDen).mpr
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ 2 * Real.pi - 2 by linarith [Real.pi_gt_three])
      (show 0 ≤ (n : ℝ) - 1 by linarith)]
  have hsCut : s ≤ t * n := max_le
    ((Real.sqrt_le_one.2 hbOne).trans hCut) (by
      simpa only [mul_comm (2 : ℝ) t] using mul_le_mul_of_nonneg_left hnReal hq.le)
  have hCompare : merminWagnerLineResolvent n t (s ^ 2) ≤ merminWagnerLineResolvent n t b := by
    unfold merminWagnerLineResolvent
    apply mul_le_mul_of_nonneg_left _ hq.le
    apply Finset.sum_le_sum
    intro j _
    exact inv_anti₀ (by linarith only [hb, Real.cos_le_one (t * j)]) (add_le_add_left hMass _)
  have hBudget : (m) ^ 2 * merminWagnerLineResolvent n t (s ^ 2) ≤
      K :=
    (mul_le_mul_of_nonneg_left hCompare (sq_nonneg _)).trans
      (mw_higher_spin_ring_finite q β b hβ hb n (Nat.lt_succ_self n) hH)
  have hFine : t ≤ Real.sqrt (s ^ 2) / 2 := by
    rw [Real.sqrt_sq hs.le]
    linarith only [show 2 * t ≤ s from le_max_right _ _]
  have hBound := merminWagner_line_fixed_field_order n t (s ^ 2) (m)
    (K) hq (sq_pos_of_pos hs) hFine (by rwa [Real.sqrt_sq hs.le]) hBudget
  calc
    _ ≤ 4 * (K) * Real.sqrt (s ^ 2) := hBound
    _ = _ := by rw [Real.sqrt_sq hs.le]

/-- The higher-spin Gibbs magnetization vanishes jointly at diverging length and
vanishing positive field on the ring, without a fixed-field thermodynamic limit. -/
theorem mw_higher_spin_ring_zero_field (q : ℕ) (β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (hH : ∀ n, (mwHigherSpinHamiltonian q (id : ZMod (n + 1) → ZMod (n + 1))
      (fun x => x + 1) (b n)).IsHermitian) :
    Tendsto (fun n => mwHigherSpinRingMagnetization q β (b n) (hH n)) atTop (𝓝 0) := by
  let t (n : ℕ) := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
  let K := β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q
  have ht : Tendsto t atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp (tendsto_add_atTop_nat 1)
  have hSqrt : Tendsto (fun n => Real.sqrt (b n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hb
  have hScale : Tendsto (fun n => max (Real.sqrt (b n)) (2 * t n)) atTop (𝓝 0) := by
    simpa only [mul_zero, max_self] using hSqrt.max (ht.const_mul (2 : ℝ))
  have hWeighted : Tendsto (fun n => 4 * K * max (Real.sqrt (b n)) (2 * t n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hScale.const_mul (4 * K)
  have hBound : Tendsto (fun n => Real.sqrt (4 * K * max (Real.sqrt (b n)) (2 * t n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hWeighted
  have hbOne : ∀ᶠ n in atTop, b n ≤ 1 := by
    filter_upwards [hb.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
    exact hn.le
  refine squeeze_zero_norm' ?_ hBound
  filter_upwards [eventually_ge_atTop (2 : ℕ), hbPos, hbOne] with n hn hbₙ hb₁
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (mw_higher_spin_ring_joint_bound q n β (b n) hβ hbₙ hb₁ hn _)

/-- The higher-spin Gibbs magnetization vanishes jointly at diverging side length
and vanishing positive field on the square torus. -/
theorem mw_higher_spin_square_zero_field (q : ℕ) (β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (hH : ∀ n, (mwHigherSpinHamiltonian q (mwSquareBondSource (L := n + 1))
      mwSquareBondTarget (b n)).IsHermitian) :
    Tendsto (fun n => mwHigherSpinSquareMagnetization q β (b n) (hH n)) atTop (𝓝 0) := by
  let t (n : ℕ) := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
  let K := β * (2 * Real.pi) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q
  have ht : Tendsto t atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp (tendsto_add_atTop_nat 1)
  refine mw_square_joint_limit_of_budget t b _ K ht hb ?_
  filter_upwards [hbPos] with n hbₙ
  have hDen : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hCut : 1 ≤ t n * ((n + 1 : ℕ) : ℝ) := by
    dsimp [t]
    rw [div_mul_cancel₀ _ hDen.ne']
    linarith [Real.pi_gt_three]
  exact ⟨div_pos (by positivity) hDen, hbₙ, hCut,
    mw_higher_spin_square_finite q β (b n) hβ hbₙ n (Nat.lt_succ_self n) _⟩

end Coelestis.CriticalPhenomena
