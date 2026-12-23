import Coelestis.CriticalPhenomena.MerminWagnerSpinHalfTorus
import Coelestis.AdvancedQuantum.HardyMerminPeres

set_option autoImplicit false
open Coelestis.CriticalPhenomena

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : MWSquareSpinHalf 2 1 1 ι) :
    (mwSquareMagnetization S)^2 * (Real.pi^2 * merminWagnerSquareModes 1 Real.pi 1) ≤
      Real.pi^2 := by
  have h := mw_square_spin_half_finite S (by norm_num) (by norm_num) 1 (by norm_num)
  convert h using 1 <;> norm_num <;> ring

open Matrix Coelestis.AdvancedQuantum
open scoped Matrix

private noncomputable def oneSiteX : Matrix (Fin 2) (Fin 2) ℂ := (1/2 : ℝ) • pmPauliX
private noncomputable def oneSiteY : Matrix (Fin 2) (Fin 2) ℂ := (1/2 : ℝ) • pmPauliY
private noncomputable def oneSiteZ : Matrix (Fin 2) (Fin 2) ℂ := (1/2 : ℝ) • pmPauliZ

private theorem half_pauli_square (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A * A = 1) :
    ((1/2 : ℝ) • A) * ((1/2 : ℝ) • A) = (1/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [smul_mul_assoc, mul_smul_comm, hA, smul_smul]
  norm_num

private noncomputable def oneSiteTorus : MWSquareSpinHalf 1 1 0 (Fin 2) := by
  refine ⟨fun _ => oneSiteX, fun _ => oneSiteY, fun _ => oneSiteZ, ?_,
    fun _ => by simp [oneSiteY, Matrix.conjTranspose_smul, pmPauliY_isHermitian.eq],
    fun _ => by simp [oneSiteZ, Matrix.conjTranspose_smul, pmPauliZ_isHermitian.eq],
    fun _ => half_pauli_square _ pmPauliY_mul_self,
    fun _ => half_pauli_square _ pmPauliZ_mul_self,
    fun _ => -(3/2), fun _ => 1/2, fun _ => by norm_num, by norm_num [Fin.sum_univ_two],
    fun _ _ => by norm_num, ?_⟩
  · constructor
    · intro i
      simp [oneSiteX, Matrix.conjTranspose_smul, pmPauliX_isHermitian.eq]
    · intro i j
      simp only [Ring.lie_def, sub_self]
    · intro i
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [oneSiteX, oneSiteY, oneSiteZ, pmPauliX, pmPauliY, pmPauliZ,
          Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul,
          Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.I_sq] <;> ring
    · intro i
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [oneSiteX, oneSiteY, oneSiteZ, pmPauliX, pmPauliY, pmPauliZ,
          Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul,
          Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]
    · intro i j h
      exact (h (Subsingleton.elim i j)).elim
    · intro i j h
      exact (h (Subsingleton.elim i j)).elim
  · have hx : oneSiteX * oneSiteX = (1/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      half_pauli_square _ pmPauliX_mul_self
    have hy : oneSiteY * oneSiteY = (1/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      half_pauli_square _ pmPauliY_mul_self
    have hz : oneSiteZ * oneSiteZ = (1/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      half_pauli_square _ pmPauliZ_mul_self
    simp only [mwSquareSpinHamiltonian, hx, hy, hz, Complex.ofReal_zero, zero_smul,
      Finset.sum_const_zero, add_zero, Fintype.sum_unique]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Complex.real_smul]

example : mwSquareMagnetization oneSiteTorus = 0 := by
  norm_num [mwSquareMagnetization, oneSiteTorus, mwAverage, oneSiteZ, Fintype.sum_unique,
    Fin.sum_univ_two, Matrix.smul_apply, pmPauliZ, Complex.real_smul, Complex.mul_re]

/-- The headline zero-field theorem applies to the genuine spin-½ square-torus
family as soon as its fixed-field thermodynamic limits are supplied. -/
example (β : ℝ) (hβ : 0 < β) (M : ℝ → ℝ)
    (hM : ∀ b > 0, Filter.Tendsto
      (fun n => mwSquareMagnetization (square_spin_half_exists n β b).some)
      Filter.atTop (nhds (M b))) :
    Filter.Tendsto M (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  mw_square_spin_half_zero_field β hβ (fun n => ZMod (n + 1) × ZMod (n + 1) → Fin 2)
    (fun n b => (square_spin_half_exists n β b).some) M hM

/-- The finite-volume bound applies to every genuine square torus (largest cut-off). -/
example (n : ℕ) (β b : ℝ) (hβ : 0 < β) (hb : 0 < b) :
    let q := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
    (mwSquareMagnetization (square_spin_half_exists n β b).some)^2 *
        (q^2 * merminWagnerSquareModes n q b) ≤ β * Real.pi^2 :=
  mw_square_spin_half_finite _ hβ hb n (Nat.lt_succ_self n)

/-! Tests for CP-91.4: the pinned Pauli site operators and the pinned instance. -/

/-- Known answer: `σˣ σˣ = 1`, computed entrywise. -/
theorem pauliX_mul_self_test : mwPauliX * mwPauliX = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [mwPauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Known answer on two sites: `σˣ` on site 0 flips site 0, `⟨10|σˣ₀|00⟩ = 1`. -/
example : mwPauliSite (0 : Fin 2) mwPauliX ![1, 0] ![0, 0] = 1 := by
  simp [mwPauliSite, CertifiedGaps.piTensor_apply, Fin.prod_univ_two, mwPauliX,
    Matrix.one_apply]

/-- Known answer on two sites: `σˣ` on site 0 leaves site 1 alone, `⟨01|σˣ₀|00⟩ = 0`. -/
example : mwPauliSite (0 : Fin 2) mwPauliX ![0, 1] ![0, 0] = 0 := by
  simp [mwPauliSite, CertifiedGaps.piTensor_apply, Fin.prod_univ_two, mwPauliX,
    Matrix.one_apply]

/-- `X · X = 1` at one site of the side-2 torus. -/
example (x : ZMod 2 × ZMod 2) : mwPauliSite x mwPauliX * mwPauliSite x mwPauliX = 1 :=
  mw_pauli_site_sq x mwPauliX pauliX_mul_self_test

/-- Pauli operators on two distinct sites of the side-2 torus commute. -/
example : mwPauliSite ((0, 0) : ZMod 2 × ZMod 2) mwPauliX *
      mwPauliSite ((1, 0) : ZMod 2 × ZMod 2) mwPauliY =
    mwPauliSite ((1, 0) : ZMod 2 × ZMod 2) mwPauliY *
      mwPauliSite ((0, 0) : ZMod 2 × ZMod 2) mwPauliX :=
  mw_pauli_site_comm (by decide) mwPauliX mwPauliY

local notation "M[" n "]" =>
  Matrix (ZMod (n + 1) × ZMod (n + 1) → Fin 2) (ZMod (n + 1) × ZMod (n + 1) → Fin 2) ℂ

/-- Non-vacuity witness: the pinned instance exists for every side, and its `X` squares to
`1/4` at every site, an identity `MWSquareSpinHalf` itself does not impose. -/
example (n : ℕ) (β b : ℝ) :
    ∃ S : MWSquareSpinHalf (n + 1) β b (ZMod (n + 1) × ZMod (n + 1) → Fin 2),
      ∀ x, S.X x * S.X x = (1/4 : ℝ) • (1 : M[n]) := by
  obtain ⟨S, U, hPin, -⟩ := square_spin_half_pinned n β b
  refine ⟨S, fun x => ?_⟩
  have hU : (U : M[n]) * star (U : M[n]) = 1 := Unitary.mul_star_self_of_mem U.2
  have hU' : star (U : M[n]) * (U : M[n]) = 1 := Unitary.star_mul_self_of_mem U.2
  rw [(hPin x).1]
  calc _ = star (U : M[n]) * mwPinnedSpinX x * ((U : M[n]) * star (U : M[n])) *
          mwPinnedSpinX x * (U : M[n]) := by
        simp only [mul_assoc]
    _ = star (U : M[n]) * (mwPinnedSpinX x * mwPinnedSpinX x) * (U : M[n]) := by
        rw [hU, mul_one, mul_assoc (star _) (mwPinnedSpinX x) (mwPinnedSpinX x)]
    _ = _ := by
        rw [(mw_pinned_spin_square x).1, mul_smul_comm, mul_one, smul_mul_assoc, hU']
