import Mathlib

/-!
# CP-11 · Heisenberg bond dispersion in the transverse spin channel

Take the Fourier sum of the X components with arbitrary complex weights.
From the site Lie brackets alone, the exchange double commutator of a
ferromagnetic bond has coefficient |uᵢ-uⱼ|². A uniform longitudinal
field contributes |uᵢ|² Zᵢ. No assumption on a Gibbs state is used.
-/

set_option autoImplicit false
open Matrix Complex
open scoped Matrix ComplexConjugate
namespace Coelestis.CriticalPhenomena

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V ι : Type*} [Fintype V] [Fintype ι]

noncomputable def mwSpinMode (u : V → ℂ) (X : V → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ i, u i • X i

structure MWSpinSites (X Y Z : V → Matrix ι ι ℂ) : Prop where
  herm : ∀ i, (X i)ᴴ = X i
  xx : ∀ i j, ⁅X i,X j⁆ = 0
  xy : ∀ i, ⁅X i,Y i⁆ = I • Z i
  xz : ∀ i, ⁅X i,Z i⁆ = (-I) • Y i
  xy_off : ∀ i j, i ≠ j → ⁅X i,Y j⁆ = 0
  xz_off : ∀ i j, i ≠ j → ⁅X i,Z j⁆ = 0

theorem mw_mode_site (u : V → ℂ) (X : V → Matrix ι ι ℂ) (B : Matrix ι ι ℂ)
    (j : V) (h : ∀ i, i ≠ j → ⁅X i,B⁆ = 0) :
    ⁅mwSpinMode u X,B⁆ = u j • ⁅X j,B⁆ := by
  classical
  calc
    ⁅mwSpinMode u X, B⁆ = ∑ i, u i • ⁅X i, B⁆ := by
      simp only [mwSpinMode, sum_lie, smul_lie]
    _ = u j • ⁅X j, B⁆ := by
      apply Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      intro i _ hij
      simp only [h i hij, smul_zero]

theorem mw_mode_product (C A B : Matrix ι ι ℂ) :
    ⁅C,A * B⁆ = ⁅C,A⁆ * B + A * ⁅C,B⁆ := by
  calc
    ⁅C, A * B⁆ = (C * A) * B - A * (B * C) := by rw [Ring.lie_def, mul_assoc, mul_assoc]
    _ = (C * A - A * C) * B + A * (C * B - B * C) := by
      rw [sub_mul, mul_sub, mul_assoc A C B]
      abel
    _ = _ := rfl

private theorem mw_lie_add (A B C : Matrix ι ι ℂ) :
    ⁅A,B + C⁆ = ⁅A,B⁆ + ⁅A,C⁆ := by
  change A * (B + C) - (B + C) * A = _
  simp only [Matrix.mul_add, Matrix.add_mul, Ring.lie_def]
  abel

private theorem mw_lie_sub (A B C : Matrix ι ι ℂ) :
    ⁅A,B - C⁆ = ⁅A,B⁆ - ⁅A,C⁆ := by
  change A * (B - C) - (B - C) * A = _
  simp only [Matrix.mul_sub, Matrix.sub_mul, Ring.lie_def]
  abel

private theorem mw_neg_lie_swap (A B : Matrix ι ι ℂ) :
    ⁅-A,B⁆ = ⁅B,A⁆ := by
  change (-A) * B - B * (-A) = B * A - A * B
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg]

private theorem mw_lie_smul (A B : Matrix ι ι ℂ) (c : ℂ) :
    ⁅A,c • B⁆ = c • ⁅A,B⁆ := by
  change A * (c • B) - (c • B) * A = c • (A * B - B * A)
  rw [smul_sub, mul_smul_comm, smul_mul_assoc]

variable {X Y Z : V → Matrix ι ι ℂ}

theorem mw_mode_actions (s : MWSpinSites X Y Z) (u : V → ℂ) (i : V) :
    ⁅mwSpinMode u X,X i⁆ = 0 ∧
    ⁅mwSpinMode u X,Y i⁆ = (u i * I) • Z i ∧
    ⁅mwSpinMode u X,Z i⁆ = (u i * -I) • Y i := by
  constructor
  · calc
      _ = u i • ⁅X i, X i⁆ := mw_mode_site u X (X i) i (fun j _ => s.xx j i)
      _ = _ := by rw [s.xx, smul_zero]
  constructor
  · calc
      _ = u i • ⁅X i, Y i⁆ := mw_mode_site u X (Y i) i (fun j => s.xy_off j i)
      _ = _ := by rw [s.xy, smul_smul]
  · calc
      _ = u i • ⁅X i, Z i⁆ := mw_mode_site u X (Z i) i (fun j => s.xz_off j i)
      _ = _ := by rw [s.xz, smul_smul]

theorem mw_mode_adjoint (s : MWSpinSites X Y Z) (u : V → ℂ) :
    (mwSpinMode u X)ᴴ = mwSpinMode (fun i => conj (u i)) X := by
  calc
    _ = ∑ i, (u i • X i)ᴴ := Matrix.conjTranspose_sum _ _
    _ = _ := Finset.sum_congr rfl fun i _ => by
      rw [Matrix.conjTranspose_smul, s.herm, Complex.star_def]

theorem mw_order_commutator (s : MWSpinSites X Y Z) (u : V → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) :
    ⁅mwSpinMode u X,mwSpinMode (fun i => conj (u i)) Y⁆ = I • ∑ i, Z i := by
  have one_norm (i : V) : conj (u i) * u i = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
    norm_num
  calc
    _ = ∑ i, ⁅mwSpinMode u X, conj (u i) • Y i⁆ := by
      rw [show mwSpinMode (fun i => conj (u i)) Y = ∑ i, conj (u i) • Y i from rfl]
      simp only [Ring.lie_def, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_sub_distrib]
    _ = ∑ i, I • Z i := by
      exact Finset.sum_congr rfl fun i _ => by
        rw [mw_lie_smul, (mw_mode_actions s u i).2.1, smul_smul, ← mul_assoc,
          one_norm, one_mul]
    _ = _ := by rw [Finset.smul_sum]

theorem mw_exchange_rotation (s : MWSpinSites X Y Z) (u : V → ℂ) (i j : V) :
    ⁅mwSpinMode u X, X i * X j + Y i * Y j + Z i * Z j⁆ =
      ((u i - u j) * I) • (Z i * Y j - Y i * Z j) := by
  let M := mwSpinMode u X
  have xx : ⁅M, X i * X j⁆ = 0 := by
    rw [mw_mode_product, (mw_mode_actions s u i).1, (mw_mode_actions s u j).1]
    simp
  have yy : ⁅M, Y i * Y j⁆ =
      (u i * I) • (Z i * Y j) + (u j * I) • (Y i * Z j) := by
    rw [mw_mode_product, (mw_mode_actions s u i).2.1, (mw_mode_actions s u j).2.1,
      smul_mul_assoc, mul_smul_comm]
  have zz : ⁅M, Z i * Z j⁆ =
      (u i * -I) • (Y i * Z j) + (u j * -I) • (Z i * Y j) := by
    rw [mw_mode_product, (mw_mode_actions s u i).2.2, (mw_mode_actions s u j).2.2,
      smul_mul_assoc, mul_smul_comm]
  change ⁅M, _⁆ = _
  rw [mw_lie_add, mw_lie_add, xx, yy, zz, zero_add]
  module

theorem mw_bond_double (s : MWSpinSites X Y Z) (u : V → ℂ) (i j : V) :
    ⁅mwSpinMode u X, ⁅-(X i * X j + Y i * Y j + Z i * Z j), (mwSpinMode u X)ᴴ⁆⁆ =
      ((‖u i - u j‖ ^ 2 : ℝ) : ℂ) • (Y i * Y j + Z i * Z j) := by
  have turn : ⁅mwSpinMode u X, Z i * Y j - Y i * Z j⁆ =
      ((u j - u i) * I) • (Y i * Y j + Z i * Z j) := by
    rw [mw_lie_sub, mw_mode_product, mw_mode_product]
    simp only [(mw_mode_actions s u i).2.1, (mw_mode_actions s u i).2.2,
      (mw_mode_actions s u j).2.1, (mw_mode_actions s u j).2.2,
      smul_mul_assoc, mul_smul_comm]
    module
  have scalar : (conj (u i) - conj (u j)) * I * ((u j - u i) * I) =
      ((‖u i - u j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sub]
    calc
      _ = (conj (u i) - conj (u j)) * (u i - u j) * (-(I ^ 2)) := by ring
      _ = _ := by rw [Complex.I_sq, neg_neg, mul_one]
  rw [mw_mode_adjoint s, mw_neg_lie_swap, mw_exchange_rotation s, mw_lie_smul,
    turn, smul_smul, scalar]

theorem mw_field_double (s : MWSpinSites X Y Z) (u : V → ℂ) (i : V) :
    ⁅mwSpinMode u X, ⁅-Z i, (mwSpinMode u X)ᴴ⁆⁆ = ((‖u i‖ ^ 2 : ℝ) : ℂ) • Z i := by
  have inner :
      ⁅-Z i, (mwSpinMode u X)ᴴ⁆ = (conj (u i) * -I) • Y i := by
    rw [mw_mode_adjoint s, mw_neg_lie_swap]
    exact (mw_mode_actions s _ i).2.2
  have coeff : (conj (u i) * -I) * (u i * I) = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    calc
      _ = (conj (u i) * u i) * (-(I ^ 2)) := by ring
      _ = _ := by rw [Complex.I_sq, neg_neg, mul_one]
  rw [inner, mw_lie_smul, (mw_mode_actions s u i).2.1, smul_smul, coeff]

end Coelestis.CriticalPhenomena
