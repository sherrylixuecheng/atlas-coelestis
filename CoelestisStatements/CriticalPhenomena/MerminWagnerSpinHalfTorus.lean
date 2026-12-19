import CoelestisStatements.CriticalPhenomena.MerminWagnerTorusFourier
import CoelestisStatements.CriticalPhenomena.MerminWagnerOperatorModes
import CoelestisStatements.CriticalPhenomena.MerminWagnerSquareFixedField

/-!
# CP-11 · Spin-half square torus and the zero-field magnetization limit

In a common energy basis the local spin matrices obey the spin commutators
and the spin-half square identities. Positivity of Hermitian squares
bounds the exchange products and the field contribution. Fourier
orthogonality supplies the transverse intensity of the same modes.
The finite-volume estimate passes to any existing fixed-field
thermodynamic magnetization limit and forces its zero-field limit to
vanish. Existence of the fixed-field thermodynamic limit is an input.
-/

set_option autoImplicit false
open Matrix Filter Topology
open scoped Matrix ComplexConjugate

namespace Coelestis.CriticalPhenomena

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def mwRealAverage (p : ι → ℝ) : Matrix ι ι ℂ →ₗ[ℝ] ℝ where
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

private theorem mw_average_real_smul (p : ι → ℝ) (t : ℝ) (A : Matrix ι ι ℂ) :
    mwRealAverage p ((t : ℂ) • A) = t * mwRealAverage p A := by
  sorry

private theorem mw_average_one (p : ι → ℝ) (hp : ∑ i, p i = 1) :
    mwRealAverage p 1 = 1 := by
  sorry

private theorem mw_average_adjoint (p : ι → ℝ) (A : Matrix ι ι ℂ) :
    mwRealAverage p Aᴴ = mwRealAverage p A := by
  sorry

private theorem mw_intensity_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (A : Matrix ι ι ℂ) :
    0 ≤ mwRealAverage p (Aᴴ * A + A * Aᴴ) := by
  sorry

private theorem mw_average_square_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A : Matrix ι ι ℂ) (hA : Aᴴ = A) : 0 ≤ mwRealAverage p (A * A) := by
  sorry

private theorem mw_spin_half_product_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (A B : Matrix ι ι ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B)
    (hAA : A * A = (1/4 : ℝ) • (1 : Matrix ι ι ℂ))
    (hBB : B * B = (1/4 : ℝ) • (1 : Matrix ι ι ℂ)) :
    mwRealAverage p (A * B) ≤ 1/4 := by
  sorry

private theorem mw_spin_half_field_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (A : Matrix ι ι ℂ) (hA : Aᴴ = A)
    (hAA : A * A = (1/4 : ℝ) • (1 : Matrix ι ι ℂ)) :
    mwRealAverage p A ≤ 1/2 := by
  sorry

local notation "V[" L "]" => ZMod L × ZMod L

noncomputable def mwSquareSpinHamiltonian {L : ℕ} [NeZero L]
    (X Y Z : V[L] → Matrix ι ι ℂ) (b : ℝ) : Matrix ι ι ℂ :=
  (∑ v, -(X v * X (v + (1,0)) + Y v * Y (v + (1,0)) + Z v * Z (v + (1,0)))) +
  (∑ v, -(X v * X (v + (0,1)) + Y v * Y (v + (0,1)) + Z v * Z (v + (0,1)))) +
  ∑ v, (b : ℂ) • (-Z v)

/-- Spin-half square identities and a normalized Gibbs state in an energy basis. -/
structure MWSquareSpinHalf (L : ℕ) [NeZero L] (β b : ℝ) (ι : Type*)
    [Fintype ι] [DecidableEq ι] where
  X : V[L] → Matrix ι ι ℂ
  Y : V[L] → Matrix ι ι ℂ
  Z : V[L] → Matrix ι ι ℂ
  sites : MWSpinSites X Y Z
  hermY : ∀ i, (Y i)ᴴ = Y i
  hermZ : ∀ i, (Z i)ᴴ = Z i
  squareY : ∀ i, Y i * Y i = (1/4 : ℝ) • (1 : Matrix ι ι ℂ)
  squareZ : ∀ i, Z i * Z i = (1/4 : ℝ) • (1 : Matrix ι ι ℂ)
  E : ι → ℝ
  p : ι → ℝ
  p_pos : ∀ i, 0 < p i
  p_total : ∑ i, p i = 1
  gibbs : ∀ i j, Real.log (p i / p j) = β * (E j - E i)
  energy : mwSquareSpinHamiltonian X Y Z b = diagonal (fun i => (E i : ℂ))

noncomputable def mwSquareMagnetization {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWSquareSpinHalf L β b ι) : ℝ :=
  (mwAverage S.p (∑ i, S.Z i)).re / (L : ℝ)^2

private theorem mw_torus_bond_bound {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWSquareSpinHalf L β b ι) (x y : V[L]) :
    mwRealAverage S.p (S.Y x * S.Y y + S.Z x * S.Z y) ≤ 1/2 := by
  sorry

private theorem mw_torus_double_bound {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWSquareSpinHalf L β b ι) (hb : 0 ≤ b) (n j : ℕ) :
    let u := mwTorusCharacter (L := L) (n, j)
    let C := mwSpinMode u S.X
    mwRealAverage S.p ⁅C, ⁅diagonal (fun i => (S.E i : ℂ)), Cᴴ⁆⁆ ≤
      (L : ℝ)^2 * (b + 2 * (1 - Real.cos ((2*Real.pi / L)*n)) +
        2 * (1 - Real.cos ((2*Real.pi / L)*j))) := by
  sorry

private theorem mw_torus_triangle_sum {L : ℕ} [NeZero L] (N : ℕ) (hNL : N < L)
    (f : V[L] → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range n, f (n, j)) ≤ ∑ x, f x := by
  sorry

/-- The actual square-torus modes give a bound uniform in side length. -/
theorem mw_square_spin_half_finite {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWSquareSpinHalf L β b ι) (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L) :
    let q := 2 * Real.pi / L
    (mwSquareMagnetization S)^2 * (q^2 * merminWagnerSquareModes N q b) ≤ β * Real.pi^2 := by
  sorry

/-- Thermodynamic size tends to infinity at each field before the field is
sent to zero. The statement allows each finite energy-basis type to differ. -/
theorem mw_square_spin_half_zero_field (β : ℝ) (hβ : 0 < β)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n (b : ℝ), MWSquareSpinHalf (n + 1) β b (ιN n))
    (M : ℝ → ℝ)
    (hM : ∀ b > 0, Tendsto (fun n => mwSquareMagnetization (S n b)) atTop (𝓝 (M b))) :
    Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

end Coelestis.CriticalPhenomena
