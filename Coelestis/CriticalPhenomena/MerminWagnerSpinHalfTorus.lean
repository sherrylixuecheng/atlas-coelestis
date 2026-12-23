import Coelestis.CriticalPhenomena.MerminWagnerTorusFourier
import Coelestis.CriticalPhenomena.MerminWagnerOperatorModes
import Coelestis.CriticalPhenomena.MerminWagnerSquareFixedField
import CertifiedGaps.Transfer.PiTensor

/-!
# CP-91 (part of CP-11) · Spin-half square torus and the zero-field magnetization limit

In a common energy basis the local spin matrices obey the spin commutators
and the spin-half square identities. Positivity of Hermitian squares
bounds the exchange products and the field contribution. Fourier
orthogonality supplies the transverse intensity of the same modes.
The finite-volume estimate passes to any existing fixed-field
thermodynamic magnetization limit and forces its zero-field limit to
vanish. Existence of the fixed-field thermodynamic limit is an input.

`square_spin_half_exists` shows the hypotheses are met by the genuine model:
spin-½ matrices embedded on each site of `(ZMod L × ZMod L) → Fin 2`, the
Hamiltonian diagonalized by its eigenvector unitary, and normalized Gibbs weights.
So the headline theorem applies to the actual square-torus family (owner
decision 2026-12-22, CP-91).

CP-91.4 (`square_spin_half_pinned`): `X`, `Y`, `Z` are pinned to the Pauli embeddings `σ/2`
up to one common unitary that diagonalizes the Hamiltonian.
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
  change mwRealAverage p (t • A) = t • mwRealAverage p A
  exact map_smul _ _ _

private theorem mw_average_one (p : ι → ℝ) (hp : ∑ i, p i = 1) :
    mwRealAverage p 1 = 1 := by
  simpa [mwRealAverage, mwAverage, Complex.real_smul, Complex.re_sum] using hp

private theorem mw_average_adjoint (p : ι → ℝ) (A : Matrix ι ι ℂ) :
    mwRealAverage p Aᴴ = mwRealAverage p A := by
  simp only [mwRealAverage, LinearMap.coe_mk, AddHom.coe_mk, mwAverage, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_ofReal_mul, Complex.conj_re]

private theorem mw_intensity_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (A : Matrix ι ι ℂ) :
    0 ≤ mwRealAverage p (Aᴴ * A + A * Aᴴ) := by
  change 0 ≤ (mwAverage p (Aᴴ * A + A * Aᴴ)).re
  rw [mw_anticommutator]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (hp i) (hp j)) (sq_nonneg _)

private theorem mw_average_square_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A : Matrix ι ι ℂ) (hA : Aᴴ = A) : 0 ≤ mwRealAverage p (A * A) := by
  have h := mw_intensity_nonneg p hp A
  rw [hA, map_add] at h
  linarith only [h]

private theorem mw_spin_half_product_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (A B : Matrix ι ι ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B)
    (hAA : A * A = (1/4 : ℝ) • (1 : Matrix ι ι ℂ))
    (hBB : B * B = (1/4 : ℝ) • (1 : Matrix ι ι ℂ)) :
    mwRealAverage p (A * B) ≤ 1/4 := by
  have hAB : mwRealAverage p (B * A) = mwRealAverage p (A * B) := by
    simpa [Matrix.conjTranspose_mul, hA, hB] using mw_average_adjoint p (A * B)
  have h := mw_average_square_nonneg p hp (A - B) (by rw [Matrix.conjTranspose_sub, hA, hB])
  rw [sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, hAA, hBB,
    map_smul, mw_average_one p hs, smul_eq_mul, mul_one, hAB] at h
  linarith only [h]

private theorem mw_spin_half_field_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (A : Matrix ι ι ℂ) (hA : Aᴴ = A)
    (hAA : A * A = (1/4 : ℝ) • (1 : Matrix ι ι ℂ)) :
    mwRealAverage p A ≤ 1/2 := by
  let B : Matrix ι ι ℂ := (1/2 : ℝ) • 1
  have hB : Bᴴ = B := by
    simp [B, Matrix.conjTranspose_smul]
  have hBB : B * B = (1/4 : ℝ) • (1 : Matrix ι ι ℂ) := by
    norm_num [B, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hAB : A * B = (1/2 : ℝ) • A := by simp [B, mul_smul_comm]
  have h := mw_spin_half_product_bound p hp hs A B hA hB hAA hBB
  rw [hAB, map_smul, smul_eq_mul] at h
  linarith only [h]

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
  have hy := mw_spin_half_product_bound S.p (fun i => (S.p_pos i).le) S.p_total _ _
    (S.hermY x) (S.hermY y) (S.squareY x) (S.squareY y)
  have hz := mw_spin_half_product_bound S.p (fun i => (S.p_pos i).le) S.p_total _ _
    (S.hermZ x) (S.hermZ y) (S.squareZ x) (S.squareZ y)
  rw [map_add]
  linarith only [hy, hz]

private theorem mw_torus_double_bound {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWSquareSpinHalf L β b ι) (hb : 0 ≤ b) (n j : ℕ) :
    let u := mwTorusCharacter (L := L) (n, j)
    let C := mwSpinMode u S.X
    mwRealAverage S.p ⁅C, ⁅diagonal (fun i => (S.E i : ℂ)), Cᴴ⁆⁆ ≤
      (L : ℝ)^2 * (b + 2 * (1 - Real.cos ((2*Real.pi / L)*n)) +
        2 * (1 - Real.cos ((2*Real.pi / L)*j))) := by
  let k : V[L] := (n, j)
  let u := mwTorusCharacter k
  let C := mwSpinMode u S.X
  have hNorm (x : V[L]) : ‖u x‖ = 1 := mw_torus_character_norm k x
  let w (m : ℕ) := 2 * (1 - Real.cos ((2*Real.pi / L)*m))
  have hweights (x : V[L]) : ‖u x - u (x+(1,0))‖^2 = w n ∧
      ‖u x - u (x+(0,1))‖^2 = w j := by
    have hHorizontal : k.1 * 1 + k.2 * 0 = ((n : ℤ) : ZMod L) := by
      simp [k]
    have hVertical : k.1 * 0 + k.2 * 1 = ((j : ℤ) : ZMod L) := by
      simp [k]
    have hAngle (m : ℕ) : 2 * Real.pi * (m : ℝ) / L = (2 * Real.pi / L) * m :=
      (div_mul_eq_mul_div₀ ..).symm
    constructor
    · simpa only [u, w, Int.cast_natCast, hAngle n] using
        mw_torus_shift_weight k x (1, 0) (n : ℤ) hHorizontal
    · simpa only [u, w, Int.cast_natCast, hAngle j] using
        mw_torus_shift_weight k x (0, 1) (j : ℤ) hVertical
  have hw (m : ℕ) : 0 ≤ w m := by unfold w; linarith [Real.cos_le_one ((2*Real.pi / L)*m)]
  have hb1 (x : V[L]) := mw_torus_bond_bound S x (x+(1,0))
  have hb2 (x : V[L]) := mw_torus_bond_bound S x (x+(0,1))
  simp only [map_add] at hb1 hb2
  have hz (x : V[L]) := mw_spin_half_field_bound S.p (fun i => (S.p_pos i).le) S.p_total
    (S.Z x) (S.hermZ x) (S.squareZ x)
  change mwRealAverage S.p ⁅C, ⁅diagonal (fun i => (S.E i : ℂ)), Cᴴ⁆⁆ ≤
    (L : ℝ)^2 * (b + w n + w j)
  rw [← S.energy]
  have hExchange := mw_exchange_sum
    (Sum.elim (id : V[L] → V[L]) id)
    (Sum.elim (fun x : V[L] => x + (1, 0)) (fun x => x + (0, 1)))
    (fun _ => 1) b S.sites u
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, id_eq, Complex.ofReal_one,
    one_smul] at hExchange
  unfold C mwSquareSpinHamiltonian
  rw [hExchange]
  simp only [map_add, map_sum, fun x => (hweights x).1, fun x => (hweights x).2,
    hNorm, one_pow, Complex.ofReal_one, one_smul, mw_average_real_smul]
  calc
    _ ≤ (∑ _ : V[L], w n * (1/2)) + (∑ _ : V[L], w j * (1/2)) +
          ∑ _ : V[L], b * (1/2) := by
      exact add_le_add (add_le_add
        (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb1 x) (hw n))
        (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb2 x) (hw j)))
        (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hz x) hb)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
        Nat.cast_mul]
      have h : 0 ≤ (L : ℝ)^2 * (b + w n + w j) :=
        mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg hb (hw n)) (hw j))
      calc
        _ = (L : ℝ)^2 * (b + w n + w j) / 2 := by ring
        _ ≤ _ := by linarith only [h]

private theorem mw_torus_triangle_sum {L : ℕ} [NeZero L] (N : ℕ) (hNL : N < L)
    (f : V[L] → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range n, f (n, j)) ≤ ∑ x, f x := by
  classical
  let T := (Finset.Icc 1 N).sigma fun n => Finset.range n
  let φ : (Σ _ : ℕ, ℕ) → V[L] := fun k => (k.1, k.2)
  have hmem (x : Σ _ : ℕ, ℕ) (hx : x ∈ T) : x.1 < L ∧ x.2 < L := by
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hx
    have h3 := (Finset.mem_Icc.mp h1).2
    have h4 := Finset.mem_range.mp h2
    exact ⟨by omega, by omega⟩
  have hi : Set.InjOn φ T := by
    intro x hx y hy h
    have h1 := congrArg (fun s : V[L] => s.1.val) h
    have h2 := congrArg (fun s : V[L] => s.2.val) h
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

/-- The actual square-torus modes give a bound uniform in side length. -/
theorem mw_square_spin_half_finite {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWSquareSpinHalf L β b ι) (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L) :
    let q := 2 * Real.pi / L
    (mwSquareMagnetization S)^2 * (q^2 * merminWagnerSquareModes N q b) ≤ β * Real.pi^2 := by
  let q := 2 * Real.pi / L
  let P := (L : ℝ)^2
  let m := (mwAverage S.p (∑ i, S.Z i)).re
  let A (k : V[L]) := mwSpinMode (fun i => conj (mwTorusCharacter k i)) S.Y
  let C (k : V[L]) := mwSpinMode (mwTorusCharacter k) S.X
  let f (k : V[L]) := mwRealAverage S.p ((A k)ᴴ * A k + A k * (A k)ᴴ)
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hP : 0 < P := by dsimp [P]; positivity
  have hf (k : V[L]) : 0 ≤ f k := mw_intensity_nonneg S.p (fun i => (S.p_pos i).le) _
  have hAdj (k : V[L]) : A k = (mwSpinMode (mwTorusCharacter k) S.Y)ᴴ := by
    simp only [A, mwSpinMode, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      S.hermY, Complex.star_def]
  have hBudget : ∑ k, f k = P^2 / 2 := by
    have hh := mw_torus_intensity_budget S.p S.Y S.hermY
    change (∑ k, (mwAverage S.p ((mwSpinMode (mwTorusCharacter k) S.Y)ᴴ *
        mwSpinMode (mwTorusCharacter k) S.Y + mwSpinMode (mwTorusCharacter k) S.Y *
        (mwSpinMode (mwTorusCharacter k) S.Y)ᴴ)).re) =
      2 * P * ∑ i, mwRealAverage S.p (S.Y i * S.Y i) at hh
    unfold f
    simp only [hAdj, Matrix.conjTranspose_conjTranspose]
    change (∑ k, (mwAverage S.p (mwSpinMode (mwTorusCharacter k) S.Y *
        (mwSpinMode (mwTorusCharacter k) S.Y)ᴴ + (mwSpinMode (mwTorusCharacter k) S.Y)ᴴ *
        mwSpinMode (mwTorusCharacter k) S.Y)).re) = _
    have hSwap (k : V[L]) : mwSpinMode (mwTorusCharacter k) S.Y *
        (mwSpinMode (mwTorusCharacter k) S.Y)ᴴ + (mwSpinMode (mwTorusCharacter k) S.Y)ᴴ *
        mwSpinMode (mwTorusCharacter k) S.Y =
        (mwSpinMode (mwTorusCharacter k) S.Y)ᴴ * mwSpinMode (mwTorusCharacter k) S.Y +
        mwSpinMode (mwTorusCharacter k) S.Y * (mwSpinMode (mwTorusCharacter k) S.Y)ᴴ := add_comm _ _
    simp only [hSwap]
    rw [hh]
    simp only [S.squareY, map_smul, mw_average_one S.p S.p_total, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      Nat.cast_mul, P]
    ring
  have hComm (k : V[L]) : |m| ≤ ‖mwAverage S.p ⁅C k, A k⁆‖ := by
    have hI (D : Matrix ι ι ℂ) :
        mwAverage S.p (Complex.I • D) = Complex.I * mwAverage S.p D := by
      unfold mwAverage
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    dsimp only [C, A]
    rw [mw_order_commutator S.sites _ (mw_torus_character_norm k), hI, norm_mul,
      Complex.norm_I, one_mul]
    exact Complex.abs_re_le_norm _
  let d (n j : ℕ) := b + 2 * (1 - Real.cos (q*n)) + 2 * (1 - Real.cos (q*j))
  have hpt (n j : ℕ) : (m/P)^2 * (d n j)⁻¹ ≤ β/2 * (f (n,j) / P) := by
    have hd : 0 < d n j := by
      dsimp [d]
      linarith [Real.cos_le_one (q*n), Real.cos_le_one (q*j)]
    have hp := mw_gibbs_mode S.p S.E β S.p_pos hβ S.gibbs (A (n,j)) (C (n,j))
      m (P * d n j) (mul_pos hP hd) (hComm _) (mw_torus_double_bound S hb.le n j)
    apply (mul_le_mul_iff_of_pos_right hP).mp
    calc
      _ = m^2 * (P * d n j)⁻¹ := by field_simp [hP.ne', hd.ne'] <;> ring
      _ ≤ β/2 * f (n,j) := hp
      _ = _ := by field_simp [hP.ne'] <;> ring
  have hs : (m/P)^2 * merminWagnerSquareModes N q b ≤
      β/2 * ((∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range n, f (n,j)) / P) := by
    unfold merminWagnerSquareModes
    simp only [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun j _ => ?_
    exact hpt n j
  change (m/P)^2 * (q^2 * merminWagnerSquareModes N q b) ≤ β * Real.pi^2
  rw [mul_left_comm ((m/P)^2)]
  calc
    _ ≤ q^2 * (β/2 * ((∑ k, f k) / P)) := by
      refine mul_le_mul_of_nonneg_left (hs.trans ?_) (sq_nonneg q)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mw_torus_triangle_sum N hNL f hf) hP.le) (half_pos hβ).le
    _ = _ := by rw [hBudget]; dsimp [q, P]; field_simp [hL.ne'] <;> ring

/-- Thermodynamic size tends to infinity at each field before the field is
sent to zero. The statement allows each finite energy-basis type to differ. -/
theorem mw_square_spin_half_zero_field (β : ℝ) (hβ : 0 < β)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n (b : ℝ), MWSquareSpinHalf (n + 1) β b (ιN n))
    (M : ℝ → ℝ)
    (hM : ∀ b > 0, Tendsto (fun n => mwSquareMagnetization (S n b)) atTop (𝓝 (M b))) :
    Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let q (n : ℕ) := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
  have hq : Tendsto q atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp (tendsto_add_atTop_nat 1)
  apply mw_square_zero_field M (β * Real.pi^2)
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  apply mw_square_volume_limit q (fun n => mwSquareMagnetization (S n b)) b _ _ hb (hM b hb)
  have hq2 : Tendsto (fun n => (q n)^2) atTop (𝓝 0) := by simpa using hq.pow 2
  have hf : ∀ᶠ n in atTop, (q n)^2 ≤ b := hq2.eventually (eventually_le_nhds hb)
  filter_upwards [hf, eventually_ge_atTop (1 : ℕ)] with n hfine hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hcut : 1 ≤ q n * n := by
    dsimp [q]
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ hden).mpr
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ 2 * Real.pi - 2 by linarith [Real.pi_gt_three])
      (show 0 ≤ (n : ℝ) - 1 by linarith), Real.pi_gt_three]
  exact ⟨div_pos (by positivity) hden, hfine, hcut,
    mw_square_spin_half_finite (S n b) hβ hb n (Nat.lt_succ_self n)⟩

open CertifiedGaps

/-! The CP-91.4 Pauli embeddings are declared here, before any other `ℂ`-valued literal `2`,
so that their elaborated values match the statement file declaration for declaration. -/

/-- The Pauli matrix `σˣ`. -/
noncomputable def mwPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σʸ`. -/
noncomputable def mwPauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix `σᶻ`. -/
noncomputable def mwPauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

section PinnedSites

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- The one-site matrix `A` acting on site `x` of `Λ → Fin 2`, the identity elsewhere. -/
noncomputable def mwPauliSite (x : Λ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  CertifiedGaps.piTensor fun i => if i = x then A else 1

/-- The spin-½ operator `σˣ_x / 2` at site `x`. -/
noncomputable def mwPinnedSpinX (x : Λ) : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  (1/2 : ℂ) • mwPauliSite x mwPauliX

/-- The spin-½ operator `σʸ_x / 2` at site `x`. -/
noncomputable def mwPinnedSpinY (x : Λ) : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  (1/2 : ℂ) • mwPauliSite x mwPauliY

/-- The spin-½ operator `σᶻ_x / 2` at site `x`. -/
noncomputable def mwPinnedSpinZ (x : Λ) : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  (1/2 : ℂ) • mwPauliSite x mwPauliZ

end PinnedSites

/-! ### The genuine spin-½ square torus

Port of the ring construction in `MerminWagnerSpinHalfRing` to an arbitrary
finite site set: spin-½ matrices are embedded on each site of the tensor-product
space `Λ → Fin 2`, and the Hamiltonian is diagonalized by its eigenvector unitary. -/

private noncomputable def sqSx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1/2; 1/2, 0]
private noncomputable def sqSy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I/2; Complex.I/2, 0]
private noncomputable def sqSz : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, 0; 0, -1/2]

private theorem sqSx_herm : sqSxᴴ = sqSx := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sqSx, conjTranspose_apply]

private theorem sqSy_herm : sqSyᴴ = sqSy := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sqSy, conjTranspose_apply, Complex.conj_I]

private theorem sqSz_herm : sqSzᴴ = sqSz := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sqSz, conjTranspose_apply]

private theorem sqSy_sq : sqSy * sqSy = ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sqSy, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem sqSz_sq : sqSz * sqSz = ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sqSz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem sqSxy : sqSx * sqSy - sqSy * sqSx = Complex.I • sqSz := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sqSx, sqSy, sqSz] <;> ring

private theorem sqSxz : sqSx * sqSz - sqSz * sqSx = (-Complex.I) • sqSy := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sqSx, sqSy, sqSz] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring

section SquareSites

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- The operator `A` on site `j`, the identity elsewhere. -/
private noncomputable def sqSite (j : Λ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  piTensor fun i => if i = j then A else 1

private theorem sqSite_apply (j : Λ) (A : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Λ → Fin 2) :
    sqSite j A σ τ =
      A (σ j) (τ j) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ i) (τ i) := by
  rw [sqSite, piTensor_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ite_eq_left_of_eq_true _ _ (eq_self j)]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hi))]

private theorem sqSite_sub (j : Λ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    sqSite j (A - B) = sqSite j A - sqSite j B := by
  ext σ τ
  simp only [sqSite_apply, Matrix.sub_apply, sub_mul]

private theorem sqSite_smul (j : Λ) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    sqSite j (c • A) = c • sqSite j A := by
  ext σ τ
  simp only [sqSite_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

private theorem sqSite_one (j : Λ) :
    sqSite j (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [sqSite]
  simp only [ite_self]
  exact piTensor_one

private theorem sqSite_mul_same (j : Λ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    sqSite j A * sqSite j B = sqSite j (A * B) := by
  rw [sqSite, sqSite, sqSite, piTensor_mul]
  congr 1
  funext i
  split_ifs <;> simp

private theorem sqSite_comm {i j : Λ} (hij : i ≠ j) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    sqSite i A * sqSite j B = sqSite j B * sqSite i A := by
  rw [sqSite, sqSite, piTensor_mul, piTensor_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk
    simp [hij]
  · by_cases hk' : k = j
    · subst hk'
      simp [hk]
    · simp [hk, hk']

private theorem sqSite_comm_self (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Λ) :
    sqSite i A * sqSite j A = sqSite j A * sqSite i A := by
  by_cases hij : i = j
  · rw [hij]
  · exact sqSite_comm hij A A

private theorem sqSite_conjTranspose (j : Λ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (sqSite j A)ᴴ = sqSite j Aᴴ := by
  ext σ τ
  simp only [sqSite, piTensor_apply, conjTranspose_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · rw [← conjTranspose_apply, conjTranspose_one]

private theorem sqSite_lie (i j : Λ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ⁅sqSite i A, sqSite j B⁆ = if i = j then sqSite j (A * B - B * A) else 0 := by
  rw [Ring.lie_def]
  split_ifs with hij
  · rw [hij, sqSite_mul_same, sqSite_mul_same, sqSite_sub]
  · rw [sqSite_comm hij, sub_self]

private theorem sq_sites :
    MWSpinSites (fun j : Λ => sqSite j sqSx) (fun j => sqSite j sqSy)
      (fun j => sqSite j sqSz) where
  herm i := by rw [sqSite_conjTranspose, sqSx_herm]
  xx i j := by
    rw [sqSite_lie]
    split_ifs
    · rw [sub_self, ← sub_self (sqSite j (0 : Matrix (Fin 2) (Fin 2) ℂ)), ← sqSite_sub,
        sub_self]
    · rfl
  xy i := by rw [sqSite_lie, ite_eq_left_of_eq_true _ _ (eq_self i), sqSxy, sqSite_smul]
  xz i := by rw [sqSite_lie, ite_eq_left_of_eq_true _ _ (eq_self i), sqSxz, sqSite_smul]
  xy_off i j hij := by rw [sqSite_lie, ite_eq_right_of_eq_false _ _ (eq_false hij)]
  xz_off i j hij := by rw [sqSite_lie, ite_eq_right_of_eq_false _ _ (eq_false hij)]

private theorem sqSite_bond_herm (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : Aᴴ = A) (v w : Λ) :
    (sqSite v A * sqSite w A)ᴴ = sqSite v A * sqSite w A := by
  rw [conjTranspose_mul, sqSite_conjTranspose, sqSite_conjTranspose, hA, sqSite_comm_self]

end SquareSites

private theorem sq_hamiltonian_herm {L : ℕ} [NeZero L] (b : ℝ) :
    (mwSquareSpinHamiltonian (fun j : V[L] => sqSite j sqSx) (fun j => sqSite j sqSy)
      (fun j => sqSite j sqSz) b).IsHermitian := by
  show (mwSquareSpinHamiltonian _ _ _ b)ᴴ = mwSquareSpinHamiltonian _ _ _ b
  rw [mwSquareSpinHamiltonian, conjTranspose_add, conjTranspose_add, conjTranspose_sum,
    conjTranspose_sum, conjTranspose_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [conjTranspose_neg, conjTranspose_add, conjTranspose_add]
    simp only [sqSite_bond_herm sqSx sqSx_herm, sqSite_bond_herm sqSy sqSy_herm,
      sqSite_bond_herm sqSz sqSz_herm]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [conjTranspose_neg, conjTranspose_add, conjTranspose_add]
    simp only [sqSite_bond_herm sqSx sqSx_herm, sqSite_bond_herm sqSy sqSy_herm,
      sqSite_bond_herm sqSz sqSz_herm]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [conjTranspose_smul, conjTranspose_neg, sqSite_conjTranspose, sqSz_herm,
      Complex.star_def, Complex.conj_ofReal]

/-- The genuine spin-½ Heisenberg square torus of side n + 1 in an eigenbasis of its
Hamiltonian, with normalized Gibbs weights: non-vacuity of `MWSquareSpinHalf`. This
supplies the family to which `mw_square_spin_half_zero_field` applies. -/
theorem square_spin_half_exists (n : ℕ) (β b : ℝ) :
    Nonempty (MWSquareSpinHalf (n + 1) β b (ZMod (n + 1) × ZMod (n + 1) → Fin 2)) := by
  let ι' := ZMod (n + 1) × ZMod (n + 1) → Fin 2
  let H := mwSquareSpinHamiltonian (fun j : V[n + 1] => sqSite j sqSx)
    (fun j => sqSite j sqSy) (fun j => sqSite j sqSz) b
  have hH : H.IsHermitian := sq_hamiltonian_herm b
  let c := (Unitary.conjStarAlgAut ℂ (Matrix ι' ι' ℂ) hH.eigenvectorUnitary).symm
  have hc (A : Matrix ι' ι' ℂ) (hA : Aᴴ = A) : (c A)ᴴ = c A := by
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, hA]
  have hcLie (A B : Matrix ι' ι' ℂ) : ⁅c A, c B⁆ = c ⁅A, B⁆ := by
    rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
  have hsq (A : Matrix ι' ι' ℂ) (hA : A * A = (1/4 : ℝ) • (1 : Matrix ι' ι' ℂ)) :
      c A * c A = (1/4 : ℝ) • (1 : Matrix ι' ι' ℂ) := by
    rw [← map_mul, hA, ← Complex.coe_smul, map_smul, map_one, Complex.coe_smul]
  have hSq (s : Matrix (Fin 2) (Fin 2) ℂ)
      (hs : s * s = ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (j : V[n + 1]) :
      sqSite j s * sqSite j s = (1/4 : ℝ) • (1 : Matrix ι' ι' ℂ) := by
    rw [sqSite_mul_same, hs, sqSite_smul, sqSite_one, Complex.coe_smul]
  let s := sq_sites (Λ := V[n + 1])
  let E := hH.eigenvalues
  let Zs := ∑ j, Real.exp (-β * E j)
  have hZs : 0 < Zs := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hEnergy : mwSquareSpinHamiltonian (fun j => c (sqSite j sqSx))
      (fun j => c (sqSite j sqSy)) (fun j => c (sqSite j sqSz)) b =
        diagonal (fun i => (E i : ℂ)) := by
    have h1 : mwSquareSpinHamiltonian (fun j => c (sqSite j sqSx))
        (fun j => c (sqSite j sqSy)) (fun j => c (sqSite j sqSz)) b = c H := by
      simp only [H, mwSquareSpinHamiltonian, map_add, map_sum, map_neg, map_mul, map_smul]
    rw [h1]
    exact (congrArg c hH.spectral_theorem).trans (StarAlgEquiv.symm_apply_apply _ _)
  refine ⟨⟨fun j => c (sqSite j sqSx), fun j => c (sqSite j sqSy),
    fun j => c (sqSite j sqSz), ?_,
    fun i => hc _ (by rw [sqSite_conjTranspose, sqSy_herm]),
    fun i => hc _ (by rw [sqSite_conjTranspose, sqSz_herm]),
    fun i => hsq _ (hSq sqSy sqSy_sq i), fun i => hsq _ (hSq sqSz sqSz_sq i),
    E, fun i => Real.exp (-β * E i) / Zs, fun i => div_pos (Real.exp_pos _) hZs,
    by rw [← Finset.sum_div, div_self hZs.ne'], fun i j => ?_, hEnergy⟩⟩
  · exact
      { herm := fun i => hc _ (s.herm i)
        xx := fun i j => by rw [hcLie, s.xx, map_zero]
        xy := fun i => by rw [hcLie, s.xy, map_smul]
        xz := fun i => by rw [hcLie, s.xz, map_smul]
        xy_off := fun i j hij => by rw [hcLie, s.xy_off i j hij, map_zero]
        xz_off := fun i j hij => by rw [hcLie, s.xz_off i j hij, map_zero] }
  · rw [div_div_div_cancel_right₀ hZs.ne', ← Real.exp_sub, Real.log_exp]
    ring

/-! ### CP-91.4: the spin operators pinned to Pauli embeddings

`mwPauliSite x A` is the one-site matrix `A` on site `x` of `Λ → Fin 2`, the identity elsewhere;
the pinned spin operators are `σ^a_x / 2`. `square_spin_half_pinned` gives an instance of
`MWSquareSpinHalf` whose `X`, `Y`, `Z` are these operators conjugated by one unitary that
diagonalizes the Hamiltonian. The change of basis is forced by the energy-basis field once
`L ≥ 2`. Written by Claude Opus 5.5 medium. -/

local notation "Cfg[" L "]" => ZMod L × ZMod L → Fin 2

private theorem sqSx_sq : sqSx * sqSx = ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sqSx, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem half_pauli_x : (1/2 : ℂ) • mwPauliX = sqSx := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [mwPauliX, sqSx] <;> ring

private theorem half_pauli_y : (1/2 : ℂ) • mwPauliY = sqSy := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [mwPauliY, sqSy] <;> ring

private theorem half_pauli_z : (1/2 : ℂ) • mwPauliZ = sqSz := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [mwPauliZ, sqSz] <;> ring

section PinnedSites

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

private theorem mw_site_eq (x : Λ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    mwPauliSite x A = sqSite x A := rfl

private theorem pinned_x (x : Λ) : mwPinnedSpinX x = sqSite x sqSx := by
  rw [mwPinnedSpinX, mw_site_eq, ← sqSite_smul, half_pauli_x]

private theorem pinned_y (x : Λ) : mwPinnedSpinY x = sqSite x sqSy := by
  rw [mwPinnedSpinY, mw_site_eq, ← sqSite_smul, half_pauli_y]

private theorem pinned_z (x : Λ) : mwPinnedSpinZ x = sqSite x sqSz := by
  rw [mwPinnedSpinZ, mw_site_eq, ← sqSite_smul, half_pauli_z]

private theorem pin_site_spin_sq (s : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : s * s = ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (j : Λ) :
    sqSite j s * sqSite j s = (1/4 : ℝ) • (1 : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ) := by
  rw [sqSite_mul_same, hs, sqSite_smul, sqSite_one, Complex.coe_smul]

/-- Operators on distinct sites commute. -/
theorem mw_pauli_site_comm {i j : Λ} (hij : i ≠ j) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    mwPauliSite i A * mwPauliSite j B = mwPauliSite j B * mwPauliSite i A := by
  simp only [mw_site_eq]
  exact sqSite_comm hij A B

/-- A one-site involution stays an involution at every site: `σ² = 1` gives `σ_x² = 1`. -/
theorem mw_pauli_site_sq (j : Λ) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A * A = 1) :
    mwPauliSite j A * mwPauliSite j A = 1 := by
  simp only [mw_site_eq]
  rw [sqSite_mul_same, hA, sqSite_one]

/-- The pinned operators `σ^a_x / 2` satisfy the spin-½ relations used by Mermin–Wagner:
Hermitian `X`, commuting `X`'s, the on-site commutators and off-site commutation. -/
theorem mw_pinned_spin_sites :
    MWSpinSites (mwPinnedSpinX (Λ := Λ)) mwPinnedSpinY mwPinnedSpinZ := by
  have hX : (mwPinnedSpinX : Λ → _) = fun j => sqSite j sqSx := funext pinned_x
  have hY : (mwPinnedSpinY : Λ → _) = fun j => sqSite j sqSy := funext pinned_y
  have hZ : (mwPinnedSpinZ : Λ → _) = fun j => sqSite j sqSz := funext pinned_z
  rw [hX, hY, hZ]
  exact sq_sites

/-- Each pinned spin component squares to `1/4` at every site. -/
theorem mw_pinned_spin_square (x : Λ) :
    mwPinnedSpinX x * mwPinnedSpinX x = (1/4 : ℝ) • (1 : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ) ∧
    mwPinnedSpinY x * mwPinnedSpinY x = (1/4 : ℝ) • (1 : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ) ∧
    mwPinnedSpinZ x * mwPinnedSpinZ x = (1/4 : ℝ) • (1 : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ) := by
  rw [pinned_x, pinned_y, pinned_z]
  exact ⟨pin_site_spin_sq sqSx sqSx_sq x, pin_site_spin_sq sqSy sqSy_sq x,
    pin_site_spin_sq sqSz sqSz_sq x⟩

end PinnedSites

/-- **CP-91.4.** For every side `n + 1`, `β` and `b`, `MWSquareSpinHalf` has an instance whose
`X`, `Y`, `Z` are the pinned spin-½ operators `σ^a_x / 2` on the tensor-product space, all
conjugated by one unitary `U`; the same `U` diagonalizes the pinned Heisenberg Hamiltonian
with the instance's energies on the diagonal. -/
theorem square_spin_half_pinned (n : ℕ) (β b : ℝ) :
    ∃ (S : MWSquareSpinHalf (n + 1) β b (Cfg[n + 1]))
      (U : Matrix.unitaryGroup (Cfg[n + 1]) ℂ),
      (∀ x : V[n + 1],
        S.X x = star (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) * mwPinnedSpinX x *
          (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) ∧
        S.Y x = star (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) * mwPinnedSpinY x *
          (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) ∧
        S.Z x = star (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) * mwPinnedSpinZ x *
          (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ)) ∧
      star (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) *
          mwSquareSpinHamiltonian (mwPinnedSpinX (Λ := V[n + 1]))
            (mwPinnedSpinY (Λ := V[n + 1])) (mwPinnedSpinZ (Λ := V[n + 1])) b *
          (U : Matrix (Cfg[n + 1]) (Cfg[n + 1]) ℂ) =
        diagonal (fun i => (S.E i : ℂ)) := by
  let ι' := Cfg[n + 1]
  let H := mwSquareSpinHamiltonian (fun j : V[n + 1] => sqSite j sqSx)
    (fun j => sqSite j sqSy) (fun j => sqSite j sqSz) b
  have hH : H.IsHermitian := sq_hamiltonian_herm b
  let U := hH.eigenvectorUnitary
  let c := (Unitary.conjStarAlgAut ℂ (Matrix ι' ι' ℂ) U).symm
  have hcApply (A : Matrix ι' ι' ℂ) :
      c A = star (U : Matrix ι' ι' ℂ) * A * (U : Matrix ι' ι' ℂ) := by
    first
      | rfl
      | simp only [c, Unitary.conjStarAlgAut_symm_apply, Unitary.coe_star]
  have hc (A : Matrix ι' ι' ℂ) (hA : Aᴴ = A) : (c A)ᴴ = c A := by
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, hA]
  have hcLie (A B : Matrix ι' ι' ℂ) : ⁅c A, c B⁆ = c ⁅A, B⁆ := by
    rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
  have hsq (A : Matrix ι' ι' ℂ) (hA : A * A = (1/4 : ℝ) • (1 : Matrix ι' ι' ℂ)) :
      c A * c A = (1/4 : ℝ) • (1 : Matrix ι' ι' ℂ) := by
    rw [← map_mul, hA, ← Complex.coe_smul, map_smul, map_one, Complex.coe_smul]
  let s := sq_sites (Λ := V[n + 1])
  let E := hH.eigenvalues
  let Zs := ∑ j, Real.exp (-β * E j)
  have hZs : 0 < Zs := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hDiag : c H = diagonal (fun i => (E i : ℂ)) :=
    (congrArg c hH.spectral_theorem).trans (StarAlgEquiv.symm_apply_apply _ _)
  have hEnergy : mwSquareSpinHamiltonian (fun j => c (sqSite j sqSx))
      (fun j => c (sqSite j sqSy)) (fun j => c (sqSite j sqSz)) b =
        diagonal (fun i => (E i : ℂ)) := by
    have h1 : mwSquareSpinHamiltonian (fun j => c (sqSite j sqSx))
        (fun j => c (sqSite j sqSy)) (fun j => c (sqSite j sqSz)) b = c H := by
      simp only [H, mwSquareSpinHamiltonian, map_add, map_sum, map_neg, map_mul, map_smul]
    rw [h1]
    exact hDiag
  have hSites : MWSpinSites (fun j : V[n + 1] => c (sqSite j sqSx))
      (fun j => c (sqSite j sqSy)) (fun j => c (sqSite j sqSz)) :=
    { herm := fun i => hc _ (s.herm i)
      xx := fun i j => by rw [hcLie, s.xx, map_zero]
      xy := fun i => by rw [hcLie, s.xy, map_smul]
      xz := fun i => by rw [hcLie, s.xz, map_smul]
      xy_off := fun i j hij => by rw [hcLie, s.xy_off i j hij, map_zero]
      xz_off := fun i j hij => by rw [hcLie, s.xz_off i j hij, map_zero] }
  have hGibbs : ∀ i j, Real.log ((Real.exp (-β * E i) / Zs) / (Real.exp (-β * E j) / Zs)) =
      β * (E j - E i) := by
    intro i j
    rw [div_div_div_cancel_right₀ hZs.ne', ← Real.exp_sub, Real.log_exp]
    ring
  have hfX : (mwPinnedSpinX : V[n + 1] → Matrix ι' ι' ℂ) = fun j => sqSite j sqSx :=
    funext pinned_x
  have hfY : (mwPinnedSpinY : V[n + 1] → Matrix ι' ι' ℂ) = fun j => sqSite j sqSy :=
    funext pinned_y
  have hfZ : (mwPinnedSpinZ : V[n + 1] → Matrix ι' ι' ℂ) = fun j => sqSite j sqSz :=
    funext pinned_z
  refine ⟨⟨fun j => c (sqSite j sqSx), fun j => c (sqSite j sqSy),
    fun j => c (sqSite j sqSz), hSites,
    fun i => hc _ (by rw [sqSite_conjTranspose, sqSy_herm]),
    fun i => hc _ (by rw [sqSite_conjTranspose, sqSz_herm]),
    fun i => hsq _ (pin_site_spin_sq sqSy sqSy_sq i), fun i => hsq _ (pin_site_spin_sq sqSz sqSz_sq i),
    E, fun i => Real.exp (-β * E i) / Zs, fun i => div_pos (Real.exp_pos _) hZs,
    by rw [← Finset.sum_div, div_self hZs.ne'], hGibbs, hEnergy⟩, U, fun x => ?_, ?_⟩
  · exact ⟨(hcApply (sqSite x sqSx)).trans (by rw [pinned_x x]),
      (hcApply (sqSite x sqSy)).trans (by rw [pinned_y x]),
      (hcApply (sqSite x sqSz)).trans (by rw [pinned_z x])⟩
  · rw [hfX, hfY, hfZ]
    exact (hcApply H).symm.trans hDiag

end Coelestis.CriticalPhenomena
