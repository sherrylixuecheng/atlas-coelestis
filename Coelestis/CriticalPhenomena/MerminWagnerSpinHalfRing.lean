import CertifiedGaps.Transfer.PiTensor
import Coelestis.CriticalPhenomena.MerminWagnerSpinSum
import Coelestis.CriticalPhenomena.MerminWagnerOperatorModes

/-!
# CP-11 · Spin-half Heisenberg ring and the zero-field magnetization limit

Theory: the Mermin–Wagner theorem in dimension one, for the spin-½
ferromagnetic Heisenberg ring (catalogue id CP-11). This is the one-dimensional
companion of `MerminWagnerSpinHalfTorus`.

Setting: the ring ℤ/Lℤ (`ZMod L`, L ≥ 1). In a common energy basis ι the
site operators X, Y, Z obey the spin commutators of `MWSpinSites`, Y and Z are
Hermitian with Y² = Z² = ¼. The Hamiltonian is
H = −Σₓ (Xₓ Xₓ₊₁ + Yₓ Yₓ₊₁ + Zₓ Zₓ₊₁) − b Σₓ Zₓ and is diagonal with
energies E. The weights p are the normalized Gibbs weights at inverse
temperature β, recorded through log(pᵢ/pⱼ) = β(Eⱼ − Eᵢ). The magnetization per
site is m = ⟨Σₓ Zₓ⟩ / L.

What this module proves:
* `mw_ring_spin_half_finite`: for β > 0, b > 0 and any cut-off N < L,
  m² · q Σₙ₌₁ᴺ (b + 2(1 − cos qn))⁻¹ ≤ βπ/2 with q = 2π/L. The bound is
  uniform in L.
* `mw_ring_spin_half_fixed_field`: if, at a fixed field 0 < b ≤ 1, the
  magnetizations of rings of size n + 1 converge to M, then M² ≤ 2βπ√b.
* `mw_ring_spin_half_zero_field`: if, at every positive field, the ring
  magnetization has a thermodynamic limit M(b), then M(b) → 0 as b → 0⁺.
* `mw_ring_spin_half_eventually`: at a fixed field 0 < b ≤ 1, every
  sufficiently large ring has m² ≤ 2βπ√b, so the magnetizations are eventually
  bounded and their limit superior is a genuine one.
* `mw_ring_spin_half_zero_field_limsup` (headline): for every family of rings,
  limsup_{n→∞} |m(n, b)| → 0 as b → 0⁺. No thermodynamic limit is assumed; it
  implies `mw_ring_spin_half_zero_field`, since |M(b)| equals the limit
  superior whenever the limit M(b) exists.

Assumptions: spin ½ (through Y² = Z² = ¼); β > 0; a strictly positive Gibbs
state in an energy basis. Only `mw_ring_spin_half_fixed_field` and
`mw_ring_spin_half_zero_field` take the existence of the fixed-field
thermodynamic limit as an input (hypothesis `hM`).

Proof sketch: port of `mw_square_spin_half_finite`. Positivity of Hermitian
squares bounds the exchange products and the field term, so the double
commutator of the Fourier mode Cₖ = Σₓ e^{ikx} Xₓ is at most L(b + 2(1 − cos k)).
The Bogoliubov inequality (`mw_gibbs_mode`) with the order commutator
⟨[Cₖ, Aₖ]⟩ = i⟨Σ Z⟩ bounds each mode, and character orthogonality on ZMod L
bounds the total transverse intensity by L²/2. The one-dimensional mesh
estimate `merminWagner_line_fixed_field_order` then gives m² ≤ 2βπ√b
uniformly in fine meshes, which passes to the limit and to b → 0. The same
estimate holds for all large rings, so the limit superior of |m| lies between 0
and √(2βπ√b), which tends to zero with b.

Not covered: general spin S (the catalogue entry's reading); the existence of
the thermodynamic limit itself; anisotropic or long-range couplings.
-/

set_option autoImplicit false
open Matrix Filter Topology
open scoped Matrix ComplexConjugate

namespace Coelestis.CriticalPhenomena

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def mwRingRealAverage (p : ι → ℝ) : Matrix ι ι ℂ →ₗ[ℝ] ℝ where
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
private theorem mw_ring_average_real_smul (p : ι → ℝ) (t : ℝ) (A : Matrix ι ι ℂ) :
    mwRingRealAverage p ((t : ℂ) • A) = t * mwRingRealAverage p A := by
  change mwRingRealAverage p (t • A) = t • mwRingRealAverage p A
  exact map_smul _ _ _

private theorem mw_ring_average_one (p : ι → ℝ) (hp : ∑ i, p i = 1) :
    mwRingRealAverage p 1 = 1 := by
  simpa [mwRingRealAverage, mwAverage, Complex.real_smul, Complex.re_sum] using hp

omit [DecidableEq ι] in
private theorem mw_ring_average_adjoint (p : ι → ℝ) (A : Matrix ι ι ℂ) :
    mwRingRealAverage p Aᴴ = mwRingRealAverage p A := by
  simp only [mwRingRealAverage, LinearMap.coe_mk, AddHom.coe_mk, mwAverage, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_ofReal_mul, Complex.conj_re]

omit [DecidableEq ι] in
private theorem mw_ring_intensity_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A : Matrix ι ι ℂ) : 0 ≤ mwRingRealAverage p (Aᴴ * A + A * Aᴴ) := by
  change 0 ≤ (mwAverage p (Aᴴ * A + A * Aᴴ)).re
  rw [mw_anticommutator]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (hp i) (hp j)) (sq_nonneg _)

private theorem mw_ring_average_square_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A : Matrix ι ι ℂ) (hA : Aᴴ = A) : 0 ≤ mwRingRealAverage p (A * A) := by
  have h := mw_ring_intensity_nonneg p hp A
  rw [hA, map_add] at h
  linarith only [h]

private theorem mw_ring_product_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (A B : Matrix ι ι ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B)
    (hAA : A * A = (1/4 : ℝ) • (1 : Matrix ι ι ℂ))
    (hBB : B * B = (1/4 : ℝ) • (1 : Matrix ι ι ℂ)) :
    mwRingRealAverage p (A * B) ≤ 1/4 := by
  have hAB : mwRingRealAverage p (B * A) = mwRingRealAverage p (A * B) := by
    simpa [Matrix.conjTranspose_mul, hA, hB] using mw_ring_average_adjoint p (A * B)
  have h := mw_ring_average_square_nonneg p hp (A - B)
    (by rw [Matrix.conjTranspose_sub, hA, hB])
  rw [sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, hAA, hBB,
    map_smul, mw_ring_average_one p hs, smul_eq_mul, mul_one, hAB] at h
  linarith only [h]

private theorem mw_ring_field_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (A : Matrix ι ι ℂ) (hA : Aᴴ = A)
    (hAA : A * A = (1/4 : ℝ) • (1 : Matrix ι ι ℂ)) :
    mwRingRealAverage p A ≤ 1/2 := by
  let B : Matrix ι ι ℂ := (1/2 : ℝ) • 1
  have hB : Bᴴ = B := by
    simp [B, Matrix.conjTranspose_smul]
  have hBB : B * B = (1/4 : ℝ) • (1 : Matrix ι ι ℂ) := by
    norm_num [B, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hAB : A * B = (1/2 : ℝ) • A := by simp [B]
  have h := mw_ring_product_bound p hp hs A B hA hB hAA hBB
  rw [hAB, map_smul, smul_eq_mul] at h
  linarith only [h]

/-- Unnormalized additive characters of the ring ZMod L. -/
noncomputable def mwRingCharacter {L : ℕ} [NeZero L] (k x : ZMod L) : ℂ :=
  ZMod.stdAddChar (k * x)

theorem mw_ring_character_norm {L : ℕ} [NeZero L] (k x : ZMod L) :
    ‖mwRingCharacter k x‖ = 1 := by
  rw [mwRingCharacter, ZMod.stdAddChar_apply, Circle.norm_coe]

private theorem mw_ring_zmod_conj {L : ℕ} [NeZero L] (a : ZMod L) :
    conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

/-- Orthogonality of the ring characters, with diagonal weight L. -/
theorem mw_ring_character_orthogonal {L : ℕ} [NeZero L] (x y : ZMod L) :
    ∑ k, conj (mwRingCharacter k x) * mwRingCharacter k y =
      if x = y then ((L : ℝ) : ℂ) else 0 := by
  have h (k : ZMod L) :
      conj (mwRingCharacter k x) * mwRingCharacter k y = ZMod.stdAddChar (k * (y - x)) := by
    rw [mwRingCharacter, mw_ring_zmod_conj, mwRingCharacter, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [h, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar L), ZMod.card, sub_eq_zero]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · simp [hxy, hxy.symm]

/-- Along a ring bond the squared mode difference is 2(1 − cos(2πn/L)). -/
theorem mw_ring_shift_weight {L : ℕ} [NeZero L] (k x : ZMod L) (n : ℤ)
    (hn : k = n) :
    ‖mwRingCharacter k x - mwRingCharacter k (x + 1)‖ ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * n / L)) := by
  have hShift :
      mwRingCharacter k (x + 1) = mwRingCharacter k x * ZMod.stdAddChar (n : ZMod L) := by
    simp only [mwRingCharacter]
    rw [show k * (x + 1) = k * x + (n : ZMod L) by rw [← hn]; ring, AddChar.map_add_eq_mul]
  let θ : ℝ := 2 * Real.pi * n / L
  have hphase : ZMod.stdAddChar (n : ZMod L) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [ZMod.stdAddChar_coe]
    congr 1
    dsimp [θ]
    push_cast
    ring
  rw [hShift, hphase, ← mul_one_sub, norm_mul, mw_ring_character_norm, one_mul, norm_sub_rev,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
  have hcos := Real.cos_two_mul_eq_one_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hcos
  nlinarith only [hcos]

/-- Ferromagnetic Heisenberg ring in a longitudinal field b. -/
noncomputable def mwRingSpinHamiltonian {L : ℕ} [NeZero L]
    (X Y Z : ZMod L → Matrix ι ι ℂ) (b : ℝ) : Matrix ι ι ℂ :=
  (∑ v, -(X v * X (v + 1) + Y v * Y (v + 1) + Z v * Z (v + 1))) +
  ∑ v, (b : ℂ) • (-Z v)

/-- Spin-half ring identities and a normalized Gibbs state in an energy basis. -/
structure MWRingSpinHalf (L : ℕ) [NeZero L] (β b : ℝ) (ι : Type*)
    [Fintype ι] [DecidableEq ι] where
  X : ZMod L → Matrix ι ι ℂ
  Y : ZMod L → Matrix ι ι ℂ
  Z : ZMod L → Matrix ι ι ℂ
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
  energy : mwRingSpinHamiltonian X Y Z b = diagonal (fun i => (E i : ℂ))

/-- Magnetization per site of the ring. -/
noncomputable def mwRingMagnetization {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWRingSpinHalf L β b ι) : ℝ :=
  (mwAverage S.p (∑ i, S.Z i)).re / (L : ℝ)

private theorem mw_ring_bond_bound {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWRingSpinHalf L β b ι) (x y : ZMod L) :
    mwRingRealAverage S.p (S.Y x * S.Y y + S.Z x * S.Z y) ≤ 1/2 := by
  have hy := mw_ring_product_bound S.p (fun i => (S.p_pos i).le) S.p_total _ _
    (S.hermY x) (S.hermY y) (S.squareY x) (S.squareY y)
  have hz := mw_ring_product_bound S.p (fun i => (S.p_pos i).le) S.p_total _ _
    (S.hermZ x) (S.hermZ y) (S.squareZ x) (S.squareZ y)
  rw [map_add]
  linarith only [hy, hz]

private theorem mw_ring_double_bound {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWRingSpinHalf L β b ι) (hb : 0 ≤ b) (n : ℕ) :
    let u := mwRingCharacter (L := L) (n : ZMod L)
    let C := mwSpinMode u S.X
    mwRingRealAverage S.p ⁅C, ⁅diagonal (fun i => (S.E i : ℂ)), Cᴴ⁆⁆ ≤
      (L : ℝ) * (b + 2 * (1 - Real.cos ((2*Real.pi / L)*n))) := by
  let k : ZMod L := n
  let u := mwRingCharacter k
  let C := mwSpinMode u S.X
  have hNorm (x : ZMod L) : ‖u x‖ = 1 := mw_ring_character_norm k x
  let w (m : ℕ) := 2 * (1 - Real.cos ((2*Real.pi / L)*m))
  have hAngle (m : ℕ) : 2 * Real.pi * (m : ℝ) / L = (2 * Real.pi / L) * m :=
    (div_mul_eq_mul_div₀ ..).symm
  have hweight (x : ZMod L) : ‖u x - u (x+1)‖^2 = w n := by
    simpa only [u, w, Int.cast_natCast, hAngle n] using
      mw_ring_shift_weight k x (n : ℤ) (by simp [k])
  have hw (m : ℕ) : 0 ≤ w m := by unfold w; linarith [Real.cos_le_one ((2*Real.pi / L)*m)]
  have hb1 (x : ZMod L) := mw_ring_bond_bound S x (x+1)
  simp only [map_add] at hb1
  have hz (x : ZMod L) := mw_ring_field_bound S.p (fun i => (S.p_pos i).le) S.p_total
    (S.Z x) (S.hermZ x) (S.squareZ x)
  change mwRingRealAverage S.p ⁅C, ⁅diagonal (fun i => (S.E i : ℂ)), Cᴴ⁆⁆ ≤
    (L : ℝ) * (b + w n)
  rw [← S.energy]
  have hExchange := mw_exchange_sum (id : ZMod L → ZMod L) (fun x : ZMod L => x + 1)
    (fun _ => 1) b S.sites u
  simp only [id_eq, Complex.ofReal_one, one_smul] at hExchange
  unfold C mwRingSpinHamiltonian
  rw [hExchange]
  simp only [map_add, map_sum, hweight, hNorm, one_pow, Complex.ofReal_one, one_smul,
    mw_ring_average_real_smul]
  calc
    _ ≤ (∑ _ : ZMod L, w n * (1/2)) + ∑ _ : ZMod L, b * (1/2) := by
      exact add_le_add
        (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb1 x) (hw n))
        (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hz x) hb)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have h : 0 ≤ (L : ℝ) * (b + w n) :=
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg hb (hw n))
      calc
        _ = (L : ℝ) * (b + w n) / 2 := by ring
        _ ≤ _ := by linarith only [h]

private theorem mw_ring_mode_sum {L : ℕ} [NeZero L] (N : ℕ) (hNL : N < L)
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

/-- The actual ring modes give a squared-magnetization bound uniform in the ring size. -/
theorem mw_ring_spin_half_finite {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWRingSpinHalf L β b ι) (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L) :
    let q := 2 * Real.pi / L
    (mwRingMagnetization S)^2 * merminWagnerLineResolvent N q b ≤ β * Real.pi / 2 := by
  let q := 2 * Real.pi / L
  let P := (L : ℝ)
  let m := (mwAverage S.p (∑ i, S.Z i)).re
  let A (k : ZMod L) := mwSpinMode (fun i => conj (mwRingCharacter k i)) S.Y
  let C (k : ZMod L) := mwSpinMode (mwRingCharacter k) S.X
  let f (k : ZMod L) := mwRingRealAverage S.p ((A k)ᴴ * A k + A k * (A k)ᴴ)
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hP : 0 < P := hL
  have hq : 0 < q := by dsimp [q]; positivity
  have hf (k : ZMod L) : 0 ≤ f k := mw_ring_intensity_nonneg S.p (fun i => (S.p_pos i).le) _
  have hAdj (k : ZMod L) : A k = (mwSpinMode (mwRingCharacter k) S.Y)ᴴ := by
    simp only [A, mwSpinMode, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      S.hermY, Complex.star_def]
  have hBudget : ∑ k, f k = P^2 / 2 := by
    have hh := mw_intensity_budget S.p mwRingCharacter (L : ℝ)
      mw_ring_character_orthogonal S.Y S.hermY
    change (∑ k, (mwAverage S.p ((mwSpinMode (mwRingCharacter k) S.Y)ᴴ *
        mwSpinMode (mwRingCharacter k) S.Y + mwSpinMode (mwRingCharacter k) S.Y *
        (mwSpinMode (mwRingCharacter k) S.Y)ᴴ)).re) =
      2 * P * ∑ i, mwRingRealAverage S.p (S.Y i * S.Y i) at hh
    unfold f
    simp only [hAdj, Matrix.conjTranspose_conjTranspose]
    change (∑ k, (mwAverage S.p (mwSpinMode (mwRingCharacter k) S.Y *
        (mwSpinMode (mwRingCharacter k) S.Y)ᴴ + (mwSpinMode (mwRingCharacter k) S.Y)ᴴ *
        mwSpinMode (mwRingCharacter k) S.Y)).re) = _
    have hSwap (k : ZMod L) : mwSpinMode (mwRingCharacter k) S.Y *
        (mwSpinMode (mwRingCharacter k) S.Y)ᴴ + (mwSpinMode (mwRingCharacter k) S.Y)ᴴ *
        mwSpinMode (mwRingCharacter k) S.Y =
        (mwSpinMode (mwRingCharacter k) S.Y)ᴴ * mwSpinMode (mwRingCharacter k) S.Y +
        mwSpinMode (mwRingCharacter k) S.Y * (mwSpinMode (mwRingCharacter k) S.Y)ᴴ :=
      add_comm _ _
    simp only [hSwap]
    rw [hh]
    simp only [S.squareY, map_smul, mw_ring_average_one S.p S.p_total, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, P]
    ring
  have hComm (k : ZMod L) : |m| ≤ ‖mwAverage S.p ⁅C k, A k⁆‖ := by
    have hI (D : Matrix ι ι ℂ) :
        mwAverage S.p (Complex.I • D) = Complex.I * mwAverage S.p D := by
      unfold mwAverage
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    dsimp only [C, A]
    rw [mw_order_commutator S.sites _ (mw_ring_character_norm k), hI, norm_mul,
      Complex.norm_I, one_mul]
    exact Complex.abs_re_le_norm _
  let d (n : ℕ) := b + 2 * (1 - Real.cos (q*n))
  have hpt (n : ℕ) : (m/P)^2 * (d n)⁻¹ ≤ β/2 * (f n / P) := by
    have hd : 0 < d n := by
      dsimp [d]
      linarith [Real.cos_le_one (q*n)]
    have hp := mw_gibbs_mode S.p S.E β S.p_pos hβ S.gibbs (A n) (C n)
      m (P * d n) (mul_pos hP hd) (hComm _) (mw_ring_double_bound S hb.le n)
    apply (mul_le_mul_iff_of_pos_right hP).mp
    calc
      _ = m^2 * (P * d n)⁻¹ := by field_simp [hP.ne', hd.ne']
      _ ≤ β/2 * f n := hp
      _ = _ := by field_simp [hP.ne']
  have hs : (m/P)^2 * ∑ n ∈ Finset.Icc 1 N, (d n)⁻¹ ≤
      β/2 * ((∑ n ∈ Finset.Icc 1 N, f n) / P) := by
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => hpt n
  change (m/P)^2 * (q * ∑ n ∈ Finset.Icc 1 N, (d n)⁻¹) ≤ β * Real.pi / 2
  rw [mul_left_comm ((m/P)^2)]
  calc
    _ ≤ q * (β/2 * ((∑ k, f k) / P)) := by
      refine mul_le_mul_of_nonneg_left (hs.trans ?_) hq.le
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mw_ring_mode_sum N hNL f hf) hP.le) (half_pos hβ).le
    _ = _ := by rw [hBudget]; dsimp [q, P]; field_simp [hL.ne']

/-- At a fixed field 0 < b ≤ 1, any thermodynamic limit of the ring
magnetization obeys M² ≤ 2βπ√b. The ring of index n has n + 1 sites, and the
energy-basis type may depend on n. -/
theorem mw_ring_spin_half_fixed_field (β b : ℝ) (hβ : 0 < β) (hb : 0 < b) (hb1 : b ≤ 1)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n, MWRingSpinHalf (n + 1) β b (ιN n)) (M : ℝ)
    (hM : Tendsto (fun n => mwRingMagnetization (S n)) atTop (𝓝 M)) :
    M ^ 2 ≤ 2 * β * Real.pi * Real.sqrt b := by
  let q (n : ℕ) := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
  have hq : Tendsto q atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp (tendsto_add_atTop_nat 1)
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hs1 : Real.sqrt b ≤ 1 := Real.sqrt_le_one.mpr hb1
  have hfine : ∀ᶠ n in atTop, q n ≤ Real.sqrt b / 2 :=
    hq.eventually (eventually_le_nhds (by positivity))
  apply le_of_tendsto (hM.pow 2)
  filter_upwards [hfine, eventually_ge_atTop (1 : ℕ)] with n hf hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hcut : 1 ≤ q n * n := by
    dsimp [q]
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ hden).mpr
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ 2 * Real.pi - 2 by linarith [Real.pi_gt_three])
      (show 0 ≤ (n : ℝ) - 1 by linarith), Real.pi_gt_three]
  have h := merminWagner_line_fixed_field_order n (q n) b (mwRingMagnetization (S n))
    (β * Real.pi / 2) (div_pos (by positivity) hden) hb hf (hs1.trans hcut)
    (mw_ring_spin_half_finite (S n) hβ hb n (Nat.lt_succ_self n))
  calc
    _ ≤ 4 * (β * Real.pi / 2) * Real.sqrt b := h
    _ = _ := by ring

/-- Mermin–Wagner for the spin-half Heisenberg ring: the thermodynamic size
tends to infinity at each field before the field is sent to zero, and the
spontaneous magnetization vanishes. Existence of the fixed-field limit is an
input. -/
theorem mw_ring_spin_half_zero_field (β : ℝ) (hβ : 0 < β)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n (b : ℝ), MWRingSpinHalf (n + 1) β b (ιN n))
    (M : ℝ → ℝ)
    (hM : ∀ b > 0, Tendsto (fun n => mwRingMagnetization (S n b)) atTop (𝓝 (M b))) :
    Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous fun b : ℝ => Real.sqrt (2 * β * Real.pi * Real.sqrt b) :=
    Real.continuous_sqrt.comp (continuous_const.mul Real.continuous_sqrt)
  have hup : Tendsto (fun b : ℝ => Real.sqrt (2 * β * Real.pi * Real.sqrt b))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  refine squeeze_zero_norm' ?_ hup
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with b hb
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (mw_ring_spin_half_fixed_field β b hβ hb.1 hb.2.le ιN
    (fun n => S n b) (M b) (hM b hb.1))

open CertifiedGaps

/-! ### Spin-½ matrices and their embedding on the ring -/

private noncomputable def sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1/2; 1/2, 0]
private noncomputable def sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I/2; Complex.I/2, 0]
private noncomputable def sz : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, 0; 0, -1/2]

private theorem sx_herm : sxᴴ = sx := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sx, conjTranspose_apply]

private theorem sy_herm : syᴴ = sy := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sy, conjTranspose_apply, Complex.conj_I]

private theorem sz_herm : szᴴ = sz := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sz, conjTranspose_apply]

private theorem sy_sq : sy * sy = ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sy, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem sz_sq : sz * sz = ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem sxy : sx * sy - sy * sx = Complex.I • sz := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sx, sy, sz] <;> ring

private theorem sxz : sx * sz - sz * sx = (-Complex.I) • sy := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sx, sy, sz] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring

section Ring

variable {L : ℕ} [NeZero L]

/-- The operator `A` on site `j` of the ring, the identity elsewhere. -/
private noncomputable def ringSite (j : ZMod L) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ZMod L → Fin 2) (ZMod L → Fin 2) ℂ :=
  piTensor fun i => if i = j then A else 1

private theorem ringSite_apply (j : ZMod L) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (σ τ : ZMod L → Fin 2) :
    ringSite j A σ τ =
      A (σ j) (τ j) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ i) (τ i) := by
  rw [ringSite, piTensor_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ite_eq_left_of_eq_true _ _ (eq_self j)]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hi))]

private theorem ringSite_sub (j : ZMod L) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ringSite j (A - B) = ringSite j A - ringSite j B := by
  ext σ τ
  simp only [ringSite_apply, Matrix.sub_apply, sub_mul]

private theorem ringSite_smul (j : ZMod L) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ringSite j (c • A) = c • ringSite j A := by
  ext σ τ
  simp only [ringSite_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

private theorem ringSite_one (j : ZMod L) :
    ringSite j (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [ringSite]
  simp only [ite_self]
  exact piTensor_one

private theorem ringSite_mul_same (j : ZMod L) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ringSite j A * ringSite j B = ringSite j (A * B) := by
  rw [ringSite, ringSite, ringSite, piTensor_mul]
  congr 1
  funext i
  split_ifs <;> simp

private theorem ringSite_comm {i j : ZMod L} (hij : i ≠ j) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ringSite i A * ringSite j B = ringSite j B * ringSite i A := by
  rw [ringSite, ringSite, piTensor_mul, piTensor_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk
    simp [hij]
  · by_cases hk' : k = j
    · subst hk'
      simp [hk]
    · simp [hk, hk']

private theorem ringSite_comm_self (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : ZMod L) :
    ringSite i A * ringSite j A = ringSite j A * ringSite i A := by
  by_cases hij : i = j
  · rw [hij]
  · exact ringSite_comm hij A A

private theorem ringSite_conjTranspose (j : ZMod L) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (ringSite j A)ᴴ = ringSite j Aᴴ := by
  ext σ τ
  simp only [ringSite, piTensor_apply, conjTranspose_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · rw [← conjTranspose_apply, conjTranspose_one]

private theorem ringSite_lie (i j : ZMod L) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ⁅ringSite i A, ringSite j B⁆ =
      if i = j then ringSite j (A * B - B * A) else 0 := by
  rw [Ring.lie_def]
  split_ifs with hij
  · rw [hij, ringSite_mul_same, ringSite_mul_same, ringSite_sub]
  · rw [ringSite_comm hij, sub_self]

/-- Tensor-product spin-½ operators on the ring. -/
private noncomputable def ringX (j : ZMod L) := ringSite j sx
private noncomputable def ringY (j : ZMod L) := ringSite j sy
private noncomputable def ringZ (j : ZMod L) := ringSite j sz

private theorem ring_sites : MWSpinSites (ringX (L := L)) ringY ringZ where
  herm i := by rw [ringX, ringSite_conjTranspose, sx_herm]
  xx i j := by
    rw [ringX, ringX, ringSite_lie]
    split_ifs
    · rw [sub_self, ← sub_self (ringSite j (0 : Matrix (Fin 2) (Fin 2) ℂ)), ← ringSite_sub,
        sub_self]
    · rfl
  xy i := by rw [ringX, ringY, ringZ, ringSite_lie,
    ite_eq_left_of_eq_true _ _ (eq_self i), sxy, ringSite_smul]
  xz i := by rw [ringX, ringY, ringZ, ringSite_lie,
    ite_eq_left_of_eq_true _ _ (eq_self i), sxz, ringSite_smul]
  xy_off i j hij := by rw [ringX, ringY, ringSite_lie,
    ite_eq_right_of_eq_false _ _ (eq_false hij)]
  xz_off i j hij := by rw [ringX, ringZ, ringSite_lie,
    ite_eq_right_of_eq_false _ _ (eq_false hij)]

private theorem ring_hamiltonian_herm (b : ℝ) :
    (mwRingSpinHamiltonian (ringX (L := L)) ringY ringZ b).IsHermitian := by
  have hbond (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : Aᴴ = A) (v : ZMod L) :
      (ringSite v A * ringSite (v + 1) A)ᴴ = ringSite v A * ringSite (v + 1) A := by
    rw [conjTranspose_mul, ringSite_conjTranspose, ringSite_conjTranspose, hA,
      ringSite_comm_self]
  show (mwRingSpinHamiltonian ringX ringY ringZ b)ᴴ = mwRingSpinHamiltonian ringX ringY ringZ b
  rw [mwRingSpinHamiltonian, conjTranspose_add, conjTranspose_sum, conjTranspose_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [conjTranspose_neg, conjTranspose_add, conjTranspose_add]
    simp only [ringX, ringY, ringZ, hbond sx sx_herm, hbond sy sy_herm, hbond sz sz_herm]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [conjTranspose_smul, conjTranspose_neg, ringZ, ringSite_conjTranspose, sz_herm,
      Complex.star_def, Complex.conj_ofReal]

end Ring

/-- The genuine spin-½ Heisenberg ring of n + 1 sites in an eigenbasis of its
Hamiltonian, with normalized Gibbs weights: non-vacuity of `MWRingSpinHalf`. -/
theorem ring_spin_half_exists (n : ℕ) (β b : ℝ) :
    Nonempty (MWRingSpinHalf (n + 1) β b (ZMod (n + 1) → Fin 2)) := by
  let H := mwRingSpinHamiltonian (ringX (L := n + 1)) ringY ringZ b
  have hH : H.IsHermitian := ring_hamiltonian_herm b
  let c := (Unitary.conjStarAlgAut ℂ (Matrix (ZMod (n + 1) → Fin 2) (ZMod (n + 1) → Fin 2) ℂ)
    hH.eigenvectorUnitary).symm
  have hc (A : Matrix (ZMod (n + 1) → Fin 2) (ZMod (n + 1) → Fin 2) ℂ) (hA : Aᴴ = A) :
      (c A)ᴴ = c A := by
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, hA]
  have hcLie (A B : Matrix (ZMod (n + 1) → Fin 2) (ZMod (n + 1) → Fin 2) ℂ) :
      ⁅c A, c B⁆ = c ⁅A, B⁆ := by
    rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
  have hsq (A : Matrix (ZMod (n + 1) → Fin 2) (ZMod (n + 1) → Fin 2) ℂ)
      (hA : A * A = (1/4 : ℝ) • (1 : Matrix _ _ ℂ)) :
      c A * c A = (1/4 : ℝ) • (1 : Matrix _ _ ℂ) := by
    rw [← map_mul, hA, ← Complex.coe_smul, map_smul, map_one, Complex.coe_smul]
  have hSq (s : Matrix (Fin 2) (Fin 2) ℂ)
      (hs : s * s = ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (j : ZMod (n + 1)) :
      ringSite j s * ringSite j s = (1/4 : ℝ) • (1 : Matrix _ _ ℂ) := by
    rw [ringSite_mul_same, hs, ringSite_smul, ringSite_one, Complex.coe_smul]
  let s := ring_sites (L := n + 1)
  let E := hH.eigenvalues
  let Zs := ∑ j, Real.exp (-β * E j)
  have hZs : 0 < Zs := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hEnergy : mwRingSpinHamiltonian (fun j => c (ringX j)) (fun j => c (ringY j))
      (fun j => c (ringZ j)) b = diagonal (fun i => (E i : ℂ)) := by
    have h1 : mwRingSpinHamiltonian (fun j => c (ringX j)) (fun j => c (ringY j))
        (fun j => c (ringZ j)) b = c H := by
      simp only [H, mwRingSpinHamiltonian, map_add, map_sum, map_neg, map_mul, map_smul]
    rw [h1]
    exact (congrArg c hH.spectral_theorem).trans (StarAlgEquiv.symm_apply_apply _ _)
  refine ⟨⟨fun j => c (ringX j), fun j => c (ringY j), fun j => c (ringZ j), ?_,
    fun i => hc _ (by rw [ringY, ringSite_conjTranspose, sy_herm]),
    fun i => hc _ (by rw [ringZ, ringSite_conjTranspose, sz_herm]),
    fun i => hsq _ (hSq sy sy_sq i), fun i => hsq _ (hSq sz sz_sq i),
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

/-! ### Zero-field magnetization without an assumed volume limit (CP-65.8, CP-65.9) -/

/-- An eventual bound pins the limit superior of absolute values between 0 and the bound. -/
private lemma mw_ring_limsup_abs_le {u : ℕ → ℝ} {G : ℝ} (h : ∀ᶠ n in atTop, |u n| ≤ G) :
    0 ≤ limsup (fun n => |u n|) atTop ∧ limsup (fun n => |u n|) atTop ≤ G :=
  ⟨le_limsup_of_frequently_le (Frequently.of_forall fun n => abs_nonneg (u n))
      (isBoundedUnder_of_eventually_le h),
    limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n => abs_nonneg (u n)) h⟩

/-- At a fixed field 0 < b ≤ 1, every sufficiently large spin-half ring obeys
m² ≤ 2βπ√b. The ring of index n has n + 1 sites. No volume limit is assumed. -/
theorem mw_ring_spin_half_eventually (β b : ℝ) (hβ : 0 < β) (hb : 0 < b) (hb1 : b ≤ 1)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n, MWRingSpinHalf (n + 1) β b (ιN n)) :
    ∀ᶠ n in atTop, (mwRingMagnetization (S n)) ^ 2 ≤ 2 * β * Real.pi * Real.sqrt b := by
  let q (n : ℕ) := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
  have hq : Tendsto q atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp (tendsto_add_atTop_nat 1)
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hs1 : Real.sqrt b ≤ 1 := Real.sqrt_le_one.mpr hb1
  have hfine : ∀ᶠ n in atTop, q n ≤ Real.sqrt b / 2 :=
    hq.eventually (eventually_le_nhds (by positivity))
  filter_upwards [hfine, eventually_ge_atTop (1 : ℕ)] with n hf hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hcut : 1 ≤ q n * n := by
    dsimp [q]
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ hden).mpr
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ 2 * Real.pi - 2 by linarith [Real.pi_gt_three])
      (show 0 ≤ (n : ℝ) - 1 by linarith), Real.pi_gt_three]
  have h := merminWagner_line_fixed_field_order n (q n) b (mwRingMagnetization (S n))
    (β * Real.pi / 2) (div_pos (by positivity) hden) hb hf (hs1.trans hcut)
    (mw_ring_spin_half_finite (S n) hβ hb n (Nat.lt_succ_self n))
  calc
    _ ≤ 4 * (β * Real.pi / 2) * Real.sqrt b := h
    _ = _ := by ring

/-- Mermin–Wagner for the spin-half Heisenberg ring without an assumed
thermodynamic limit: the limit superior over ring sizes of the absolute
magnetization tends to zero as the field b → 0⁺. -/
theorem mw_ring_spin_half_zero_field_limsup (β : ℝ) (hβ : 0 < β)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n (b : ℝ), MWRingSpinHalf (n + 1) β b (ιN n)) :
    Tendsto (fun b => limsup (fun n => |mwRingMagnetization (S n b)|) atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous fun b : ℝ => Real.sqrt (2 * β * Real.pi * Real.sqrt b) :=
    Real.continuous_sqrt.comp (continuous_const.mul Real.continuous_sqrt)
  have hup : Tendsto (fun b : ℝ => Real.sqrt (2 * β * Real.pi * Real.sqrt b))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  have hbd : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 ≤ limsup (fun n => |mwRingMagnetization (S n b)|) atTop ∧
      limsup (fun n => |mwRingMagnetization (S n b)|) atTop ≤
        Real.sqrt (2 * β * Real.pi * Real.sqrt b) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with b hb
    exact mw_ring_limsup_abs_le ((mw_ring_spin_half_eventually β b hβ hb.1 hb.2.le ιN
      (fun n => S n b)).mono fun n hn => Real.abs_le_sqrt hn)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)

end Coelestis.CriticalPhenomena
