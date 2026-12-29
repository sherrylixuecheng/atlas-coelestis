import Coelestis.CriticalPhenomena.MerminWagnerBoundaryResponseParent
import Mathlib.Analysis.Matrix.Order

/-!
# CP-11 · Deleting the periodic seams gives open boundaries

The operator norm of an isotropic spin bond is bounded independently of
the volume. On a ring only a bounded number of bonds per displacement wrap;
on a square the wrapped bonds are bounded by the two seam lengths.
The explicit Hermitian cut correction cancels exactly these exchange terms.
-/

set_option autoImplicit false
open Filter Set Matrix CertifiedGaps
open scoped BigOperators Topology Matrix.Norms.L2Operator MatrixOrder

namespace Coelestis.CriticalPhenomena

/-- The isotropic spin bond without its exchange coefficient. -/
noncomputable def mwOpenBoundaryBond {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (x y : V) : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  mwHigherSpinSite x (mwHigherSpinX q) * mwHigherSpinSite y (mwHigherSpinX q) +
  mwHigherSpinSite x (mwHigherSpinY q) * mwHigherSpinSite y (mwHigherSpinY q) +
  mwHigherSpinSite x (mwHigherSpinZ q) * mwHigherSpinSite y (mwHigherSpinZ q)

/-- Cancel the periodic exchange terms listed by their source and displacement. -/
noncomputable def mwCutBondBoundary {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (cut : D → Finset V) :
    Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  ∑ a, ∑ x ∈ cut a, (J a : ℂ) • mwOpenBoundaryBond q x (shift x a)

/-- Sources whose displaced integer representative exits the open interval. -/
def mwOpenRingCut (L : ℕ) [NeZero L] (r : ℤ) : Finset (ZMod L) :=
  Finset.univ.filter (fun x => ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (L : ℤ)))

/-- Sources whose displacement exits the open square in either coordinate. -/
def mwOpenSquareCut (L : ℕ) [NeZero L] (r : ℤ × ℤ) : Finset (ZMod L × ZMod L) :=
  ((mwOpenRingCut L r.1).product Finset.univ) ∪ (Finset.univ.product (mwOpenRingCut L r.2))


private theorem mw_open_same_spin_comm {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) (i j : V) :
    mwHigherSpinSite i A * mwHigherSpinSite j A = mwHigherSpinSite j A * mwHigherSpinSite i A := by
  by_cases hij : i = j
  · rw [hij]
  rw [mwHigherSpinSite, mwHigherSpinSite, piTensor_mul, piTensor_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · subst k
    simp [hij]
  · by_cases hkj : k = j
    · subst k
      simp [hk]
    · simp [hk, hkj]

private theorem mw_open_bond_hermitian {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (i j : V) : (mwOpenBoundaryBond q i j).IsHermitian := by
  obtain ⟨hS, hY, hZ, _⟩ := mw_higher_spin_tensor_sites (V := V) q
  have hX := hS.herm
  unfold Matrix.IsHermitian mwOpenBoundaryBond
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hX, hY, hZ]
  rw [mw_open_same_spin_comm _ j i, mw_open_same_spin_comm _ j i, mw_open_same_spin_comm _ j i]

private theorem mw_open_spin_square_norm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (X Y Z : Matrix ι ι ℂ) (hX : Xᴴ = X) (hY : Yᴴ = Y) (hZ : Zᴴ = Z)
    (C : ℝ) (hC : 0 ≤ C) (hs : X * X + Y * Y + Z * Z = (C : ℂ) • 1) :
    ‖X‖ * ‖X‖ ≤ C := by
  have posX : 0 ≤ X * X := by
    simpa only [Matrix.star_eq_conjTranspose, hX] using (star_mul_self_nonneg X)
  have posY : 0 ≤ Y * Y := by
    simpa only [Matrix.star_eq_conjTranspose, hY] using (star_mul_self_nonneg Y)
  have posZ : 0 ≤ Z * Z := by
    simpa only [Matrix.star_eq_conjTranspose, hZ] using (star_mul_self_nonneg Z)
  have hle : X * X ≤ (C : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [← hs, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg posY posZ)
  have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle posX
  rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] at hnorm
  have he : ‖X * X‖ = ‖X‖ * ‖X‖ := by
    simpa only [hX] using Matrix.l2_opNorm_conjTranspose_mul_self X
  exact he.symm.le.trans hnorm

private theorem mw_open_bond_norm {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : ℕ) (i j : V) : ‖mwOpenBoundaryBond q i j‖ ≤ 3 * mwHigherSpinCasimir q := by
  let X := fun x : V => mwHigherSpinSite x (mwHigherSpinX q)
  let Y := fun x : V => mwHigherSpinSite x (mwHigherSpinY q)
  let Z := fun x : V => mwHigherSpinSite x (mwHigherSpinZ q)
  let C := mwHigherSpinCasimir q
  obtain ⟨hS, hY, hZ, hSum⟩ := mw_higher_spin_tensor_sites (V := V) q
  have hX := hS.herm
  have hC : 0 ≤ C := by dsimp [C, mwHigherSpinCasimir]; positivity
  have hxx (x : V) : ‖X x‖ * ‖X x‖ ≤ C :=
    mw_open_spin_square_norm (X x) (Y x) (Z x) (hX x) (hY x) (hZ x) C hC (hSum x)
  have hyy (x : V) : ‖Y x‖ * ‖Y x‖ ≤ C :=
    mw_open_spin_square_norm (Y x) (X x) (Z x) (hY x) (hX x) (hZ x) C hC
      (by rw [add_comm (Y x * Y x)]; exact hSum x)
  have hzz (x : V) : ‖Z x‖ * ‖Z x‖ ≤ C :=
    mw_open_spin_square_norm (Z x) (X x) (Y x) (hZ x) (hX x) (hY x) C hC
      (by
        calc
          _ = X x * X x + Y x * Y x + Z x * Z x := by abel
          _ = _ := hSum x)
  have hpair (A : V → Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ)
      (hA : ∀ x, ‖A x‖ * ‖A x‖ ≤ C) : ‖A i * A j‖ ≤ C :=
    (norm_mul_le _ _).trans (by nlinarith only [hA i, hA j, sq_nonneg (‖A i‖ - ‖A j‖)])
  change ‖X i * X j + Y i * Y j + Z i * Z j‖ ≤ 3 * C
  exact (norm_add_le _ _).trans (by
    linarith only [norm_add_le (X i * X j) (Y i * Y j), hpair X hxx, hpair Y hyy, hpair Z hzz])

private theorem mw_open_cut_norm {V D : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype D]
    (q : ℕ) (s : V → D → V) (J : D → ℝ) (cut : D → Finset V) :
    ‖mwCutBondBoundary q s J cut‖ ≤
      (3 * mwHigherSpinCasimir q) * ∑ a, |J a| * ((cut a).card : ℝ) := by
  unfold mwCutBondBoundary
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ cut a, |J a| * (3 * mwHigherSpinCasimir q) := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (mw_open_bond_norm q x (s x a)) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

private theorem mw_open_ring_count (n : ℕ) [NeZero n] (r : ℤ) :
    (mwOpenRingCut n r).card ≤ r.natAbs := by
  classical
  let S := mwOpenRingCut n r
  change S.card ≤ r.natAbs
  by_cases hr : 0 ≤ r
  · let T := Finset.Ico ((n : ℤ) - r) (n : ℤ)
    have h : S.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun x : ZMod n => (x.val : ℤ)) _
        (fun x _ y _ he => ZMod.val_injective n (by
          change (x.val : ℤ) = (y.val : ℤ) at he
          exact Int.ofNat_inj.mp he))
      intro x hx
      change (x.val : ℤ) ∈ T
      rw [Finset.mem_Ico]
      have hx' : x ∈ Finset.univ.filter
          (fun y : ZMod n => ¬ (0 ≤ (y.val : ℤ) + r ∧ (y.val : ℤ) + r < (n : ℤ))) := hx
      have hx₁ := (Finset.mem_filter.mp hx').2
      have hx₂ := ZMod.val_lt x
      omega
    refine h.trans ?_
    simp only [T, Int.card_Ico, sub_sub_cancel]
    omega
  · let T := Finset.Ico (0 : ℤ) (-r)
    have h : S.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun x : ZMod n => (x.val : ℤ)) _
        (fun x _ y _ he => ZMod.val_injective n (by
          change (x.val : ℤ) = (y.val : ℤ) at he
          exact Int.ofNat_inj.mp he))
      intro x hx
      change (x.val : ℤ) ∈ T
      rw [Finset.mem_Ico]
      have hx' : x ∈ Finset.univ.filter
          (fun y : ZMod n => ¬ (0 ≤ (y.val : ℤ) + r ∧ (y.val : ℤ) + r < (n : ℤ))) := hx
      have hx₁ := (Finset.mem_filter.mp hx').2
      have hx₂ := ZMod.val_lt x
      omega
    refine h.trans ?_
    simp only [T, Int.card_Ico, sub_zero]
    omega

/-- Deleting any prescribed finite set of real exchange bonds is a Hermitian perturbation. -/
theorem mw_cut_bond_boundary_hermitian {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (cut : D → Finset V) :
    (mwCutBondBoundary q shift J cut).IsHermitian := by
  unfold Matrix.IsHermitian mwCutBondBoundary
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (mw_open_bond_hermitian _ _ _ : Matrix.IsHermitian _).eq]

/-- The actual open ring Gibbs magnetization after cancelling all wraps. -/
noncomputable def mwOpenRingMagnetization {D : Type*} [Fintype D] (L : ℕ) [NeZero L]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (σ : ZMod L → ℝ) (β b : ℝ) : ℝ :=
  let shift (x : ZMod L) (a : D) := x + (r a : ZMod L)
  mwBoundaryMagnetization q shift J σ
    (mw_cut_bond_boundary_hermitian q shift J (fun a => mwOpenRingCut L (r a))) β b

/-- The actual open square Gibbs magnetization after cancelling all wraps. -/
noncomputable def mwOpenSquareMagnetization {D : Type*} [Fintype D] (L : ℕ) [NeZero L]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (σ : ZMod L × ZMod L → ℝ) (β b : ℝ) : ℝ :=
  let shift (x : ZMod L × ZMod L) (a : D) := mwFiniteRangeSquareShift (r a) x
  mwBoundaryMagnetization q shift J σ
    (mw_cut_bond_boundary_hermitian q shift J (fun a => mwOpenSquareCut L (r a))) β b


/-- Adding the cut correction gives exactly the Hamiltonian with deleted
exchange coefficients, leaving the original longitudinal field. -/
theorem mw_cut_bond_hamiltonian_eq {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (cut : D → Finset V)
    (σ : V → ℝ) (b : ℝ) :
    mwFiniteRangeHamiltonian q shift J σ b + mwCutBondBoundary q shift J cut =
      mwWeightedSignedHamiltonian Prod.fst (fun e : V × D => shift e.1 e.2)
        (fun e => if e.1 ∈ cut e.2 then 0 else J e.2) σ b
        (fun i => mwHigherSpinSite i (mwHigherSpinX q))
        (fun i => mwHigherSpinSite i (mwHigherSpinY q))
        (fun i => mwHigherSpinSite i (mwHigherSpinZ q)) := by
  classical
  unfold mwFiniteRangeHamiltonian mwWeightedSignedHamiltonian mwCutBondBoundary
  simp_rw [Fintype.sum_prod_type]
  have hComm (f : V → D → Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ) :
      (∑ x, ∑ a, f x a) = ∑ a, ∑ x, f x a := Finset.sum_comm
  rw [hComm, add_right_comm]
  congr 1
  rw [hComm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hFilter : ∑ x ∈ cut a, (J a : ℂ) • mwOpenBoundaryBond q x (shift x a) =
      ∑ x : V, if x ∈ cut a then (J a : ℂ) • mwOpenBoundaryBond q x (shift x a) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [hFilter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ cut a
  · simp only [hx, ite_true, Complex.ofReal_zero, zero_smul, smul_neg, mwOpenBoundaryBond, neg_add_cancel, neg_zero]
  · simp [hx]

/-- For arbitrary-spin finite-range rings the Euclidean operator norm of
the open-boundary correction is uniformly bounded by the exchange seam cost. -/
theorem mw_open_ring_boundary_opNorm_bound {D : Type*} [Fintype D] (L : ℕ) [NeZero L]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) :
    ‖mwCutBondBoundary q (fun (x : ZMod L) a => x + (r a : ZMod L)) J
      (fun a => mwOpenRingCut L (r a))‖ ≤
        (3 * mwHigherSpinCasimir q) * ∑ a, |J a| * (r a).natAbs := by
  refine (mw_open_cut_norm q _ J _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by unfold mwHigherSpinCasimir; positivity)
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact_mod_cast mw_open_ring_count L (r a)

/-- On a square of side length `L`, deleting all periodic wraps has
Euclidean operator norm controlled by the two directional seam lengths. -/
theorem mw_open_square_boundary_opNorm_bound {D : Type*} [Fintype D] (L : ℕ) [NeZero L]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) :
    ‖mwCutBondBoundary q (fun (x : ZMod L × ZMod L) a => mwFiniteRangeSquareShift (r a) x) J
      (fun a => mwOpenSquareCut L (r a))‖ ≤
        ((3 * mwHigherSpinCasimir q) * ∑ a, |J a| * ((r a).1.natAbs + (r a).2.natAbs : ℕ)) * L := by
  have hcount (a : D) : (mwOpenSquareCut L (r a)).card ≤
      ((r a).1.natAbs + (r a).2.natAbs) * L := by
    let badX := mwOpenRingCut L (r a).1
    let badY := mwOpenRingCut L (r a).2
    let U : Finset (ZMod L) := Finset.univ
    have hU : U.card = L := by simp [U, ZMod.card]
    have hProdX : (badX.product U).card = badX.card * L :=
      (Finset.card_product badX U).trans (congrArg (badX.card * ·) hU)
    have hProdY : (U.product badY).card = badY.card * L :=
      (Finset.card_product U badY).trans ((congrArg (· * badY.card) hU).trans (mul_comm _ _))
    change ((badX.product U) ∪ (U.product badY)).card ≤ _
    calc
      _ ≤ (badX.product U).card + (U.product badY).card := Finset.card_union_le _ _
      _ = badX.card * L + badY.card * L := congrArg₂ (· + ·) hProdX hProdY
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (Nat.mul_le_mul_right _ (mw_open_ring_count L _))
          (Nat.mul_le_mul_right _ (mw_open_ring_count L _))
  refine (mw_open_cut_norm (V := ZMod L × ZMod L) q
    (fun x a => mwFiniteRangeSquareShift (r a) x) J (fun a => mwOpenSquareCut L (r a))).trans ?_
  rw [mul_assoc (3 * mwHigherSpinCasimir q), Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by unfold mwHigherSpinCasimir; positivity)
  apply Finset.sum_le_sum
  intro a _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact_mod_cast hcount a

/-- The actual open chain has the zero-field joint limit whenever the
reference periodic family has boundary-stable response. -/
theorem mw_open_ring_joint_zero_field {D : Type*} [Fintype D] (L : ℕ → ℕ)
    [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (σ : ∀ n, ZMod (L n) → ℝ) (β : ℝ)
    (hStable : mwBoundaryStableResponse (V := fun n => ZMod (L n)) q
      (fun n x a => x + (r a : ZMod (L n))) J σ β)
    (k : ℕ → ℕ) (b : ℕ → ℝ) (hk : Tendsto k atTop atTop) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => mwOpenRingMagnetization (L (k n)) q J r (σ (k n)) β (b n)) atTop (𝓝 0) := by
  let shift (n : ℕ) (x : ZMod (L n)) (a : D) := x + (r a : ZMod (L n))
  let cut (n : ℕ) (a : D) := mwOpenRingCut (L n) (r a)
  let B (n : ℕ) := mwCutBondBoundary q (shift n) J (cut n)
  let C : ℝ := (3 * mwHigherSpinCasimir q) * ∑ a, |J a| * (r a).natAbs
  have hSmall : Tendsto (fun n => ‖B n‖ / (Fintype.card (ZMod (L n)) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) ?_ ((tendsto_const_div_atTop_nhds_zero_nat C).comp hL)
    intro n
    rw [ZMod.card]
    exact div_le_div_of_nonneg_right (mw_open_ring_boundary_opNorm_bound (L n) q J r) (by positivity)
  exact hStable B (fun n => mw_cut_bond_boundary_hermitian q (shift n) J (cut n)) hSmall k b hk hb

/-- The actual open square has the zero-field joint limit whenever the
reference periodic family has boundary-stable response. -/
theorem mw_open_square_joint_zero_field {D : Type*} [Fintype D] (L : ℕ → ℕ)
    [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ) (σ : ∀ n, ZMod (L n) × ZMod (L n) → ℝ) (β : ℝ)
    (hStable : mwBoundaryStableResponse (V := fun n => ZMod (L n) × ZMod (L n)) q
      (fun _ x a => mwFiniteRangeSquareShift (r a) x) J σ β)
    (k : ℕ → ℕ) (b : ℕ → ℝ) (hk : Tendsto k atTop atTop) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => mwOpenSquareMagnetization (L (k n)) q J r (σ (k n)) β (b n)) atTop (𝓝 0) := by
  let shift (n : ℕ) (x : ZMod (L n) × ZMod (L n)) (a : D) := mwFiniteRangeSquareShift (r a) x
  let cut (n : ℕ) (a : D) := mwOpenSquareCut (L n) (r a)
  let B (n : ℕ) := mwCutBondBoundary q (shift n) J (cut n)
  let C : ℝ := (3 * mwHigherSpinCasimir q) * ∑ a, |J a| * ((r a).1.natAbs + (r a).2.natAbs : ℕ)
  have hSmall : Tendsto (fun n => ‖B n‖ / (Fintype.card (ZMod (L n) × ZMod (L n)) : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) ?_ ((tendsto_const_div_atTop_nhds_zero_nat C).comp hL)
    intro n
    have hLpos : (0 : ℝ) < L n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (L n))
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    refine (div_le_div_of_nonneg_right (mw_open_square_boundary_opNorm_bound (L n) q J r)
      (by positivity : 0 ≤ (L n : ℝ) * (L n : ℝ))).trans_eq ?_
    change (C * (L n : ℝ)) / ((L n : ℝ) * (L n : ℝ)) = C / (L n : ℝ)
    field_simp
  exact hStable B (fun n => mw_cut_bond_boundary_hermitian q (shift n) J (cut n)) hSmall k b hk hb

end Coelestis.CriticalPhenomena
