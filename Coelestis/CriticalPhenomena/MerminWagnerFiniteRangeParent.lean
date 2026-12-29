import Coelestis.CriticalPhenomena.MerminWagnerStaggeredHigherSpinParent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# CP-11 · Signed-field infrared budget for finite-range exchange

Real exchange weights of either sign are allowed. The exchange double
commutator is bounded by the weighted squared Fourier differences using
absolute coupling values. For shifts on a periodic line or square torus,
that weighted sum is bounded by the squared momentum times the finite
second moment of the coupling displacements.
-/

set_option autoImplicit false
open Matrix Filter CertifiedGaps
open scoped Matrix ComplexConjugate BigOperators Topology

namespace Coelestis.CriticalPhenomena

/-- Add an integer displacement to a square-torus site, reducing both coordinates. -/
def mwFiniteRangeSquareShift {L : ℕ} (r : ℤ × ℤ) (x : ZMod L × ZMod L) : ZMod L × ZMod L :=
  (x.1 + (r.1 : ZMod L), x.2 + (r.2 : ZMod L))

section Weighted

variable {V A ι : Type*} [Fintype V] [Fintype A] [Fintype ι] [DecidableEq ι]

/-- Finite isotropic Heisenberg Hamiltonian with real exchange weights and a
longitudinal field profile. The exchange sign convention is `-J Sᵢ ⋅ Sⱼ`. -/
noncomputable def mwWeightedSignedHamiltonian (src dst : A → V) (J : A → ℝ)
    (σ : V → ℝ) (b : ℝ) (X Y Z : V → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (∑ e, (J e : ℂ) • -(X (src e) * X (dst e) + Y (src e) * Y (dst e) +
    Z (src e) * Z (dst e))) + ∑ i, ((b * σ i : ℝ) : ℂ) • (-Z i)

end Weighted

section FiniteRange

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]

/-- Occupation-basis Hamiltonian for finitely many weighted displacements per
site. Each displacement label contributes once per site. -/
noncomputable def mwFiniteRangeHamiltonian (q : ℕ) (shift : V → D → V) (J : D → ℝ)
    (σ : V → ℝ) (b : ℝ) : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  mwWeightedSignedHamiltonian Prod.fst (fun e : V × D => shift e.1 e.2) (fun e => J e.2) σ b
    (fun i => mwHigherSpinSite i (mwHigherSpinX q))
    (fun i => mwHigherSpinSite i (mwHigherSpinY q))
    (fun i => mwHigherSpinSite i (mwHigherSpinZ q))

/-- Signed Gibbs magnetization per site of the concrete weighted model. -/
noncomputable def mwFiniteRangeMagnetization (q : ℕ) (shift : V → D → V) (J : D → ℝ)
    (σ : V → ℝ) (β b : ℝ) (hH : (mwFiniteRangeHamiltonian q shift J σ b).IsHermitian) : ℝ :=
  let c := (Unitary.conjStarAlgAut ℂ (Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ)
    hH.eigenvectorUnitary).symm
  let E := hH.eigenvalues
  let p := fun i => Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)
  (mwAverage p (c (∑ i, (σ i : ℂ) • mwHigherSpinSite i (mwHigherSpinZ q)))).re /
    (Fintype.card V : ℝ)

end FiniteRange

section Average

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def mwWeightedRealAverage (p : ι → ℝ) : Matrix ι ι ℂ →ₗ[ℝ] ℝ where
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
private theorem mw_weighted_average_real_smul (p : ι → ℝ) (t : ℝ) (A : Matrix ι ι ℂ) :
    mwWeightedRealAverage p ((t : ℂ) • A) = t * mwWeightedRealAverage p A := by
  change mwWeightedRealAverage p (t • A) = t • mwWeightedRealAverage p A
  exact map_smul _ _ _

private theorem mw_weighted_average_one (p : ι → ℝ) (hp : ∑ i, p i = 1) :
    mwWeightedRealAverage p 1 = 1 := by
  simpa [mwWeightedRealAverage, mwAverage, Complex.real_smul, Complex.re_sum] using hp

omit [DecidableEq ι] in
private theorem mw_weighted_average_adjoint (p : ι → ℝ) (A : Matrix ι ι ℂ) :
    mwWeightedRealAverage p Aᴴ = mwWeightedRealAverage p A := by
  simp only [mwWeightedRealAverage, LinearMap.coe_mk, AddHom.coe_mk, mwAverage, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_ofReal_mul, Complex.conj_re]

omit [DecidableEq ι] in
private theorem mw_weighted_intensity_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A : Matrix ι ι ℂ) : 0 ≤ mwWeightedRealAverage p (Aᴴ * A + A * Aᴴ) := by
  change 0 ≤ (mwAverage p (Aᴴ * A + A * Aᴴ)).re
  rw [mw_anticommutator]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (hp i) (hp j)) (sq_nonneg _)

private theorem mw_weighted_average_square_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A : Matrix ι ι ℂ) (hA : Aᴴ = A) : 0 ≤ mwWeightedRealAverage p (A * A) := by
  have h := mw_weighted_intensity_nonneg p hp A
  rw [hA, map_add] at h
  linarith only [h]


private theorem mw_weighted_product_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A B : Matrix ι ι ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) (c : ℝ)
    (hAA : mwWeightedRealAverage p (A * A) ≤ c)
    (hBB : mwWeightedRealAverage p (B * B) ≤ c) :
    mwWeightedRealAverage p (A * B) ≤ c := by
  have hAB : mwWeightedRealAverage p (B * A) = mwWeightedRealAverage p (A * B) := by
    simpa [Matrix.conjTranspose_mul, hA, hB] using mw_weighted_average_adjoint p (A * B)
  have h := mw_weighted_average_square_nonneg p hp (A - B)
    (by rw [Matrix.conjTranspose_sub, hA, hB])
  rw [sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, hAB] at h
  linarith only [h, hAA, hBB]

private theorem mw_weighted_field_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (A : Matrix ι ι ℂ) (hA : Aᴴ = A) (c : ℝ)
    (hAA : mwWeightedRealAverage p (A * A) ≤ c) :
    mwWeightedRealAverage p A ≤ 1 + c := by
  have h := mw_weighted_average_square_nonneg p hp (A - 1)
    (by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA])
  rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul, map_sub, map_sub, map_sub,
    mw_weighted_average_one p hs] at h
  have hTriple : 0 ≤ mwWeightedRealAverage p (A * A) := mw_weighted_average_square_nonneg p hp A hA
  linarith only [h, hAA, hTriple]


private theorem mw_weighted_pair_lower (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A B : Matrix ι ι ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) (c : ℝ)
    (hAA : mwWeightedRealAverage p (A * A) ≤ c)
    (hBB : mwWeightedRealAverage p (B * B) ≤ c) :
    -mwWeightedRealAverage p (A * B) ≤ c := by
  have hNeg : (-A)ᴴ = -A := by rw [Matrix.conjTranspose_neg, hA]
  have hNegSq : (-A) * (-A) = A * A := neg_mul_neg _ _
  have h := mw_weighted_product_bound p hp (-A) B hNeg hB c (by rwa [hNegSq]) hBB
  simpa only [neg_mul, map_neg] using h

private theorem mw_weighted_signed_field (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hpTotal : ∑ i, p i = 1) (A : Matrix ι ι ℂ) (hA : Aᴴ = A)
    (r c : ℝ) (hr : r ^ 2 = 1) (hAA : mwWeightedRealAverage p (A * A) ≤ c) :
    r * mwWeightedRealAverage p A ≤ 1 + c := by
  have hr' : (r : ℂ) * (r : ℂ) = 1 := by
    exact_mod_cast ((pow_two r).symm.trans hr)
  have hHerm : (((r : ℂ) • A)ᴴ) = (r : ℂ) • A := by
    simp only [Matrix.conjTranspose_smul, hA, Complex.star_def, Complex.conj_ofReal]
  have hSquare : ((r : ℂ) • A) * ((r : ℂ) • A) = A * A := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hr', one_smul]
  have h := mw_weighted_field_bound p hp hpTotal _ hHerm c (by rwa [hSquare])
  rwa [mw_weighted_average_real_smul] at h

end Average

section Weighted

variable {V A ι : Type*} [Fintype V] [Fintype A] [Fintype ι] [DecidableEq ι]

/-- Exact double-commutator identity for weighted isotropic exchange and a
site-dependent longitudinal source. -/
theorem mw_weighted_signed_double (src dst : A → V) (J : A → ℝ)
    (σ : V → ℝ) (b : ℝ) {X Y Z : V → Matrix ι ι ℂ} (s : MWSpinSites X Y Z)
    (u : V → ℂ) :
    ⁅mwSpinMode u X, ⁅mwWeightedSignedHamiltonian src dst J σ b X Y Z,
      (mwSpinMode u X)ᴴ⁆⁆ =
      (∑ e, (J e : ℂ) • (((‖u (src e) - u (dst e)‖ ^ 2 : ℝ) : ℂ) •
        (Y (src e) * Y (dst e) + Z (src e) * Z (dst e)))) +
      ∑ i, ((b * σ i : ℝ) : ℂ) • (((‖u i‖ ^ 2 : ℝ) : ℂ) • Z i) := by
  let P := mwSpinMode u X
  let D : Matrix ι ι ℂ →+ Matrix ι ι ℂ :=
    AddMonoidHom.mk' (fun M => ⁅P, ⁅M, Pᴴ⁆⁆) (fun B G => by
      simp only [Ring.lie_def, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
      abel)
  have hExchange := mw_exchange_sum src dst J 0 s u
  dsimp only at hExchange
  simp only [Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero] at hExchange
  have hSource (i : V) : D (((b * σ i : ℝ) : ℂ) • (-Z i)) =
      ((b * σ i : ℝ) : ℂ) • (((‖u i‖ ^ 2 : ℝ) : ℂ) • Z i) := by
    have hWeighted (r : ℂ) (A : Matrix ι ι ℂ) : D (r • A) = r • D A := by
      change ⁅P, ⁅r • A, Pᴴ⁆⁆ = r • ⁅P, ⁅A, Pᴴ⁆⁆
      simp only [Ring.lie_def, ← smul_sub, smul_mul_assoc, mul_smul_comm]
    exact (hWeighted _ _).trans (congrArg ((((b * σ i : ℝ) : ℂ) • ·)) (mw_field_double s u i))
  change D (mwWeightedSignedHamiltonian src dst J σ b X Y Z) = _
  unfold mwWeightedSignedHamiltonian
  have hSum : D (∑ i, ((b * σ i : ℝ) : ℂ) • (-Z i)) =
      ∑ i, D (((b * σ i : ℝ) : ℂ) • (-Z i)) := map_sum D _ _
  rw [map_add, hSum]
  exact congrArg₂ (· + ·) hExchange (Finset.sum_congr rfl fun i _ => hSource i)

/-- A uniform local Gibbs second-moment bound controls the weighted double
commutator through absolute exchange weights. It applies without a common sign
for the couplings. -/
theorem mw_weighted_signed_double_le (src dst : A → V) (J : A → ℝ)
    (σ : V → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) (b : ℝ) (hb : 0 ≤ b)
    {X Y Z : V → Matrix ι ι ℂ} (s : MWSpinSites X Y Z)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hpTotal : ∑ i, p i = 1)
    (B : ℝ) (hB : 0 ≤ B)
    (hY : ∀ i, (Y i)ᴴ = Y i) (hZ : ∀ i, (Z i)ᴴ = Z i)
    (hYY : ∀ i, (mwAverage p (Y i * Y i)).re ≤ B)
    (hZZ : ∀ i, (mwAverage p (Z i * Z i)).re ≤ B)
    (u : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    (mwAverage p ⁅mwSpinMode u X, ⁅mwWeightedSignedHamiltonian src dst J σ b X Y Z,
      (mwSpinMode u X)ᴴ⁆⁆).re ≤
      2 * (1 + B) * ((Fintype.card V : ℝ) * b +
        ∑ e, |J e| * ‖u (src e) - u (dst e)‖ ^ 2) := by
  let F := mwWeightedRealAverage p
  let κ := 2 * (1 + B)
  have hPair (A B₁ : Matrix ι ι ℂ) (hA : Aᴴ = A) (hB₁ : B₁ᴴ = B₁)
      (hAA : F (A * A) ≤ B) (hBB : F (B₁ * B₁) ≤ B) :
      |F (A * B₁)| ≤ B := by
    refine abs_le.mpr ⟨?_, mw_weighted_product_bound p hp _ _ hA hB₁ _ hAA hBB⟩
    have hLower := mw_weighted_pair_lower p hp _ _ hA hB₁ _ hAA hBB
    linarith only [hLower]
  have hBond (i j : V) : |F (Y i * Y j + Z i * Z j)| ≤ κ := by
    rw [map_add]
    calc
      _ ≤ |F (Y i * Y j)| + |F (Z i * Z j)| := abs_add_le _ _
      _ ≤ B + B := add_le_add (hPair _ _ (hY i) (hY j) (hYY i) (hYY j))
        (hPair _ _ (hZ i) (hZ j) (hZZ i) (hZZ j))
      _ ≤ κ := by dsimp [κ]; linarith
  have hField (i : V) : σ i * F (Z i) ≤ κ := by
    have h := mw_weighted_signed_field p hp hpTotal _ (hZ i) (σ i) B (hσ i) (hZZ i)
    dsimp [κ]
    change σ i * mwWeightedRealAverage p (Z i) ≤ _
    linarith only [h, hB]
  have hTerm (e : A) : J e * (‖u (src e) - u (dst e)‖ ^ 2 *
      F (Y (src e) * Y (dst e) + Z (src e) * Z (dst e))) ≤
        (|J e| * ‖u (src e) - u (dst e)‖ ^ 2) * κ := by
    let w := ‖u (src e) - u (dst e)‖ ^ 2
    let f := F (Y (src e) * Y (dst e) + Z (src e) * Z (dst e))
    have hw : 0 ≤ w := sq_nonneg _
    calc
      J e * (w * f) ≤ |J e * (w * f)| := le_abs_self _
      _ = (|J e| * w) * |f| := by rw [abs_mul, abs_mul, abs_of_nonneg hw, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBond (src e) (dst e)) (mul_nonneg (abs_nonneg _) hw)
  change F ⁅mwSpinMode u X, ⁅mwWeightedSignedHamiltonian src dst J σ b X Y Z,
    (mwSpinMode u X)ᴴ⁆⁆ ≤ _
  rw [mw_weighted_signed_double src dst J σ b s u]
  have hSmul (r : ℝ) (A : Matrix ι ι ℂ) : F ((r : ℂ) • A) = r * F A :=
    mw_weighted_average_real_smul p r A
  simp only [map_add, map_sum, hu, one_pow, Complex.ofReal_one, one_smul, hSmul]
  calc
    _ ≤ (∑ e, (|J e| * ‖u (src e) - u (dst e)‖ ^ 2) * κ) + ∑ _ : V, b * κ := by
      apply add_le_add
      · exact Finset.sum_le_sum fun e _ => by simpa only [map_add] using hTerm e
      · exact Finset.sum_le_sum fun i _ => by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hField i) hb
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [κ]
      ring

/-- Uniform finite Gibbs infrared budget for signed magnetization with weighted
isotropic exchange. The positive dispersion upper bound is normalized per site. -/
theorem mw_weighted_signed_gibbs_budget [DecidableEq V] [Nonempty V] {K : Type*} [Fintype K]
    (src dst : A → V) (J : A → ℝ) (σ : V → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    {X Y Z : V → Matrix ι ι ℂ} (s : MWSpinSites X Y Z)
    (p E : ι → ℝ) (hp : ∀ i, 0 < p i) (hpTotal : ∑ i, p i = 1)
    (hgibbs : ∀ i j, Real.log (p i / p j) = β * (E j - E i))
    (hEnergy : mwWeightedSignedHamiltonian src dst J σ b X Y Z = diagonal (fun i => (E i : ℂ)))
    (B : ℝ) (hB : 0 ≤ B)
    (hY : ∀ i, (Y i)ᴴ = Y i) (hZ : ∀ i, (Z i)ᴴ = Z i)
    (hYY : ∀ i, (mwAverage p (Y i * Y i)).re ≤ B)
    (hZZ : ∀ i, (mwAverage p (Z i * Z i)).re ≤ B)
    (u : K → V → ℂ) (hu : ∀ k i, ‖u k i‖ = 1)
    (horth : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (Fintype.card V : ℂ) else 0)
    (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hdisp : ∀ k, (∑ e, |J e| * ‖u k (src e) - u k (dst e)‖ ^ 2) ≤ (Fintype.card V : ℝ) * a k) :
    let m := (mwAverage p (∑ i, (σ i : ℂ) • Z i)).re / (Fintype.card V : ℝ)
    m ^ 2 * (∑ k, (b + a k)⁻¹) ≤ β * Fintype.card V * (2 * (1 + B)) * B := by
  let v : ℝ := Fintype.card V
  let κ := 2 * (1 + B)
  let d (k : K) := v * κ * (b + a k)
  let M := (mwAverage p (∑ i, (σ i : ℂ) • Z i)).re
  let R := ∑ k, (b + a k)⁻¹
  have hv : 0 < v := by
    change 0 < (Fintype.card V : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hd (k : K) : 0 < d k := mul_pos (mul_pos hv hκ) (add_pos_of_pos_of_nonneg hb (ha k))
  have horthReal : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (v : ℂ) else 0 := by
    simpa [v] using horth
  have hDouble (k : K) : (mwAverage p ⁅mwSpinMode (u k) X,
      ⁅diagonal (fun i => (E i : ℂ)), (mwSpinMode (u k) X)ᴴ⁆⁆).re ≤ d k := by
    rw [← hEnergy]
    have h := mw_weighted_signed_double_le src dst J σ hσ b hb.le s p (fun i => (hp i).le)
      hpTotal B hB hY hZ hYY hZZ (u k) (hu k)
    calc
      _ ≤ κ * (v * b + ∑ e, |J e| * ‖u k (src e) - u k (dst e)‖ ^ 2) := h
      _ ≤ κ * (v * b + v * a k) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl (v * b)) (hdisp k)) hκ.le
      _ = d k := by dsimp [d]; ring
  have hBudget := mw_signed_gibbs_budget s p E β hβ hp hgibbs σ hσ u hu v B hv.le
    horthReal hY hYY d hd hDouble
  have hScale : ∑ k, (d k)⁻¹ = (v * κ)⁻¹ * R := by
    simp only [d, R, mul_inv, Finset.mul_sum]
  change M ^ 2 * (∑ k, (d k)⁻¹) ≤ β * v * v * B at hBudget
  rw [hScale] at hBudget
  change (M / v) ^ 2 * R ≤ β * v * κ * B
  have hFactor : ((M / v) ^ 2 * R) * (v / κ) = M ^ 2 * ((v * κ)⁻¹ * R) := by
    field_simp [hv.ne', hκ.ne'] <;> ring
  apply le_of_mul_le_mul_right _ (div_pos hv hκ)
  rw [hFactor]
  calc
    _ ≤ β * v * v * B := hBudget
    _ = (β * v * κ * B) * (v / κ) := by field_simp [hκ.ne'] <;> ring

end Weighted

/-- A finite displacement list on the ring has quadratic Fourier dispersion
with coefficient equal to the absolute-coupling second moment. -/
theorem mw_ring_exchange_second_moment {L : ℕ} [NeZero L] {D : Type*} [Fintype D]
    (J : D → ℝ) (r : D → ℤ) (n : ℤ) (x : ZMod L) :
    let t := 2 * Real.pi / (L : ℝ)
    (∑ j, |J j| * ‖mwRingCharacter (n : ZMod L) x -
      mwRingCharacter (n : ZMod L) (x + (r j : ZMod L))‖ ^ 2) ≤
      (∑ j, |J j| * (r j : ℝ) ^ 2) * (t * (n : ℝ)) ^ 2 := by
  let t := 2 * Real.pi / (L : ℝ)
  change (∑ j, |J j| * ‖mwRingCharacter (n : ZMod L) x -
      mwRingCharacter (n : ZMod L) (x + (r j : ZMod L))‖ ^ 2) ≤
      (∑ j, |J j| * (r j : ℝ) ^ 2) * (t * (n : ℝ)) ^ 2
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hPhase := mw_torus_shift_weight ((n : ZMod L), 0) (x, 0) ((r j : ZMod L), 0)
    (n * r j) (by push_cast; simp)
  have hθ : 2 * Real.pi * ((n * r j : ℤ) : ℝ) / (L : ℝ) = (t * n) * (r j : ℝ) := by
    dsimp [t]
    push_cast
    ring
  simp only [mwTorusCharacter, Prod.fst_add, Prod.snd_add, zero_mul, add_zero, hθ] at hPhase
  change ‖mwRingCharacter (n : ZMod L) x -
      mwRingCharacter (n : ZMod L) (x + (r j : ZMod L))‖ ^ 2 = _ at hPhase
  rw [hPhase]
  calc
    _ ≤ ((t * (n : ℝ)) * (r j : ℝ)) ^ 2 := by
      linarith only [Real.one_sub_sq_div_two_le_cos (x := (t * (n : ℝ)) * (r j : ℝ))]
    _ = _ := by ring

/-- A finite displacement list on the square torus has quadratic Fourier
dispersion controlled by the absolute-coupling Euclidean second moment. -/
theorem mw_square_exchange_second_moment {L : ℕ} [NeZero L] {D : Type*} [Fintype D]
    (J : D → ℝ) (r : D → ℤ × ℤ) (n m : ℤ) (x : ZMod L × ZMod L) :
    let t := 2 * Real.pi / (L : ℝ)
    let k : ZMod L × ZMod L := (n, m)
    (∑ j, |J j| * ‖mwTorusCharacter k x -
      mwTorusCharacter k (mwFiniteRangeSquareShift (r j) x)‖ ^ 2) ≤
      (∑ j, |J j| * (((r j).1 : ℝ) ^ 2 + ((r j).2 : ℝ) ^ 2)) *
        (t ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by
  let t := 2 * Real.pi / (L : ℝ)
  let k : ZMod L × ZMod L := (n, m)
  change (∑ j, |J j| * ‖mwTorusCharacter k x -
      mwTorusCharacter k (mwFiniteRangeSquareShift (r j) x)‖ ^ 2) ≤
      (∑ j, |J j| * (((r j).1 : ℝ) ^ 2 + ((r j).2 : ℝ) ^ 2)) *
        (t ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  let r₁ : ℝ := (r j).1
  let r₂ : ℝ := (r j).2
  let θ := t * ((n : ℝ) * r₁ + (m : ℝ) * r₂)
  have hPhase := mw_torus_shift_weight k x (((r j).1 : ZMod L), ((r j).2 : ZMod L))
    (n * (r j).1 + m * (r j).2) (by dsimp [k]; push_cast; rfl)
  have hθ : 2 * Real.pi * ((n * (r j).1 + m * (r j).2 : ℤ) : ℝ) / (L : ℝ) = θ := by
    dsimp [θ, t, r₁, r₂]
    push_cast
    ring
  rw [show mwFiniteRangeSquareShift (r j) x = x + (((r j).1 : ZMod L), ((r j).2 : ZMod L)) from rfl,
    hPhase, hθ]
  have hCS : ((n : ℝ) * r₁ + (m : ℝ) * r₂) ^ 2 ≤
      (r₁ ^ 2 + r₂ ^ 2) * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
    nlinarith only [sq_nonneg ((n : ℝ) * r₂ - (m : ℝ) * r₁)]
  calc
    _ ≤ θ ^ 2 := by linarith only [Real.one_sub_sq_div_two_le_cos (x := θ)]
    _ = t ^ 2 * ((n : ℝ) * r₁ + (m : ℝ) * r₂) ^ 2 := mul_pow _ _ _
    _ ≤ t ^ 2 * ((r₁ ^ 2 + r₂ ^ 2) * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ = _ := by dsimp [r₁, r₂]; ring

section Tensor

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

private theorem mwRangeSite_comm_self (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) (i j : V) :
    mwHigherSpinSite i A * mwHigherSpinSite j A = mwHigherSpinSite j A * mwHigherSpinSite i A := by
  by_cases hij : i = j
  · rw [hij]
  · exact mwHigherSpinSite_mul_comm_of_ne hij A A

end Tensor

section FiniteRange

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]

/-- The real weighted Heisenberg Hamiltonian is Hermitian at every field strength. -/
theorem mw_finite_range_hermitian (q : ℕ) (shift : V → D → V) (J : D → ℝ)
    (σ : V → ℝ) (b : ℝ) : (mwFiniteRangeHamiltonian q shift J σ b).IsHermitian := by
  obtain ⟨hX, hY, hZ, _, _, _⟩ := mw_higher_spin_cartesian q
  have hBond (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) (hA : Aᴴ = A) (x y : V) :
      (mwHigherSpinSite x A * mwHigherSpinSite y A)ᴴ =
        mwHigherSpinSite x A * mwHigherSpinSite y A := by
    rw [Matrix.conjTranspose_mul, mwHigherSpinSite_adjoint, mwHigherSpinSite_adjoint,
      hA, mwRangeSite_comm_self A y x]
  unfold Matrix.IsHermitian mwFiniteRangeHamiltonian mwWeightedSignedHamiltonian
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hBond _ hX, hBond _ hY,
    hBond _ hZ, mwHigherSpinSite_adjoint, hZ]

/-- The weighted infrared budget for the actual arbitrary-spin Gibbs state.
The mode estimate is only required at one site at a time, uniformly in position. -/
theorem mw_finite_range_gibbs_budget [Nonempty V] {K : Type*} [Fintype K]
    (q : ℕ) (shift : V → D → V) (J : D → ℝ) (σ : V → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (hH : (mwFiniteRangeHamiltonian q shift J σ b).IsHermitian)
    (u : K → V → ℂ) (hu : ∀ k i, ‖u k i‖ = 1)
    (horth : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (Fintype.card V : ℂ) else 0)
    (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hdisp : ∀ k x, (∑ j, |J j| * ‖u k x - u k (shift x j)‖ ^ 2) ≤ a k) :
    (mwFiniteRangeMagnetization q shift J σ β b hH) ^ 2 * (∑ k, (b + a k)⁻¹) ≤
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
  let F := mwWeightedRealAverage p
  have hC : 0 ≤ C := by dsimp [C, mwHigherSpinCasimir]; positivity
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
    have hXpos := mw_weighted_average_square_nonneg p hp0 _ (hs.herm i)
    have hZpos := mw_weighted_average_square_nonneg p hp0 _ (hZ i)
    have heq := congrArg F (hCas i)
    rw [map_add, map_add, mw_weighted_average_real_smul, mw_weighted_average_one p hpTotal, mul_one] at heq
    linarith only [heq, hXpos, hZpos]
  have hLocalZ (i : V) : F (Z i * Z i) ≤ C := by
    have hXpos := mw_weighted_average_square_nonneg p hp0 _ (hs.herm i)
    have hYpos := mw_weighted_average_square_nonneg p hp0 _ (hY i)
    have heq := congrArg F (hCas i)
    rw [map_add, map_add, mw_weighted_average_real_smul, mw_weighted_average_one p hpTotal, mul_one] at heq
    linarith only [heq, hXpos, hYpos]
  have hEnergy : mwWeightedSignedHamiltonian Prod.fst (fun e : V × D => shift e.1 e.2)
      (fun e => J e.2) σ b X Y Z = diagonal (fun i => (E i : ℂ)) := by
    calc
      _ = c (mwFiniteRangeHamiltonian q shift J σ b) := by
        simp only [mwFiniteRangeHamiltonian, mwWeightedSignedHamiltonian, X, Y, Z, X₀, Y₀, Z₀,
          map_add, map_sum, map_neg, map_mul, map_smul]
      _ = _ := (congrArg c hH.spectral_theorem).trans (StarAlgEquiv.symm_apply_apply _ _)
  have hTotal (k : K) : (∑ e : V × D, |J e.2| * ‖u k e.1 - u k (shift e.1 e.2)‖ ^ 2) ≤
      (Fintype.card V : ℝ) * a k := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : V, a k := Finset.sum_le_sum fun x _ => hdisp k x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBudget := mw_weighted_signed_gibbs_budget Prod.fst (fun e : V × D => shift e.1 e.2)
    (fun e => J e.2) σ hσ β b hβ hb hs p E hp hpTotal hgibbs hEnergy C hC hY hZ
    hLocalY hLocalZ u hu horth a ha hTotal
  change ((mwAverage p (c (∑ i, (σ i : ℂ) • Z₀ i))).re / (Fintype.card V : ℝ)) ^ 2 *
    (∑ k, (b + a k)⁻¹) ≤ _
  simpa only [map_sum, map_smul, Z, C] using hBudget

end FiniteRange

/-- Finite-range ring Gibbs magnetization obeys the infrared budget with an
explicit squared-displacement exchange moment. -/
theorem mw_finite_range_ring_budget {L : ℕ} [NeZero L] {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (σ : ZMod L → ℝ) (hσ : ∀ x, σ x ^ 2 = 1)
    (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (hH : (mwFiniteRangeHamiltonian q (fun (x : ZMod L) j => x + (r j : ZMod L)) J σ b).IsHermitian) :
    let t := 2 * Real.pi / (L : ℝ)
    let M := ∑ j, |J j| * (r j : ℝ) ^ 2
    (mwFiniteRangeMagnetization q (fun x j => x + (r j : ZMod L)) J σ β b hH) ^ 2 *
        (∑ k : ZMod L, (b + M * (t * (k.val : ℝ)) ^ 2)⁻¹) ≤
      β * L * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  let t := 2 * Real.pi / (L : ℝ)
  let M := ∑ j, |J j| * (r j : ℝ) ^ 2
  let a (k : ZMod L) := M * (t * (k.val : ℝ)) ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have horth (x y : ZMod L) : ∑ k, conj (mwRingCharacter k x) * mwRingCharacter k y =
      if x = y then (Fintype.card (ZMod L) : ℂ) else 0 := by
    simpa [ZMod.card] using mw_ring_character_orthogonal x y
  have hDisp (k : ZMod L) (x : ZMod L) :
      (∑ j, |J j| * ‖mwRingCharacter k x - mwRingCharacter k (x + (r j : ZMod L))‖ ^ 2) ≤ a k := by
    simpa [a, M, t] using mw_ring_exchange_second_moment J r (k.val : ℤ) x
  simpa only [ZMod.card, a, M, t] using
    mw_finite_range_gibbs_budget q (fun x j => x + (r j : ZMod L)) J σ hσ β b hβ hb hH
      mwRingCharacter mw_ring_character_norm horth a (fun _ => mul_nonneg hM (sq_nonneg _)) hDisp

/-- Finite-range square-torus Gibbs magnetization obeys the infrared budget
with an explicit squared-displacement exchange moment. -/
theorem mw_finite_range_square_budget {L : ℕ} [NeZero L] {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ)
    (σ : ZMod L × ZMod L → ℝ) (hσ : ∀ x, σ x ^ 2 = 1)
    (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (hH : (mwFiniteRangeHamiltonian q (fun (x : ZMod L × ZMod L) j =>
      mwFiniteRangeSquareShift (r j) x) J σ b).IsHermitian) :
    let t := 2 * Real.pi / (L : ℝ)
    let M := ∑ j, |J j| * (((r j).1 : ℝ) ^ 2 + ((r j).2 : ℝ) ^ 2)
    (mwFiniteRangeMagnetization q (fun (x : ZMod L × ZMod L) j => mwFiniteRangeSquareShift (r j) x)
      J σ β b hH) ^ 2 *
        (∑ k : ZMod L × ZMod L, (b + M * (t ^ 2 * ((k.1.val : ℝ) ^ 2 + (k.2.val : ℝ) ^ 2)))⁻¹) ≤
      β * (L : ℝ) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  let t := 2 * Real.pi / (L : ℝ)
  let M := ∑ j, |J j| * (((r j).1 : ℝ) ^ 2 + ((r j).2 : ℝ) ^ 2)
  let a (k : ZMod L × ZMod L) := M * (t ^ 2 * ((k.1.val : ℝ) ^ 2 + (k.2.val : ℝ) ^ 2))
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have horth (x y : ZMod L × ZMod L) : ∑ k, conj (mwTorusCharacter k x) * mwTorusCharacter k y =
      if x = y then (Fintype.card (ZMod L × ZMod L) : ℂ) else 0 := by
    simpa [Fintype.card_prod, ZMod.card, pow_two] using mw_torus_character_orthogonal x y
  have hDisp (k x : ZMod L × ZMod L) :
      (∑ j, |J j| * ‖mwTorusCharacter k x -
        mwTorusCharacter k (mwFiniteRangeSquareShift (r j) x)‖ ^ 2) ≤ a k := by
    simpa [a, M, t] using mw_square_exchange_second_moment J r (k.1.val : ℤ) (k.2.val : ℤ) x
  simpa only [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← pow_two (L : ℝ), a, M, t] using
    mw_finite_range_gibbs_budget q (fun (x : ZMod L × ZMod L) j => mwFiniteRangeSquareShift (r j) x)
      J σ hσ β b hβ hb hH mwTorusCharacter mw_torus_character_norm horth a
      (fun _ => mul_nonneg hM (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
      hDisp

private theorem mw_range_quadratic_cos_bound (M θ : ℝ) (hM : 0 ≤ M) (hθ : |θ| ≤ Real.pi) :
    M * θ ^ 2 ≤ max 1 (M * Real.pi ^ 2 / 4) * (2 * (1 - Real.cos θ)) := by
  have hCos := Real.cos_le_one_sub_mul_cos_sq hθ
  have h₀ : 0 ≤ 2 * (1 - Real.cos θ) := by linarith [Real.cos_le_one θ]
  have hConv : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by linarith only [hCos]
  have hQuad : θ ^ 2 ≤ (Real.pi ^ 2 / 4) * (2 * (1 - Real.cos θ)) := by
    calc
      _ = (Real.pi ^ 2 / 2) * (2 / Real.pi ^ 2 * θ ^ 2) := by
        field_simp [Real.pi_pos.ne'] <;> ring
      _ ≤ (Real.pi ^ 2 / 2) * (1 - Real.cos θ) :=
        mul_le_mul_of_nonneg_left hConv (by positivity)
      _ = _ := by ring
  calc
    _ ≤ M * ((Real.pi ^ 2 / 4) * (2 * (1 - Real.cos θ))) :=
      mul_le_mul_of_nonneg_left hQuad hM
    _ = (M * Real.pi ^ 2 / 4) * (2 * (1 - Real.cos θ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h₀

private theorem mw_range_resolvent_compare {b M x y : ℝ} (hb : 0 < b)
    (hM : 0 ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : M * x ≤ max 1 (M * Real.pi ^ 2 / 4) * y) :
    (b + y)⁻¹ ≤ max 1 (M * Real.pi ^ 2 / 4) * (b + M * x)⁻¹ := by
  let C := max 1 (M * Real.pi ^ 2 / 4)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hxPos : 0 < b + M * x := add_pos_of_pos_of_nonneg hb (mul_nonneg hM hx)
  have hyPos : 0 < b + y := add_pos_of_pos_of_nonneg hb hy
  have hbC : b ≤ C * b := by
    have hc : (1 : ℝ) ≤ C := le_max_left _ _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hb.le
  have hDen : b + M * x ≤ C * (b + y) := by
    rw [mul_add]
    exact add_le_add hbC hxy
  calc
    _ = C * (C * (b + y))⁻¹ := by field_simp [hC.ne', hyPos.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ hxPos hDen) hC.le

private theorem mw_range_half_angle {n j : ℕ} (hj : j ≤ n / 2) :
    |(2 * Real.pi / ((n + 1 : ℕ) : ℝ)) * (j : ℝ)| ≤ Real.pi := by
  have hLen : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hCast : (2 : ℝ) * j ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * j ≤ n + 1 by omega)
  rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div₀]
  apply (div_le_iff₀ hLen).2
  have h := mul_le_mul_of_nonneg_left hCast Real.pi_pos.le
  nlinarith only [h]

private theorem mw_range_half_cut {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) ≤ 2 * Real.pi / ((n + 1 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ) := by
  have hLen : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hCast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div₀]
  apply (le_div_iff₀ hLen).2
  push_cast
  nlinarith only [hCast, hnR, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
    (show 0 ≤ ((n / 2 : ℕ) : ℝ) by positivity)]

private theorem mw_finite_range_ring_cos_budget {D : Type*} [Fintype D]
    (q n : ℕ) (J : D → ℝ) (r : D → ℤ)
    (σ : ZMod (n + 1) → ℝ) (hσ : ∀ x, σ x ^ 2 = 1)
    (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (hH : (mwFiniteRangeHamiltonian q (fun (x : ZMod (n + 1)) j => x + (r j : ZMod (n + 1)))
      J σ b).IsHermitian) :
    let t := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
    let M := ∑ j, |J j| * (r j : ℝ) ^ 2
    let C := max 1 (M * Real.pi ^ 2 / 4)
    let m := mwFiniteRangeMagnetization q (fun (x : ZMod (n + 1)) j => x + (r j : ZMod (n + 1)))
      J σ β b hH
    m ^ 2 * merminWagnerLineResolvent (n / 2) t b ≤
      C * β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  let t := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
  let M := ∑ j, |J j| * (r j : ℝ) ^ 2
  let C := max 1 (M * Real.pi ^ 2 / 4)
  let m := mwFiniteRangeMagnetization q (fun (x : ZMod (n + 1)) j => x + (r j : ZMod (n + 1)))
    J σ β b hH
  let f (k : ZMod (n + 1)) := (b + M * (t * (k.val : ℝ)) ^ 2)⁻¹
  have hL : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have ht : 0 < t := div_pos (by positivity) hL
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hf (k : ZMod (n + 1)) : 0 ≤ f k := inv_nonneg.mpr
    (add_nonneg hb.le (mul_nonneg hM (sq_nonneg _)))
  have hBudget := mw_finite_range_ring_budget q J r σ hσ β b hβ hb hH
  change m ^ 2 * (∑ k, f k) ≤ β * ((n + 1 : ℕ) : ℝ) *
    (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q at hBudget
  have hFit : n / 2 < n + 1 := by omega
  have hCompare :
      (∑ j ∈ Finset.Icc 1 (n / 2), (b + 2 * (1 - Real.cos (t * j)))⁻¹) ≤
        C * ∑ k, f k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mw_ring_mode_sum_le _ hFit f hf) hC)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjCut := (Finset.mem_Icc.mp hj).2
    have hjFit := hjCut.trans_lt hFit
    simp only [f, ZMod.val_natCast_of_lt hjFit]
    exact mw_range_resolvent_compare hb hM (sq_nonneg _) (by linarith [Real.cos_le_one (t * j)])
      (mw_range_quadratic_cos_bound M (t * j) hM (mw_range_half_angle hjCut))
  change m ^ 2 * (t * ∑ j ∈ Finset.Icc 1 (n / 2), (b + 2 * (1 - Real.cos (t * j)))⁻¹) ≤ _
  rw [mul_left_comm (m ^ 2)]
  calc
    _ ≤ t * (m ^ 2 * (C * ∑ k, f k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCompare (sq_nonneg _)) ht.le
    _ = t * (C * (m ^ 2 * ∑ k, f k)) := by rw [mul_left_comm (m ^ 2)]
    _ ≤ t * (C * (β * ((n + 1 : ℕ) : ℝ) * (2 * (1 + mwHigherSpinCasimir q)) *
        mwHigherSpinCasimir q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBudget hC) ht.le
    _ = C * β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
      dsimp only [t]
      field_simp [hL.ne'] <;> ring

private theorem mw_finite_range_square_cos_budget {D : Type*} [Fintype D]
    (q n : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ)
    (σ : ZMod (n + 1) × ZMod (n + 1) → ℝ) (hσ : ∀ x, σ x ^ 2 = 1)
    (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (hH : (mwFiniteRangeHamiltonian q (fun (x : ZMod (n + 1) × ZMod (n + 1)) j =>
      mwFiniteRangeSquareShift (r j) x) J σ b).IsHermitian) :
    let t := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
    let M := ∑ j, |J j| * (((r j).1 : ℝ) ^ 2 + ((r j).2 : ℝ) ^ 2)
    let C := max 1 (M * Real.pi ^ 2 / 4)
    let m := mwFiniteRangeMagnetization q (fun (x : ZMod (n + 1) × ZMod (n + 1)) j =>
      mwFiniteRangeSquareShift (r j) x) J σ β b hH
    m ^ 2 * (t ^ 2 * merminWagnerSquareModes (n / 2) t b) ≤
      C * β * (2 * Real.pi) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  let t := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
  let M := ∑ j, |J j| * (((r j).1 : ℝ) ^ 2 + ((r j).2 : ℝ) ^ 2)
  let C := max 1 (M * Real.pi ^ 2 / 4)
  let m := mwFiniteRangeMagnetization q (fun (x : ZMod (n + 1) × ZMod (n + 1)) j =>
    mwFiniteRangeSquareShift (r j) x) J σ β b hH
  let f (k : ZMod (n + 1) × ZMod (n + 1)) :=
    (b + M * (t ^ 2 * ((k.1.val : ℝ) ^ 2 + (k.2.val : ℝ) ^ 2)))⁻¹
  have hL : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hf (k) : 0 ≤ f k := inv_nonneg.mpr (add_nonneg hb.le
    (mul_nonneg hM (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))))
  have hBudget := mw_finite_range_square_budget q J r σ hσ β b hβ hb hH
  change m ^ 2 * (∑ k, f k) ≤ β * ((n + 1 : ℕ) : ℝ) ^ 2 *
    (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q at hBudget
  have hFit : n / 2 < n + 1 := by omega
  have hCompare : merminWagnerSquareModes (n / 2) t b ≤ C * ∑ k, f k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mw_torus_triangle_sum_le _ hFit f hf) hC)
    unfold merminWagnerSquareModes
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have hiCut := (Finset.mem_Icc.mp hi).2
    have hjCut := (Finset.mem_range.mp hj).le.trans hiCut
    have hiFit := hiCut.trans_lt hFit
    have hjFit := hjCut.trans_lt hFit
    simp only [f, ZMod.val_natCast_of_lt hiFit, ZMod.val_natCast_of_lt hjFit, add_assoc]
    have hEq : t ^ 2 * ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) = (t * i) ^ 2 + (t * j) ^ 2 := by ring
    rw [hEq]
    have hCos := add_le_add
      (mw_range_quadratic_cos_bound M (t * i) hM (mw_range_half_angle hiCut))
      (mw_range_quadratic_cos_bound M (t * j) hM (mw_range_half_angle hjCut))
    rw [← mul_add, ← mul_add] at hCos
    exact mw_range_resolvent_compare hb hM (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (by linarith [Real.cos_le_one (t * i), Real.cos_le_one (t * j)]) hCos
  change m ^ 2 * (t ^ 2 * merminWagnerSquareModes (n / 2) t b) ≤ _
  rw [mul_left_comm (m ^ 2)]
  calc
    _ ≤ t ^ 2 * (m ^ 2 * (C * ∑ k, f k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCompare (sq_nonneg _)) (sq_nonneg _)
    _ = t ^ 2 * (C * (m ^ 2 * ∑ k, f k)) := by rw [mul_left_comm (m ^ 2)]
    _ ≤ t ^ 2 * (C * (β * ((n + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) *
        mwHigherSpinCasimir q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBudget hC) (sq_nonneg _)
    _ = C * β * (2 * Real.pi) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
      dsimp only [t]
      field_simp [hL.ne'] <;> ring

private theorem mw_range_line_order (W : ℕ) (t b m K : ℝ)
    (hW : 2 ≤ W) (ht : 0 < t) (hb : 0 < b) (hb₁ : b ≤ 1) (hCut : 1 ≤ t * W)
    (hBudget : m ^ 2 * merminWagnerLineResolvent W t b ≤ K) :
    m ^ 2 ≤ 4 * K * max (Real.sqrt b) (2 * t) := by
  let s := max (Real.sqrt b) (2 * t)
  have hs : 0 < s := (Real.sqrt_pos.2 hb).trans_le (le_max_left _ _)
  have hMass : b ≤ s ^ 2 := by
    rw [← Real.sq_sqrt hb.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  have hWReal : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hsCut : s ≤ t * W := max_le ((Real.sqrt_le_one.2 hb₁).trans hCut) (by
    simpa only [mul_comm (2 : ℝ) t] using mul_le_mul_of_nonneg_left hWReal ht.le)
  have hCompare : merminWagnerLineResolvent W t (s ^ 2) ≤ merminWagnerLineResolvent W t b := by
    unfold merminWagnerLineResolvent
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply Finset.sum_le_sum
    intro j _
    exact inv_anti₀ (by linarith only [hb, Real.cos_le_one (t * j)]) (add_le_add_left hMass _)
  have hFine : t ≤ Real.sqrt (s ^ 2) / 2 := by
    rw [Real.sqrt_sq hs.le]
    linarith only [show 2 * t ≤ s from le_max_right _ _]
  have hBound := merminWagner_line_fixed_field_order W t (s ^ 2) m K ht
    (sq_pos_of_pos hs) hFine (by rwa [Real.sqrt_sq hs.le])
    ((mul_le_mul_of_nonneg_left hCompare (sq_nonneg _)).trans hBudget)
  simpa only [Real.sqrt_sq hs.le] using hBound

/-- The actual finite-range ring Gibbs magnetization tends to zero jointly
along any divergent sequence of lengths and eventually positive fields tending
to zero. The signed profile may vary with the length. -/
theorem mw_finite_range_ring_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (σ : ∀ n, ZMod (N n + 1) → ℝ) (hσ : ∀ n x, σ n x ^ 2 = 1)
    (β : ℝ) (hβ : 0 < β) (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (hH : ∀ n, (mwFiniteRangeHamiltonian q (fun (x : ZMod (N n + 1)) j =>
      x + (r j : ZMod (N n + 1))) J (σ n) (b n)).IsHermitian) :
    Tendsto (fun n => mwFiniteRangeMagnetization q (fun (x : ZMod (N n + 1)) j =>
      x + (r j : ZMod (N n + 1))) J (σ n) β (b n) (hH n)) atTop (𝓝 0) := by
  let t (n : ℕ) := 2 * Real.pi / ((N n + 1 : ℕ) : ℝ)
  let M := ∑ j, |J j| * (r j : ℝ) ^ 2
  let C := max 1 (M * Real.pi ^ 2 / 4)
  let K := C * β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q
  have ht : Tendsto t atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp
      ((tendsto_add_atTop_nat 1).comp hN)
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
  filter_upwards [hN.eventually (eventually_ge_atTop (4 : ℕ)), hbPos, hbOne] with n hn hbₙ hb₁
  have htₙ : 0 < t n := by dsimp [t]; positivity
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt
    (mw_range_line_order (N n / 2) (t n) (b n) _ K (by omega) htₙ hbₙ hb₁
      (mw_range_half_cut (by omega))
      (mw_finite_range_ring_cos_budget q (N n) J r (σ n) (hσ n) β (b n) hβ hbₙ (hH n)))

/-- The actual finite-range square-torus Gibbs magnetization tends to zero
jointly along any divergent sequence of side lengths and eventually positive
fields tending to zero. The signed profile may vary with the side length. -/
theorem mw_finite_range_square_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ × ℤ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (σ : ∀ n, ZMod (N n + 1) × ZMod (N n + 1) → ℝ) (hσ : ∀ n x, σ n x ^ 2 = 1)
    (β : ℝ) (hβ : 0 < β) (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (hH : ∀ n, (mwFiniteRangeHamiltonian q (fun (x : ZMod (N n + 1) × ZMod (N n + 1)) j =>
      mwFiniteRangeSquareShift (r j) x) J (σ n) (b n)).IsHermitian) :
    Tendsto (fun n => mwFiniteRangeMagnetization q (fun (x : ZMod (N n + 1) × ZMod (N n + 1)) j =>
      mwFiniteRangeSquareShift (r j) x) J (σ n) β (b n) (hH n)) atTop (𝓝 0) := by
  let t (n : ℕ) := 2 * Real.pi / ((N n + 1 : ℕ) : ℝ)
  let M := ∑ j, |J j| * (((r j).1 : ℝ) ^ 2 + ((r j).2 : ℝ) ^ 2)
  let C := max 1 (M * Real.pi ^ 2 / 4)
  let K := C * β * (2 * Real.pi) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q
  let m (n : ℕ) := mwFiniteRangeMagnetization q (fun (x : ZMod (N n + 1) × ZMod (N n + 1)) j =>
    mwFiniteRangeSquareShift (r j) x) J (σ n) β (b n) (hH n)
  let scale (n : ℕ) := b n + 2 * t n ^ 2
  have ht : Tendsto t atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp
      ((tendsto_add_atTop_nat 1).comp hN)
  have hScale : Tendsto scale atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, ?_⟩
    · simpa only [scale, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using
        hb.add ((ht.pow 2).const_mul (2 : ℝ))
    · filter_upwards [hbPos] with n hbₙ
      change 0 < b n + 2 * t n ^ 2
      exact add_pos_of_pos_of_nonneg hbₙ (by positivity)
  have hLog : Tendsto (fun n => Real.log (scale n)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hScale
  have hFinal : ∀ᶠ n in atTop, (m n) ^ 2 * (-Real.log (scale n)) ≤ 6 * K := by
    filter_upwards [hbPos, hN.eventually (eventually_ge_atTop (3 : ℕ))] with n hbₙ hn
    have htₙ : 0 < t n := by dsimp [t]; positivity
    have hCut : 1 ≤ t n * ((N n / 2 + 1 : ℕ) : ℝ) := by
      have hHalf := mw_range_half_cut hn
      change 1 ≤ t n * ((N n / 2 : ℕ) : ℝ) at hHalf
      exact hHalf.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ (N n / 2)) htₙ.le)
    have hLogEst := mw_square_joint_log_lower (N n / 2) (t n) (b n) htₙ hbₙ hCut
    have hBudget := mw_finite_range_square_cos_budget q (N n) J r (σ n) (hσ n) β (b n) hβ hbₙ (hH n)
    change (m n) ^ 2 * (t n ^ 2 * merminWagnerSquareModes (N n / 2) (t n) (b n)) ≤ K at hBudget
    calc
      _ ≤ (m n) ^ 2 * (6 * t n ^ 2 * merminWagnerSquareModes (N n / 2) (t n) (b n)) :=
        mul_le_mul_of_nonneg_left hLogEst (sq_nonneg _)
      _ = 6 * ((m n) ^ 2 * (t n ^ 2 * merminWagnerSquareModes (N n / 2) (t n) (b n))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (by norm_num)
  change Tendsto m atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let B := max 0 (6 * K / ε ^ 2)
  have hLarge : ∀ᶠ n in atTop, B < -Real.log (scale n) := by
    filter_upwards [hLog.eventually (eventually_lt_atBot (-B))] with n hn
    change Real.log (scale n) < -B at hn
    linarith only [hn]
  filter_upwards [hFinal, hLarge] with n hBound hLargeₙ
  have hPos : 0 < -Real.log (scale n) := (le_max_left _ _).trans_lt hLargeₙ
  have hStrict : 6 * K < ε ^ 2 * (-Real.log (scale n)) := by
    have hDiv : 6 * K / ε ^ 2 < -Real.log (scale n) := (le_max_right _ _).trans_lt hLargeₙ
    simpa only [mul_comm (-Real.log (scale n))] using (div_lt_iff₀ (sq_pos_of_pos hε)).mp hDiv
  have hSquare : (m n) ^ 2 < ε ^ 2 :=
    lt_of_mul_lt_mul_right (hBound.trans_lt hStrict) hPos.le
  rw [Real.dist_eq, sub_zero]
  by_contra! h
  exact (not_le_of_gt hSquare) (by simpa only [sq_abs] using pow_le_pow_left₀ hε.le h 2)

end Coelestis.CriticalPhenomena
