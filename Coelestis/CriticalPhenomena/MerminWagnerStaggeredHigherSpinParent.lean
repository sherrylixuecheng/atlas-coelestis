import Coelestis.CriticalPhenomena.MerminWagnerHigherSpinParent

/-!
# CP-11 · Higher-spin isotropic antiferromagnet in a staggered field

The local spin is `q / 2`. The exchange has positive sign in the Hamiltonian
with unit magnitude. A real profile of magnitude one couples to the local
third spin component as a longitudinal source. Even rings and square tori
use the parity character of the site or of the sum of the two coordinates.
The finite Gibbs bound and the zero-field limit apply to the resulting
staggered magnetization.
-/

set_option autoImplicit false
open Matrix Filter CertifiedGaps
open scoped Matrix ComplexConjugate BigOperators Topology

namespace Coelestis.CriticalPhenomena

section Hamiltonian

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]

/-- Unit-coupling antiferromagnetic exchange in a signed longitudinal source. -/
noncomputable def mwHigherSpinAntiferroHamiltonian (q : ℕ) (src dst : A → V)
    (σ : V → ℝ) (b : ℝ) : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  let X (i : V) := mwHigherSpinSite i (mwHigherSpinX q)
  let Y (i : V) := mwHigherSpinSite i (mwHigherSpinY q)
  let Z (i : V) := mwHigherSpinSite i (mwHigherSpinZ q)
  (∑ e, (X (src e) * X (dst e) + Y (src e) * Y (dst e) + Z (src e) * Z (dst e))) +
    ∑ i, ((b * σ i : ℝ) : ℂ) • (-Z i)

/-- Signed Gibbs magnetization of the antiferromagnet, divided by the number of sites. -/
noncomputable def mwHigherSpinAntiferroMagnetization (q : ℕ) (src dst : A → V)
    (σ : V → ℝ) (β b : ℝ) (hH : (mwHigherSpinAntiferroHamiltonian q src dst σ b).IsHermitian) : ℝ :=
  let c := (Unitary.conjStarAlgAut ℂ (Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ)
    hH.eigenvectorUnitary).symm
  let E := hH.eigenvalues
  let p := fun i => Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)
  (mwAverage p (c (∑ i, (σ i : ℂ) • mwHigherSpinSite i (mwHigherSpinZ q)))).re /
    (Fintype.card V : ℝ)

end Hamiltonian

/-- Parity character at a site of an even periodic one-dimensional lattice. -/
def mwEvenRingSign {L : ℕ} (hL : 2 ∣ L) (x : ZMod L) : ℝ :=
  if ZMod.castHom hL (ZMod 2) x = 0 then 1 else -1

/-- Parity character of the coordinate sum on an even square torus. -/
def mwEvenSquareSign {L : ℕ} (hL : 2 ∣ L) (x : ZMod L × ZMod L) : ℝ :=
  mwEvenRingSign hL (x.1 + x.2)

/-- Gibbs magnetization of the concrete higher-spin antiferromagnetic ring in a staggered field. -/
noncomputable def mwHigherSpinStaggeredRingMagnetization {L : ℕ} [NeZero L] (hEven : 2 ∣ L) (q : ℕ) (β b : ℝ)
    (hH : (mwHigherSpinAntiferroHamiltonian q (id : ZMod L → ZMod L)
      (fun x => x + 1) (mwEvenRingSign hEven) b).IsHermitian) : ℝ :=
  mwHigherSpinAntiferroMagnetization q id (fun x => x + 1) (mwEvenRingSign hEven) β b hH

/-- Gibbs magnetization of the concrete higher-spin antiferromagnetic square torus in a staggered field. -/
noncomputable def mwHigherSpinStaggeredSquareMagnetization {L : ℕ} [NeZero L] (hEven : 2 ∣ L) (q : ℕ) (β b : ℝ)
    (hH : (mwHigherSpinAntiferroHamiltonian q (mwSquareBondSource (L := L))
      mwSquareBondTarget (mwEvenSquareSign hEven) b).IsHermitian) : ℝ :=
  mwHigherSpinAntiferroMagnetization q mwSquareBondSource mwSquareBondTarget (mwEvenSquareSign hEven) β b hH

/-- Checkerboard signs square to one and reverse across every nearest-neighbor bond. -/
theorem mw_even_checkerboard_signs {L : ℕ} (hL : 2 ∣ L) :
    (∀ x : ZMod L, mwEvenRingSign hL x ^ 2 = 1) ∧
    (∀ x : ZMod L, mwEvenRingSign hL (x + 1) = -mwEvenRingSign hL x) ∧
    (∀ x : ZMod L × ZMod L, mwEvenSquareSign hL x ^ 2 = 1) ∧
    (∀ x : ZMod L × ZMod L, mwEvenSquareSign hL (x + (1, 0)) = -mwEvenSquareSign hL x) ∧
    (∀ x : ZMod L × ZMod L, mwEvenSquareSign hL (x + (0, 1)) = -mwEvenSquareSign hL x) := by
  let p := ZMod.castHom hL (ZMod 2)
  have hSq (x : ZMod L) : mwEvenRingSign hL x ^ 2 = 1 := by
    unfold mwEvenRingSign
    split_ifs <;> norm_num
  have hFlip (x : ZMod L) : mwEvenRingSign hL (x + 1) = -mwEvenRingSign hL x := by
    have hAdd : p (x + 1) = p x + 1 := by rw [map_add, map_one]
    change (if p (x + 1) = 0 then (1 : ℝ) else -1) =
      -(if p x = 0 then (1 : ℝ) else -1)
    rw [hAdd]
    have hOne : (1 : ZMod 2) ≠ 0 := by decide
    have hTwo : (1 : ZMod 2) + 1 = 0 := by decide
    have hCases (a : ZMod 2) : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hCases (p x) with hZero | hUnit
    · rw [hZero, zero_add, if_neg hOne, if_pos rfl]
    · rw [hUnit, hTwo, if_pos rfl, if_neg hOne, neg_neg]
  refine ⟨hSq, hFlip, fun x => hSq (x.1 + x.2), ?_, ?_⟩
  · intro x
    unfold mwEvenSquareSign
    rw [Prod.fst_add, Prod.snd_add]
    simpa only [add_zero, add_right_comm x.1 (1 : ZMod L) x.2] using hFlip (x.1 + x.2)
  · intro x
    unfold mwEvenSquareSign
    rw [Prod.fst_add, Prod.snd_add]
    simpa only [add_zero, ← add_assoc] using hFlip (x.1 + x.2)

section Tensor

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

private theorem mwAFSite_comm_self (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) (i j : V) :
    mwHigherSpinSite i A * mwHigherSpinSite j A = mwHigherSpinSite j A * mwHigherSpinSite i A := by
  by_cases hij : i = j
  · rw [hij]
  · exact mwHigherSpinSite_mul_comm_of_ne hij A A

end Tensor

section Average

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def mwAFRealAverage (p : ι → ℝ) : Matrix ι ι ℂ →ₗ[ℝ] ℝ where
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
private theorem mw_af_average_real_smul (p : ι → ℝ) (t : ℝ) (A : Matrix ι ι ℂ) :
    mwAFRealAverage p ((t : ℂ) • A) = t * mwAFRealAverage p A := by
  change mwAFRealAverage p (t • A) = t • mwAFRealAverage p A
  exact map_smul _ _ _

private theorem mw_af_average_one (p : ι → ℝ) (hp : ∑ i, p i = 1) :
    mwAFRealAverage p 1 = 1 := by
  simpa [mwAFRealAverage, mwAverage, Complex.real_smul, Complex.re_sum] using hp

omit [DecidableEq ι] in
private theorem mw_af_average_adjoint (p : ι → ℝ) (A : Matrix ι ι ℂ) :
    mwAFRealAverage p Aᴴ = mwAFRealAverage p A := by
  simp only [mwAFRealAverage, LinearMap.coe_mk, AddHom.coe_mk, mwAverage, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_ofReal_mul, Complex.conj_re]

omit [DecidableEq ι] in
private theorem mw_af_intensity_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A : Matrix ι ι ℂ) : 0 ≤ mwAFRealAverage p (Aᴴ * A + A * Aᴴ) := by
  change 0 ≤ (mwAverage p (Aᴴ * A + A * Aᴴ)).re
  rw [mw_anticommutator]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (hp i) (hp j)) (sq_nonneg _)

private theorem mw_af_average_square_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A : Matrix ι ι ℂ) (hA : Aᴴ = A) : 0 ≤ mwAFRealAverage p (A * A) := by
  have h := mw_af_intensity_nonneg p hp A
  rw [hA, map_add] at h
  linarith only [h]


private theorem mw_af_product_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A B : Matrix ι ι ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) (c : ℝ)
    (hAA : mwAFRealAverage p (A * A) ≤ c)
    (hBB : mwAFRealAverage p (B * B) ≤ c) :
    mwAFRealAverage p (A * B) ≤ c := by
  have hAB : mwAFRealAverage p (B * A) = mwAFRealAverage p (A * B) := by
    simpa [Matrix.conjTranspose_mul, hA, hB] using mw_af_average_adjoint p (A * B)
  have h := mw_af_average_square_nonneg p hp (A - B)
    (by rw [Matrix.conjTranspose_sub, hA, hB])
  rw [sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, hAB] at h
  linarith only [h, hAA, hBB]

private theorem mw_af_field_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (A : Matrix ι ι ℂ) (hA : Aᴴ = A) (c : ℝ)
    (hAA : mwAFRealAverage p (A * A) ≤ c) :
    mwAFRealAverage p A ≤ 1 + c := by
  have h := mw_af_average_square_nonneg p hp (A - 1)
    (by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA])
  rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul, map_sub, map_sub, map_sub,
    mw_af_average_one p hs] at h
  have hTriple : 0 ≤ mwAFRealAverage p (A * A) := mw_af_average_square_nonneg p hp A hA
  linarith only [h, hAA, hTriple]


private theorem mw_af_pair_lower (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A B : Matrix ι ι ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) (c : ℝ)
    (hAA : mwAFRealAverage p (A * A) ≤ c)
    (hBB : mwAFRealAverage p (B * B) ≤ c) :
    -mwAFRealAverage p (A * B) ≤ c := by
  have hNeg : (-A)ᴴ = -A := by rw [Matrix.conjTranspose_neg, hA]
  have hNegSq : (-A) * (-A) = A * A := neg_mul_neg _ _
  have h := mw_af_product_bound p hp (-A) B hNeg hB c (by rwa [hNegSq]) hBB
  simpa only [neg_mul, map_neg] using h

private theorem mw_af_signed_field (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hpTotal : ∑ i, p i = 1) (A : Matrix ι ι ℂ) (hA : Aᴴ = A)
    (r c : ℝ) (hr : r ^ 2 = 1) (hAA : mwAFRealAverage p (A * A) ≤ c) :
    r * mwAFRealAverage p A ≤ 1 + c := by
  have hr' : (r : ℂ) * (r : ℂ) = 1 := by
    exact_mod_cast ((pow_two r).symm.trans hr)
  have hHerm : (((r : ℂ) • A)ᴴ) = (r : ℂ) • A := by
    simp only [Matrix.conjTranspose_smul, hA, Complex.star_def, Complex.conj_ofReal]
  have hSquare : ((r : ℂ) • A) * ((r : ℂ) • A) = A * A := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hr', one_smul]
  have h := mw_af_field_bound p hp hpTotal _ hHerm c (by rwa [hSquare])
  rwa [mw_af_average_real_smul] at h

end Average

section FiniteGibbs

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]

/-- The antiferromagnetic Hamiltonian with a real source profile is Hermitian. -/
theorem mw_higher_spin_antiferro_hermitian (q : ℕ) (src dst : A → V) (σ : V → ℝ) (b : ℝ) :
    (mwHigherSpinAntiferroHamiltonian q src dst σ b).IsHermitian := by
  obtain ⟨hX, hY, hZ, _, _, _⟩ := mw_higher_spin_cartesian q
  have hBond (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) (hA : Aᴴ = A) (x y : V) :
      (mwHigherSpinSite x A * mwHigherSpinSite y A)ᴴ =
        mwHigherSpinSite x A * mwHigherSpinSite y A := by
    rw [Matrix.conjTranspose_mul, mwHigherSpinSite_adjoint, mwHigherSpinSite_adjoint,
      hA, mwAFSite_comm_self A y x]
  unfold Matrix.IsHermitian mwHigherSpinAntiferroHamiltonian
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hBond _ hX, hBond _ hY,
    hBond _ hZ, mwHigherSpinSite_adjoint, hZ]

/-- Infrared budget for the actual finite antiferromagnetic Gibbs state with a
unit-magnitude signed field. The exchange estimate uses both signs of the
two-site correlator, and the source term uses the signed one-site moment. -/
theorem mw_higher_spin_antiferro_gibbs_budget [Nonempty V] {K : Type*} [Fintype K]
    (q : ℕ) (src dst : A → V) (σ : V → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    (hH : (mwHigherSpinAntiferroHamiltonian q src dst σ b).IsHermitian)
    (u : K → V → ℂ) (hu : ∀ k i, ‖u k i‖ = 1)
    (horth : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (Fintype.card V : ℂ) else 0)
    (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hdisp : ∀ k, (∑ e, ‖u k (src e) - u k (dst e)‖ ^ 2) ≤ (Fintype.card V : ℝ) * a k) :
    (mwHigherSpinAntiferroMagnetization q src dst σ β b hH) ^ 2 * (∑ k, (b + a k)⁻¹) ≤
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
  let F := mwAFRealAverage p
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
    have hXpos := mw_af_average_square_nonneg p hp0 _ (hs.herm i)
    have hZpos := mw_af_average_square_nonneg p hp0 _ (hZ i)
    have heq := congrArg F (hCas i)
    rw [map_add, map_add, mw_af_average_real_smul, mw_af_average_one p hpTotal, mul_one] at heq
    linarith only [heq, hXpos, hZpos]
  have hLocalZ (i : V) : F (Z i * Z i) ≤ C := by
    have hXpos := mw_af_average_square_nonneg p hp0 _ (hs.herm i)
    have hYpos := mw_af_average_square_nonneg p hp0 _ (hY i)
    have heq := congrArg F (hCas i)
    rw [map_add, map_add, mw_af_average_real_smul, mw_af_average_one p hpTotal, mul_one] at heq
    linarith only [heq, hXpos, hYpos]
  have hBond (i j : V) : -F (Y i * Y j + Z i * Z j) ≤ κ := by
    rw [map_add]
    have hy := mw_af_pair_lower p hp0 _ _ (hY i) (hY j) C (hLocalY i) (hLocalY j)
    have hz := mw_af_pair_lower p hp0 _ _ (hZ i) (hZ j) C (hLocalZ i) (hLocalZ j)
    dsimp [κ]
    change -(mwAFRealAverage p (Y i * Y j) + mwAFRealAverage p (Z i * Z j)) ≤ _
    linarith only [hy, hz]
  have hField (i : V) : σ i * F (Z i) ≤ κ := by
    have h := mw_af_signed_field p hp0 hpTotal _ (hZ i) (σ i) C (hσ i) (hLocalZ i)
    dsimp [κ]
    change σ i * mwAFRealAverage p (Z i) ≤ _
    linarith only [h, hC]
  have hEnergy :
      (∑ e, (X (src e) * X (dst e) + Y (src e) * Y (dst e) + Z (src e) * Z (dst e))) +
        ∑ i, ((b * σ i : ℝ) : ℂ) • (-Z i) = diagonal (fun i => (E i : ℂ)) := by
    calc
      _ = c (mwHigherSpinAntiferroHamiltonian q src dst σ b) := by
        simp only [mwHigherSpinAntiferroHamiltonian, X, Y, Z, X₀, Y₀, Z₀,
          map_add, map_sum, map_neg, map_mul, map_smul]
      _ = _ := (congrArg c hH.spectral_theorem).trans (StarAlgEquiv.symm_apply_apply _ _)
  let d (k : K) := v * κ * (b + a k)
  have hd (k : K) : 0 < d k := mul_pos (mul_pos hv hκ) (add_pos_of_pos_of_nonneg hb (ha k))
  have hDouble (k : K) : F ⁅mwSpinMode (u k) X,
      ⁅diagonal (fun i => (E i : ℂ)), (mwSpinMode (u k) X)ᴴ⁆⁆ ≤ d k := by
    rw [← hEnergy]
    let P := mwSpinMode (u k) X
    let D : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ →+ _ :=
      AddMonoidHom.mk' (fun M => ⁅P, ⁅M, Pᴴ⁆⁆) (fun B G => by
        simp only [Ring.lie_def, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
        abel)
    have hExchange := mw_exchange_sum src dst (fun _ => -1) 0 hs (u k)
    dsimp only at hExchange
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, neg_neg,
      Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero] at hExchange
    have hSrc (i : V) : D (((b * σ i : ℝ) : ℂ) • (-Z i)) =
        ((b * σ i : ℝ) : ℂ) • Z i := by
      have h := mw_field_double hs (u k) i
      simp only [hu k i, one_pow, Complex.ofReal_one, one_smul] at h
      have hWeighted (r : ℂ) (A : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ) :
          D (r • A) = r • D A := by
        change ⁅P, ⁅r • A, Pᴴ⁆⁆ = r • ⁅P, ⁅A, Pᴴ⁆⁆
        simp only [Ring.lie_def, ← smul_sub, smul_mul_assoc, mul_smul_comm]
      exact (hWeighted _ _).trans (congrArg ((((b * σ i : ℝ) : ℂ) • ·)) h)
    change F (D ((∑ e, (X (src e) * X (dst e) + Y (src e) * Y (dst e) + Z (src e) * Z (dst e))) +
      ∑ i, ((b * σ i : ℝ) : ℂ) • (-Z i))) ≤ d k
    have hSourceSum : D (∑ i, ((b * σ i : ℝ) : ℂ) • (-Z i)) =
        ∑ i, D (((b * σ i : ℝ) : ℂ) • (-Z i)) := map_sum D _ _
    rw [map_add, hSourceSum]
    change F (⁅P, ⁅(∑ e, (X (src e) * X (dst e) + Y (src e) * Y (dst e) + Z (src e) * Z (dst e))), Pᴴ⁆⁆ +
      ∑ i, D (((b * σ i : ℝ) : ℂ) • (-Z i))) ≤ d k
    rw [hExchange]
    have hSmul (r : ℝ) (A : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ) :
        F ((r : ℂ) • A) = r * F A := mw_af_average_real_smul p r A
    simp only [hSrc, map_add, map_sum, map_neg, hSmul, ← mul_neg, mul_assoc]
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
  have hBudget := mw_signed_gibbs_budget hs p E β hβ hp hgibbs σ hσ
    u hu v C hv.le horthReal hY hLocalY d hd hDouble
  let M := F (∑ i, (σ i : ℂ) • Z i)
  let R := ∑ k, (b + a k)⁻¹
  have hScale : ∑ k, (d k)⁻¹ = (v * κ)⁻¹ * R := by
    simp only [d, R, mul_inv, Finset.mul_sum]
  have hm : mwHigherSpinAntiferroMagnetization q src dst σ β b hH = M / v := by
    change (mwAverage p (c (∑ i, (σ i : ℂ) • Z₀ i))).re / v =
      (mwAverage p (∑ i, (σ i : ℂ) • Z i)).re / v
    simp only [map_sum, map_smul, Z]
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

/-- The staggered-field ring bound is uniform in the number of sites. -/
theorem mw_higher_spin_staggered_ring_finite {L : ℕ} [NeZero L] (hEven : 2 ∣ L) (q : ℕ) (β b : ℝ)
    (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L)
    (hH : (mwHigherSpinAntiferroHamiltonian q (id : ZMod L → ZMod L)
      (fun x => x + 1) (mwEvenRingSign hEven) b).IsHermitian) :
    let a := 2 * Real.pi / (L : ℝ)
    (mwHigherSpinStaggeredRingMagnetization hEven q β b hH) ^ 2 * merminWagnerLineResolvent N a b ≤
      β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  let t := 2 * Real.pi / (L : ℝ)
  let w (n : ℕ) := 2 * (1 - Real.cos (t * n))
  let m := mwHigherSpinStaggeredRingMagnetization hEven q β b hH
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
  have hBudget := mw_higher_spin_antiferro_gibbs_budget q (id : ZMod L → ZMod L) (fun x => x + 1)
    (mwEvenRingSign hEven) (mw_even_checkerboard_signs hEven).1 β b hβ hb hH mwRingCharacter mw_ring_character_norm horth (fun k => w k.val)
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

/-- The staggered-field square-torus bound is uniform in side length. -/
theorem mw_higher_spin_staggered_square_finite {L : ℕ} [NeZero L] (hEven : 2 ∣ L) (q : ℕ) (β b : ℝ)
    (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L)
    (hH : (mwHigherSpinAntiferroHamiltonian q (mwSquareBondSource (L := L))
      mwSquareBondTarget (mwEvenSquareSign hEven) b).IsHermitian) :
    let a := 2 * Real.pi / (L : ℝ)
    (mwHigherSpinStaggeredSquareMagnetization hEven q β b hH) ^ 2 * (a ^ 2 * merminWagnerSquareModes N a b) ≤
      β * (2 * Real.pi) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q := by
  let t := 2 * Real.pi / (L : ℝ)
  let w (n : ℕ) := 2 * (1 - Real.cos (t * n))
  let m := mwHigherSpinStaggeredSquareMagnetization hEven q β b hH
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
  have hBudget := mw_higher_spin_antiferro_gibbs_budget q mwSquareBondSource mwSquareBondTarget
    (mwEvenSquareSign hEven) (mw_even_checkerboard_signs hEven).2.2.1 β b hβ hb hH mwTorusCharacter mw_torus_character_norm horth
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


private theorem mw_higher_spin_staggered_ring_joint_bound (q n : ℕ) (β b : ℝ)
    (hβ : 0 < β) (hb : 0 < b) (hbOne : b ≤ 1) (hn : 2 ≤ n)
    (hH : (mwHigherSpinAntiferroHamiltonian q (id : ZMod (2 * (n + 1)) → ZMod (2 * (n + 1)))
      (fun x => x + 1) (mwEvenRingSign ⟨n + 1, rfl⟩) b).IsHermitian) :
    let t := 2 * Real.pi / ((2 * (n + 1) : ℕ) : ℝ)
    let K := β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q
    (mwHigherSpinStaggeredRingMagnetization ⟨n + 1, rfl⟩ q β b hH) ^ 2 ≤
      4 * K * max (Real.sqrt b) (2 * t) := by
  let K := β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q
  let t : ℝ := 2 * Real.pi / ((2 * (n + 1) : ℕ) : ℝ)
  let m := mwHigherSpinStaggeredRingMagnetization ⟨n + 1, rfl⟩ q β b hH
  let s := max (Real.sqrt b) (2 * t)
  have hDen : 0 < ((2 * (n + 1) : ℕ) : ℝ) := by positivity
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
    nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ 2 * Real.pi - 2 by linarith [Real.pi_gt_three])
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
      (mw_higher_spin_staggered_ring_finite ⟨n + 1, rfl⟩ q β b hβ hb n (by omega) hH)
  have hFine : t ≤ Real.sqrt (s ^ 2) / 2 := by
    rw [Real.sqrt_sq hs.le]
    linarith only [show 2 * t ≤ s from le_max_right _ _]
  have hBound := merminWagner_line_fixed_field_order n t (s ^ 2) (m)
    (K) hq (sq_pos_of_pos hs) hFine (by rwa [Real.sqrt_sq hs.le]) hBudget
  calc
    _ ≤ 4 * (K) * Real.sqrt (s ^ 2) := hBound
    _ = _ := by rw [Real.sqrt_sq hs.le]

/-- The staggered Gibbs magnetization vanishes on diverging even rings along
every eventually positive field sequence tending to zero. -/
theorem mw_higher_spin_staggered_ring_zero_field (q : ℕ) (β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (hH : ∀ n, (mwHigherSpinAntiferroHamiltonian q
      (id : ZMod (2 * (n + 1)) → ZMod (2 * (n + 1))) (fun x => x + 1)
      (mwEvenRingSign ⟨n + 1, rfl⟩) (b n)).IsHermitian) :
    Tendsto (fun n => mwHigherSpinStaggeredRingMagnetization ⟨n + 1, rfl⟩ q β (b n) (hH n))
      atTop (𝓝 0) := by
  let t (n : ℕ) := 2 * Real.pi / ((2 * (n + 1) : ℕ) : ℝ)
  let K := β * (2 * Real.pi) * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q
  have hSize : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * (n + 1); omega) tendsto_id
  have ht : Tendsto t atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp hSize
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
  exact Real.abs_le_sqrt (mw_higher_spin_staggered_ring_joint_bound q n β (b n) hβ hbₙ hb₁ hn (hH n))

/-- The staggered Gibbs magnetization vanishes on diverging even square tori
along every eventually positive field sequence tending to zero. -/
theorem mw_higher_spin_staggered_square_zero_field (q : ℕ) (β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (hH : ∀ n, (mwHigherSpinAntiferroHamiltonian q
      (mwSquareBondSource (L := 2 * (n + 1))) mwSquareBondTarget
      (mwEvenSquareSign ⟨n + 1, rfl⟩) (b n)).IsHermitian) :
    Tendsto (fun n => mwHigherSpinStaggeredSquareMagnetization ⟨n + 1, rfl⟩ q β (b n) (hH n))
      atTop (𝓝 0) := by
  let t (n : ℕ) := 2 * Real.pi / ((2 * (n + 1) : ℕ) : ℝ)
  let K := β * (2 * Real.pi) ^ 2 * (2 * (1 + mwHigherSpinCasimir q)) * mwHigherSpinCasimir q
  have hSize : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * (n + 1); omega) tendsto_id
  have ht : Tendsto t atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp hSize
  refine mw_square_joint_limit_of_budget t b _ K ht hb ?_
  filter_upwards [hbPos] with n hbₙ
  have hDen : 0 < ((2 * (n + 1) : ℕ) : ℝ) := by positivity
  have hCut : 1 ≤ t n * ((n + 1 : ℕ) : ℝ) := by
    have hEq : t n * ((n + 1 : ℕ) : ℝ) = Real.pi := by
      dsimp [t]
      push_cast
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity] <;> ring
    rw [hEq]
    linarith [Real.pi_gt_three]
  exact ⟨div_pos (by positivity) hDen, hbₙ, hCut,
    mw_higher_spin_staggered_square_finite ⟨n + 1, rfl⟩ q β (b n) hβ hbₙ n
      (by omega) (hH n)⟩

end Coelestis.CriticalPhenomena
