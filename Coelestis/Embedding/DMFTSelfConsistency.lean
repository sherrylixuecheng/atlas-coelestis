import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic

/-!
# EM-07 · DMFT self-consistency, finite-bath form (proofs)

Proofs of the statements in `CoelestisStatements/Embedding/DMFTSelfConsistency.lean`; see that
file for the physics, the setting and what is not covered. Definitions are repeated verbatim.

**Proof sketch.**
* Anti-Herglotz property (with the standard mathematical convention):
  `Im (1/(z − ε)) = −Im z / |z − ε|²` termwise (`Complex.inv_im`), so
  `Im Δ(z) = −Im z · Σ_l |V_l|²/|z − ε_l|²`; in the same way `Im 𝒢₀(z)⁻¹ = Im z (1 + …) ≠ 0`.
* Schur complement: the vector `x` with `x_d = g := (z + μ − Δ(z))⁻¹`, `x_l = V̄_l g/(z − ε_l)`
  solves `(z − H) x = e_d`. The kernel of `z − H` is trivial by the same elimination (the bath
  rows give `y_l = V̄_l y_d/(z − ε_l)`, the impurity row then gives `(z + μ − Δ) y_d = 0`), so
  `z − H` is invertible (`Matrix.mulVec_injective_iff_isUnit`) and `(z − H)⁻¹ e_d = x`.
* `Im G_loc < 0`: each term `(z + μ − ε_k − Σ)⁻¹` has negative imaginary part.
* The Dyson-form equation is `G_imp⁻¹ = G_loc⁻¹` after substituting `Σ = 𝒢₀⁻¹ − G_imp⁻¹`, which is
  equivalent to `G_imp = G_loc` by `inv_inj`.

Catalogue id EM-07 (propositions EM-07.1–EM-07.6).
-/

namespace Coelestis.Embedding

open Matrix

variable {L : Type*} [Fintype L]

/-- **Hybridization function** of a finite bath with real levels `ε l` and complex couplings
`V l` to the impurity: `Δ(z) = Σ_l |V_l|² / (z − ε_l)`. -/
noncomputable def hybridization (ε : L → ℝ) (V : L → ℂ) (z : ℂ) : ℂ :=
  ∑ l, (Complex.normSq (V l) : ℂ) / (z - ε l)

/-- Inverse of the Weiss (noninteracting impurity) Green's function, `𝒢₀(z)⁻¹ = z + μ − Δ(z)`. -/
noncomputable def weissInv (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) (z : ℂ) : ℂ :=
  z + μ - hybridization ε V z

/-- One-body Hamiltonian matrix of the Anderson impurity model with a finite bath, on the orbitals
`Unit ⊕ L` (the impurity orbital `Sum.inl ()` first, then the bath orbitals): impurity level `−μ`,
impurity–bath hopping `H_{d,l} = V_l`, `H_{l,d} = V̄_l`, and diagonal bath levels `ε_l`. -/
def andersonMatrix [DecidableEq L] (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) :
    Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => -(μ : ℂ)) (Matrix.of fun _ l => V l)
    (Matrix.of fun l _ => star (V l)) (Matrix.diagonal fun l => (ε l : ℂ))

private theorem sub_real_ne_zero_of_im {z : ℂ} (hz : z.im ≠ 0) (e : ℝ) : z - e ≠ 0 := by
  intro h
  apply hz
  have := congrArg Complex.im h
  simpa using this

/-- Imaginary part of the hybridization function:
`Im Δ(z) = −Im z · Σ_l |V_l|² / |z − ε_l|²`. -/
theorem hybridization_im (ε : L → ℝ) (V : L → ℂ) (z : ℂ) :
    (hybridization ε V z).im = -z.im * ∑ l, Complex.normSq (V l) / Complex.normSq (z - ε l) := by
  unfold hybridization
  rw [Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re]
  simp
  ring

/-- **EM-07.1 · The hybridization function is anti-Herglotz.** For `Im z > 0`, `Im Δ(z) ≤ 0`. -/
theorem hybridization_im_nonpos (ε : L → ℝ) (V : L → ℂ) {z : ℂ} (hz : 0 < z.im) :
    (hybridization ε V z).im ≤ 0 := by
  rw [hybridization_im]
  have : 0 ≤ ∑ l, Complex.normSq (V l) / Complex.normSq (z - ε l) :=
    Finset.sum_nonneg fun l _ => div_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  nlinarith

/-- Imaginary part of the inverse Weiss function:
`Im 𝒢₀(z)⁻¹ = Im z · (1 + Σ_l |V_l|² / |z − ε_l|²)`. -/
theorem weissInv_im (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) (z : ℂ) :
    (weissInv μ ε V z).im = z.im * (1 + ∑ l, Complex.normSq (V l) / Complex.normSq (z - ε l)) := by
  unfold weissInv
  rw [Complex.sub_im, hybridization_im]
  simp
  ring

/-- **EM-07.2 · The Weiss function is finite off the real axis.** For `Im z ≠ 0` and real `μ`,
`z + μ − Δ(z) ≠ 0`. -/
theorem weissInv_ne_zero (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    weissInv μ ε V z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [weissInv_im, Complex.zero_im] at him
  have : 0 ≤ ∑ l, Complex.normSq (V l) / Complex.normSq (z - ε l) :=
    Finset.sum_nonneg fun l _ => div_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rcases mul_eq_zero.1 him with h1 | h1
  · exact hz h1
  · linarith

private theorem resolvent_mulVec_inl [DecidableEq L] (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) (z : ℂ)
    (y : Unit ⊕ L → ℂ) :
    ((z • (1 : Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ) - andersonMatrix μ ε V) *ᵥ y) (Sum.inl ()) =
      (z + μ) * y (Sum.inl ()) - ∑ l, V l * y (Sum.inr l) := by
  simp [andersonMatrix, mulVec, dotProduct, Fintype.sum_sum_type, sub_mul, Matrix.one_apply,
    Finset.sum_sub_distrib]
  ring

private theorem resolvent_mulVec_inr [DecidableEq L] (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) (z : ℂ)
    (y : Unit ⊕ L → ℂ) (l : L) :
    ((z • (1 : Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ) - andersonMatrix μ ε V) *ᵥ y) (Sum.inr l) =
      -(star (V l)) * y (Sum.inl ()) + (z - ε l) * y (Sum.inr l) := by
  simp [andersonMatrix, mulVec, dotProduct, Fintype.sum_sum_type, sub_mul, Matrix.one_apply,
    Finset.sum_sub_distrib, Matrix.diagonal_apply]
  ring

/-- `z − H` is invertible for the Anderson one-body matrix `H` when `Im z ≠ 0`. -/
theorem anderson_resolvent_isUnit [DecidableEq L] (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) {z : ℂ}
    (hz : z.im ≠ 0) :
    IsUnit (z • (1 : Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ) - andersonMatrix μ ε V) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  have h0 : (z • (1 : Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ) - andersonMatrix μ ε V) *ᵥ (a - b) = 0 := by
    rw [Matrix.mulVec_sub, hab, sub_self]
  set y := a - b with hy
  have hbath : ∀ l, y (Sum.inr l) = star (V l) * y (Sum.inl ()) / (z - ε l) := by
    intro l
    have h := congrFun h0 (Sum.inr l)
    rw [resolvent_mulVec_inr, Pi.zero_apply] at h
    have hl := sub_real_ne_zero_of_im hz (ε l)
    field_simp
    linear_combination h
  have himp : y (Sum.inl ()) = 0 := by
    have h := congrFun h0 (Sum.inl ())
    rw [resolvent_mulVec_inl, Pi.zero_apply] at h
    have hsum : ∑ l, V l * y (Sum.inr l) = hybridization ε V z * y (Sum.inl ()) := by
      unfold hybridization
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hbath l, Complex.normSq_eq_conj_mul_self, Complex.star_def]
      ring
    rw [hsum, ← sub_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (weissInv_ne_zero μ ε V hz)
  have hy0 : y = 0 := by
    funext i
    rcases i with ⟨⟩ | l
    · exact himp
    · rw [hbath l, himp]; simp
  exact sub_eq_zero.1 hy0

/-- **EM-07.3 · Integrating out a finite bath (Schur complement).** For `Im z ≠ 0`, the
impurity–impurity entry of the resolvent `(z − H)⁻¹` of the Anderson one-body matrix equals the
Weiss function `(z + μ − Δ(z))⁻¹`. -/
theorem impurity_resolvent_entry [DecidableEq L] (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) {z : ℂ}
    (hz : z.im ≠ 0) :
    (z • (1 : Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ) - andersonMatrix μ ε V)⁻¹ (Sum.inl ()) (Sum.inl ()) =
      (weissInv μ ε V z)⁻¹ := by
  set A := z • (1 : Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ) - andersonMatrix μ ε V
  set g := (weissInv μ ε V z)⁻¹
  have hW := weissInv_ne_zero μ ε V hz
  let x : Unit ⊕ L → ℂ := Sum.elim (fun _ => g) (fun l => star (V l) * g / (z - ε l))
  have hx : A *ᵥ x = Pi.single (Sum.inl ()) 1 := by
    funext i
    rcases i with ⟨⟩ | l
    · rw [resolvent_mulVec_inl]
      simp only [x, Sum.elim_inl, Sum.elim_inr, Pi.single_eq_same]
      have : ∑ l, V l * (star (V l) * g / (z - ε l)) = hybridization ε V z * g := by
        unfold hybridization
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
        ring
      rw [this, ← sub_mul]
      exact mul_inv_cancel₀ hW
    · rw [resolvent_mulVec_inr]
      have hl := sub_real_ne_zero_of_im hz (ε l)
      simp only [x, Sum.elim_inl, Sum.elim_inr]
      rw [Pi.single_eq_of_ne (by simp)]
      field_simp
      ring
  have hU := anderson_resolvent_isUnit μ ε V hz
  have : A⁻¹ *ᵥ (A *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).1 hU)]
    simp
  rw [hx, Matrix.mulVec_single_one] at this
  have := congrFun this (Sum.inl ())
  simpa [x] using this

variable {K : Type*} [Fintype K]

/-- **Local lattice Green's function** for a finite set of momenta `K` with band energies `εk`
and a momentum-independent self-energy value `sigma` at frequency `z`:
`G_loc(z) = (1/|K|) Σ_k (z + μ − ε_k − sigma)⁻¹`. -/
noncomputable def localGreen (μ : ℝ) (εk : K → ℝ) (sigma z : ℂ) : ℂ :=
  (Fintype.card K : ℂ)⁻¹ * ∑ k, (z + μ - εk k - sigma)⁻¹

/-- **Impurity self-energy** from the Dyson equation, `Σ(z) = 𝒢₀(z)⁻¹ − G_imp(z)⁻¹`, for an
impurity Green's function `Gimp` supplied by any impurity solver. -/
noncomputable def selfEnergy (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) (Gimp : ℂ → ℂ) (z : ℂ) : ℂ :=
  weissInv μ ε V z - (Gimp z)⁻¹

/-- **DMFT self-consistency** on a set `S` of frequencies: the impurity Green's function equals the
local lattice Green's function computed with the impurity self-energy,
`G_imp(z) = G_loc(z)` for all `z ∈ S`. -/
def IsDMFTSelfConsistent (S : Set ℂ) (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) (εk : K → ℝ)
    (Gimp : ℂ → ℂ) : Prop :=
  ∀ z ∈ S, Gimp z = localGreen μ εk (selfEnergy μ ε V Gimp z) z

/-- **EM-07.4 · The local lattice Green's function is causal.** For `Im z > 0` and a self-energy
value with `Im Σ ≤ 0`, `Im G_loc(z) < 0` (so in particular `G_loc(z) ≠ 0`). -/
theorem localGreen_im_neg [Nonempty K] (μ : ℝ) (εk : K → ℝ) {sigma z : ℂ} (hz : 0 < z.im)
    (hsigma : sigma.im ≤ 0) : (localGreen μ εk sigma z).im < 0 := by
  unfold localGreen
  have hN : (Fintype.card K : ℂ)⁻¹ = ((Fintype.card K : ℝ)⁻¹ : ℝ) := by push_cast; rfl
  rw [hN]
  rw [Complex.im_ofReal_mul, Complex.im_sum]
  apply mul_neg_of_pos_of_neg
  · exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  · apply Finset.sum_neg (fun k _ => ?_) Finset.univ_nonempty
    have him : 0 < (z + μ - εk k - sigma).im := by simp; linarith
    have hne : z + μ - εk k - sigma ≠ 0 := fun h => by rw [h] at him; simp at him
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos him) (Complex.normSq_pos.2 hne)

/-- **EM-07.5 · Self-consistency in bath-update (Dyson) form.** The condition `G_imp = G_loc` on
`S` holds if and only if, on `S`, the bath hybridization satisfies
`Δ(z) = z + μ − Σ(z) − G_loc(z)⁻¹`, i.e. `𝒢₀⁻¹ = G_loc⁻¹ + Σ`. -/
theorem selfConsistent_iff_hybridization (S : Set ℂ) (μ : ℝ) (ε : L → ℝ) (V : L → ℂ)
    (εk : K → ℝ) (Gimp : ℂ → ℂ) :
    IsDMFTSelfConsistent S μ ε V εk Gimp ↔
      ∀ z ∈ S, hybridization ε V z = z + μ - selfEnergy μ ε V Gimp z -
        (localGreen μ εk (selfEnergy μ ε V Gimp z) z)⁻¹ := by
  refine forall₂_congr fun z _ => ?_
  rw [← _root_.inv_inj]
  unfold selfEnergy weissInv
  constructor
  · intro h; rw [← h]; ring
  · intro h; linear_combination -h

/-- **EM-07.6 · Noninteracting limit.** If the impurity Green's function is the noninteracting one,
the impurity entry of `(z − H)⁻¹` for the Anderson one-body matrix, and every `z ∈ S` is off the
real axis, then self-consistency on `S` is equivalent to the bath fit
`(z + μ − Δ(z))⁻¹ = G_loc(z)` with zero self-energy, for all `z ∈ S`. -/
theorem selfConsistent_noninteracting_iff [DecidableEq L] (S : Set ℂ) (hS : ∀ z ∈ S, z.im ≠ 0)
    (μ : ℝ) (ε : L → ℝ) (V : L → ℂ) (εk : K → ℝ) :
    IsDMFTSelfConsistent S μ ε V εk
        (fun z => (z • (1 : Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ) - andersonMatrix μ ε V)⁻¹
          (Sum.inl ()) (Sum.inl ())) ↔
      ∀ z ∈ S, (weissInv μ ε V z)⁻¹ = localGreen μ εk 0 z := by
  refine forall₂_congr fun z hz => ?_
  have hsig : selfEnergy μ ε V (fun z => (z • (1 : Matrix (Unit ⊕ L) (Unit ⊕ L) ℂ) -
      andersonMatrix μ ε V)⁻¹ (Sum.inl ()) (Sum.inl ())) z = 0 := by
    simp only [selfEnergy]
    rw [impurity_resolvent_entry μ ε V (hS z hz), inv_inv, sub_self]
  rw [hsig]
  dsimp only
  rw [impurity_resolvent_entry μ ε V (hS z hz)]

end Coelestis.Embedding
