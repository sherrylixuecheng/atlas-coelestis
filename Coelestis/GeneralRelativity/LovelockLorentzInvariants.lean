import Coelestis.GeneralRelativity.LovelockEinsteinTensorWitness
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# GR-15 · Lorentzian signature, step 1: invariant theory of `O(1,3)` and the normal form

**Theory.** Lovelock's theorem (Navarro–Navarro, *Lovelock's theorem revisited*,
arXiv:1005.2386, Theorem 2.6) holds for semi-Riemannian metrics of any signature.
Rounds 7–9 proved it in four dimensions at every positive-definite jet (GR-15.28) and
showed it non-vacuous (`lovelock_four_dim_einstein_general_einsteinSym`). Their two algebraic inputs are specific to the
Riemannian case: the invariant theory of `O(4)` (GR-15.21, GR-15.23) and the reduction of a
positive-definite `g` to `δ` (`lovelock_exists_orthonormalizing`). This module supplies the Lorentzian versions.

**Setting.** `η = diag(−1, 1, 1, 1)` (`lovelockMinkowski`; `lovelockEta t` puts the `−1` at
index `t`). A Lorentz transformation is a matrix `L` with `Lᵀ η L = η` (all of `O(1,3)`,
including reflections and time reversal). Indices are raised with `η⁻¹ = η`:
`Ric_bd = η^{ac} R_abcd` (`lovelockRicciWith η`), `Scal = η^{bd} Ric_bd`
(`lovelockScalarWith η`). Signature `(1, n − 1)` (`LovelockLorentzSignature`) means: `g`
symmetric (Hermitian over `ℝ`), `det g ≠ 0`, and exactly one eigenvalue of `g` negative.

**Results.**
* GR-15.30 `lovelock_lorentz_invariant_two_tensor`: a `(0,2)`-array invariant under every
  Lorentz transformation is `Λ η`.
* GR-15.31 `lovelock_lorentz_curvature_classification`: a linear map from 4-index arrays to
  `(0,2)`-arrays that is Lorentz-equivariant on algebraic curvature tensors equals
  `α Ric + β Scal η` on them.
* GR-15.32 `lovelock_lorentz_normal_form`: a metric of signature `(1, n − 1)` is brought to
  `η` by an invertible linear change, `Lᵀ g L = η` (any index type, any choice of time index).
* GR-15.33 `lovelock_lorentz_flat_linear_part` (first step on the flat Lorentzian slice): if
  `A` is differentiable at the jet `(η, 0, 0)` and obeys the `(0,2)` law under every
  Lorentz transformation on the jets `(η, 0, Q)`, then `A(η, 0, 0) = Λ η` and
  `DA(η, 0, 0)·(0, 0, N(R)) = α Ric(R) + β Scal(R) η` for every algebraic curvature tensor
  `R`, where `N(R)_{abef} = −⅓(R_aebf + R_afbe)` is round 6's normal jet. The equivariance of
  the linear part is obtained by differentiating the transformation law along the lines
  `s ↦ (η, 0, s N)` (Lorentz transformations preserve the slice).

**Proof sketch.** Only three kinds of Lorentz transformations are used: coordinate
reflections, permutations of the space coordinates, and one boost in the `01` plane with
rational `cosh = 5/4`, `sinh = 3/4`. Reflections and the space permutation `2 ↔ 3` reduce
the `01` and `10` components to one coefficient each (round 7's 256-component projection
`lovelockOffMask_proj` uses only the transposition `2 ↔ 3`, which fixes the time
coordinate); permutations fixing `0` give every time–space component. The boost then
yields, from the `02`, `20` and `01` components of the equivariance law, every space–space
component and the relation `ℓ_kk − z Ric_kk = −(ℓ_00 − z Ric_00)`; it also ties the
time–space and space–time coefficients together. Round 7's projection
`lovelockDiagMask_proj` (reflections only) expresses `ℓ_00` through the six coordinate
planes; one more boost applied to the plane `e_0 ∧ e_2` fixes the remaining coefficient,
giving `ℓ = z Ric − (y/2) Scal η`. The invariance of `Ric` and `Scal` under Lorentz
transformations follows from `L η Lᵀ = η`, itself a consequence of `Lᵀ η L = η`.
For the normal form: the spectral theorem diagonalises `g` by an orthogonal matrix, the
eigenvalues are non-zero because `det g = ∏ λ_i ≠ 0`, the rescaling by `|λ_i|^{-1/2}`
gives `diag(±1)` with exactly one `−1`, and a transposition moves it to index `t`.
`η` itself has this signature (`lovelockEta_signature`, via the roots of the characteristic
polynomial), so the hypothesis of GR-15.32 is satisfiable.

**Assumptions and what is not covered.** The invariant theory is for `n = 4` (GR-15.32 for
every `n`). GR-15.33 assumes the Lorentz transformation law only on the slice `(η, 0, Q)`
and differentiability only at `(η, 0, 0)`; it does not yet identify `A(η, 0, Q)` with its
linearisation (that needs the `η`-based copies of rounds 3–6: polynomial form along cubic
metrics through `η`, the normal-jet reduction and the divergence identity, which would give
`β = −α/2`). Not covered either: Sylvester's law of inertia in the converse direction (that
`Lᵀ g L = η` forces signature `(1, n − 1)`), quadratic changes at `η` (round 8's step 2), a
Lorentz-invariant replacement for round 8's cut-off, and the assembly of a Lorentzian
GR-15.28. Catalogue: GR-15.
-/

set_option autoImplicit false

open scoped Matrix ContDiff

namespace Coelestis.GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Contract definitions -/

/-- The Minkowski-type form `diag(…, −1, …, 1, …)` with `−1` at the time index `t`. It is its
own inverse, so it serves both as the metric and as the inverse metric. -/
noncomputable def lovelockEta (t : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i => if i = t then -1 else 1

/-- The Minkowski metric `η = diag(−1, 1, 1, 1)` in four dimensions. -/
noncomputable def lovelockMinkowski : Matrix (Fin 4) (Fin 4) ℝ := lovelockEta 0

/-- Ricci contraction with indices raised by `h` (the inverse metric): `Ric_bd = h^{ac} R_abcd`. -/
noncomputable def lovelockRicciWith (h : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) (b d : ι) : ℝ :=
  ∑ a, ∑ c, h a c * R a b c d

/-- Scalar curvature with indices raised by `h`: `Scal = h^{bd} Ric_bd`. -/
noncomputable def lovelockScalarWith (h : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : ℝ :=
  ∑ b, ∑ d, h b d * lovelockRicciWith h R b d

/-- Lorentzian signature `(1, n − 1)`: `g` is symmetric (Hermitian over `ℝ`), non-degenerate,
and has exactly one negative eigenvalue. -/
def LovelockLorentzSignature (g : Matrix ι ι ℝ) : Prop :=
  ∃ hH : g.IsHermitian, g.det ≠ 0 ∧
    (Finset.univ.filter fun i => hH.eigenvalues i < 0).card = 1

/-! ### Proof-only definitions -/

/-- The boost with `cosh = 5/4`, `sinh = 3/4` in the plane of coordinates `0`, `1`. -/
noncomputable def lovelockBoost : Matrix (Fin 4) (Fin 4) ℝ :=
  !![5 / 4, 3 / 4, 0, 0; 3 / 4, 5 / 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-! ### The Lorentz group: generators and the dual condition -/

omit [DecidableEq ι] in
theorem lovelock_mul_eq_pull2 (M g : Matrix ι ι ℝ) (i j : ι) :
    (Mᵀ * g * M) i j = lovelockPull2 M g i j := by
  simp only [lovelockPull2, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem lovelockEta_mul_self (t : ι) : lovelockEta t * lovelockEta t = 1 := by
  rw [lovelockEta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

theorem lovelockEta_det_ne_zero (t : ι) : (lovelockEta t).det ≠ 0 := by
  rw [lovelockEta, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> norm_num

/-- `Lᵀ η L = η` implies `L η Lᵀ = η` (`η` is its own inverse). -/
theorem lovelock_lorentz_dual (t : ι) (L : Matrix ι ι ℝ)
    (hL : Lᵀ * lovelockEta t * L = lovelockEta t) : L * lovelockEta t * Lᵀ = lovelockEta t := by
  have hη := lovelockEta_mul_self t
  have h1 : (lovelockEta t * Lᵀ * lovelockEta t) * L = 1 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc Lᵀ, hL, hη]
  have h2 : L * (lovelockEta t * Lᵀ * lovelockEta t) = 1 := mul_eq_one_comm.mp h1
  calc L * lovelockEta t * Lᵀ = L * lovelockEta t * Lᵀ * (lovelockEta t * lovelockEta t) := by
        rw [hη, mul_one]
    _ = L * (lovelockEta t * Lᵀ * lovelockEta t) * lovelockEta t := by simp only [mul_assoc]
    _ = lovelockEta t := by rw [h2, one_mul]

/-- Coordinate reflections preserve `η`. -/
theorem lovelock_lorentz_diag (t : ι) (w : ι → ℝ) (hw : ∀ a, w a * w a = 1) :
    (Matrix.diagonal w)ᵀ * lovelockEta t * Matrix.diagonal w = lovelockEta t := by
  rw [Matrix.diagonal_transpose, lovelockEta, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  linear_combination (if a = t then (-1 : ℝ) else 1) * hw a

/-- Permutations of coordinates fixing the time index preserve `η`. -/
theorem lovelock_lorentz_perm (t : ι) (σ : Equiv.Perm ι) (hσ : σ t = t) :
    (lovelockPermMat σ)ᵀ * lovelockEta t * lovelockPermMat σ = lovelockEta t := by
  ext a b
  rw [lovelock_mul_eq_pull2]
  refine (lovelockPull2_perm σ (fun x y => lovelockEta t x y) a b).trans ?_
  have ht : σ a = t ↔ a = t := by
    constructor
    · intro h
      exact σ.injective (h.trans hσ.symm)
    · rintro rfl
      exact hσ
  simp only [lovelockEta, Matrix.diagonal_apply, σ.injective.eq_iff, ht]

theorem lovelockBoost_lorentz :
    lovelockBoostᵀ * lovelockMinkowski * lovelockBoost = lovelockMinkowski := by
  ext i j
  rw [lovelock_mul_eq_pull2]
  fin_cases i <;> fin_cases j <;>
    norm_num [lovelockPull2, Fin.sum_univ_four, lovelockBoost, lovelockMinkowski, lovelockEta,
      Matrix.diagonal_apply]

theorem lovelockPull2_boost00 (S : Fin 4 → Fin 4 → ℝ) :
    lovelockPull2 lovelockBoost S 0 0 =
      25 / 16 * S 0 0 + 15 / 16 * S 0 1 + 15 / 16 * S 1 0 + 9 / 16 * S 1 1 := by
  simp only [lovelockPull2, Fin.sum_univ_four]
  norm_num [lovelockBoost]
  ring

theorem lovelockPull2_boost01 (S : Fin 4 → Fin 4 → ℝ) :
    lovelockPull2 lovelockBoost S 0 1 =
      15 / 16 * S 0 0 + 25 / 16 * S 0 1 + 9 / 16 * S 1 0 + 15 / 16 * S 1 1 := by
  simp only [lovelockPull2, Fin.sum_univ_four]
  norm_num [lovelockBoost]
  ring

theorem lovelockPull2_boost02 (S : Fin 4 → Fin 4 → ℝ) :
    lovelockPull2 lovelockBoost S 0 2 = 5 / 4 * S 0 2 + 3 / 4 * S 1 2 := by
  simp only [lovelockPull2, Fin.sum_univ_four]
  norm_num [lovelockBoost]

theorem lovelockPull2_boost20 (S : Fin 4 → Fin 4 → ℝ) :
    lovelockPull2 lovelockBoost S 2 0 = 5 / 4 * S 2 0 + 3 / 4 * S 2 1 := by
  simp only [lovelockPull2, Fin.sum_univ_four]
  norm_num [lovelockBoost]

theorem lovelockPull4_perm_fun (σ : Equiv.Perm ι) (R : ι → ι → ι → ι → ℝ) :
    lovelockPull4 (lovelockPermMat σ) R = fun a b c d => R (σ a) (σ b) (σ c) (σ d) := by
  funext a b c d
  exact lovelockPull4_perm σ R a b c d

theorem lovelock_swap_fix0 : ∀ k : Fin 4, k ≠ 0 → Equiv.swap 1 k 0 = 0 ∧ Equiv.swap 1 k 1 = k := by
  decide

theorem lovelock_perm_fix0 : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
    (Equiv.swap 1 i * Equiv.swap 2 (Equiv.swap 1 i j)) 0 = 0 ∧
      (Equiv.swap 1 i * Equiv.swap 2 (Equiv.swap 1 i j)) 1 = i ∧
      (Equiv.swap 1 i * Equiv.swap 2 (Equiv.swap 1 i j)) 2 = j := by
  decide

/-! ### Contractions with a raised index are tensorial -/

omit [DecidableEq ι] in
/-- If `L h Lᵀ = h` (the inverse metric is preserved), the Ricci contraction of the pull-back
is the pull-back of the Ricci contraction. -/
theorem lovelockRicciWith_pull4 (L h : Matrix ι ι ℝ) (hL : L * h * Lᵀ = h)
    (R : ι → ι → ι → ι → ℝ) :
    lovelockRicciWith h (lovelockPull4 L R) = lovelockPull2 L (lovelockRicciWith h R) := by
  funext b d
  simp only [lovelockRicciWith, lovelockPull4_split]
  rw [lovelock_contract2, hL]
  simp only [lovelockPull2, lovelockRicciWith, Finset.mul_sum]
  rw [lovelock_sum_comm_pair]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
theorem lovelockScalarWith_pull4 (L h : Matrix ι ι ℝ) (hL : L * h * Lᵀ = h)
    (R : ι → ι → ι → ι → ℝ) :
    lovelockScalarWith h (lovelockPull4 L R) = lovelockScalarWith h R := by
  simp only [lovelockScalarWith, lovelockRicciWith_pull4 L h hL]
  simp only [lovelockPull2]
  rw [lovelock_contract2, hL]

theorem lovelockRicciWith_minkowski (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (b d : Fin 4) :
    lovelockRicciWith lovelockMinkowski R b d = -R 0 b 0 d + R 1 b 1 d + R 2 b 2 d + R 3 b 3 d := by
  simp only [lovelockRicciWith, lovelockMinkowski, lovelockEta, Matrix.diagonal_apply,
    Fin.sum_univ_four]
  norm_num

theorem lovelockScalarWith_minkowski (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    lovelockScalarWith lovelockMinkowski R =
      -lovelockRicciWith lovelockMinkowski R 0 0 + lovelockRicciWith lovelockMinkowski R 1 1 +
        lovelockRicciWith lovelockMinkowski R 2 2 + lovelockRicciWith lovelockMinkowski R 3 3 := by
  conv_lhs => simp only [lovelockScalarWith, Fin.sum_univ_four]
  conv_lhs => simp only [lovelockMinkowski, lovelockEta, Matrix.diagonal_apply]
  simp only [lovelockMinkowski, lovelockEta]
  norm_num

/-! ### Invariant theory for `O(1,3)` -/

/-- GR-15.30: a `(0,2)`-array invariant under every Lorentz transformation,
`S_ij = ∑ L_ki L_lj S_kl` whenever `Lᵀ η L = η`, is a multiple of `η`. -/
theorem lovelock_lorentz_invariant_two_tensor (S : Fin 4 → Fin 4 → ℝ)
    (hInv : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * lovelockMinkowski * L = lovelockMinkowski →
      ∀ i j, lovelockPull2 L S i j = S i j) :
    ∃ Λ : ℝ, ∀ i j, S i j = Λ * lovelockMinkowski i j := by
  have hoff : ∀ i j, i ≠ j → S i j = 0 := by
    intro i j hij
    have h := hInv _ (lovelock_lorentz_diag 0 (fun a => if a = i then -1 else 1)
      (fun a => by split_ifs <;> norm_num)) i j
    rw [lovelockPull2_diag] at h
    simp [Ne.symm hij] at h
    linarith
  have hsp : ∀ k : Fin 4, k ≠ 0 → S k k = S 1 1 := by
    intro k hk
    obtain ⟨hσ0, hσ1⟩ := lovelock_swap_fix0 k hk
    have h := hInv _ (lovelock_lorentz_perm 0 _ hσ0) 1 1
    rw [lovelockPull2_perm, hσ1] at h
    exact h
  have hb := hInv _ lovelockBoost_lorentz 0 0
  rw [lovelockPull2_boost00, hoff 0 1 (by decide), hoff 1 0 (by decide)] at hb
  refine ⟨S 1 1, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · subst hi
      simp [lovelockMinkowski, lovelockEta]
      linarith
    · rw [hsp i hi]
      simp [lovelockMinkowski, lovelockEta, hi]
  · rw [hoff i j hij]
    simp [lovelockMinkowski, lovelockEta, hij]

/-- GR-15.31: invariant theory for the Lorentz group in four dimensions. A family of linear
maps from 4-index arrays to `(0,2)`-arrays that is equivariant under every Lorentz
transformation (`Lᵀ η L = η`) on the algebraic curvature tensors equals
`α Ric(R) + β Scal(R) η` on them, with `Ric_bd = η^{ac} R_abcd` and `Scal = η^{bd} Ric_bd`. -/
theorem lovelock_lorentz_curvature_classification
    (ℓ : Fin 4 → Fin 4 → (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hEquiv : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * lovelockMinkowski * L = lovelockMinkowski →
      ∀ R, LovelockCurvatureTensor R →
        ∀ i j, ℓ i j (lovelockPull4 L R) = lovelockPull2 L (fun k l => ℓ k l R) i j) :
    ∃ α β : ℝ, ∀ R, LovelockCurvatureTensor R → ∀ i j,
      ℓ i j R = α * lovelockRicciWith lovelockMinkowski R i j +
        β * lovelockScalarWith lovelockMinkowski R * lovelockMinkowski i j := by
  have hRicL : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * lovelockMinkowski * L = lovelockMinkowski →
      ∀ R, lovelockRicciWith lovelockMinkowski (lovelockPull4 L R) =
        lovelockPull2 L (lovelockRicciWith lovelockMinkowski R) :=
    fun L hL R => lovelockRicciWith_pull4 L _ (lovelock_lorentz_dual 0 L hL) R
  -- reflections
  have hRefl : ∀ (k : Fin 4) (ε : ℝ) R, LovelockCurvatureTensor R → ∀ i j,
      ℓ i j (lovelockAvgRefl k ε R) =
        (1 / 2 + ε / 2 * (lovelockSgn k i * lovelockSgn k j)) * ℓ i j R := by
    intro k ε R hR i j
    have hw : ∀ a, lovelockSgn k a * lovelockSgn k a = 1 := fun a => by
      unfold lovelockSgn; split_ifs <;> norm_num
    have h := hEquiv _ (lovelock_lorentz_diag 0 _ hw) R hR i j
    rw [lovelockPull2_diag] at h
    have hsplit : lovelockAvgRefl k ε R =
        (1 / 2 : ℝ) • R + (ε / 2) • lovelockPull4 (Matrix.diagonal (lovelockSgn k)) R := by
      funext a b c d
      simp only [lovelockAvgRefl, lovelockPull4_diag, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit, map_add, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul]
    ring
  have hAvgCurv : ∀ (k : Fin 4) (ε : ℝ) R, LovelockCurvatureTensor R →
      LovelockCurvatureTensor (lovelockAvgRefl k ε R) := by
    intro k ε R hR
    have heq : lovelockAvgRefl k ε R = fun a b c d => 1 / 2 * R a b c d + ε / 2 *
        (lovelockSgn k a * lovelockSgn k b * lovelockSgn k c * lovelockSgn k d * R a b c d) := by
      funext a b c d
      simp only [lovelockAvgRefl]
      ring
    rw [heq]
    exact lovelockCurv_lin hR (lovelockCurv_weight hR (lovelockSgn k)) _ _
  -- permutations fixing the time coordinate
  have hPerm : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∀ R, LovelockCurvatureTensor R → ∀ i j,
      ℓ i j (fun a b c d => R (σ a) (σ b) (σ c) (σ d)) = ℓ (σ i) (σ j) R := by
    intro σ hσ R hR i j
    have h := hEquiv _ (lovelock_lorentz_perm 0 σ hσ) R hR i j
    rwa [lovelockPull2_perm, lovelockPull4_perm_fun] at h
  have hRicPerm : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∀ R (b d : Fin 4),
      lovelockRicciWith lovelockMinkowski (fun a b c d => R (σ a) (σ b) (σ c) (σ d)) b d =
        lovelockRicciWith lovelockMinkowski R (σ b) (σ d) := by
    intro σ hσ R b d
    rw [← lovelockPull4_perm_fun, hRicL _ (lovelock_lorentz_perm 0 σ hσ), lovelockPull2_perm]
  -- the components `01` and `10`
  have hOffAt : ∀ i j : Fin 4, (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) → ∀ R, LovelockCurvatureTensor R →
      ℓ i j R = ℓ i j lovelockM23 / 2 * (R 2 0 2 1 + R 3 0 3 1) := by
    intro i j hij R hR
    have hσ0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
    have hσij : Equiv.swap (2 : Fin 4) 3 i = i ∧ Equiv.swap (2 : Fin 4) 3 j = j := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hR0 : LovelockCurvatureTensor (lovelockAvgSwap23 R) :=
      lovelockCurv_lin hR (lovelockCurv_perm hR (Equiv.swap 2 3)) (1 / 2) (1 / 2)
    have e0 : ℓ i j (lovelockAvgSwap23 R) = ℓ i j R := by
      have hs : lovelockAvgSwap23 R = (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • (fun a b c d =>
          R (Equiv.swap 2 3 a) (Equiv.swap 2 3 b) (Equiv.swap 2 3 c) (Equiv.swap 2 3 d)) := by
        funext a b c d
        simp only [lovelockAvgSwap23, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hs, map_add, map_smul, map_smul, hPerm _ hσ0 R hR, smul_eq_mul, smul_eq_mul,
        hσij.1, hσij.2]
      ring
    have hR1 := hAvgCurv 0 (-1) _ hR0
    have hR2 := hAvgCurv 2 1 _ hR1
    have key : ℓ i j (lovelockOffMask R) = ℓ i j R := by
      have e1 := hRefl 0 (-1) _ hR0 i j
      have e2 := hRefl 2 1 _ hR1 i j
      have e3 := hRefl 3 1 _ hR2 i j
      unfold lovelockOffMask
      rw [e3, e2, e1, e0]
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [lovelockSgn]
    have hm := lovelockOffMask_proj R
    rw [lovelockCurvProj_eq hR] at hm
    rw [hm] at key
    have hcm : (fun a b c d => (R 2 0 2 1 + R 3 0 3 1) / 2 * lovelockM23 a b c d) =
        ((R 2 0 2 1 + R 3 0 3 1) / 2) • lovelockM23 := by
      funext a b c d
      rfl
    rw [hcm, map_smul, smul_eq_mul] at key
    rw [← key]
    ring
  obtain ⟨z, hz⟩ : ∃ z, z = ℓ 0 1 lovelockM23 / 2 := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' = ℓ 1 0 lovelockM23 / 2 := ⟨_, rfl⟩
  have hRicTime : ∀ R, LovelockCurvatureTensor R →
      lovelockRicciWith lovelockMinkowski R 0 1 = R 2 0 2 1 + R 3 0 3 1 ∧
        lovelockRicciWith lovelockMinkowski R 1 0 = R 2 0 2 1 + R 3 0 3 1 := by
    intro R hR
    obtain ⟨r1, r2, r3, -⟩ := hR
    rw [lovelockRicciWith_minkowski, lovelockRicciWith_minkowski]
    have := r1 0 0 0 1
    have := r2 1 0 1 1
    have := r2 0 1 0 0
    have := r1 1 1 1 0
    have := r3 2 0 2 1
    have := r3 3 0 3 1
    constructor <;> linarith
  have hOff01 : ∀ R, LovelockCurvatureTensor R →
      ℓ 0 1 R = z * lovelockRicciWith lovelockMinkowski R 0 1 := by
    intro R hR
    rw [hOffAt 0 1 (Or.inl ⟨rfl, rfl⟩) R hR, (hRicTime R hR).1, hz]
  have hOff10 : ∀ R, LovelockCurvatureTensor R →
      ℓ 1 0 R = z' * lovelockRicciWith lovelockMinkowski R 1 0 := by
    intro R hR
    rw [hOffAt 1 0 (Or.inr ⟨rfl, rfl⟩) R hR, (hRicTime R hR).2, hz']
  -- every time–space component
  have hTime : ∀ k : Fin 4, k ≠ 0 → ∀ R, LovelockCurvatureTensor R →
      ℓ 0 k R = z * lovelockRicciWith lovelockMinkowski R 0 k ∧
        ℓ k 0 R = z' * lovelockRicciWith lovelockMinkowski R k 0 := by
    intro k hk R hR
    obtain ⟨hσ0, hσ1⟩ := lovelock_swap_fix0 k hk
    have h1 := hPerm _ hσ0 R hR 0 1
    have h2 := hPerm _ hσ0 R hR 1 0
    rw [hσ0, hσ1] at h1 h2
    constructor
    · rw [← h1, hOff01 _ (lovelockCurv_perm hR _), hRicPerm _ hσ0, hσ0, hσ1]
    · rw [← h2, hOff10 _ (lovelockCurv_perm hR _), hRicPerm _ hσ0, hσ0, hσ1]
  -- space–space components, from a boost
  have h12 : ∀ R, LovelockCurvatureTensor R →
      ℓ 1 2 R = z * lovelockRicciWith lovelockMinkowski R 1 2 := by
    intro R hR
    have h := hEquiv _ lovelockBoost_lorentz R hR 0 2
    rw [(hTime 2 (by decide) _ (lovelockCurv_pull4 _ hR)).1, hRicL _ lovelockBoost_lorentz R,
      lovelockPull2_boost02, lovelockPull2_boost02] at h
    rw [(hTime 2 (by decide) R hR).1] at h
    linear_combination (-4 / 3) * h
  have h21' : ∀ R, LovelockCurvatureTensor R →
      ℓ 2 1 R = z' * lovelockRicciWith lovelockMinkowski R 2 1 := by
    intro R hR
    have h := hEquiv _ lovelockBoost_lorentz R hR 2 0
    rw [(hTime 2 (by decide) _ (lovelockCurv_pull4 _ hR)).2, hRicL _ lovelockBoost_lorentz R,
      lovelockPull2_boost20, lovelockPull2_boost20] at h
    rw [(hTime 2 (by decide) R hR).2] at h
    linear_combination (-4 / 3) * h
  have hSpace : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ R, LovelockCurvatureTensor R →
      ℓ i j R = z * lovelockRicciWith lovelockMinkowski R i j := by
    intro i j hi hj hij R hR
    obtain ⟨hσ0, hσ1, hσ2⟩ := lovelock_perm_fix0 i j hi hj hij
    have h := hPerm _ hσ0 R hR 1 2
    rw [hσ1, hσ2] at h
    rw [← h, h12 _ (lovelockCurv_perm hR _), hRicPerm _ hσ0, hσ1, hσ2]
  -- the two off-diagonal coefficients agree
  have hzz : z' = z := by
    have hP := lovelockCurv_plane (lovelockUnit 3) (fun p => lovelockUnit 1 p + lovelockUnit 2 p)
    have e1 := h21' _ hP
    have e2 := hSpace 2 1 (by decide) (by decide) (by decide) _ hP
    have hv : lovelockRicciWith lovelockMinkowski
        (lovelockPlane (lovelockUnit 3) (fun p => lovelockUnit 1 p + lovelockUnit 2 p)) 2 1 = 1 := by
      rw [lovelockRicciWith_minkowski]
      norm_num [lovelockPlane, lovelockWedge, lovelockUnit]
    rw [hv] at e1 e2
    linarith
  have hOffAll : ∀ i j : Fin 4, i ≠ j → ∀ R, LovelockCurvatureTensor R →
      ℓ i j R = z * lovelockRicciWith lovelockMinkowski R i j := by
    intro i j hij R hR
    by_cases hi : i = 0
    · subst hi
      exact (hTime j (Ne.symm hij) R hR).1
    · by_cases hj : j = 0
      · subst hj
        rw [(hTime i hi R hR).2, hzz]
      · exact hSpace i j hi hj hij R hR
  -- diagonal components, from a boost
  have hD : ∀ R, LovelockCurvatureTensor R →
      ℓ 1 1 R - z * lovelockRicciWith lovelockMinkowski R 1 1 =
        -(ℓ 0 0 R - z * lovelockRicciWith lovelockMinkowski R 0 0) := by
    intro R hR
    have h := hEquiv _ lovelockBoost_lorentz R hR 0 1
    rw [hOff01 _ (lovelockCurv_pull4 _ hR), hRicL _ lovelockBoost_lorentz R,
      lovelockPull2_boost01, lovelockPull2_boost01] at h
    rw [hOff01 R hR, hOffAll 1 0 (by decide) R hR] at h
    linear_combination (-16 / 15) * h
  have hDk : ∀ k : Fin 4, k ≠ 0 → ∀ R, LovelockCurvatureTensor R →
      ℓ k k R - z * lovelockRicciWith lovelockMinkowski R k k =
        -(ℓ 0 0 R - z * lovelockRicciWith lovelockMinkowski R 0 0) := by
    intro k hk R hR
    obtain ⟨hσ0, hσ1⟩ := lovelock_swap_fix0 k hk
    have h1 := hPerm _ hσ0 R hR 1 1
    have h0 := hPerm _ hσ0 R hR 0 0
    have r1 := hRicPerm _ hσ0 R 1 1
    have r0 := hRicPerm _ hσ0 R 0 0
    rw [hσ1] at h1 r1
    rw [hσ0] at h0 r0
    rw [← h1, ← h0, ← r1, ← r0]
    exact hD _ (lovelockCurv_perm hR _)
  -- the `00` component on the six coordinate planes
  obtain ⟨x, hx⟩ : ∃ x, x = ℓ 0 0 (lovelockPlane (lovelockUnit 0) (lovelockUnit 1)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ℓ 0 0 (lovelockPlane (lovelockUnit 1) (lovelockUnit 2)) := ⟨_, rfl⟩
  have hPlanePerm : ∀ (σ : Equiv.Perm (Fin 4)) (a b : Fin 4),
      (fun p q r s => lovelockPlane (lovelockUnit a) (lovelockUnit b) (σ p) (σ q) (σ r) (σ s)) =
        lovelockPlane (lovelockUnit (σ.symm a)) (lovelockUnit (σ.symm b)) := by
    intro σ a b
    funext p q r s
    simp only [lovelockPlane, lovelockWedge, lovelockUnit, Equiv.eq_symm_apply]
  have hPl : ∀ (σ : Equiv.Perm (Fin 4)) (a b : Fin 4), σ 0 = 0 →
      ℓ 0 0 (lovelockPlane (lovelockUnit (σ.symm a)) (lovelockUnit (σ.symm b))) =
        ℓ 0 0 (lovelockPlane (lovelockUnit a) (lovelockUnit b)) := by
    intro σ a b h0
    rw [← hPlanePerm, hPerm σ h0 _ (lovelockCurv_plane _ _), h0]
  have v02 : ℓ 0 0 (lovelockPlane (lovelockUnit 0) (lovelockUnit 2)) = x := by
    have h := hPl (Equiv.swap 1 2) 0 1 (by decide)
    rw [show (Equiv.swap (1 : Fin 4) 2).symm 0 = 0 by decide,
      show (Equiv.swap (1 : Fin 4) 2).symm 1 = 2 by decide] at h
    rw [h, hx]
  have v03 : ℓ 0 0 (lovelockPlane (lovelockUnit 0) (lovelockUnit 3)) = x := by
    have h := hPl (Equiv.swap 1 3) 0 1 (by decide)
    rw [show (Equiv.swap (1 : Fin 4) 3).symm 0 = 0 by decide,
      show (Equiv.swap (1 : Fin 4) 3).symm 1 = 3 by decide] at h
    rw [h, hx]
  have v13 : ℓ 0 0 (lovelockPlane (lovelockUnit 1) (lovelockUnit 3)) = y := by
    have h := hPl (Equiv.swap 2 3) 1 2 (by decide)
    rw [show (Equiv.swap (2 : Fin 4) 3).symm 1 = 1 by decide,
      show (Equiv.swap (2 : Fin 4) 3).symm 2 = 3 by decide] at h
    rw [h, hy]
  have v23 : ℓ 0 0 (lovelockPlane (lovelockUnit 2) (lovelockUnit 3)) = y := by
    have h := hPl (Equiv.swap 1 3) 1 2 (by decide)
    rw [show (Equiv.swap (1 : Fin 4) 3).symm 1 = 3 by decide,
      show (Equiv.swap (1 : Fin 4) 3).symm 2 = 2 by decide, lovelockPlane_comm] at h
    rw [h, hy]
  have hDiag00 : ∀ R, LovelockCurvatureTensor R →
      ℓ 0 0 R = x * (R 0 1 0 1 + R 0 2 0 2 + R 0 3 0 3) + y * (R 1 2 1 2 + R 1 3 1 3 + R 2 3 2 3) := by
    intro R hR
    have hR1 := hAvgCurv 1 1 R hR
    have hR2 := hAvgCurv 2 1 _ hR1
    have e1 := hRefl 1 1 R hR 0 0
    have e2 := hRefl 2 1 _ hR1 0 0
    have e3 := hRefl 3 1 _ hR2 0 0
    simp only [lovelockSgn] at e1 e2 e3
    norm_num at e1 e2 e3
    have key : ℓ 0 0 (lovelockDiagMask R) = ℓ 0 0 R := by
      unfold lovelockDiagMask
      rw [e3, e2, e1]
    have hm := lovelockDiagMask_proj R
    rw [lovelockCurvProj_eq hR] at hm
    rw [hm] at key
    simp only [map_add, map_smul, smul_eq_mul, ← hx, v02, v03, ← hy, v13, v23] at key
    rw [← key]
    ring
  -- Ricci and scalar curvature in components
  have hComp : ∀ R, LovelockCurvatureTensor R →
      lovelockRicciWith lovelockMinkowski R 0 0 = R 0 1 0 1 + R 0 2 0 2 + R 0 3 0 3 ∧
      lovelockScalarWith lovelockMinkowski R =
        2 * (-(R 0 1 0 1 + R 0 2 0 2 + R 0 3 0 3) + (R 1 2 1 2 + R 1 3 1 3 + R 2 3 2 3)) := by
    intro R hR
    obtain ⟨r1, r2, -, -⟩ := hR
    have hsw : ∀ a b, R b a b a = R a b a b := fun a b => by
      rw [r1 a b b a, r2 a b a b]
      ring
    have hz0 : ∀ a c d, R a a c d = 0 := fun a c d => by
      have := r1 a a c d
      linarith
    rw [lovelockScalarWith_minkowski]
    simp only [lovelockRicciWith_minkowski, hz0, hsw 0 1, hsw 0 2, hsw 0 3, hsw 1 2, hsw 1 3,
      hsw 2 3]
    constructor <;> ring
  -- one boost ties the plane coefficients to `z`
  have hxy : y = z - x := by
    have hP := lovelockCurv_plane (lovelockUnit 0) (lovelockUnit 2)
    have h := hEquiv _ lovelockBoost_lorentz _ hP 0 0
    rw [lovelockPull4_plane, hDiag00 _ (lovelockCurv_plane _ _), lovelockPull2_boost00] at h
    have c01 : ℓ 0 1 (lovelockPlane (lovelockUnit 0) (lovelockUnit 2)) = 0 := by
      rw [hOff01 _ hP, lovelockRicciWith_minkowski]
      norm_num [lovelockPlane, lovelockWedge, lovelockUnit]
    have c10 : ℓ 1 0 (lovelockPlane (lovelockUnit 0) (lovelockUnit 2)) = 0 := by
      rw [hOffAll 1 0 (by decide) _ hP, lovelockRicciWith_minkowski]
      norm_num [lovelockPlane, lovelockWedge, lovelockUnit]
    have c11 : ℓ 1 1 (lovelockPlane (lovelockUnit 0) (lovelockUnit 2)) = z - x := by
      have e := hD _ hP
      have r11 : lovelockRicciWith lovelockMinkowski
          (lovelockPlane (lovelockUnit 0) (lovelockUnit 2)) 1 1 = 0 := by
        rw [lovelockRicciWith_minkowski]
        norm_num [lovelockPlane, lovelockWedge, lovelockUnit]
      have r00 : lovelockRicciWith lovelockMinkowski
          (lovelockPlane (lovelockUnit 0) (lovelockUnit 2)) 0 0 = 1 := by
        rw [lovelockRicciWith_minkowski]
        norm_num [lovelockPlane, lovelockWedge, lovelockUnit]
      rw [r11, r00, v02] at e
      linarith
    rw [v02, c01, c10, c11] at h
    norm_num [lovelockPlane, lovelockWedge, lovelockVecPull, lovelockUnit, Fin.sum_univ_four,
      lovelockBoost] at h
    linarith
  have hf : ∀ R, LovelockCurvatureTensor R →
      z * lovelockRicciWith lovelockMinkowski R 0 0 - ℓ 0 0 R =
        -(y / 2) * lovelockScalarWith lovelockMinkowski R := by
    intro R hR
    rw [hDiag00 R hR, (hComp R hR).1, (hComp R hR).2]
    linear_combination (-(R 0 1 0 1 + R 0 2 0 2 + R 0 3 0 3)) * hxy
  have hη0 : lovelockMinkowski 0 0 = -1 := by simp [lovelockMinkowski, lovelockEta]
  have hηk : ∀ k : Fin 4, k ≠ 0 → lovelockMinkowski k k = 1 := fun k hk => by
    simp [lovelockMinkowski, lovelockEta, hk]
  have hηoff : ∀ i j : Fin 4, i ≠ j → lovelockMinkowski i j = 0 := fun i j hij => by
    simp [lovelockMinkowski, lovelockEta, hij]
  refine ⟨z, -(y / 2), fun R hR i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · subst hi
      rw [hη0]
      linear_combination (-1 : ℝ) * hf R hR
    · rw [hηk i hi]
      linear_combination hDk i hi R hR + hf R hR
  · rw [hOffAll i j hij R hR, hηoff i j hij]
    ring

/-! ### Normal form of a Lorentzian metric -/

/-- `η` itself has Lorentzian signature (one eigenvalue `−1`, the others `1`). -/
theorem lovelockEta_signature (t : ι) : LovelockLorentzSignature (lovelockEta t) := by
  have hH : (lovelockEta t).IsHermitian := Matrix.isHermitian_diagonal _
  refine ⟨hH, lovelockEta_det_ne_zero t, ?_⟩
  have hc : (lovelockEta t).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (if i = t then (-1 : ℝ) else 1)) :=
    Matrix.charpoly_diagonal _
  have hr := hH.roots_charpoly_eq_eigenvalues
  rw [hc, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ =>
    Polynomial.X_sub_C_ne_zero _)] at hr
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
  have hmap : Multiset.map hH.eigenvalues Finset.univ.val =
      Multiset.map (fun i => if i = t then (-1 : ℝ) else 1) Finset.univ.val := by
    have e : (RCLike.ofReal ∘ hH.eigenvalues : ι → ℝ) = hH.eigenvalues := by
      funext i
      simp
    rw [e] at hr
    exact hr.symm
  have hcount : ∀ f : ι → ℝ, (Finset.univ.filter fun i => f i < 0).card =
      Multiset.countP (fun r : ℝ => r < 0) (Multiset.map f Finset.univ.val) := by
    intro f
    rw [Multiset.countP_map]
    rfl
  rw [hcount, hmap, ← hcount]
  have hfilt : (Finset.univ.filter fun i => (if i = t then (-1 : ℝ) else 1) < 0) = {t} := by
    ext i
    by_cases hi : i = t <;> simp [hi]
  rw [hfilt, Finset.card_singleton]

/-- GR-15.32: Sylvester normal form of a Lorentzian metric. A symmetric `g` of signature
`(1, n − 1)` (non-degenerate, exactly one negative eigenvalue) is brought to `η` (with time
index `t`) by an invertible linear change of coordinates: `Lᵀ g L = η`. -/
theorem lovelock_lorentz_normal_form (g : Matrix ι ι ℝ) (hg : LovelockLorentzSignature g)
    (t : ι) : ∃ L : Matrix ι ι ℝ, IsUnit L.det ∧ Lᵀ * g * L = lovelockEta t := by
  obtain ⟨hH, hdet, hcard⟩ := hg
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
  have hneg : ∀ i, hH.eigenvalues i < 0 ↔ i = k := by
    intro i
    have h := congrArg (fun s : Finset ι => i ∈ s) hk
    simpa using h
  have hne : ∀ i, hH.eigenvalues i ≠ 0 := by
    intro i hi
    apply hdet
    rw [hH.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have hspec : g = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by
    have h := hH.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at h
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hstar : Uᵀ = star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  set w : ι → ℝ := fun i => 1 / Real.sqrt |hH.eigenvalues i| with hw
  have hdiag : Matrix.diagonal w * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
      Matrix.diagonal w = Matrix.diagonal fun i => if i = k then (-1 : ℝ) else 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id, hw]
    have hs := Real.mul_self_sqrt (abs_nonneg (hH.eigenvalues i))
    have hq : 1 / Real.sqrt |hH.eigenvalues i| * hH.eigenvalues i *
        (1 / Real.sqrt |hH.eigenvalues i|) =
        hH.eigenvalues i / (Real.sqrt |hH.eigenvalues i| * Real.sqrt |hH.eigenvalues i|) := by
      ring
    rw [hq, hs]
    split_ifs with hik
    · have hlt : hH.eigenvalues i < 0 := (hneg i).2 hik
      rw [abs_of_neg hlt, div_neg, div_self (hne i)]
    · have hpos : 0 < hH.eigenvalues i :=
        lt_of_le_of_ne (not_lt.1 fun h => hik ((hneg i).1 h)) (hne i).symm
      rw [abs_of_pos hpos, div_self (hne i)]
  set D : Matrix ι ι ℝ := U * Matrix.diagonal w with hD
  have key : Dᵀ * g * D = Matrix.diagonal fun i => if i = k then (-1 : ℝ) else 1 := by
    rw [hspec, hD, Matrix.transpose_mul, Matrix.diagonal_transpose, hstar, ← hdiag]
    simp only [← mul_assoc]
    rw [mul_assoc (Matrix.diagonal w) (star U) U, hUU, mul_one,
      mul_assoc (Matrix.diagonal w * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) (star U) U,
      hUU, mul_one]
  set P : Matrix ι ι ℝ := lovelockPermMat (Equiv.swap t k) with hP
  have heq : (D * P)ᵀ * g * (D * P) = lovelockEta t := by
    rw [Matrix.transpose_mul,
      show Pᵀ * Dᵀ * g * (D * P) = Pᵀ * (Dᵀ * g * D) * P by simp only [mul_assoc], key]
    ext a b
    rw [lovelock_mul_eq_pull2, hP]
    refine (lovelockPull2_perm _ (fun x y => Matrix.diagonal
      (fun i => if i = k then (-1 : ℝ) else 1) x y) a b).trans ?_
    simp only [lovelockEta, Matrix.diagonal_apply, (Equiv.swap t k).injective.eq_iff,
      Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  refine ⟨D * P, ?_, heq⟩
  rw [isUnit_iff_ne_zero]
  intro h0
  apply lovelockEta_det_ne_zero t
  rw [← heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0]
  ring

/-! ### The flat Lorentzian jet: constant term and linear part -/

omit [DecidableEq ι] in
theorem lovelockPull4_smul (L : Matrix ι ι ℝ) (s : ℝ) (X : ι → ι → ι → ι → ℝ) :
    lovelockPull4 L (s • X) = s • lovelockPull4 L X := by
  funext a b c d
  simp only [lovelockPull4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Lorentz transformations map the flat Lorentzian slice `(η, 0, Q)` to itself. -/
theorem lovelock_lorentz_linearJet_flat (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : Lᵀ * lovelockMinkowski * L = lovelockMinkowski) (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    lovelockLinearJet L ((lovelockMinkowski, 0, Q) : LovelockJet (Fin 4)) =
      ((lovelockMinkowski, 0, lovelockPull4 L Q) : LovelockJet (Fin 4)) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i j
    exact (lovelock_mul_eq_pull2 L lovelockMinkowski i j).symm.trans (by rw [hL])
  · funext a b e
    show lovelockPull3 L 0 a b e = 0
    simp [lovelockPull3]

/-- GR-15.33 (first step on the flat Lorentzian slice): a tensor of the second jet that is
differentiable at the flat Lorentzian jet `(η, 0, 0)` and obeys the `(0,2)` transformation
law under every Lorentz transformation on the jets `(η, 0, Q)` has constant term
`A(η, 0, 0) = Λ η`, and its derivative in the direction of the normal jet `N(R)` of an
algebraic curvature tensor is `α Ric(R) + β Scal(R) η` (indices raised with `η`). -/
theorem lovelock_lorentz_flat_linear_part (A : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (A i j) ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)))
    (hNatLor : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * lovelockMinkowski * L = lovelockMinkowski →
      ∀ (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4),
        A i j (lovelockLinearJet L (lovelockMinkowski, 0, Q)) =
          ∑ k, ∑ l, L k i * L l j * A k l (lovelockMinkowski, 0, Q)) :
    ∃ Λ α β : ℝ, (∀ i j, A i j (lovelockMinkowski, 0, 0) = Λ * lovelockMinkowski i j) ∧
      ∀ R, LovelockCurvatureTensor R → ∀ i j,
        fderiv ℝ (A i j) (lovelockMinkowski, 0, 0)
            ((0, 0, lovelockNormalJetOfRiemann R) : LovelockJet (Fin 4)) =
          α * lovelockRicciWith lovelockMinkowski R i j +
            β * lovelockScalarWith lovelockMinkowski R * lovelockMinkowski i j := by
  obtain ⟨Λ, hΛ⟩ := lovelock_lorentz_invariant_two_tensor
    (fun i j => A i j (lovelockMinkowski, 0, 0)) fun L hL i j => by
      have h := hNatLor L hL 0 i j
      have hz : lovelockPull4 L (0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) = 0 := by
        funext a b c d
        simp [lovelockPull4]
      rw [lovelock_lorentz_linearJet_flat L hL 0, hz] at h
      exact h.symm
  let Nmap : (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :=
    { toFun := lovelockNormalJetOfRiemann
      map_add' := fun R S => by
        funext a b e f
        simp only [lovelockNormalJetOfRiemann, Pi.add_apply]
        ring
      map_smul' := fun c R => by
        funext a b e f
        simp only [lovelockNormalJetOfRiemann, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let ℓ : Fin 4 → Fin 4 → (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun i j =>
    (fderiv ℝ (A i j) ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4))).toLinearMap ∘ₗ
      (LinearMap.inr ℝ (Fin 4 → Fin 4 → ℝ) _ ∘ₗ LinearMap.inr ℝ (Fin 4 → Fin 4 → Fin 4 → ℝ) _) ∘ₗ Nmap
  have hℓ : ∀ i j R, ℓ i j R = fderiv ℝ (A i j) ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4))
      ((0, 0, lovelockNormalJetOfRiemann R) : LovelockJet (Fin 4)) := fun _ _ _ => rfl
  -- derivatives along the lines `s ↦ (η, 0, s T)`
  have hline : ∀ (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (k l : Fin 4),
      HasDerivAt (fun s : ℝ => A k l (lovelockMinkowski, 0, s • T))
        (fderiv ℝ (A k l) ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4))
          ((0, 0, T) : LovelockJet (Fin 4))) 0 := by
    intro T k l
    have hγ : HasDerivAt (fun s : ℝ => ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) +
        s • ((0, 0, T) : LovelockJet (Fin 4))) ((1 : ℝ) • ((0, 0, T) : LovelockJet (Fin 4))) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _
    rw [one_smul] at hγ
    have h := (hA k l).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
    have hfun : (A k l ∘ fun s : ℝ => ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)) +
        s • ((0, 0, T) : LovelockJet (Fin 4))) =
        fun s : ℝ => A k l (lovelockMinkowski, 0, s • T) := by
      funext s
      simp only [Function.comp_apply, Prod.smul_mk, smul_zero]
      congr 1
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact add_zero _
      · exact add_zero _
      · exact zero_add _
    rwa [hfun] at h
  have hEq : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * lovelockMinkowski * L = lovelockMinkowski →
      ∀ R, LovelockCurvatureTensor R →
        ∀ i j, ℓ i j (lovelockPull4 L R) = lovelockPull2 L (fun k l => ℓ k l R) i j := by
    intro L hL R _ i j
    have h1 := hline (lovelockPull4 L (lovelockNormalJetOfRiemann R)) i j
    have hfeq : (fun s : ℝ => A i j (lovelockMinkowski, 0,
        s • lovelockPull4 L (lovelockNormalJetOfRiemann R))) =
        fun s : ℝ => ∑ k, ∑ l, L k i * L l j *
          A k l (lovelockMinkowski, 0, s • lovelockNormalJetOfRiemann R) := by
      funext s
      rw [← hNatLor L hL (s • lovelockNormalJetOfRiemann R) i j,
        lovelock_lorentz_linearJet_flat L hL, lovelockPull4_smul]
    rw [hfeq] at h1
    have h2 : HasDerivAt (fun s : ℝ => ∑ k, ∑ l, L k i * L l j *
        A k l (lovelockMinkowski, 0, s • lovelockNormalJetOfRiemann R))
        (∑ k, ∑ l, L k i * L l j * fderiv ℝ (A k l) ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4))
          ((0, 0, lovelockNormalJetOfRiemann R) : LovelockJet (Fin 4))) 0 :=
      HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
        (hline (lovelockNormalJetOfRiemann R) k l).const_mul _
    have h3 := h1.unique h2
    rw [hℓ, lovelockNormalJetOfRiemann_pull4]
    exact h3
  obtain ⟨α, β, hαβ⟩ := lovelock_lorentz_curvature_classification ℓ hEq
  exact ⟨Λ, α, β, hΛ, fun R hR i j => (hℓ i j R).symm.trans (hαβ R hR i j)⟩

end Coelestis.GeneralRelativity
