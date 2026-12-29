import Coelestis.DFT.OptimizedEffectivePotentialFock
import Mathlib.Data.Matrix.Mul

/-!
# DF-20 · Finite-lattice OEP from the occupied projector

In one real spin channel, the exact-exchange Hartree–Fock energy on a finite lattice
depends only on the occupied density matrix. Differentiating a supplied commuting
orthogonal projector under a local potential perturbation makes its derivative
off-diagonal between the occupied and virtual spaces. Differentiating commutation
then determines those off-diagonal elements by the occupied–virtual energy gaps.
The explicit density-matrix energy derivative and stationarity give the lattice
OEP equation.

The reference eigenvectors may be degenerate within either space. They are used
only at the reference potential. The projector is assumed to exist and to be
differentiable along the local-potential lines. Construction of those branches
from a gap, existence of a minimizing potential, and the continuum equation are
outside this version.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix Topology

namespace Coelestis.DFT

variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]

/-- The one-body, Hartree and exchange energies of a real density matrix. -/
noncomputable def oepProjectorEnergy (H₀ U P : Matrix S S ℝ) : ℝ :=
  (∑ x, ∑ y, H₀ x y * P x y) +
    (1 / 2 : ℝ) * ∑ x, ∑ y, U x y * (P x x * P y y - P x y ^ 2)

private lemma hasDerivAt_oep_mul_apply
    {P Q : ℝ → Matrix S S ℝ} {D E : Matrix S S ℝ}
    (hP : ∀ x y, HasDerivAt (fun t => P t x y) (D x y) 0)
    (hQ : ∀ x y, HasDerivAt (fun t => Q t x y) (E x y) 0) (x y : S) :
    HasDerivAt (fun t => (P t * Q t) x y) ((D * Q 0 + P 0 * E) x y) 0 := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun z _ => (hP x z).fun_mul (hQ z y))

/-- Linearized symmetry, idempotence and commutation of the occupied projector. -/
theorem oep_projector_derivative {H W D : Matrix S S ℝ} (P : ℝ → Matrix S S ℝ)
    (hProjector : ∀ᶠ t in 𝓝 (0 : ℝ), (P t)ᵀ = P t ∧ P t * P t = P t ∧
      (H + t • W) * P t = P t * (H + t • W))
    (hD : ∀ x y, HasDerivAt (fun t => P t x y) (D x y) 0) :
    Dᵀ = D ∧ D * P 0 + P 0 * D = D ∧ W * P 0 + H * D = D * H + P 0 * W := by
  have hH (x y : S) :
      HasDerivAt (fun t : ℝ => (H + t • W) x y) (W x y) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (W x y)).const_add (H x y))
  refine ⟨?_, ?_, ?_⟩
  · ext x y
    exact (hD y x).unique ((hD x y).congr_of_eventuallyEq
      (hProjector.mono fun t ht => congrFun (congrFun ht.1 x) y))
  · ext x y
    exact (hasDerivAt_oep_mul_apply hD hD x y).unique
      ((hD x y).congr_of_eventuallyEq
        (hProjector.mono fun t ht => congrFun (congrFun ht.2.1 x) y))
  · ext x y
    have hL := hasDerivAt_oep_mul_apply hH hD x y
    have hR := hasDerivAt_oep_mul_apply hD hH x y
    have hEq := hL.unique (hR.congr_of_eventuallyEq
      (hProjector.mono fun t ht => congrFun (congrFun ht.2.2 x) y))
    simpa only [zero_smul, add_zero] using hEq

private lemma hasDerivAt_oepProjectorEnergy (H₀ U : Matrix S S ℝ)
    {P : ℝ → Matrix S S ℝ} {D : Matrix S S ℝ}
    (hD : ∀ x y, HasDerivAt (fun t => P t x y) (D x y) 0) :
    HasDerivAt (fun t => oepProjectorEnergy H₀ U (P t))
      ((∑ x, ∑ y, H₀ x y * D x y) + (1 / 2 : ℝ) * ∑ x, ∑ y, U x y *
        (D x x * P 0 y y + P 0 x x * D y y - 2 * P 0 x y * D x y)) 0 := by
  unfold oepProjectorEnergy
  apply HasDerivAt.fun_add
  · exact HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
      (hD x y).const_mul (H₀ x y)
  · apply HasDerivAt.const_mul
    refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
      HasDerivAt.const_mul _ ?_
    simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] using
      (((hD x x).fun_mul (hD y y)).fun_sub ((hD x y).fun_pow 2))

private lemma oepProjectorEnergy_densityMatrix (H₀ U : Matrix S S ℝ) (φ : O → S → ℝ) :
    oepProjectorEnergy H₀ U (Matrix.of (oepDensityMatrix φ)) = oepFockEnergy H₀ U φ := by
  unfold oepProjectorEnergy oepFockEnergy
  congr 1
  simp only [Matrix.of_apply, oepDensityMatrix, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i x => ∑ y, φ i x * (H₀ x y * φ i y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring

private lemma oep_matrix_pairing_swap {M : Matrix S S ℝ} (hSym : Mᵀ = M)
    (f g : S → ℝ) :
    f ⬝ᵥ (M *ᵥ g) = (M *ᵥ f) ⬝ᵥ g := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hSym]

private lemma oep_densityMatrix_mulVec (φ : O → S → ℝ) (f : S → ℝ) (x : S) :
    (Matrix.of (oepDensityMatrix φ) *ᵥ f) x = ∑ i, φ i x * (φ i ⬝ᵥ f) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, oepDensityMatrix,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma oep_mul_densityMatrix_apply (D : Matrix S S ℝ) (φ : O → S → ℝ) (x y : S) :
    (D * Matrix.of (oepDensityMatrix φ)) x y =
      ∑ i, (D *ᵥ φ i) x * φ i y := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    oepDensityMatrix, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A local minimizer of the projector Hartree–Fock energy satisfies the real
finite-lattice OEP equation even with degeneracies within the occupied space. -/
theorem oep_equation_of_occupied_projector [DecidableEq S] [DecidableEq O]
    (H₀ U : Matrix S S ℝ) (hSym : ∀ x y, H₀ x y = H₀ y x)
    (hUSym : ∀ x y, U x y = U y x) (v : S → ℝ)
    (φ : O → S → ℝ) (ψ : A → S → ℝ) (εocc : O → ℝ) (εvirt : A → ℝ)
    (hOcc : ∀ i x, (∑ y, H₀ x y * φ i y) + v x * φ i x = εocc i * φ i x)
    (hVirt : ∀ a x, (∑ y, H₀ x y * ψ a y) + v x * ψ a x = εvirt a * ψ a x)
    (hOrtho : ∀ i j, ∑ x, φ i x * φ j x = if i = j then 1 else 0)
    (hComplete : ∀ x y, (∑ i, φ i x * φ i y) + (∑ a, ψ a x * ψ a y) =
      if x = y then 1 else 0)
    (hGap : ∀ i a, εocc i < εvirt a)
    (P : (S → ℝ) → Matrix S S ℝ) (D : (S → ℝ) → Matrix S S ℝ)
    (hBase : P v = Matrix.of (oepDensityMatrix φ))
    (hProjector : ∀ w, ∀ᶠ t in 𝓝 (0 : ℝ),
      (P (v + t • w))ᵀ = P (v + t • w) ∧
      P (v + t • w) * P (v + t • w) = P (v + t • w) ∧
      ((H₀ + diagonal v) + t • diagonal w) * P (v + t • w) =
        P (v + t • w) * ((H₀ + diagonal v) + t • diagonal w))
    (hD : ∀ w x y, HasDerivAt (fun t : ℝ => P (v + t • w) x y) (D w x y) 0)
    (hMin : IsLocalMin (fun v' => oepProjectorEnergy H₀ U (P v')) v) :
    ∀ x, ∑ y, oepKernel (fun i a z => φ i z * ψ a z) εocc εvirt x y * v y =
      oepExchangeSource (fun i a z => φ i z * ψ a z) εocc εvirt (oepHxElement U φ ψ) x := by
  let B := Matrix.of (oepDensityMatrix φ)
  let H := H₀ + diagonal v
  have hBSym : Bᵀ = B := by
    ext x y
    exact oepDensityMatrix_symm φ y x
  have hHSym : Hᵀ = H := by
    have h₀ : H₀ᵀ = H₀ := by
      ext x y
      exact hSym y x
    simp only [H, transpose_add, diagonal_transpose, h₀]
  have hH_apply (f : S → ℝ) (x : S) :
      (H *ᵥ f) x = (∑ y, H₀ x y * f y) + v x * f x := by
    change ((H₀ + diagonal v) *ᵥ f) x = _
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal]
    rfl
  have hHo (i : O) : H *ᵥ φ i = εocc i • φ i :=
    funext fun x => (hH_apply (φ i) x).trans (hOcc i x)
  have hHv (a : A) : H *ᵥ ψ a = εvirt a • ψ a :=
    funext fun x => (hH_apply (ψ a) x).trans (hVirt a x)
  have hgap (i : O) (a : A) : εocc i - εvirt a ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (hGap i a))
  have hov (i : O) (a : A) : ψ a ⬝ᵥ φ i = 0 :=
    oep_orbital_orthogonal H₀ hSym v (φ i) (ψ a) (εocc i) (εvirt a)
      (hOcc i) (hVirt a) (hgap i a)
  have hBo (i : O) : B *ᵥ φ i = φ i := by
    ext x
    rw [show B = Matrix.of (oepDensityMatrix φ) from rfl, oep_densityMatrix_mulVec]
    simp [dotProduct, hOrtho]
  have hBv (a : A) : B *ᵥ ψ a = 0 := by
    ext x
    rw [show B = Matrix.of (oepDensityMatrix φ) from rfl, oep_densityMatrix_mulVec]
    simp [dotProduct_comm (φ _) (ψ a), hov]
  have hBaseLine (w : S → ℝ) : P (v + (0 : ℝ) • w) = B := by
    simpa only [zero_smul, add_zero] using hBase
  let δ (w : S → ℝ) (i : O) := D w *ᵥ φ i
  have hlin (w : S → ℝ) :
      (D w)ᵀ = D w ∧ D w * B + B * D w = D w ∧
        diagonal w * B + H * D w = D w * H + B * diagonal w := by
    simpa only [hBaseLine w] using
      oep_projector_derivative (fun t : ℝ => P (v + t • w)) (hProjector w) (hD w)
  have hoo (w : S → ℝ) (i j : O) : φ j ⬝ᵥ δ w i = 0 := by
    have h := congrArg (fun M => M *ᵥ φ i) (hlin w).2.1
    simp only [add_mulVec, ← mulVec_mulVec, hBo] at h
    have hzero : B *ᵥ δ w i = 0 := add_left_cancel (h.trans (add_zero _).symm)
    rw [← hBo j, ← oep_matrix_pairing_swap hBSym, hzero, dotProduct_zero]
  let response (w : S → ℝ) (i : O) (a : A) := ψ a ⬝ᵥ δ w i
  have hresponse (w : S → ℝ) (i : O) (a : A) :
      response w i a * (εocc i - εvirt a) =
        oepLocalElement (fun i a x => φ i x * ψ a x) w i a := by
    have h := congrArg (fun M : Matrix S S ℝ => ψ a ⬝ᵥ (M *ᵥ φ i)) (hlin w).2.2
    change ψ a ⬝ᵥ ((diagonal w * B + H * D w) *ᵥ φ i) =
      ψ a ⬝ᵥ ((D w * H + B * diagonal w) *ᵥ φ i) at h
    simp only [add_mulVec, ← mulVec_mulVec, hBo, hHo, mulVec_smul, dotProduct_add] at h
    rw [oep_matrix_pairing_swap hHSym, hHv, oep_matrix_pairing_swap hBSym, hBv,
      zero_dotProduct, add_zero, smul_dotProduct, dotProduct_smul] at h
    have hlocal : ψ a ⬝ᵥ (diagonal w *ᵥ φ i) =
        oepLocalElement (fun i a x => φ i x * ψ a x) w i a := by
      simp only [dotProduct, mulVec_diagonal, oepLocalElement]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hlocal] at h
    dsimp only [response, δ]
    linear_combination -h
  refine oep_equation_of_isLocalMin _ εocc εvirt (oepHxElement U φ ψ)
    (fun v' => oepProjectorEnergy H₀ U (P v')) v response hMin hgap hresponse ?_
  intro w
  -- A linear orbital path reproduces the first jet of the projector density.
  let Φ (t : ℝ) (i : O) (x : S) := φ i x + t * δ w i x
  have hΦ (i : O) (x : S) : HasDerivAt (fun t => Φ t i x) (δ w i x) 0 := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (δ w i x)).const_add (φ i x))
  have hΦ0 : Φ 0 = φ := by ext i x; simp [Φ]
  have hDP (x y : S) : (D w * B) x y = ∑ i, δ w i x * φ i y :=
    oep_mul_densityMatrix_apply (D w) φ x y
  have hPD (x y : S) : (B * D w) x y = ∑ i, δ w i y * φ i x := by
    have h := congrArg (fun M : Matrix S S ℝ => M y x) (Matrix.transpose_mul B (D w))
    change (B * D w) x y = ((D w)ᵀ * Bᵀ) y x at h
    rw [h, (hlin w).1, hBSym, hDP]
  have hΦD (x y : S) : HasDerivAt
      (fun t => Matrix.of (oepDensityMatrix (Φ t)) x y) (D w x y) 0 := by
    refine (HasDerivAt.fun_sum
      (u := Finset.univ) fun i _ => (hΦ i x).fun_mul (hΦ i y)).congr_deriv ?_
    change (∑ i, (δ w i x * Φ 0 i y + Φ 0 i x * δ w i y)) = D w x y
    rw [hΦ0, Finset.sum_add_distrib, ← hDP]
    simp_rw [mul_comm (φ _ x), ← hPD x y]
    exact congrArg (fun M : Matrix S S ℝ => M x y) (hlin w).2.1
  have hE := hasDerivAt_oepProjectorEnergy H₀ U (hD w)
  have hAux := hasDerivAt_oepProjectorEnergy H₀ U hΦD
  change HasDerivAt (fun t => oepProjectorEnergy H₀ U (P (v + t • w))) _ 0 at hE
  simp only [hBaseLine w] at hE
  simp only [hΦ0, ← show B = Matrix.of (oepDensityMatrix φ) from rfl,
    oepProjectorEnergy_densityMatrix] at hAux
  have hOrb := hasDerivAt_oepFockEnergy H₀ U hSym hUSym Φ (δ w) hΦ
  rw [hΦ0] at hOrb
  refine (hE.congr_deriv (hAux.unique hOrb)).congr_deriv ?_
  have hElem (i : O) (a : A) :
      (∑ x, ψ a x * ((∑ y, H₀ x y * φ i y) + oepHxAction U φ (φ i) x)) =
        oepHxElement U φ ψ a i - oepLocalElement (fun i a x => φ i x * ψ a x) v i a := by
    have hsum : ∑ x, ψ a x * ((∑ y, H₀ x y * φ i y) + oepHxAction U φ (φ i) x) =
        ∑ x, (εocc i * (ψ a x * φ i x) - φ i x * ψ a x * v x +
          ψ a x * oepHxAction U φ (φ i) x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show (∑ y, H₀ x y * φ i y) = εocc i * φ i x - v x * φ i x by
        linarith only [hOcc i x]]
      ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change εocc i * (ψ a ⬝ᵥ φ i) - (∑ x, φ i x * ψ a x * v x) +
      (∑ x, ψ a x * oepHxAction U φ (φ i) x) =
      (∑ x, ψ a x * oepHxAction U φ (φ i) x) - (∑ x, φ i x * ψ a x * v x)
    rw [hov]
    ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [oep_pairing_resolve φ ψ hComplete]
  change 2 * ((∑ j, (φ j ⬝ᵥ δ w i) * _) + _) = _
  simp only [hoo, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hElem, mul_assoc]
  rfl

end Coelestis.DFT
