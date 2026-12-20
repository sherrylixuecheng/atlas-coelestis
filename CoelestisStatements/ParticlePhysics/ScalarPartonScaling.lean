import CoelestisStatements.ParticlePhysics.PartonShellConvolution
import Mathlib

/-!
# PP-24 · Scalar versus spin-half Bjorken scaling

Use the same null collinear momenta and charge-weighted density convention
as PartonTensor. The scalar vector current is the sum of the incident and
outgoing momenta. The reduced numerator is half its outer product, with
the same overall half as the spin-averaged Dirac trace in the reduced
spin-half numerator. On shell the current is parallel to the transverse
target momentum. A rank argument shows that the metric coefficient is
unique, independently of the choice of longitudinal coefficient.
No claim about target masses, radiative corrections or higher twist.
-/

set_option autoImplicit false
open MeasureTheory Filter
open scoped minkowskiMatrix Topology BoundedContinuousFunction
namespace Coelestis.ParticlePhysics

open Coelestis.QuantumFieldTheory

noncomputable def scalarPartonNumerator (k k' : Fin 1 ⊕ Fin 3 → ℝ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  fun i j => (k i + k' i) * (k j + k' j) / 2

/-- A nonzero metric term cannot be expressed by two rank-one tensors. -/
theorem dis_first_coefficient_unique (P q : Fin 1 ⊕ Fin 3 → ℝ) (a b c d : ℝ)
    (he : transverseDISTensor P q a b = transverseDISTensor P q c d) : a = c := by
  contrapose! he
  let v := fun i => P i - disDot P q / disDot q q * q i
  let U : Matrix (Fin 1 ⊕ Fin 3) (Fin 2) ℝ := fun i => ![q i, v i]
  let W : Matrix (Fin 2) (Fin 1 ⊕ Fin 3) ℝ :=
    ![fun j => q j / disDot q q, fun j => ((b-d) / disDot P q / (a-c)) * v j]
  intro same
  have hfac : U * W = @minkowskiMatrix 3 := by
    ext i j
    have eq := congrFun (congrFun same i) j
    change (U * W) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change q i * (q j / disDot q q) +
      v i * (((b - d) / disDot P q / (a - c)) * v j) = _
    apply (mul_left_inj' (sub_ne_zero.mpr he)).mp
    change a * (-(minkowskiMatrix : Matrix _ _ ℝ) i j + q i * q j / disDot q q) +
      b / disDot P q * v i * v j =
      c * (-(minkowskiMatrix : Matrix _ _ ℝ) i j + q i * q j / disDot q q) +
      d / disDot P q * v i * v j at eq
    have cancel := div_mul_cancel₀ ((b - d) / disDot P q) (sub_ne_zero.mpr he)
    simp only [div_eq_mul_inv] at eq cancel ⊢
    linear_combination eq + v i * v j * cancel
  have hr := (Matrix.rank_mul_le_left U W).trans U.rank_le_card_width
  have hl := Matrix.rank_mul_le_left (@minkowskiMatrix 3) (@minkowskiMatrix 3)
  rw [hfac] at hr
  rw [minkowskiMatrix.sq, Matrix.rank_one] at hl
  have hc := hl.trans hr
  norm_num [Fintype.card_sum] at hc

theorem scalar_parton_tensor_decomposition
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (x : ℝ) (ρ : ℝ → ℝ)
    (hP : disDot P P = 0) (hPq : 0 < disDot P q) (hq : disDot q q < 0)
    (hOut : disDot (fun i => x * P i + q i) (fun i => x * P i + q i) = 0) :
    (ρ x / (2 * x * disDot P q)) •
      scalarPartonNumerator (fun i => x * P i) (fun i => x * P i + q i) =
      transverseDISTensor P q 0 (x * ρ x) := by
  have onShell := parton_fraction_on_shell P q x hP hPq hOut
  have positive : 0 < x := by rw [onShell]; exact div_pos (neg_pos.mpr hq) (by positivity)
  have identity := (eq_div_iff (show 2 * disDot P q ≠ 0 by positivity)).mp onShell
  have transfer : disDot q q = -(2 * x * disDot P q) := by linarith
  have current (i : Fin 1 ⊕ Fin 3) :
      x * P i + (x * P i + q i) =
        2 * x * (P i - disDot P q / disDot q q * q i) := by
    rw [transfer]
    field_simp [positive.ne', hPq.ne']
    <;> ring
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, scalarPartonNumerator, transverseDISTensor,
    current, zero_mul, zero_add]
  field_simp [positive.ne', hPq.ne']
  <;> ring

/-- The affine shell integral selects the scalar tensor, with vanishing F₁. -/
theorem scalar_parton_weak_convolution
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (x : ℝ) (ρ : ℝ → ℝ) (i j : Fin 1 ⊕ Fin 3)
    (g : ℝ →ᵇ ℝ) (hP : disDot P P = 0) (hPq : 0 < disDot P q) (hq : disDot q q < 0)
    (hOut : disDot (fun l => x * P l + q l) (fun l => x * P l + q l) = 0)
    (hg : g x = (ρ x / x) *
      scalarPartonNumerator (fun l => x * P l) (fun l => x * P l + q l) i j) :
    Tendsto (fun ε : ℝ => ∫ ξ,
      scalarPropagatorJump ((2 * disDot P q) * (ξ - x)) ε * (g ξ : ℂ))
      (𝓝[>] 0)
      (𝓝 ((↑(-2 * Real.pi * transverseDISTensor P q 0 (x * ρ x) i j) : ℂ) *
        Complex.I)) := by
  have element := congrFun (congrFun
    (scalar_parton_tensor_decomposition P q x ρ hP hPq hq hOut) i) j
  have rescale : g x / (2 * disDot P q) = transverseDISTensor P q 0 (x * ρ x) i j := by
    rw [hg, ← element, Matrix.smul_apply, smul_eq_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  convert parton_affine_shell_jump g x (2 * disDot P q) (by positivity) using 3
  rw [mul_div_assoc, rescale]

/-- A null target with nonzero transfer has a nonvanishing transverse projection. -/
theorem dis_coefficients_unique (P q : Fin 1 ⊕ Fin 3 → ℝ) (a b c d : ℝ)
    (hP : disDot P P = 0) (hPq : 0 < disDot P q) (hq : disDot q q < 0)
    (he : transverseDISTensor P q a b = transverseDISTensor P q c d) :
    a = c ∧ b = d := by
  have first := dis_first_coefficient_unique P q a b c d he
  refine ⟨first, ?_⟩
  let z := disDot P q / disDot q q
  have existsCoordinate : ∃ i, P i - z * q i ≠ 0 := by
    by_contra! vanish
    have zeroDot : z * disDot P q = 0 := by
      rw [← hP]
      simp only [disDot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have coord := sub_eq_zero.mp (vanish j)
      linear_combination -(minkowskiMatrix : Matrix _ _ ℝ) i j * P i * coord
    exact (mul_ne_zero (div_ne_zero hPq.ne' hq.ne) hPq.ne') zeroDot
  obtain ⟨i, hi⟩ := existsCoordinate
  have eq := congrFun (congrFun he i) i
  subst c
  unfold transverseDISTensor at eq
  have second := add_left_cancel eq
  have cancel := mul_right_cancel₀ hi (mul_right_cancel₀ hi second)
  exact (div_left_inj₀ hPq.ne').mp cancel

/-- Any extracted structure functions for these two reduced tensors have
the same F₂ for equal density, while only spin half obeys Callan–Gross
at positive x and nonzero density. -/
theorem parton_spin_comparison (P q : Fin 1 ⊕ Fin 3 → ℝ) (x : ℝ) (ρ : ℝ → ℝ)
    (hP : disDot P P = 0) (hPq : 0 < disDot P q) (hq : disDot q q < 0)
    (hOut : disDot (fun i => x * P i + q i) (fun i => x * P i + q i) = 0)
    (a b c d : ℝ)
    (hf : transverseDISTensor P q a b = (ρ x / (2 * x * disDot P q)) •
      spinHalfPartonNumerator (fun i => x * P i) (fun i => x * P i + q i))
    (hs : transverseDISTensor P q c d = (ρ x / (2 * x * disDot P q)) •
      scalarPartonNumerator (fun i => x * P i) (fun i => x * P i + q i)) :
    a = ρ x / 2 ∧ b = 2 * x * a ∧ c = 0 ∧ d = x * ρ x ∧ b = d := by
  have spinHalf : transverseDISTensor P q a b =
      transverseDISTensor P q (ρ x / 2) (x * ρ x) := calc
    _ = _ := hf
    _ = _ := by
      have identity := (spin_half_parton_tensor_decomposition P q x ρ hP hPq hq hOut).1
      rwa [← parton_fraction_on_shell P q x hP hPq hOut] at identity
  have scalar : transverseDISTensor P q c d = transverseDISTensor P q 0 (x * ρ x) :=
    hs.trans (scalar_parton_tensor_decomposition P q x ρ hP hPq hq hOut)
  obtain ⟨rfl, rfl⟩ := dis_coefficients_unique P q _ _ _ _ hP hPq hq spinHalf
  obtain ⟨rfl, rfl⟩ := dis_coefficients_unique P q _ _ _ _ hP hPq hq scalar
  exact ⟨rfl, by ring, rfl, rfl, rfl⟩

end Coelestis.ParticlePhysics
