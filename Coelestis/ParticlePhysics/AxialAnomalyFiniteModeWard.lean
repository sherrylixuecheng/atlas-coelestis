import Mathlib

/-!
# PP-72 · Euclidean axial Ward identity for a finite Dirac mode sum

For a real Abelian potential on four-dimensional Euclidean coordinate
space, use the covariant derivative `∂μ + i e Aμ` and Hermitian gamma
matrices. The product rule and the anticommutation of the chirality
matrix with each gamma matrix give the divergence of the mode current
`ψ† γμ Γ ψ` as `-2 i λ ψ† Γ ψ` for an eigenmode of eigenvalue `i λ`.
Weighting the modes by `w/(m + i λ)` yields the exact finite-regulator
identity `div J - 2m P = -2 S`, where `S` is the chiral density with
weight `w`. For the heat cutoff, take `w = exp(-t λ²)`.
Pointwise unitary phase rotations leave the bilinear current invariant.
The continuum spectral construction, cutoff removal, local interacting
heat-kernel coefficient, and identification with the quantum Ward
identity remain separate.
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate Matrix

namespace Coelestis.ParticlePhysics
noncomputable section

local notation "Point₄" => (Fin 4 → ℝ)

variable {s : Type*} [Fintype s]

/-- Coordinate derivative of a complex-valued function on real Euclidean space. -/
def abjModePartial (μ : Fin 4) (f : Point₄ → ℂ) (x : Point₄) : ℂ :=
  fderiv ℝ f x (Pi.single μ 1)

/-- The Euclidean Dirac differential expression on a charged spinor. -/
def abjModeDirac (γ : Fin 4 → Matrix s s ℂ) (e : ℝ) (A : Fin 4 → Point₄ → ℝ)
    (ψ : Point₄ → s → ℂ) (x : Point₄) : s → ℂ :=
  ∑ μ, γ μ *ᵥ ((fun j => abjModePartial μ (fun y => ψ y j) x) +
    (Complex.I * (e : ℂ) * (A μ x : ℂ)) • ψ x)

/-- The local axial current of an individual mode, for its Euclidean adjoint. -/
def abjModeCurrent (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ)
    (ψ : Point₄ → s → ℂ) (μ : Fin 4) (x : Point₄) : ℂ :=
  star (ψ x) ⬝ᵥ ((γ μ * Γ) *ᵥ ψ x)

/-- The local chirality density of one mode. -/
def abjModeChirality (Γ : Matrix s s ℂ) (ψ : Point₄ → s → ℂ) (x : Point₄) : ℂ :=
  star (ψ x) ⬝ᵥ (Γ *ᵥ ψ x)


private theorem abjModePartial_sum {n : Type*} (modes : Finset n) (μ : Fin 4)
    (f : n → Point₄ → ℂ) (x : Point₄)
    (hf : ∀ k ∈ modes, DifferentiableAt ℝ (f k) x) :
    abjModePartial μ (fun y => ∑ k ∈ modes, f k y) x =
      ∑ k ∈ modes, abjModePartial μ (f k) x := by
  simp only [abjModePartial, fderiv_fun_sum hf, _root_.sum_apply]

private theorem abjModePartial_mul (μ : Fin 4) (f g : Point₄ → ℂ) (x : Point₄)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    abjModePartial μ (fun y => f y * g y) x =
      f x * abjModePartial μ g x + g x * abjModePartial μ f x := by
  simp only [abjModePartial, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]

private theorem abjModePartial_const_mul (μ : Fin 4) (a : ℂ) (f : Point₄ → ℂ) (x : Point₄)
    (hf : DifferentiableAt ℝ f x) :
    abjModePartial μ (fun y => a * f y) x = a * abjModePartial μ f x := by
  rw [abjModePartial_mul μ _ f x (differentiableAt_const a) hf]
  simp [abjModePartial]

private theorem abjModePartial_star (μ : Fin 4) (f : Point₄ → ℂ) (x : Point₄)
    (hf : DifferentiableAt ℝ f x) :
    abjModePartial μ (fun y => star (f y)) x = star (abjModePartial μ f x) := by
  change fderiv ℝ ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ f) x (Pi.single μ 1) = _
  rw [fderiv_comp x (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt hf]
  rw [ContinuousLinearMap.fderiv]
  rfl

private theorem abj_mode_bilinear_differentiable (M : Matrix s s ℂ)
    (ψ : Point₄ → s → ℂ) (x : Point₄)
    (hDiff : ∀ j, DifferentiableAt ℝ (fun y => ψ y j) x) :
    DifferentiableAt ℝ (fun y => star (ψ y) ⬝ᵥ (M *ᵥ ψ y)) x := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  have hs (i : s) : DifferentiableAt ℝ (fun y => star (ψ y i)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x (hDiff i)
  exact DifferentiableAt.fun_sum fun i _ =>
    (hs i).mul (DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_const (M i j)).mul (hDiff j))

private theorem abj_mode_bilinear_partial (M : Matrix s s ℂ)
    (ψ : Point₄ → s → ℂ) (x : Point₄) (μ : Fin 4)
    (hDiff : ∀ j, DifferentiableAt ℝ (fun y => ψ y j) x) :
    let d (j : s) := abjModePartial μ (fun y => ψ y j) x
    abjModePartial μ (fun y => star (ψ y) ⬝ᵥ (M *ᵥ ψ y)) x =
      star d ⬝ᵥ (M *ᵥ ψ x) + star (ψ x) ⬝ᵥ (M *ᵥ d) := by
  dsimp only
  have hs (i : s) : DifferentiableAt ℝ (fun y => star (ψ y i)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x (hDiff i)
  have hd (i j : s) : DifferentiableAt ℝ (fun y => M i j * ψ y j) x :=
    (differentiableAt_const (M i j)).mul (hDiff j)
  have hrow (i : s) : DifferentiableAt ℝ (fun y => ∑ j, M i j * ψ y j) x :=
    DifferentiableAt.fun_sum fun j _ => hd i j
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  erw [abjModePartial_sum Finset.univ μ (fun i y => star (ψ y i) * ∑ j, M i j * ψ y j) x
    (fun i _ => (hs i).mul (hrow i)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [abjModePartial_mul μ (fun y => star (ψ y i)) (fun y => ∑ j, M i j * ψ y j) x
    (hs i) (hrow i), abjModePartial_star μ _ x (hDiff i),
    abjModePartial_sum Finset.univ μ (fun j y => M i j * ψ y j) x (fun j _ => hd i j)]
  have hconst (j : s) : abjModePartial μ (fun y => M i j * ψ y j) x =
      M i j * abjModePartial μ (fun y => ψ y j) x :=
    abjModePartial_const_mul μ _ _ x (hDiff j)
  simp_rw [hconst]
  ring

/-- The divergence of the mode current follows from the covariant Dirac eigenmode equation. -/
theorem abj_mode_current_divergence
    (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ)
    (hHerm : ∀ μ, (γ μ).IsHermitian) (hAnti : ∀ μ, γ μ * Γ = -(Γ * γ μ))
    (e : ℝ) (A : Fin 4 → Point₄ → ℝ) (ψ : Point₄ → s → ℂ) (frequency : ℝ) (x : Point₄)
    (hDiff : ∀ j, DifferentiableAt ℝ (fun y => ψ y j) x)
    (hMode : abjModeDirac γ e A ψ x = (Complex.I * (frequency : ℂ)) • ψ x) :
    (∑ μ, abjModePartial μ (abjModeCurrent γ Γ ψ μ) x) =
      -2 * (Complex.I * (frequency : ℂ)) * abjModeChirality Γ ψ x := by
  let d (μ : Fin 4) (j : s) := abjModePartial μ (fun y => ψ y j) x
  let a (μ : Fin 4) := Complex.I * (e : ℂ) * (A μ x : ℂ)
  let Q (μ : Fin 4) := γ μ *ᵥ (d μ + a μ • ψ x)
  have hStarA (μ : Fin 4) : star (a μ) = -a μ := by
    simp [a]
  have hStarFrequency : star (Complex.I * (frequency : ℂ)) = -(Complex.I * (frequency : ℂ)) := by
    simp
  have hQ (μ : Fin 4) :
      abjModePartial μ (abjModeCurrent γ Γ ψ μ) x =
        star (Q μ) ⬝ᵥ (Γ *ᵥ ψ x) - star (ψ x) ⬝ᵥ (Γ *ᵥ Q μ) := by
    have hAssoc (v : s → ℂ) :
        star v ⬝ᵥ ((γ μ * Γ) *ᵥ ψ x) =
          star (γ μ *ᵥ v) ⬝ᵥ (Γ *ᵥ ψ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec, (hHerm μ).eq]
    have hSwap (v : s → ℂ) : (γ μ * Γ) *ᵥ v = -(Γ *ᵥ (γ μ *ᵥ v)) := by
      rw [hAnti μ, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    unfold abjModeCurrent
    rw [abj_mode_bilinear_partial (γ μ * Γ) ψ x μ hDiff]
    change star (d μ) ⬝ᵥ ((γ μ * Γ) *ᵥ ψ x) +
      star (ψ x) ⬝ᵥ ((γ μ * Γ) *ᵥ d μ) = _
    rw [hAssoc (d μ), hSwap (d μ), dotProduct_neg]
    simp only [Q, Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul, hStarA,
      add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      ← hAssoc (ψ x), hSwap (ψ x), dotProduct_neg]
    ring
  simp_rw [hQ]
  rw [Finset.sum_sub_distrib, ← sum_dotProduct, ← star_sum, ← dotProduct_sum, ← Matrix.mulVec_sum]
  change star (abjModeDirac γ e A ψ x) ⬝ᵥ (Γ *ᵥ ψ x) -
    star (ψ x) ⬝ᵥ (Γ *ᵥ abjModeDirac γ e A ψ x) = _
  rw [hMode]
  simp only [abjModeChirality, star_smul, hStarFrequency, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

/-- Finite diagonal mode sums satisfy the regulated axial Ward identity with mass term. -/
theorem abj_finite_mode_ward {n : Type*} (modes : Finset n)
    (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ)
    (hHerm : ∀ μ, (γ μ).IsHermitian) (hAnti : ∀ μ, γ μ * Γ = -(Γ * γ μ))
    (e : ℝ) (A : Fin 4 → Point₄ → ℝ) (ψ : n → Point₄ → s → ℂ) (frequency : n → ℝ)
    (w : n → ℂ) (m : ℝ) (hm : 0 < m) (x : Point₄)
    (hDiff : ∀ k ∈ modes, ∀ j, DifferentiableAt ℝ (fun y => ψ k y j) x)
    (hMode : ∀ k ∈ modes, abjModeDirac γ e A (ψ k) x = (Complex.I * (frequency k : ℂ)) • ψ k x) :
    let c (k : n) := w k / ((m : ℂ) + Complex.I * (frequency k : ℂ))
    (∑ μ, abjModePartial μ (fun y => ∑ k ∈ modes, c k * abjModeCurrent γ Γ (ψ k) μ y) x) -
      2 * (m : ℂ) * (∑ k ∈ modes, c k * abjModeChirality Γ (ψ k) x) =
        -2 * ∑ k ∈ modes, w k * abjModeChirality Γ (ψ k) x := by
  let c (k : n) := w k / ((m : ℂ) + Complex.I * (frequency k : ℂ))
  change (∑ μ, abjModePartial μ (fun y => ∑ k ∈ modes, c k * abjModeCurrent γ Γ (ψ k) μ y) x) -
    2 * (m : ℂ) * (∑ k ∈ modes, c k * abjModeChirality Γ (ψ k) x) =
      -2 * ∑ k ∈ modes, w k * abjModeChirality Γ (ψ k) x
  have hDeriv (μ : Fin 4) :
      abjModePartial μ (fun y => ∑ k ∈ modes, c k * abjModeCurrent γ Γ (ψ k) μ y) x =
        ∑ k ∈ modes, c k * abjModePartial μ (abjModeCurrent γ Γ (ψ k) μ) x := by
    have hC (k : n) (hk : k ∈ modes) : DifferentiableAt ℝ (abjModeCurrent γ Γ (ψ k) μ) x :=
      abj_mode_bilinear_differentiable (γ μ * Γ) (ψ k) x (hDiff k hk)
    erw [abjModePartial_sum modes μ (fun k y => c k * abjModeCurrent γ Γ (ψ k) μ y) x
      (fun k hk => (differentiableAt_const (c k)).mul (hC k hk))]
    exact Finset.sum_congr rfl fun k hk => abjModePartial_const_mul μ _ _ x (hC k hk)
  simp_rw [hDeriv]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [abj_mode_current_divergence γ Γ hHerm hAnti e A (ψ k) (frequency k) x (hDiff k hk) (hMode k hk)]
  have hDenom : (m : ℂ) + Complex.I * (frequency k : ℂ) ≠ 0 := by
    intro hz
    have hRe := congrArg Complex.re hz
    simp [Complex.mul_re] at hRe
    exact hm.ne' hRe
  dsimp only [c]
  field_simp [hDenom]
  ring

/-- Multiplying a mode by a unitary phase leaves each component of its axial current invariant. -/
theorem abj_mode_current_phase
    (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ) (ψ : Point₄ → s → ℂ)
    (u : Point₄ → ℂ) (μ : Fin 4) (x : Point₄) (hu : star (u x) * u x = 1) :
    abjModeCurrent γ Γ (fun y => u y • ψ y) μ x = abjModeCurrent γ Γ ψ μ x := by
  have hu' : u x * star (u x) = 1 := by simpa only [mul_comm] using hu
  simp only [abjModeCurrent, star_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, ← mul_assoc, hu', one_mul]

end
end Coelestis.ParticlePhysics
