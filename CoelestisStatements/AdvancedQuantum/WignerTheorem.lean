import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# QA-03 · Wigner's theorem on symmetry transformations (statement)

**Theory.** Wigner (1931): a symmetry of a quantum system is a map of pure states that preserves
every transition probability `|⟨ψ, φ⟩|²`. Such a map need not be linear, and it is only defined
on states, that is up to a phase on each vector. Wigner's theorem says that every symmetry is,
up to these phases, given by a single operator `U` that is either **unitary** (linear and
inner-product preserving) or **antiunitary** (conjugate-linear, with `⟨U ψ, U φ⟩ = conj ⟨ψ, φ⟩`;
time reversal is the standard example). Conversely, every map of this form preserves transition
probabilities.

**Setting.** A finite-dimensional complex inner-product space `E` (any dimension, including `0`
and `1`). A symmetry is described in Bargmann's form, as a map `T : E → E` on vectors whose
values on unit vectors matter: for all unit vectors `x, y`, `‖⟨T x, T y⟩‖ = ‖⟨x, y⟩‖`
(equivalent to preserving `|⟨x, y⟩|²`). Nothing is assumed about `T` off the unit sphere, and
neither linearity, continuity, nor surjectivity of `T` is assumed; `T` may change the phase of
each vector independently. A unitary is a linear isometric equivalence `E ≃ₗᵢ[ℂ] E`, an
antiunitary a conjugate-linear isometric equivalence `E ≃ₗᵢ⋆[ℂ] E` (Mathlib).

**Results.**
* `wigner_theorem`: if `T` preserves all transition probabilities between unit vectors, there is
  a unitary or an antiunitary `U` and, for every unit vector `x`, a phase `θ` with
  `T x = e^{iθ} U x`.
* `transitionProbability_of_unitary`, `transitionProbability_of_antiunitary`: the converse for
  each kind of operator.
* `wigner_iff`: the two directions together.

**Not covered here.** Infinite-dimensional (separable) Hilbert spaces; the formulation on the
projective space of rays or on rank-one projections (here a symmetry is a map of unit vectors and
the phases are explicit); uniqueness of `U` up to a global phase, and the fact that in dimension
`≥ 2` it cannot be both unitary and antiunitary; real and quaternionic Hilbert spaces; continuous
symmetry groups and Bargmann's theory of projective representations; Kadison's and Uhlhorn's
variants (preservation of orthogonality only, or of mixed states).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AdvancedQuantum/WignerTheorem.lean` under the same names.
-/

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace Coelestis.AdvancedQuantum

namespace WignerAux

/-- Formalization result · Complex scalar recovery in the linear phase case. -/
theorem alg_lin (p q a b : ℂ) (hp : ‖p‖ = ‖a‖) (hq : ‖q‖ = ‖b‖) (h1 : ‖p + q‖ = ‖a + b‖)
    (h2 : ‖p - I * q‖ = ‖a - I * b‖) : conj p * q = conj a * b := by
  sorry

/-- Formalization result · Complex scalar recovery in the conjugate-linear phase case. -/
theorem alg_anti (p q a b : ℂ) (hp : ‖p‖ = ‖a‖) (hq : ‖q‖ = ‖b‖) (h1 : ‖p + q‖ = ‖a + b‖)
    (h2 : ‖p + I * q‖ = ‖a - I * b‖) : conj p * q = conj (conj a * b) := by
  sorry

/-- Formalization result · Equal-norm complex scalars with a specified sum norm differ by a quarter-turn. -/
theorem alg_rot (p q : ℂ) (hpq : ‖q‖ = ‖p‖) (h : ‖p + q‖ ^ 2 = 2 * ‖p‖ ^ 2) :
    q = I * p ∨ q = -(I * p) := by
  sorry

/-- Proof auxiliary · Cancellation through conjugation by a nonzero scalar. -/
theorem cancel_conj {p q r : ℂ} (hp : p ≠ 0) (h : conj p * q = conj p * r) : q = r := by
  sorry

/-- `1/√2` and `1/√3`. -/
noncomputable def sH : ℝ := (Real.sqrt 2)⁻¹

noncomputable def tH : ℝ := (Real.sqrt 3)⁻¹

/-- Proof auxiliary · Positivity of the first normalization scalar. -/
theorem sH_pos : 0 < sH := by
  sorry

/-- Proof auxiliary · Positivity of the second normalization scalar. -/
theorem tH_pos : 0 < tH := by
  sorry

/-- Proof auxiliary · The first complex normalization scalar has square one half. -/
theorem csH_mul : (sH : ℂ) * sH = 1 / 2 := by
  sorry

/-- Proof auxiliary · The first real normalization scalar has square one half. -/
theorem sH_mul : sH * sH = 1 / 2 := by
  sorry

/-- Proof auxiliary · The second complex normalization scalar has square one third. -/
theorem ctH_mul : (tH : ℂ) * tH = 1 / 3 := by
  sorry

/-- Proof auxiliary · Norm of the first complex normalization scalar. -/
theorem norm_csH : ‖(sH : ℂ)‖ = sH := by
  sorry

/-- Proof auxiliary · Norm of the second complex normalization scalar. -/
theorem norm_ctH : ‖(tH : ℂ)‖ = tH := by
  sorry

/-- Proof auxiliary · The first complex normalization scalar is nonzero. -/
theorem csH_ne : (sH : ℂ) ≠ 0 := by
  sorry

theorem ctH_ne : (tH : ℂ) ≠ 0 := by
  sorry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Maps on unit vectors that preserve all transition probabilities `|⟨x, y⟩|`. -/
def IsWigner (T : E → E) : Prop :=
  ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖

theorem IsWigner.norm_map {T : E → E} (hT : IsWigner T) {x : E} (hx : ‖x‖ = 1) : ‖T x‖ = 1 := by
  sorry

/-- Proof auxiliary · Self-inner product one gives norm one. -/
theorem norm_eq_one_of_inner_self {v : E} (h : ⟪v, v⟫_ℂ = 1) : ‖v‖ = 1 := by
  sorry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem eq_of_inner_basis (b : OrthonormalBasis ι ℂ E) {x y : E}
    (h : ∀ i, ⟪b i, x⟫_ℂ = ⟪b i, y⟫_ℂ) : x = y := by
  rw [← b.sum_repr' x, ← b.sum_repr' y]; simp_rw [h]

/-- Proof auxiliary · Inner products of conjugated orthonormal-basis sums. -/
theorem inner_conjSum (b : OrthonormalBasis ι ℂ E) (x : E) (k : ι) :
    ⟪b k, ∑ l, conj ⟪b l, x⟫_ℂ • b l⟫_ℂ = conj ⟪b k, x⟫_ℂ := by
  simp [inner_sum, inner_smul_right, b.inner_eq_ite]

/-- The antiunitary `x ↦ ∑ conj ⟨b k, x⟩ b k` (complex conjugation of coordinates in `b`). -/
noncomputable def conjOf (b : OrthonormalBasis ι ℂ E) : E ≃ₗᵢ⋆[ℂ] E :=
  { toFun := fun x => ∑ k, conj ⟪b k, x⟫_ℂ • b k
    invFun := fun x => ∑ k, conj ⟪b k, x⟫_ℂ • b k
    map_add' := fun x y => by simp [inner_add_right, Finset.sum_add_distrib, add_smul]
    map_smul' := fun c x => by simp [inner_smul_right, Finset.smul_sum, smul_smul]
    left_inv := fun x => eq_of_inner_basis b fun k => by
      dsimp only; rw [inner_conjSum, inner_conjSum, Complex.conj_conj]
    right_inv := fun x => eq_of_inner_basis b fun k => by
      dsimp only; rw [inner_conjSum, inner_conjSum, Complex.conj_conj]
    norm_map' := fun x => by
      have h := b.sum_sq_norm_inner_right (∑ k, conj ⟪b k, x⟫_ℂ • b k)
      simp only [inner_conjSum, Complex.norm_conj, b.sum_sq_norm_inner_right] at h
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h.symm }

theorem inner_conjOf (b : OrthonormalBasis ι ℂ E) (x : E) (k : ι) :
    ⟪b k, conjOf b x⟫_ℂ = conj ⟪b k, x⟫_ℂ := by
  sorry

theorem inner_conjOf_conjOf (b : OrthonormalBasis ι ℂ E) (x y : E) :
    ⟪conjOf b x, conjOf b y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  sorry

/-- Formalization result · Basis conjugation is an involution. -/
theorem conjOf_conjOf (b : OrthonormalBasis ι ℂ E) (x : E) : conjOf b (conjOf b x) = x := by
  sorry

/-- Linear relation of the `j`-th coefficient to the base coefficient. -/
def LinAt (b b' : OrthonormalBasis ι ℂ E) (i0 : ι) (T : E → E) (j : ι) : Prop :=
  ∀ x : E, ‖x‖ = 1 → conj ⟪b' i0, T x⟫_ℂ * ⟪b' j, T x⟫_ℂ = conj ⟪b i0, x⟫_ℂ * ⟪b j, x⟫_ℂ

/-- Antilinear relation of the `j`-th coefficient to the base coefficient. -/
def AntiAt (b b' : OrthonormalBasis ι ℂ E) (i0 : ι) (T : E → E) (j : ι) : Prop :=
  ∀ x : E, ‖x‖ = 1 →
    conj ⟪b' i0, T x⟫_ℂ * ⟪b' j, T x⟫_ℂ = conj (conj ⟪b i0, x⟫_ℂ * ⟪b j, x⟫_ℂ)

variable (b b' : OrthonormalBasis ι ℂ E) (i0 : ι) (T : E → E)

/-- Hypothesis `P1`: moduli of coefficients are preserved. -/
def CoeffNorm : Prop := ∀ x : E, ‖x‖ = 1 → ∀ k, ‖⟪b' k, T x⟫_ℂ‖ = ‖⟪b k, x⟫_ℂ‖

omit [DecidableEq ι] in
theorem coeff_zero {b b' : OrthonormalBasis ι ℂ E} {T : E → E} (hP : CoeffNorm b b' T) {x : E}
    (hx : ‖x‖ = 1) {k : ι} (h : ⟪b k, x⟫_ℂ = 0) : ⟪b' k, T x⟫_ℂ = 0 := by
  sorry

/-- Proof auxiliary · The normalized map satisfies one of the two coefficient rules. -/
theorem lin_or_anti (hT : IsWigner T) (hP : CoeffNorm b b' T) {j : ι} (hj : j ≠ i0)
    (hU : ∀ x : E, ‖x‖ = 1 →
      ‖⟪b' i0, T x⟫_ℂ + ⟪b' j, T x⟫_ℂ‖ = ‖⟪b i0, x⟫_ℂ + ⟪b j, x⟫_ℂ‖) :
    LinAt b b' i0 T j ∨ AntiAt b b' i0 T j := by
  sorry

/-- Proof auxiliary · The linear and conjugate-linear coefficient rules are incompatible. -/
theorem not_lin_anti (hT : IsWigner T) (hP : CoeffNorm b b' T) {j j1 : ι} (hj : j ≠ i0)
    (hj1 : j1 ≠ i0) (hjj : j ≠ j1) (hL : LinAt b b' i0 T j) (hA : AntiAt b b' i0 T j1) :
    False := by
  sorry

/-- Proof auxiliary · The linear coefficient rule determines the map up to phase. -/
theorem final_lin (hT : IsWigner T) (hP : CoeffNorm b b' T)
    (hL : ∀ j, j ≠ i0 → LinAt b b' i0 T j) :
    ∀ x : E, ‖x‖ = 1 → ∃ l : ℂ, ‖l‖ = 1 ∧ T x = l • b.equiv b' (Equiv.refl ι) x := by
  sorry

/-- Formalization result · Antiunitary maps conjugate inner products. -/
theorem inner_map_map_antiunitary (U : E ≃ₗᵢ⋆[ℂ] E) (x y : E) :
    ⟪U x, U y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  sorry

/-- Formalization result · A unit-norm complex number is the exponential of its imaginary argument. -/
theorem exp_arg_of_norm_one {l : ℂ} (hl : ‖l‖ = 1) : Complex.exp (l.arg * I) = l := by
  sorry

theorem exists_basis [FiniteDimensional ℂ E] (hT : IsWigner T) :
    ∃ b' : OrthonormalBasis ι ℂ E, CoeffNorm b b' T ∧ ∀ j, j ≠ i0 → ∀ x : E, ‖x‖ = 1 →
      ‖⟪b' i0, T x⟫_ℂ + ⟪b' j, T x⟫_ℂ‖ = ‖⟪b i0, x⟫_ℂ + ⟪b j, x⟫_ℂ‖ := by
  sorry

end WignerAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Wigner's theorem** (finite dimension): a map that preserves every transition probability
`|⟨x, y⟩|` between unit vectors is, up to a phase on each unit vector, a unitary or an
antiunitary operator. -/
theorem wigner_theorem [FiniteDimensional ℂ E] (T : E → E)
    (hT : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) :
    (∃ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) ∨
    (∃ U : E ≃ₗᵢ⋆[ℂ] E, ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) := by
  sorry

/-- Converse, unitary case: a unitary up to phases preserves transition probabilities. -/
theorem transitionProbability_of_unitary (T : E → E) (U : E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) :
    ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  sorry

/-- Converse, antiunitary case: an antiunitary up to phases preserves transition
probabilities. -/
theorem transitionProbability_of_antiunitary (T : E → E) (U : E ≃ₗᵢ⋆[ℂ] E)
    (hU : ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) :
    ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  sorry

/-- Wigner's theorem as an equivalence (finite dimension). -/
theorem wigner_iff [FiniteDimensional ℂ E] (T : E → E) :
    (∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) ↔
    ((∃ U : E ≃ₗᵢ[ℂ] E, ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x) ∨
     (∃ U : E ≃ₗᵢ⋆[ℂ] E, ∀ x : E, ‖x‖ = 1 → ∃ θ : ℝ, T x = Complex.exp (θ * I) • U x)) := by
  sorry

end Coelestis.AdvancedQuantum
