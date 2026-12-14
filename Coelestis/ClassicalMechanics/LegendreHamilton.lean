import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# CM-07 · Legendre transform: Euler–Lagrange ⇔ Hamilton for a natural Lagrangian

Configuration space `ℝⁿ` (`Fin n → ℝ`), a constant positive-definite mass matrix `M` and a
potential `V : ℝⁿ → ℝ`. The natural Lagrangian is `L(q, v) = ½ vᵀ M v − V(q)`; it is
hyperregular. Partial derivatives are Fréchet derivatives along the coordinate directions,
`(∂f/∂x)ᵢ = Df(x) eᵢ`; the potential gradient is `(∇V)ᵢ = DV(q) eᵢ`.

* The Legendre (fibre-derivative) map `v ↦ ∂L/∂v (q, v)` equals `v ↦ M v`, a bijection of `ℝⁿ`
  with inverse `p ↦ M⁻¹ p`.
* The Legendre transform `H(q, p) = p · v − L(q, v)` at `p = M v` equals
  `½ pᵀ M⁻¹ p + V(q)`; equivalently `H(q, p) = sup_v (p · v − L(q, v))`, with the supremum
  attained at `v = M⁻¹ p`.
* `∂H/∂p = M⁻¹ p` and `∂H/∂q = ∇V(q)`.
* A curve `(q(t), v(t))` satisfies `q̇ = v` and the Euler–Lagrange equation
  `d/dt (∂L/∂v) = ∂L/∂q` iff its image `(q(t), p(t) = M v(t))` satisfies Hamilton's equations
  `q̇ = ∂H/∂p`, `ṗ = −∂H/∂q`. Conversely, every phase-space curve `(q, p)` is the image of
  `(q, M⁻¹ p)`, so Hamiltonian curves are exactly the images of Lagrangian ones.
* For a twice differentiable configuration curve, the Euler–Lagrange equation is Newton's law
  `M q̈ = −∇V(q)`.

All derivatives are stated with explicit `HasDerivAt`. The identities hold for any `V`; when `V`
is not differentiable the Fréchet derivative is Mathlib's junk value `0` on both sides, so the
physically meaningful case is differentiable `V`.

**Not covered.** General (non-quadratic in `v`, or position-dependent `M(q)`) hyperregular
Lagrangians; time-dependent Lagrangians; manifolds and cotangent bundles; the symplectic
formulation; existence of solutions.

**Proof sketch.** The quadratic form `½ xᵀ A x` with `A` symmetric has coordinate derivatives
`(A x)ᵢ`, computed along the lines `x + s eᵢ`. `M` is symmetric (positive definite) and invertible,
and `M⁻¹` is symmetric. The sup bound is `½ (v − M⁻¹p)ᵀ M (v − M⁻¹p) ≥ 0`. The equivalence of the
curve equations is then a rewrite with these formulas.

Catalogue: CM-07.
-/

namespace Coelestis.ClassicalMechanics

open Matrix

variable {n : ℕ}

/-- The natural Lagrangian `L(q, v) = ½ vᵀ M v − V(q)`. -/
noncomputable def naturalLagrangian (M : Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ)
    (q v : Fin n → ℝ) : ℝ :=
  (1 / 2) * (v ⬝ᵥ M *ᵥ v) - V q

/-- The natural Hamiltonian `H(q, p) = ½ pᵀ M⁻¹ p + V(q)`. -/
noncomputable def naturalHamiltonian (M : Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ)
    (q p : Fin n → ℝ) : ℝ :=
  (1 / 2) * (p ⬝ᵥ M⁻¹ *ᵥ p) + V q

/-- Coordinate partial derivatives in the first slot: `(∂F/∂x)ᵢ (x, y) = D(F(·, y))(x) eᵢ`. -/
noncomputable def partialFst (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => fderiv ℝ (fun x' => F x' y) x (Pi.single i 1)

/-- Coordinate partial derivatives in the second slot: `(∂F/∂y)ᵢ (x, y) = D(F(x, ·))(y) eᵢ`. -/
noncomputable def partialSnd (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => fderiv ℝ (fun y' => F x y') y (Pi.single i 1)

/-- The coordinate gradient `(∇V)ᵢ (q) = DV(q) eᵢ`. -/
noncomputable def coordGradient (V : (Fin n → ℝ) → ℝ) (q : Fin n → ℝ) : Fin n → ℝ :=
  fun i => fderiv ℝ V q (Pi.single i 1)

/-! ### Auxiliary facts -/

private lemma posDef_transpose_eq {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) : Mᵀ = M := by
  have h := hM.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

private lemma inv_transpose_eq {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (M⁻¹)ᵀ = M⁻¹ := by
  rw [transpose_nonsing_inv, posDef_transpose_eq hM]

private lemma mul_inv_eq_one {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) : M * M⁻¹ = 1 :=
  mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma inv_mul_eq_one {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) : M⁻¹ * M = 1 :=
  nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM.isUnit)

/-- For symmetric `A`, `x ⬝ (A y) = y ⬝ (A x)`. -/
private lemma dot_mulVec_symm {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) (x y : Fin n → ℝ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

/-- A derivative along a line computes the Fréchet derivative in that direction. -/
private lemma fderiv_apply_of_line {f : (Fin n → ℝ) → ℝ} {x e : Fin n → ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f x) (h : HasDerivAt (fun s : ℝ => f (x + s • e)) c 0) :
    fderiv ℝ f x e = c := by
  have hline : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
    exact HasDerivAt.congr_deriv this (one_smul ℝ e)
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℝ) hline).unique h

private lemma differentiable_quadForm (A : Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ (fun x : Fin n → ℝ => (1 / 2) * (x ⬝ᵥ A *ᵥ x)) := by
  have : (fun x : Fin n → ℝ => (1 / 2) * (x ⬝ᵥ A *ᵥ x)) =
      fun x => (1 / 2) * ∑ i, x i * ∑ j, A i j * x j := by
    funext x; simp [dotProduct, mulVec]
  rw [this]
  fun_prop

/-- Coordinate derivatives of `½ xᵀ A x` for symmetric `A` are `(A x)ᵢ`. -/
private lemma fderiv_quadForm {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) (x : Fin n → ℝ)
    (i : Fin n) :
    fderiv ℝ (fun x' : Fin n → ℝ => (1 / 2) * (x' ⬝ᵥ A *ᵥ x')) x (Pi.single i 1) =
      (A *ᵥ x) i := by
  apply fderiv_apply_of_line ((differentiable_quadForm A) x)
  set e : Fin n → ℝ := Pi.single i 1
  have hexp : (fun s : ℝ => (1 / 2) * ((x + s • e) ⬝ᵥ A *ᵥ (x + s • e))) =
      fun s => (1 / 2) * (x ⬝ᵥ A *ᵥ x) + s * ((1 / 2) * (e ⬝ᵥ A *ᵥ x + x ⬝ᵥ A *ᵥ e)) +
        s ^ 2 * ((1 / 2) * (e ⬝ᵥ A *ᵥ e)) := by
    funext s
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    ring
  rw [hexp]
  set c0 : ℝ := (1 / 2) * (x ⬝ᵥ A *ᵥ x)
  set c1 : ℝ := (1 / 2) * (e ⬝ᵥ A *ᵥ x + x ⬝ᵥ A *ᵥ e)
  set c2 : ℝ := (1 / 2) * (e ⬝ᵥ A *ᵥ e)
  have hd : HasDerivAt (fun s : ℝ => c0 + s * c1 + s ^ 2 * c2) c1 0 := by
    have := HasDerivAt.add (HasDerivAt.add (hasDerivAt_const (0 : ℝ) c0)
      (HasDerivAt.mul_const (hasDerivAt_id' (0 : ℝ)) c1))
      (HasDerivAt.mul_const (hasDerivAt_pow 2 (0 : ℝ)) c2)
    exact HasDerivAt.congr_deriv this (by simp)
  convert hd using 1
  simp only [c1]
  rw [dot_mulVec_symm hA x e]
  simp [e]
  ring

/-! ### The Legendre map -/

/-- **Fibre derivative.** For a positive-definite `M`, the Legendre map of the natural Lagrangian is
`∂L/∂v (q, v) = M v`. -/
theorem naturalLagrangian_partialSnd {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (V : (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ) :
    partialSnd (naturalLagrangian M V) q v = M *ᵥ v := by
  funext i
  simp only [partialSnd, naturalLagrangian]
  rw [fderiv_sub_const]
  exact fderiv_quadForm (posDef_transpose_eq hM) v i

/-- **Hyperregularity.** The Legendre map `v ↦ M v` is a bijection of `ℝⁿ` whose inverse is
`p ↦ M⁻¹ p`. -/
theorem legendreMap_bijective {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Function.Bijective (fun v : Fin n → ℝ => M *ᵥ v) ∧
      Function.LeftInverse (fun p : Fin n → ℝ => M⁻¹ *ᵥ p) (fun v => M *ᵥ v) ∧
      Function.RightInverse (fun p : Fin n → ℝ => M⁻¹ *ᵥ p) (fun v => M *ᵥ v) := by
  have hl : Function.LeftInverse (fun p : Fin n → ℝ => M⁻¹ *ᵥ p) (fun v => M *ᵥ v) := by
    intro v; simp [mulVec_mulVec, inv_mul_eq_one hM]
  have hr : Function.RightInverse (fun p : Fin n → ℝ => M⁻¹ *ᵥ p) (fun v => M *ᵥ v) := by
    intro p; simp [mulVec_mulVec, mul_inv_eq_one hM]
  exact ⟨⟨hl.injective, hr.surjective⟩, hl, hr⟩

/-! ### The Legendre transform -/

/-- **Legendre transform.** At `p = M v`, `p · v − L(q, v) = ½ pᵀ M⁻¹ p + V(q)`. -/
theorem naturalHamiltonian_legendre {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (V : (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ) :
    naturalHamiltonian M V q (M *ᵥ v) = (M *ᵥ v) ⬝ᵥ v - naturalLagrangian M V q v := by
  simp only [naturalHamiltonian, naturalLagrangian, mulVec_mulVec, inv_mul_eq_one hM,
    one_mulVec]
  rw [dotProduct_comm (M *ᵥ v) v]
  ring

/-- **Variational (sup) characterization.** `H(q, p)` is the greatest value of
`p · v − L(q, v)` over all velocities `v`, attained at `v = M⁻¹ p`. -/
theorem naturalHamiltonian_isGreatest {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (V : (Fin n → ℝ) → ℝ) (q p : Fin n → ℝ) :
    IsGreatest (Set.range fun v : Fin n → ℝ => p ⬝ᵥ v - naturalLagrangian M V q v)
      (naturalHamiltonian M V q p) := by
  have hMT := posDef_transpose_eq hM
  have hp : p = M *ᵥ (M⁻¹ *ᵥ p) := by simp [mulVec_mulVec, mul_inv_eq_one hM]
  refine ⟨⟨M⁻¹ *ᵥ p, ?_⟩, ?_⟩
  · conv_rhs => rw [hp]
    rw [naturalHamiltonian_legendre hM, ← hp]
  · rintro _ ⟨v, rfl⟩
    set w := M⁻¹ *ᵥ p
    have hnn : 0 ≤ (v - w) ⬝ᵥ M *ᵥ (v - w) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg (v - w)
    have hexp : (v - w) ⬝ᵥ M *ᵥ (v - w) =
        v ⬝ᵥ M *ᵥ v - 2 * (p ⬝ᵥ v) + p ⬝ᵥ M⁻¹ *ᵥ p := by
      have h1 : v ⬝ᵥ M *ᵥ w = p ⬝ᵥ v := by rw [← hp, dotProduct_comm]
      have h2 : w ⬝ᵥ M *ᵥ v = p ⬝ᵥ v := by rw [dot_mulVec_symm hMT, h1]
      have h3 : w ⬝ᵥ M *ᵥ w = p ⬝ᵥ M⁻¹ *ᵥ p := by rw [← hp, dotProduct_comm]
      simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, h1, h2, h3]
      ring
    simp only [naturalLagrangian, naturalHamiltonian]
    nlinarith [hnn, hexp]

/-! ### Hamilton's partial derivatives -/

/-- `∂H/∂p (q, p) = M⁻¹ p`. -/
theorem naturalHamiltonian_partialSnd {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (V : (Fin n → ℝ) → ℝ) (q p : Fin n → ℝ) :
    partialSnd (naturalHamiltonian M V) q p = M⁻¹ *ᵥ p := by
  funext i
  simp only [partialSnd, naturalHamiltonian]
  rw [fderiv_add_const]
  exact fderiv_quadForm (inv_transpose_eq hM) p i

/-- `∂H/∂q (q, p) = ∇V(q)`. -/
theorem naturalHamiltonian_partialFst (M : Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (q p : Fin n → ℝ) :
    partialFst (naturalHamiltonian M V) q p = coordGradient V q := by
  funext i
  simp only [partialFst, naturalHamiltonian, coordGradient]
  rw [fderiv_const_add]

/-- `∂L/∂q (q, v) = −∇V(q)`. -/
theorem naturalLagrangian_partialFst (M : Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ) :
    partialFst (naturalLagrangian M V) q v = -coordGradient V q := by
  funext i
  simp only [partialFst, naturalLagrangian]
  rw [fderiv_const_sub]
  rfl

/-! ### Equivalence of the equations of motion -/

/-- **Euler–Lagrange ⇔ Hamilton (CM-07).** A curve `(q(t), v(t))` satisfies `q̇ = v` and the
Euler–Lagrange equation `d/dt (∂L/∂v (q, v)) = ∂L/∂q (q, v)` at every time iff its Legendre image
`(q(t), p(t) = M v(t))` satisfies Hamilton's equations `q̇ = ∂H/∂p`, `ṗ = −∂H/∂q` at every time. -/
theorem eulerLagrange_iff_hamilton {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (V : (Fin n → ℝ) → ℝ) (q v : ℝ → Fin n → ℝ) :
    (∀ t, HasDerivAt q (v t) t ∧
      HasDerivAt (fun s => partialSnd (naturalLagrangian M V) (q s) (v s))
        (partialFst (naturalLagrangian M V) (q t) (v t)) t) ↔
    (∀ t, HasDerivAt q (partialSnd (naturalHamiltonian M V) (q t) (M *ᵥ v t)) t ∧
      HasDerivAt (fun s => M *ᵥ v s)
        (-partialFst (naturalHamiltonian M V) (q t) (M *ᵥ v t)) t) := by
  simp only [naturalLagrangian_partialSnd hM, naturalLagrangian_partialFst,
    naturalHamiltonian_partialSnd hM, naturalHamiltonian_partialFst, mulVec_mulVec,
    inv_mul_eq_one hM, one_mulVec]

/-- **Hamilton ⇒ Euler–Lagrange for every phase-space curve.** A curve `(q(t), p(t))` satisfies
Hamilton's equations iff `(q(t), v(t) = M⁻¹ p(t))` satisfies `q̇ = v` and the Euler–Lagrange
equation; the Legendre image of this `v` is `p` itself. -/
theorem hamilton_iff_eulerLagrange {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (V : (Fin n → ℝ) → ℝ) (q p : ℝ → Fin n → ℝ) :
    (∀ t, HasDerivAt q (partialSnd (naturalHamiltonian M V) (q t) (p t)) t ∧
      HasDerivAt p (-partialFst (naturalHamiltonian M V) (q t) (p t)) t) ↔
    ((fun s => partialSnd (naturalLagrangian M V) (q s) (M⁻¹ *ᵥ p s)) = p ∧
      ∀ t, HasDerivAt q (M⁻¹ *ᵥ p t) t ∧
        HasDerivAt (fun s => partialSnd (naturalLagrangian M V) (q s) (M⁻¹ *ᵥ p s))
          (partialFst (naturalLagrangian M V) (q t) (M⁻¹ *ᵥ p t)) t) := by
  have hpp : ∀ x : Fin n → ℝ, M *ᵥ (M⁻¹ *ᵥ x) = x := fun x => by
    simp [mulVec_mulVec, mul_inv_eq_one hM]
  have hfun : (fun s => partialSnd (naturalLagrangian M V) (q s) (M⁻¹ *ᵥ p s)) = p := by
    funext s; rw [naturalLagrangian_partialSnd hM, hpp]
  rw [hfun]
  simp only [naturalLagrangian_partialFst, naturalHamiltonian_partialSnd hM,
    naturalHamiltonian_partialFst, true_and]

/-- **Newton form.** For a velocity curve with `v̇ = a`, the Euler–Lagrange equation of the
natural Lagrangian is `M a = −∇V(q)`; together with `q̇ = v` this is `M q̈ = −∇V(q)`. -/
theorem eulerLagrange_iff_newton {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (V : (Fin n → ℝ) → ℝ) (q v a : ℝ → Fin n → ℝ) (hv : ∀ t, HasDerivAt v (a t) t) :
    (∀ t, HasDerivAt (fun s => partialSnd (naturalLagrangian M V) (q s) (v s))
        (partialFst (naturalLagrangian M V) (q t) (v t)) t) ↔
    ∀ t, M *ᵥ a t = -coordGradient V (q t) := by
  simp only [naturalLagrangian_partialSnd hM, naturalLagrangian_partialFst]
  have hMv : ∀ t, HasDerivAt (fun s => M *ᵥ v s) (M *ᵥ a t) t := fun t =>
    (LinearMap.toContinuousLinearMap M.mulVecLin).hasFDerivAt.comp_hasDerivAt t (hv t)
  constructor
  · intro h t; exact (hMv t).unique (h t)
  · intro h t; rw [← h t]; exact hMv t

end Coelestis.ClassicalMechanics
