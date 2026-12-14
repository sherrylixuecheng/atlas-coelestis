import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# CM-07 · Legendre transform: Euler–Lagrange ⇔ Hamilton for a natural Lagrangian (statement)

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

/-! ### The Legendre map -/

/-- **Fibre derivative.** For a positive-definite `M`, the Legendre map of the natural Lagrangian is
`∂L/∂v (q, v) = M v`. -/
theorem naturalLagrangian_partialSnd {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (V : (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ) :
    partialSnd (naturalLagrangian M V) q v = M *ᵥ v := by
  sorry

/-- **Hyperregularity.** The Legendre map `v ↦ M v` is a bijection of `ℝⁿ` whose inverse is
`p ↦ M⁻¹ p`. -/
theorem legendreMap_bijective {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Function.Bijective (fun v : Fin n → ℝ => M *ᵥ v) ∧
      Function.LeftInverse (fun p : Fin n → ℝ => M⁻¹ *ᵥ p) (fun v => M *ᵥ v) ∧
      Function.RightInverse (fun p : Fin n → ℝ => M⁻¹ *ᵥ p) (fun v => M *ᵥ v) := by
  sorry

/-! ### The Legendre transform -/

/-- **Legendre transform.** At `p = M v`, `p · v − L(q, v) = ½ pᵀ M⁻¹ p + V(q)`. -/
theorem naturalHamiltonian_legendre {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (V : (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ) :
    naturalHamiltonian M V q (M *ᵥ v) = (M *ᵥ v) ⬝ᵥ v - naturalLagrangian M V q v := by
  sorry

/-- **Variational (sup) characterization.** `H(q, p)` is the greatest value of
`p · v − L(q, v)` over all velocities `v`, attained at `v = M⁻¹ p`. -/
theorem naturalHamiltonian_isGreatest {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (V : (Fin n → ℝ) → ℝ) (q p : Fin n → ℝ) :
    IsGreatest (Set.range fun v : Fin n → ℝ => p ⬝ᵥ v - naturalLagrangian M V q v)
      (naturalHamiltonian M V q p) := by
  sorry

/-! ### Hamilton's partial derivatives -/

/-- `∂H/∂p (q, p) = M⁻¹ p`. -/
theorem naturalHamiltonian_partialSnd {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (V : (Fin n → ℝ) → ℝ) (q p : Fin n → ℝ) :
    partialSnd (naturalHamiltonian M V) q p = M⁻¹ *ᵥ p := by
  sorry

/-- `∂H/∂q (q, p) = ∇V(q)`. -/
theorem naturalHamiltonian_partialFst (M : Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (q p : Fin n → ℝ) :
    partialFst (naturalHamiltonian M V) q p = coordGradient V q := by
  sorry

/-- `∂L/∂q (q, v) = −∇V(q)`. -/
theorem naturalLagrangian_partialFst (M : Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ) :
    partialFst (naturalLagrangian M V) q v = -coordGradient V q := by
  sorry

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
  sorry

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
  sorry

/-- **Newton form.** For a velocity curve with `v̇ = a`, the Euler–Lagrange equation of the
natural Lagrangian is `M a = −∇V(q)`; together with `q̇ = v` this is `M q̈ = −∇V(q)`. -/
theorem eulerLagrange_iff_newton {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (V : (Fin n → ℝ) → ℝ) (q v a : ℝ → Fin n → ℝ) (hv : ∀ t, HasDerivAt v (a t) t) :
    (∀ t, HasDerivAt (fun s => partialSnd (naturalLagrangian M V) (q s) (v s))
        (partialFst (naturalLagrangian M V) (q t) (v t)) t) ↔
    ∀ t, M *ᵥ a t = -coordGradient V (q t) := by
  sorry

end Coelestis.ClassicalMechanics
