-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Ingredients.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.WilsonLattice

/-! # Ingredients of the statement: the gauge-group Casimir, Wick polynomials, Wilson loops

Definitions used by `YangMillsTarget.Statement` that are not in the upstream files (`Wightman`,
`WilsonLattice`):

* the trace form on the Lie algebra, orthonormal frames, and the adjoint Casimir `C_A` computed in a frame;
* `TwoLoopRunning`: the lattice coupling follows the two-loop asymptotic-freedom law;
* Wick polynomials of generalized free (Gaussian) fields and their correlations;
* Wilson loops: parallel transport along a lattice path, and polynomials in traces of closed loops.

Conventions. The trace form is `⟨X, Y⟩ = -Re tr(XY) / (n+1)` on `(n+1) × (n+1)` matrices; it is positive on the
skew-Hermitian Lie algebra of a compact group. For SU(N) in its defining representation this normalization gives
`C_A = 2N²`. The Wilson energy of `WilsonLattice` is `Σ_P (1 - Re tr U_P / (n+1))` at inverse coupling `β`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills

section frames
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology ContDiff

/-! ## The adjoint Casimir -/

namespace GaugeGroup
variable (g : GaugeGroup)

/-- The trace form `⟨X, Y⟩ = -Re tr(XY) / (n+1)`, positive on the (skew-Hermitian) Lie algebra. -/
def traceForm (X Y : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) : ℝ := -(X * Y).trace.re / ((g.n + 1 : ℕ) : ℝ)

/-- A basis of the Lie algebra, orthonormal for `traceForm`. -/
structure OrthonormalFrame where
  X : Fin (Module.finrank ℝ g.lieAlgebra) → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ
  mem (a) : X a ∈ g.lieAlgebra
  spans : Submodule.span ℝ (Set.range X) = g.lieAlgebra
  orthonormal (a c) : g.traceForm (X a) (X c) = if a = c then 1 else 0

/-- The adjoint Casimir computed in a frame: `(1/dim) Σ_{a,c} ⟨[X_a, X_c], [X_a, X_c]⟩`. It does not depend on
the frame (for SU(N): `2N²`). -/
def OrthonormalFrame.casimir {g : GaugeGroup} (F : g.OrthonormalFrame) : ℝ :=
  (∑ a, ∑ c, g.traceForm (F.X a * F.X c - F.X c * F.X a) (F.X a * F.X c - F.X c * F.X a)) /
    (Module.finrank ℝ g.lieAlgebra : ℝ)
end GaugeGroup

end frames

section loops
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology BigOperators Classical

/-! ## Wick polynomials of generalized free fields -/

/-- A Wick polynomial in `k` Gaussian fields: `Σ_j coeff j · :φ_{mono j 0} ⋯ φ_{mono j (m-1)}:`. -/
structure WickPolynomial (k : ℕ) where
  J : ℕ
  coeff : Fin J → ℂ
  mono : Fin J → List (Fin k)

/-- Correlation of Wick monomials at the points `y`, for Gaussian fields with two-point functions
`W a b (x - x')`: the sum over pairings of the field slots that never pair two slots at the same point. -/
def wickMonomials (k : ℕ) (W : Fin k → Fin k → Spacetime → ℂ) {n : ℕ} (mono : Fin n → List (Fin k))
    (y : Fin n → Spacetime) : ℂ :=
  let e := Fintype.equivFin (Σ i : Fin n, Fin (mono i).length)
  ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Σ i : Fin n, Fin (mono i).length))).filter
      (fun σ => (∀ s, σ (σ s) = s) ∧ ∀ s, (σ s).1 ≠ s.1),
    ∏ s ∈ (Finset.univ : Finset (Σ i : Fin n, Fin (mono i).length)).filter (fun s => e s < e (σ s)),
      W ((mono s.1).get s.2) ((mono (σ s).1).get (σ s).2) (y s.1 - y (σ s).1)

/-! ## Two-loop running of the lattice coupling

With `L = log (1/a)` (`a` the lattice spacing), `1/g² = 2 b₀ L + (b₁/b₀) log L + O(1)`, and the first two
coefficients are the same in every mass-independent scheme, the lattice included. So
`β = s L + (51/121) s log L + O(1)`, where `s = 11 C_A / (24π²)` is the one-loop slope of `β` (for the Wilson
energy above and the trace form `⟨X, Y⟩ = -Re tr(XY)/(n+1)`) and `51/121 = b₁ / (2 b₀²)`
(`b₀ = 11 C_A / (48π²)`, `b₁ = 34 C_A² / (3 (16π²)²)`). -/

/-- The coupling follows the two-loop trajectory up to a bounded error, uniformly in the volume. -/
def TwoLoopRunning {g : GaugeGroup} (C : WilsonFamily g) : Prop :=
  ∃ F : g.OrthonormalFrame, ∃ K : ℝ, ∀ᶠ N : ℕ in atTop, ∀ p,
    let L := Real.log (C.mesh N)⁻¹
    let s := 11 * F.casimir / (24 * Real.pi ^ 2)
    |C.beta N p - s * L - 51 / 121 * s * Real.log L| ≤ K

/-! ## Wilson loops -/

/-- The parallel transport along a lattice path from `x`: steps `(i, true)` forward, `(i, false)` backward. -/
def holonomy {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) : Site l → List (Axis × Bool) → g.image
  | _, [] => 1
  | x, (i, true) :: rest => U (x, i) * holonomy U (x + Pi.single i 1) rest
  | x, (i, false) :: rest => (U (x - Pi.single i 1, i))⁻¹ * holonomy U (x - Pi.single i 1) rest

/-- The total displacement of a path; a loop closes when it is zero. -/
def displacement : List (Axis × Bool) → (Axis → ℤ)
  | [] => 0
  | (i, b) :: rest => (if b then Pi.single i 1 else -Pi.single i 1) + displacement rest

/-- A polynomial in traces of closed lattice loops based at the insertion site. The empty product (a term with
no loops) is the constant `1`, so constants are loop polynomials. -/
structure LoopPolynomial where
  terms : ℕ
  loops : Fin terms → List (List (Axis × Bool))
  closed : ∀ t, ∀ γ ∈ loops t, displacement γ = 0

/-- The value of a loop polynomial at site `x` of configuration `U`, with coefficients `coeff`:
`Σ_t coeff t · Π_{γ ∈ loops t} tr(holonomy of γ from x)`. -/
def LoopPolynomial.eval {g : GaugeGroup} {l : ℕ+} (P : LoopPolynomial) (coeff : Fin P.terms → ℂ)
    (U : Configuration g l) (x : Site l) : ℂ :=
  ∑ t, coeff t * ((P.loops t).map fun γ => (holonomy U x γ).val.val.trace).prod

end loops

end YangMills
