import CoelestisShared.Graetz.GreenOperator
import Coelestis.ChemicalEngineering.GraetzHilbertSchmidt
import ForMathlib.Analysis.SturmLiouville.Operator

/-!
# CE-10 · The Graetz Green operator on `L²(0,1)`: compact, symmetric, with the modes as eigenvectors

Theory. The radial Graetz problem `(r R')' = −q r (1 − r²) R`, regular at the axis, `R(1) = 0`,
is inverted by the logarithmic kernel `k(r,s) = −log max(r,s)` against the weight
`w(s) = s (1 − s²)` (`graetz_mode_kernel_identity`). Conjugating by `√w` gives the symmetric kernel
`K(r,s) = √w(r) · k(r,s) · √w(s)` acting on the plain space `L²(0,1)`; the map `R ↦ √w · R` is an
isometry from the weighted space onto `L²(0,1)`, so this is the weighted problem in other clothes.

Setting. `HL = L²(0,1)` (Lebesgue measure on `(0,1)`) and its embedding of continuous functions,
both taken from the vendored lean_dft Sturm–Liouville library (`ForMathlib`, Apache-2.0).

Results.
* `graetzSymKernel_continuousOn`: `K` is continuous on the closed square, including the corner
  `(0,0)`, where `|K(r,s)| ≤ |m log m|` with `m = max(r,s)`.
* `graetzOp : HL →L[ℝ] HL`, `f ↦ (r ↦ ∫ K(r,s) f(s) ds)`; `graetzOp_ae` identifies it pointwise.
* `graetzOp_isCompactOperator` (Arzelà–Ascoli: the operator factors through `C([0,1])` and maps
  the unit ball to a bounded equicontinuous family) and `graetzOp_isSymmetric` (Fubini).
* `graetzOp_eigenspaces_dense`: the spectral theorem for compact self-adjoint operators (Mathlib),
  so the eigenvectors of `graetzOp` span a dense subspace of `L²(0,1)`.
* `graetzOp_mode_eigen`, `graetzOp_hasEigenvalue`: for every regular eigenvalue `q`
  (`graetzSeries q 1 = 0`) the function `√w · R_q` is a nonzero eigenvector of `graetzOp`
  with eigenvalue `1/q`.

Not covered here. That every eigenvector of `graetzOp` with nonzero eigenvalue is some `√w · R_q`
(axis uniqueness for the regular singular point) and that `graetzOp` is injective. Together with
`graetzOp_eigenspaces_dense` these give completeness of the Graetz modes.

Proof sketch. Continuity at the corner by squeezing with `x log x → 0`; elsewhere `log max` is
continuous. Operator construction, compactness and symmetry follow the lean_dft `Operator.lean`
pattern with this kernel. The eigen identity is `graetz_mode_kernel_identity` multiplied by `√w(r)`,
using `√w · √w = w` on `[0,1]`.

Catalogue: CE-10 (propositions CE-10.19 – CE-10.23).
-/

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set Filter Topology Metric BoundedContinuousFunction SturmLiouville

/-! ### The regular modes are eigenvectors -/

/-- **Every regular Graetz eigenvalue `q` gives the eigenvalue `1/q` of `graetzOp`.** -/
theorem graetzOp_hasEigenvalue (q : ℝ) (hWall : graetzSeries q 1 = 0) :
    Module.End.HasEigenvalue (graetzOp : Module.End ℝ HL) (1 / q) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (graetzOp_mode_eigen q hWall), graetzSymMode_ne_zero q⟩

end Coelestis.ChemicalEngineering
