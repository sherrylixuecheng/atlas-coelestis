import CoelestisStatements.AdvancedQuantum.LandauSchwartzCore
import Hilbert6.Spectral.Unbounded.Spectrum
import Hilbert6.Operators.LpDiagonal

/-!
# QA-19 · Landau levels: domain and spectrum of the closure of the Landau Hamiltonian

Spinless particle of charge `e > 0` and mass `m > 0` in the plane, uniform field `B > 0`, Landau
gauge (QA-37 conventions). `LandauSchwartzCore` shows that the differential Landau Hamiltonian with
domain `𝓢(ℝ²)` is essentially self-adjoint and that its closure equals the closure of the operator
defined diagonal in the planar Landau basis `Ψ_{n,j}` with eigenvalues `ħω_c(n + 1/2)`.

This module computes that closure and its spectrum as a set.

* **Closure of a diagonal operator (general Hilbert basis `b`, real eigenvalues `λᵢ`).** The
  closure equals the adjoint. Its domain is exactly the vectors `x` with `(λᵢ ⟨bᵢ, x⟩)ᵢ ∈ ℓ²`, and
  on it the closure acts by `⟨bᵢ, A x⟩ = λᵢ ⟨bᵢ, x⟩`.
* **Spectrum of the closure.** With the spectrum of an unbounded operator from the vendored
  Hilbert6 library (`pmapSpectrum`: `z` is in the resolvent set when `A − z` has a bounded
  two-sided inverse defined on all of `H` and landing in the domain), the spectrum of the closure
  is the closure in `ℂ` of the set of eigenvalues `{λᵢ}`. Off it the inverse is built
  coordinatewise from the gap `inf_i |λᵢ − z| > 0`. On it, a bounded inverse `R` would give
  `1 = ‖bᵢ‖ ≤ ‖R‖ |λᵢ − z|` for all `i`, which is impossible near an eigenvalue.
* **Landau Hamiltonian.** The Landau levels are spaced by `ħω_c > 0`, so their set is closed, and
  the spectrum of the closure of the differential Landau Hamiltonian on Schwartz space is exactly
  `{ħω_c(n + 1/2) : n ∈ ℕ}`. Its domain is described in every planar Landau basis.

Assumptions: `m, e, B > 0`; the auxiliary oscillator `Q'` labelling the degeneracy index is
arbitrary. Not covered: the degeneracy count `eB/h` per unit area on a torus, the core
`C_c^∞(ℝ²)`, and magnetic translations as unitaries commuting with the closure.

Catalogue: QA-19 (spectrum of the closure as a set).
-/

set_option autoImplicit false

open scoped InnerProductSpace ENNReal
open MeasureTheory LinearPMap

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension Constants
open Hilbert6.Spectral.Unbounded (pmapSpectrum IsResolvent)

section DiagonalClosure

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The span of a Hilbert basis, the domain of the diagonal operator, is dense. -/
theorem diagonalOperator_dense (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    Dense ((diagonalOperator b lam).domain : Set H) := by
  sorry

/-- The closure of a diagonal operator with real eigenvalues equals its adjoint. -/
theorem diagonalOperator_closure_eq_adjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    (diagonalOperator b lam).closure = (diagonalOperator b lam)† := by
  sorry

/-- On the domain of the adjoint, the coordinates are multiplied by the eigenvalues. -/
theorem diagonalOperator_adjoint_repr (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (x : (diagonalOperator b lam)†.domain) (i : ι) :
    b.repr ((diagonalOperator b lam)† x) i = (lam i : ℂ) * b.repr x i := by
  sorry

/-- A vector whose coordinates multiplied by the eigenvalues are those of some `w` lies in the
domain of the adjoint, which maps it to `w`. -/
theorem diagonalOperator_mem_adjoint_domain (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (x w : H)
    (hw : ∀ i, b.repr w i = (lam i : ℂ) * b.repr x i) :
    ∃ hx : x ∈ (diagonalOperator b lam)†.domain, (diagonalOperator b lam)† ⟨x, hx⟩ = w := by
  sorry

/-- **Action of the closure.** On the domain of the closure of a diagonal operator, the
coordinates are multiplied by the eigenvalues: `⟨bᵢ, A x⟩ = λᵢ ⟨bᵢ, x⟩`. -/
theorem diagonalOperator_closure_repr (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (x : (diagonalOperator b lam).closure.domain) (i : ι) :
    b.repr ((diagonalOperator b lam).closure x) i = (lam i : ℂ) * b.repr x i := by
  sorry

/-- A vector whose coordinates multiplied by the eigenvalues are those of some `w` lies in the
domain of the closure, which maps it to `w`. -/
theorem diagonalOperator_closure_mem_domain (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (x w : H)
    (hw : ∀ i, b.repr w i = (lam i : ℂ) * b.repr x i) :
    ∃ hx : x ∈ (diagonalOperator b lam).closure.domain,
      (diagonalOperator b lam).closure ⟨x, hx⟩ = w := by
  sorry

/-- **Domain of the closure.** A vector lies in the domain of the closure of a diagonal operator
exactly when its coordinates multiplied by the eigenvalues are square summable. -/
theorem diagonalOperator_closure_domain (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (x : H) :
    x ∈ (diagonalOperator b lam).closure.domain ↔
      Memℓp (fun i => (lam i : ℂ) * b.repr x i) 2 := by
  sorry

/-- **Spectrum of the closure of a diagonal operator.** For any Hilbert basis and real
eigenvalues, the spectrum of the closure is the closure in `ℂ` of the set of eigenvalues. -/
theorem diagonalOperator_closure_pmapSpectrum (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    pmapSpectrum (diagonalOperator b lam).closure = closure (Set.range fun i => (lam i : ℂ)) := by
  sorry

end DiagonalClosure

/-- The Landau levels are spaced by `ħω_c > 0`, so their set is closed in `ℂ`. -/
theorem landauLevel_range_isClosed (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) : IsClosed (Set.range fun n : ℕ => (landauLevel m e B n : ℂ)) := by
  sorry

/-- **Domain of the closed Landau Hamiltonian.** In every planar Landau basis, a vector of
`L²(ℝ²)` lies in the domain of the closure of the differential Landau Hamiltonian on Schwartz
space exactly when its coordinates multiplied by the Landau levels are square summable. -/
theorem landauSchwartzHamiltonian_closure_domain (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    f ∈ (landauSchwartzHamiltonian m e B).closure.domain ↔
      Memℓp (fun i : ℕ × ℕ => (landauLevel m e B i.1 : ℂ) *
        (landauPlanarBasis m e B hMass hCharge hField Q').repr f i) 2 := by
  sorry

/-- **Action of the closed Landau Hamiltonian.** On its domain, the closure multiplies the
coordinate of `Ψ_{n,j}` by `ħω_c(n + 1/2)`. -/
theorem landauSchwartzHamiltonian_closure_repr (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator)
    (f : (landauSchwartzHamiltonian m e B).closure.domain) (i : ℕ × ℕ) :
    (landauPlanarBasis m e B hMass hCharge hField Q').repr
        ((landauSchwartzHamiltonian m e B).closure f) i =
      (landauLevel m e B i.1 : ℂ) * (landauPlanarBasis m e B hMass hCharge hField Q').repr f i := by
  sorry

/-- **Spectrum of the Landau Hamiltonian (QA-19).** The spectrum of the closure of the
differential Landau Hamiltonian on Schwartz space is exactly the set of Landau levels
`{ħω_c(n + 1/2) : n ∈ ℕ}`. -/
theorem landauSchwartzHamiltonian_closure_pmapSpectrum (m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) :
    pmapSpectrum (landauSchwartzHamiltonian m e B).closure =
      Set.range fun n : ℕ => (landauLevel m e B n : ℂ) := by
  sorry

end Coelestis.AdvancedQuantum
