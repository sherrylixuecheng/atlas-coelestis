import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# BS-19 · Dirac points of the nearest-neighbour honeycomb tight-binding model (statement)

**Theory.** Wallace's nearest-neighbour tight-binding model of a graphite (graphene) sheet. The
honeycomb lattice has two carbon sites A and B per cell; each A site has three B neighbours at

  `δ₁ = a(1/2, √3/2)`, `δ₂ = a(1/2, −√3/2)`, `δ₃ = a(−1, 0)`,

with `a` the carbon–carbon distance. With one π orbital per site, hopping `t` between nearest
neighbours and zero on-site energy, the Bloch Hamiltonian on the (A, B) orbitals is

  `H(k) = [[0, t f(k)], [t conj f(k), 0]]`,   `f(k) = ∑ⱼ exp(i k·δⱼ)`,

whose eigenvalues are `E±(k) = ±t |f(k)|`. The two bands touch exactly where `f(k) = 0`, which
happens exactly at the Brillouin-zone corners `K = (2π/(3a), 2π/(3√3 a))` and
`K' = (2π/(3a), −2π/(3√3 a))` modulo the reciprocal lattice `Λ* = ℤb₁ + ℤb₂`,
`b₁ = (2π/(3a), 2π/(√3 a))`, `b₂ = (2π/(3a), −2π/(√3 a))`. Near either corner
`|f(K + q)| = (3a/2)|q| + O(|q|²)`, so the bands form Dirac cones `E± ≈ ±(3ta/2)|q|` with velocity
`v = 3ta/2` (in units `ħ = 1`).

**Setting and conventions.** Wavevectors are coordinate pairs `k = (k₁, k₂) : ℝ × ℝ` (Cartesian
components; `k·δ = k₁δ₁ + k₂δ₂`), and `|q|` is written out as `√(q₁² + q₂²)` (we do not use the
sup norm of `ℝ × ℝ`). Units `ħ = 1`. Hopping `t` is real; the sign convention is `H_AB = +t f`.
Assumptions are explicit hypotheses: `t > 0` where the bands are compared (for `t = 0` they touch
everywhere), `a ≠ 0` for the location of the zeros and `a > 0`, `t ≥ 0` for the dispersion bounds.
The eigenvalues are stated through the characteristic polynomial and `det (H − μ)`, as in BS-03,
rather than Mathlib's unordered `Matrix.IsHermitian.eigenvalues`.

**Results.**
* `H(k)` is Hermitian, `charpoly H(k) = (X + t|f(k)|)(X − t|f(k)|)`, and `det (H(k) − μ) = 0` iff
  `μ = ±t|f(k)|`; for `t > 0` the bands touch iff `f(k) = 0`.
* `f(K) = f(K') = 0`, and `f(k) = 0` iff `k − K ∈ Λ*` or `k − K' ∈ Λ*` (the zeros are exactly
  the zone corners); hence the bands touch exactly there.
* Explicit linear-dispersion bounds `| |f(K + q)| − (3a/2)|q| | ≤ 3a²|q|²` and the same at `K'`;
  for the upper band `| E₊(K + q) − (3ta/2)|q| | ≤ 3ta²|q|²` (the lower band is `−E₊`).

**Not covered here.** Next-nearest-neighbour hopping `t'` and overlap (which break the
electron–hole symmetry), the Berry phase `±π` of the Dirac cones, the Dirac (Weyl) effective
Hamiltonian `v σ·q` as an operator statement, the interlayer coupling of three-dimensional
graphite, the derivation of the Bloch block from the lattice Hamiltonian
(SS-04 is a conceptual dependency only), and spin or spin–orbit coupling.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SolidElectronic/GrapheneDiracPoints.lean` under the same names.
Catalogue id BS-19.
-/

namespace Coelestis.SolidElectronic

open Complex Polynomial

/-- The three nearest-neighbour vectors `δ₁ = a(1/2, √3/2)`, `δ₂ = a(1/2, −√3/2)`,
`δ₃ = a(−1, 0)` from an A site to its B neighbours; `a` is the carbon–carbon distance. -/
noncomputable def honeycombBondVector (a : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(a / 2, Real.sqrt 3 * a / 2), (a / 2, -(Real.sqrt 3 * a / 2)), (-a, 0)]

/-- The structure factor `f(k) = ∑ⱼ exp(i k·δⱼ)` of the three nearest-neighbour bonds. -/
noncomputable def honeycombStructureFactor (a : ℝ) (k : ℝ × ℝ) : ℂ :=
  ∑ j, exp (I * ((k.1 * (honeycombBondVector a j).1 + k.2 * (honeycombBondVector a j).2 : ℝ) : ℂ))

/-- The nearest-neighbour Bloch Hamiltonian `H(k) = [[0, t f(k)], [t conj f(k), 0]]` on the two
sublattice orbitals (A, B), with real hopping `t` and zero on-site energy. -/
noncomputable def honeycombHamiltonian (t a : ℝ) (k : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (t : ℂ) * honeycombStructureFactor a k; (t : ℂ) * star (honeycombStructureFactor a k), 0]

/-- The upper (π*) band `E₊(k) = t |f(k)|`. -/
noncomputable def honeycombUpperBand (t a : ℝ) (k : ℝ × ℝ) : ℝ :=
  t * ‖honeycombStructureFactor a k‖

/-- The lower (π) band `E₋(k) = −t |f(k)|`. -/
noncomputable def honeycombLowerBand (t a : ℝ) (k : ℝ × ℝ) : ℝ :=
  -(t * ‖honeycombStructureFactor a k‖)

/-- The zone corner `K = (2π/(3a), 2π/(3√3 a))`. -/
noncomputable def diracK (a : ℝ) : ℝ × ℝ :=
  (2 * Real.pi / (3 * a), 2 * Real.pi / (3 * Real.sqrt 3 * a))

/-- The zone corner `K' = (2π/(3a), −2π/(3√3 a))`. -/
noncomputable def diracK' (a : ℝ) : ℝ × ℝ :=
  (2 * Real.pi / (3 * a), -(2 * Real.pi / (3 * Real.sqrt 3 * a)))

/-- The reciprocal primitive vector `b₁ = (2π/(3a), 2π/(√3 a))`, dual to the lattice vectors
`a₁ = δ₁ − δ₃ = a(3/2, √3/2)` and `a₂ = δ₂ − δ₃ = a(3/2, −√3/2)`: `b₁·a₁ = 2π`, `b₁·a₂ = 0`. -/
noncomputable def honeycombReciprocalVector₁ (a : ℝ) : ℝ × ℝ :=
  (2 * Real.pi / (3 * a), 2 * Real.pi / (Real.sqrt 3 * a))

/-- The reciprocal primitive vector `b₂ = (2π/(3a), −2π/(√3 a))`: `b₂·a₁ = 0`, `b₂·a₂ = 2π`. -/
noncomputable def honeycombReciprocalVector₂ (a : ℝ) : ℝ × ℝ :=
  (2 * Real.pi / (3 * a), -(2 * Real.pi / (Real.sqrt 3 * a)))

/-- The reciprocal lattice `{m b₁ + n b₂ | m, n ∈ ℤ}`. -/
def honeycombReciprocalLattice (a : ℝ) : Set (ℝ × ℝ) :=
  {G | ∃ m n : ℤ,
    G = (m : ℝ) • honeycombReciprocalVector₁ a + (n : ℝ) • honeycombReciprocalVector₂ a}

/-- **Zeros of `f` are exactly the zone corners.** `f(k) = 0` iff `k ∈ K + Λ*` or `k ∈ K' + Λ*`,
with `Λ*` the reciprocal lattice. -/
theorem honeycombStructureFactor_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (k : ℝ × ℝ) :
    honeycombStructureFactor a k = 0 ↔
      k - diracK a ∈ honeycombReciprocalLattice a ∨
        k - diracK' a ∈ honeycombReciprocalLattice a := by
  sorry

/-- `f(K) = 0`. -/
theorem honeycombStructureFactor_diracK {a : ℝ} (ha : a ≠ 0) :
    honeycombStructureFactor a (diracK a) = 0 := by
  sorry

/-- `f(K') = 0`. -/
theorem honeycombStructureFactor_diracK' {a : ℝ} (ha : a ≠ 0) :
    honeycombStructureFactor a (diracK' a) = 0 := by
  sorry

/-- The Bloch Hamiltonian is Hermitian. -/
theorem honeycombHamiltonian_isHermitian (t a : ℝ) (k : ℝ × ℝ) :
    (honeycombHamiltonian t a k).IsHermitian := by
  sorry

/-- **Bands.** The characteristic polynomial of `H(k)` is `(X − E₋(k))(X − E₊(k))`, i.e. the
eigenvalues are `±t |f(k)|`. -/
theorem honeycombHamiltonian_charpoly (t a : ℝ) (k : ℝ × ℝ) :
    (honeycombHamiltonian t a k).charpoly =
      (X - C ((honeycombLowerBand t a k : ℝ) : ℂ)) *
        (X - C ((honeycombUpperBand t a k : ℝ) : ℂ)) := by
  sorry

/-- **Bands, determinant form.** `det (H(k) − μ) = 0` exactly when `μ = −t|f(k)|` or
`μ = t|f(k)|`. -/
theorem honeycomb_det_sub_eq_zero_iff (t a : ℝ) (k : ℝ × ℝ) (μ : ℂ) :
    (honeycombHamiltonian t a k - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ↔
      μ = ((honeycombLowerBand t a k : ℝ) : ℂ) ∨ μ = ((honeycombUpperBand t a k : ℝ) : ℂ) := by
  sorry

/-- For `t > 0` the two bands touch at `k` exactly when `f(k) = 0`. -/
theorem honeycombUpperBand_eq_lowerBand_iff {t : ℝ} (ht : 0 < t) (a : ℝ) (k : ℝ × ℝ) :
    honeycombUpperBand t a k = honeycombLowerBand t a k ↔ honeycombStructureFactor a k = 0 := by
  sorry

/-- **Dirac points.** For `t > 0` and `a ≠ 0` the bands touch exactly at the zone corners
`K + Λ*` and `K' + Λ*`. -/
theorem honeycombBands_touch_iff {t a : ℝ} (ht : 0 < t) (ha : a ≠ 0) (k : ℝ × ℝ) :
    honeycombUpperBand t a k = honeycombLowerBand t a k ↔
      k - diracK a ∈ honeycombReciprocalLattice a ∨
        k - diracK' a ∈ honeycombReciprocalLattice a := by
  sorry

/-- **Linear dispersion of `|f|` at `K`.** `| |f(K + q)| − (3a/2)|q| | ≤ 3a²|q|²`, where
`|q| = √(q₁² + q₂²)`. -/
theorem honeycombStructureFactor_diracK_linear {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    |‖honeycombStructureFactor a (diracK a + q)‖ - 3 * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)| ≤
      3 * a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
  sorry

/-- **Linear dispersion of `|f|` at `K'`.** `| |f(K' + q)| − (3a/2)|q| | ≤ 3a²|q|²`. -/
theorem honeycombStructureFactor_diracK'_linear {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    |‖honeycombStructureFactor a (diracK' a + q)‖ - 3 * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)| ≤
      3 * a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
  sorry

/-- **Dirac cone at `K` with velocity `3ta/2`.** `| E₊(K + q) − (3ta/2)|q| | ≤ 3ta²|q|²`. -/
theorem honeycombUpperBand_diracK_linear {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (q : ℝ × ℝ) :
    |honeycombUpperBand t a (diracK a + q) - 3 * t * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)| ≤
      3 * t * a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
  sorry

/-- **Dirac cone at `K'` with velocity `3ta/2`.** `| E₊(K' + q) − (3ta/2)|q| | ≤ 3ta²|q|²`. -/
theorem honeycombUpperBand_diracK'_linear {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (q : ℝ × ℝ) :
    |honeycombUpperBand t a (diracK' a + q) - 3 * t * a / 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)| ≤
      3 * t * a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
  sorry

/-- `f(0) = 3`: all three bond phases are `1` at the zone centre. -/
theorem honeycombStructureFactor_zero (a : ℝ) : honeycombStructureFactor a (0, 0) = 3 := by
  sorry

/-- At the zone-edge midpoint, `|f(M)| = 1` at `M = (2π/(3a), 0)`. -/
theorem norm_honeycombStructureFactor_M {a : ℝ} (ha : a ≠ 0) :
    ‖honeycombStructureFactor a (2 * Real.pi / (3 * a), 0)‖ = 1 := by
  sorry

end Coelestis.SolidElectronic
