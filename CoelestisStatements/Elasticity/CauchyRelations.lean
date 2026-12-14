import CoelestisStatements.Elasticity.CubicSymmetry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# EA-03 · Cauchy relations for central pair forces

**Theory.** In a crystal held together by central pair forces, with every atom at a centre of
inversion, the elastic constants satisfy the Cauchy relations. For a cubic crystal they reduce to
`C₁₂ = C₄₄`.

**Setting.** One atom per primitive cell (a Bravais lattice), positive volume `Ω > 0` per atom. The
neighbour shell is a finite set `S` of nonzero vectors `R ∈ ℝ³` (`Fin 3 → ℝ`, Euclidean length
`|R|`). A pair potential `φ` is differentiable on `(0, ∞)` with derivative `φ₁ = φ′`, and `φ₁` is
differentiable on `(0, ∞)` with derivative `φ₂ = φ″`; these are explicit hypotheses. Truncating the
lattice sum to `S` is a modelling assumption, as for any finite shell. A homogeneous
displacement gradient `ε` maps each bond `R` to `(I + ε) R`. The energy per site is
`E(ε) = ½ ∑_{R∈S} φ(|(I + ε) R|)`.

**What is proved.**
* The first strain derivative of `E/Ω` is the stress `σⱼₗ = (1/(2Ω)) ∑_R φ′ Rⱼ Rₗ/|R|`.
* The mixed second derivative is `Cᵢⱼₖₗ + δᵢₖ σⱼₗ` with
  `Cᵢⱼₖₗ = (1/(2Ω)) ∑_R (φ″ − φ′/|R|) Rᵢ Rⱼ Rₖ Rₗ / |R|²`.
* Under the zero-stress hypothesis `∑_R φ′(|R|) Rⱼ Rₗ / |R| = 0` the stress term drops out, so `C`
  is the elastic tensor. This derives the zero-stress formula; it is not assumed.
* If `S = −S` (centrosymmetric site), the net force on an atom vanishes under every homogeneous
  deformation that keeps all deformed bonds nonzero. In this one-atom cell there is no relative
  basis coordinate to relax.
* `C` is symmetric under all 24 permutations of its indices. This gives the six Cauchy relations
  `C₂₃ = C₄₄, C₃₁ = C₅₅, C₁₂ = C₆₆, C₁₄ = C₅₆, C₂₅ = C₆₄, C₃₆ = C₄₅` (Voigt order
  `xx, yy, zz, yz, xz, xy`; Lean indices are 0-based).
* If `S` is closed under signed permutations of the axes (cubic), `C` is EA-02's cubic tensor
  `cubic C₁₁ C₁₂ C₄₄` with `C₄₄ = C₁₂`. The fcc nearest-neighbour shell in the tests gives
  `C₁₁ = 1` and `C₁₂ = C₄₄ = 1/2` at primitive-cell volume `Ω = 2` in the test's half-cube-edge
  units, so `C₁₁ ≠ C₁₂` in general.

**Conventions.** `ε` is the displacement gradient, not the symmetrized strain. At zero stress the
second derivatives agree with those in the symmetric (Lagrangian) strain. Stress is
tensile-positive, as in `OMAIElasticity`. The Voigt matrix `toVoigt C` has entries
`C_{αβ} = C_{ij kl}` with no shear factors.

**Not covered.** Collapsed deformed bonds, where a central force direction is undefined. Lattices
with a basis or with sites that are not inversion centres, where internal
strain breaks the relations. Many-body, angular or embedded-atom forces, which break them. Infinite
lattice sums and their convergence. Thermal and zero-point contributions. Stressed reference states,
where only `C + δσ` is computed. The size of the observed deviations (`C₁₂ − C₄₄`) in real crystals.

**Proof sketch.** The chain rule through `|v| = √(∑ vₘ²)` gives the derivatives on a
neighbourhood of zero strain, where every bond length stays positive. Each bond contributes
`(φ″ − φ′/r) (R·AR)(R·BR)/r² + φ′ (AR·BR)/r`, and contracting with matrix units gives `C + δσ`.
Index symmetry holds because `Rᵢ Rⱼ Rₖ Rₗ` is a product. The cubic case reindexes the sum by the
signed permutation and applies EA-02 (`cubicInvariant_iff`). The force vanishes because the bonds
`R` and `−R` cancel.

Catalogue: EA-03 (`catalog/52_Elasticity.toml`). Reuses `Stiffness`, `Tensor2`, `kron`, `cubic`
from `OMAIElasticity` and `CubicInvariant`, `cubicInvariant_iff` from EA-02.
-/

namespace Coelestis.Elasticity

open OMAI.PhyslibBridge.Elasticity

/-- Euclidean length `|R|` of a Cartesian vector. -/
noncomputable def bondLength (R : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ m, R m ^ 2)

/-- Energy per lattice site, `E(ε) = ½ ∑_{R∈S} φ(|(I + ε) R|)`, of the homogeneously deformed
lattice with displacement gradient `ε`; each bond is shared by two sites. -/
noncomputable def latticeEnergy (S : Finset (Fin 3 → ℝ)) (φ : ℝ → ℝ)
    (ε : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2) * ∑ R ∈ S, φ (bondLength (R + ε.mulVec R))

/-- Stress of the undeformed lattice, `σⱼₗ = (1/(2Ω)) ∑_R φ′(|R|) Rⱼ Rₗ / |R|`, with `φ₁ = φ′`
and positive `Ω` the volume per site. Physical theorems below require `0 < Ω`. -/
noncomputable def pairStress (S : Finset (Fin 3 → ℝ)) (φ₁ : ℝ → ℝ) (Ω : ℝ) : Tensor2 :=
  fun j l => (1 / (2 * Ω)) * ∑ R ∈ S, φ₁ (bondLength R) * (R j * R l) / bondLength R

/-- Pair-potential elastic tensor in zero-stress form,
`Cᵢⱼₖₗ = (1/(2Ω)) ∑_R (φ″(|R|) − φ′(|R|)/|R|) Rᵢ Rⱼ Rₖ Rₗ / |R|²`, with `φ₁ = φ′`, `φ₂ = φ″`
and positive `Ω` the volume per site. Physical theorems below require `0 < Ω`. -/
noncomputable def pairStiffness (S : Finset (Fin 3 → ℝ)) (φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ) :
    Stiffness :=
  fun i j k l => (1 / (2 * Ω)) * ∑ R ∈ S,
    (φ₂ (bondLength R) - φ₁ (bondLength R) / bondLength R) * (R i * R j * R k * R l)
      / bondLength R ^ 2

/-- Voigt index `α ↦ (i, j)`, order `xx, yy, zz, yz, xz, xy` (0-based). -/
def voigtPair : Fin 6 → Fin 3 × Fin 3 := ![(0, 0), (1, 1), (2, 2), (1, 2), (0, 2), (0, 1)]

/-- The 6 × 6 Voigt matrix `C_{αβ} = C_{ij kl}` of a fourth-rank stiffness. -/
def toVoigt (C : Stiffness) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun α β => C (voigtPair α).1 (voigtPair α).2 (voigtPair β).1 (voigtPair β).2

/-- A neighbour set closed under the signed permutations of the coordinate axes, the convention
of EA-02's `CubicInvariant`. -/
def CubicStar (S : Finset (Fin 3 → ℝ)) : Prop :=
  ∀ (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ), (∀ i, s i ^ 2 = 1) →
    ∀ R ∈ S, (fun a => s a * R (p a)) ∈ S

/-- **Stress of the pair-potential lattice.** Along any homogeneous displacement gradient
`t • B`, the energy per cell volume `E(t B) / Ω` has derivative `∑ₖₗ Bₖₗ σₖₗ` at `t = 0`, with
`σ = pairStress S φ₁ Ω`. So `pairStress` is the (tensile-positive) stress of the undeformed
lattice, and the zero-stress hypothesis below says exactly that it vanishes. -/
theorem hasDerivAt_latticeEnergy (S : Finset (Fin 3 → ℝ)) (φ φ₁ : ℝ → ℝ) (Ω : ℝ)
    (hΩ : 0 < Ω) (hS : ∀ R ∈ S, R ≠ 0)
    (hφ : ∀ r, 0 < r → HasDerivAt φ (φ₁ r) r)
    (B : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => latticeEnergy S φ (t • B) / Ω)
      (∑ k, ∑ l, B k l * pairStress S φ₁ Ω k l) 0 := by
  sorry

/-- **Second strain derivative of the lattice energy.** For two homogeneous displacement-gradient
directions `A`, `B`, the mixed second derivative of the energy per cell volume at zero strain is
`∑ᵢⱼₖₗ Aᵢⱼ Bₖₗ (Cᵢⱼₖₗ + δᵢₖ σⱼₗ)`, with `C = pairStiffness S φ₁ φ₂ Ω` and
`σ = pairStress S φ₁ Ω`. Taking `A`, `B` to be matrix units recovers each component. -/
theorem hasDerivAt_deriv_latticeEnergy (S : Finset (Fin 3 → ℝ)) (φ φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ)
    (hΩ : 0 < Ω) (hS : ∀ R ∈ S, R ≠ 0)
    (hφ : ∀ r, 0 < r → HasDerivAt φ (φ₁ r) r)
    (hφ₁ : ∀ r, 0 < r → HasDerivAt φ₁ (φ₂ r) r)
    (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => latticeEnergy S φ (s • A + t • B) / Ω) 0)
      (∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l *
        (pairStiffness S φ₁ φ₂ Ω i j k l + kron i k * pairStress S φ₁ Ω j l)) 0 := by
  sorry

/-- **Elastic constants of a stress-free pair lattice.** If the lattice is in equilibrium under
zero applied stress, `∑_R φ′(|R|) Rⱼ Rₗ / |R| = 0`, the second strain derivative of the energy
per cell volume is given by `pairStiffness` alone: the formula
`Cᵢⱼₖₗ = (1/(2Ω)) ∑_R (φ″ − φ′/|R|) Rᵢ Rⱼ Rₖ Rₗ / |R|²` is the zero-stress elastic tensor. -/
theorem hasDerivAt_deriv_latticeEnergy_of_zeroStress (S : Finset (Fin 3 → ℝ))
    (φ φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ) (hΩ : 0 < Ω) (hS : ∀ R ∈ S, R ≠ 0)
    (hφ : ∀ r, 0 < r → HasDerivAt φ (φ₁ r) r)
    (hφ₁ : ∀ r, 0 < r → HasDerivAt φ₁ (φ₂ r) r)
    (hZero : ∀ j l, ∑ R ∈ S, φ₁ (bondLength R) * (R j * R l) / bondLength R = 0)
    (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => latticeEnergy S φ (s • A + t • B) / Ω) 0)
      (∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * pairStiffness S φ₁ φ₂ Ω i j k l) 0 := by
  sorry

/-- **Centrosymmetric site: no internal force.** If the neighbour set is closed under
`R ↦ −R` and every deformed bond is nonzero, the net central pair force on the reference atom
vanishes under the homogeneous deformation `ε`. The force direction is undefined at a collapsed
bond, so no claim is made for deformations that collapse one. -/
theorem centralForce_eq_zero (S : Finset (Fin 3 → ℝ)) (hNeg : ∀ R ∈ S, -R ∈ S)
    (φ₁ : ℝ → ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ)
    (_hNoCollapse : ∀ R ∈ S, R + ε.mulVec R ≠ 0) :
    ∑ R ∈ S, (φ₁ (bondLength (R + ε.mulVec R)) / bondLength (R + ε.mulVec R)) •
      (R + ε.mulVec R) = 0 := by
  sorry

/-- **Full index symmetry.** The pair-potential stiffness is invariant under every permutation of
its four Cartesian indices, not only under the minor and major symmetries of a general
elastic tensor. -/
theorem pairStiffness_perm (S : Finset (Fin 3 → ℝ)) (φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ)
    (_hΩ : 0 < Ω) (p : Equiv.Perm (Fin 4)) (a : Fin 4 → Fin 3) :
    pairStiffness S φ₁ φ₂ Ω (a (p 0)) (a (p 1)) (a (p 2)) (a (p 3))
      = pairStiffness S φ₁ φ₂ Ω (a 0) (a 1) (a 2) (a 3) := by
  sorry

/-- **The six Cauchy relations** in Voigt notation (indices printed 0-based, Voigt pair order
`xx, yy, zz, yz, xz, xy`): `C₂₃ = C₄₄`, `C₃₁ = C₅₅`, `C₁₂ = C₆₆`, `C₁₄ = C₅₆`,
`C₂₅ = C₆₄`, `C₃₆ = C₄₅`, for every finite neighbour set. -/
theorem cauchy_relations (S : Finset (Fin 3 → ℝ)) (φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ)
    (_hΩ : 0 < Ω) :
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 1 2 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 3 3 ∧
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 2 0 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 4 4 ∧
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 0 1 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 5 5 ∧
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 0 3 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 4 5 ∧
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 1 4 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 5 3 ∧
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 2 5 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 3 4 := by
  sorry

/-- A neighbour set invariant under the signed coordinate permutations (the cube group with
inversion) gives a stiffness invariant in the sense of EA-02. -/
theorem pairStiffness_cubicInvariant (S : Finset (Fin 3 → ℝ)) (φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ)
    (_hΩ : 0 < Ω) (hCubic : CubicStar S) : CubicInvariant (pairStiffness S φ₁ φ₂ Ω) := by
  sorry

/-- **Cubic lattice.** For a cubic neighbour set the pair-potential stiffness is the cubic tensor
of EA-02 with `C₄₄ = C₁₂`; only two constants `C₁₁ = C₀₀₀₀` and `C₁₂ = C₀₀₁₁` remain. -/
theorem pairStiffness_eq_cubic (S : Finset (Fin 3 → ℝ)) (φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ)
    (hΩ : 0 < Ω) (hCubic : CubicStar S) :
    pairStiffness S φ₁ φ₂ Ω = cubic (pairStiffness S φ₁ φ₂ Ω 0 0 0 0)
      (pairStiffness S φ₁ φ₂ Ω 0 0 1 1) (pairStiffness S φ₁ φ₂ Ω 0 0 1 1) := by
  sorry

/-- **Cauchy relation for a cubic crystal:** `C₁₂ = C₄₄` in Voigt notation. -/
theorem cauchy_c12_eq_c44 (S : Finset (Fin 3 → ℝ)) (φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ)
    (hΩ : 0 < Ω) (hCubic : CubicStar S) :
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 0 1 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 3 3 := by
  sorry

end Coelestis.Elasticity
