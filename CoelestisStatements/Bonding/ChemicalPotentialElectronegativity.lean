import CoelestisStatements.Bonding.ChemicalHardness
import CoelestisStatements.Bonding.MullikenElectronegativity
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# CB-17 · Electronegativity as minus the electronic chemical potential (statement)

**Theory.** Parr, Donnelly, Levy and Palke (1978) identified the Lagrange multiplier `μ` of the
electron-number constraint in the density-functional Euler equation with the derivative of the
ground-state energy with respect to the electron number, `μ = ∂E/∂N`, and the electronegativity
with its negative, `χ = -μ = -∂E/∂N`. Electrons then flow from the system of lower `χ` (higher `μ`)
to that of higher `χ` until the chemical potentials are equal (Sanderson's equalization).

**What already exists (not re-proved here).** In the three-point finite-difference model
(`Coelestis.Bonding.ChemicalHardness`, CB-07): the slope at `N` is `μ = -(I + A)/2`
(`threePointQuad_hasDerivAt`, CB-07.3), the curvature is `I - A` (`threePointQuad_deriv_deriv`,
CB-07.4), `χ_M = (I + A)/2 = -μ` (`mulliken_eq_neg_chemPotential`, CB-07.7) and the optimal
transfer `ΔN* = (μ_B - μ_A)/(2(η_A + η_B))` minimizes the two-system energy
(`chargeTransfer_min`, CB-07.8). Many-atom equalization in the quadratic charge model is CB-09
(`electronegativity_equalized`, `isMinOn_iff_equalized`). Piecewise linearity of the exact `E(N)`
(the reason `∂E/∂N` jumps at integers) is DF-11, imported from `lean_dft`.

**Setting and results of this file.**
* *Sanderson direction of flow* (`sanderson_flow_direction`). Two systems in the Mulliken model
  with ionization energies and electron affinities `I_A, A_A, I_B, A_B` and hardnesses
  `η_A + η_B > 0`. The optimal number `ΔN*` of electrons passing from `B` to `A` (CB-07.8) is
  positive iff `χ_B < χ_A`, zero iff `χ_A = χ_B`, negative iff `χ_A < χ_B`.
* *Chemical-potential equalization* (`chemPotential_equalized`). After the optimal transfer the
  slopes `μ_A + 2η_A ΔN*` and `μ_B + 2η_B (-ΔN*)` of the two quadratic models are equal, with
  common value `(η_B μ_A + η_A μ_B)/(η_A + η_B)`.
* *Euler–Lagrange equation* (`lagrange_common_multiplier`). Finite site space `ι` (lattice or
  basis-function populations `ρ : ι → ℝ`), energy functional `F` Fréchet-differentiable at `ρ₀`.
  If `ρ₀` is a local minimizer of `F` on the hyperplane `Σ_i ρ_i = N`, all partial derivatives
  `∂F/∂ρ_i(ρ₀)` are equal to one number `μ`, the Lagrange multiplier: `F'(v) = μ Σ_i v_i`.
* *Envelope identity* (`hasDerivAt_energy_of_lagrange`). Let `E : ℝ → ℝ` be bounded above by the
  constrained energies near `ρ₀` (`E(Σ_i ρ_i) ≤ F(ρ)` for `ρ` in a neighbourhood `D` of `ρ₀`, as
  for `E(N) = inf {F ρ | Σ ρ = N}` over admissible `ρ` when `ρ₀` is interior), attained at `ρ₀`
  (`E(N₀) = F(ρ₀)`, `Σ ρ₀ = N₀`). If `F'(v) = μ Σ_i v_i` and `E` is differentiable at `N₀`,
  then `E'(N₀) = μ`.
* *Parr–Donnelly–Levy–Palke* (`electronegativity_eq_neg_multiplier`). Under the hypotheses of the
  envelope identity without a given `μ`, the multiplier exists, equals `∂E/∂N` at `N₀`, and
  `χ := -∂E/∂N = -μ`.

**Assumptions, made explicit.** `F` differentiable at the minimizer (in exact DFT this fails in
the electron-number direction at integer `N`: the derivative discontinuity); `E` differentiable
at `N₀` (false at integer `N` for the exact piecewise-linear `E(N)` of DF-11, where only one-sided
derivatives `-I` and `-A` exist); the minimizer is interior to the admissible set (`D ∈ 𝓝 ρ₀`).

**Proof sketch.** Sanderson: `μ_B - μ_A = χ_A - χ_B` and `2(η_A + η_B) > 0`. Equalization:
`2(η_A + η_B) ΔN* = μ_B - μ_A`. Euler–Lagrange: along the line `ρ₀ + t(e_i - e_j)`, which stays
on the hyperplane, `t = 0` is a local minimum, so `F'(e_i - e_j) = 0`; then
`F'(v) = Σ_i v_i F'(e_i)`. Envelope: `g(N) = F(ρ₀ + (N - N₀) e_{i₀})` satisfies `E ≤ g` near
`N₀` with equality at `N₀`, so `g - E` has a local minimum at `N₀` and `g'(N₀) = μ = E'(N₀)`.

**Not covered.** The continuum (functional-derivative) Euler equation `δF/δρ(r) + v(r) = μ` and
its use with the Hohenberg–Kohn functional; existence or differentiability of minimizers; the
one-sided derivatives `μ⁻ = -I`, `μ⁺ = -A` of the exact `E(N)` and the derivative discontinuity
(DF-11 states the piecewise linearity; the piecewise-linear finite-difference version with
`χ_M = -(μ⁻ + μ⁺)/2` is CB-05, `Coelestis.Bonding.MullikenElectronegativity`); the
grand-canonical/zero-temperature-limit justification of `χ = -μ` at integer `N`; Sanderson's
geometric-mean rule.

Catalogue id CB-17.
-/

namespace Coelestis.Bonding

open Filter Topology

/-- **Sanderson direction of flow.** In the Mulliken model, the optimal number of electrons
`ΔN* = (μ_B - μ_A)/(2(η_A + η_B))` passing from `B` to `A` (CB-07.8) is positive iff
`χ_B < χ_A`, zero iff `χ_A = χ_B`, and negative iff `χ_A < χ_B`: electrons flow from the less to
the more electronegative system. -/
theorem sanderson_flow_direction (IA AA IB AB ηA ηB : ℝ) (hη : 0 < ηA + ηB) :
    (0 < (chemPotential IB AB - chemPotential IA AA) / (2 * (ηA + ηB)) ↔
        mullikenElectronegativity IB AB < mullikenElectronegativity IA AA) ∧
      ((chemPotential IB AB - chemPotential IA AA) / (2 * (ηA + ηB)) = 0 ↔
        mullikenElectronegativity IA AA = mullikenElectronegativity IB AB) ∧
      ((chemPotential IB AB - chemPotential IA AA) / (2 * (ηA + ηB)) < 0 ↔
        mullikenElectronegativity IA AA < mullikenElectronegativity IB AB) := by
  sorry

/-- Slope of the one-system quadratic model `μ x + η x²` at `x`: `μ + 2η x`. -/
theorem quadEnergyChange_hasDerivAt (μ η y : ℝ) :
    HasDerivAt (quadEnergyChange μ η) (μ + 2 * η * y) y := by
  sorry

/-- **Chemical-potential equalization.** With `η_A + η_B > 0`, after the optimal transfer
`ΔN*` the chemical potentials (slopes) of the two quadratic models, `μ_A + 2η_A ΔN*` for `A`
(which gained `ΔN*`) and `μ_B + 2η_B (-ΔN*)` for `B`, are equal, with common value
`(η_B μ_A + η_A μ_B)/(η_A + η_B)`. -/
theorem chemPotential_equalized (μA ηA μB ηB : ℝ) (hη : 0 < ηA + ηB) :
    HasDerivAt (quadEnergyChange μA ηA) (μA + 2 * ηA * ((μB - μA) / (2 * (ηA + ηB))))
        ((μB - μA) / (2 * (ηA + ηB))) ∧
      HasDerivAt (quadEnergyChange μB ηB) (μB + 2 * ηB * (-((μB - μA) / (2 * (ηA + ηB)))))
        (-((μB - μA) / (2 * (ηA + ηB)))) ∧
      μA + 2 * ηA * ((μB - μA) / (2 * (ηA + ηB))) =
        μB + 2 * ηB * (-((μB - μA) / (2 * (ηA + ηB)))) ∧
      μA + 2 * ηA * ((μB - μA) / (2 * (ηA + ηB))) = (ηB * μA + ηA * μB) / (ηA + ηB) := by
  sorry

/-- **Euler–Lagrange equation with a common multiplier.** If `ρ₀` locally minimizes a functional
`F`, differentiable at `ρ₀`, on the hyperplane `Σ_i ρ_i = N` of a finite site space, then all
partial derivatives `F'(e_i)` equal one number `μ` (the Lagrange multiplier of the
electron-number constraint) and `F'(v) = μ Σ_i v_i`. -/
theorem lagrange_common_multiplier {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : (ι → ℝ) → ℝ) (F' : (ι → ℝ) →L[ℝ] ℝ) (ρ₀ : ι → ℝ) (N : ℝ)
    (hN : ∑ i, ρ₀ i = N) (hF : HasFDerivAt F F' ρ₀)
    (hMin : IsLocalMinOn F {ρ | ∑ i, ρ i = N} ρ₀) :
    ∃ μ : ℝ, (∀ i, F' (Pi.single i 1) = μ) ∧ ∀ v : ι → ℝ, F' v = μ * ∑ i, v i := by
  sorry

/-- **Envelope identity `μ = ∂E/∂N`.** Let `E(Σ_i ρ_i) ≤ F(ρ)` on a neighbourhood `D` of `ρ₀`,
with equality `E(N₀) = F(ρ₀)` at `Σ_i ρ₀_i = N₀` (as for the constrained minimum energy with an
interior minimizer). If `F'(v) = μ Σ_i v_i` (Euler–Lagrange equation with multiplier `μ`) and `E`
is differentiable at `N₀`, then `E'(N₀) = μ`. -/
theorem hasDerivAt_energy_of_lagrange {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : (ι → ℝ) → ℝ) (F' : (ι → ℝ) →L[ℝ] ℝ) (E : ℝ → ℝ) (D : Set (ι → ℝ)) (ρ₀ : ι → ℝ)
    (N₀ μ : ℝ) (hD : D ∈ 𝓝 ρ₀) (hLower : ∀ ρ ∈ D, E (∑ i, ρ i) ≤ F ρ)
    (hAttain : E N₀ = F ρ₀) (hN : ∑ i, ρ₀ i = N₀) (hF : HasFDerivAt F F' ρ₀)
    (hLagrange : ∀ v : ι → ℝ, F' v = μ * ∑ i, v i) (hE : DifferentiableAt ℝ E N₀) :
    HasDerivAt E μ N₀ := by
  sorry

/-- **Parr–Donnelly–Levy–Palke: `χ = -μ = -∂E/∂N`.** Under the hypotheses of
`hasDerivAt_energy_of_lagrange` but without a given multiplier, the Euler–Lagrange multiplier
`μ` of the electron-number constraint exists (`F'(v) = μ Σ_i v_i`), it is the derivative of the
energy in the electron number, and the electronegativity `-∂E/∂N` equals `-μ`. -/
theorem electronegativity_eq_neg_multiplier {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : (ι → ℝ) → ℝ) (F' : (ι → ℝ) →L[ℝ] ℝ) (E : ℝ → ℝ) (D : Set (ι → ℝ)) (ρ₀ : ι → ℝ)
    (N₀ : ℝ) (hD : D ∈ 𝓝 ρ₀) (hLower : ∀ ρ ∈ D, E (∑ i, ρ i) ≤ F ρ)
    (hAttain : E N₀ = F ρ₀) (hN : ∑ i, ρ₀ i = N₀) (hF : HasFDerivAt F F' ρ₀)
    (hE : DifferentiableAt ℝ E N₀) :
    ∃ μ : ℝ, (∀ v : ι → ℝ, F' v = μ * ∑ i, v i) ∧ HasDerivAt E μ N₀ ∧ -deriv E N₀ = -μ := by
  sorry

/-- **(CB-17.7) No differentiable upper contact at a strict convex kink.** If the left slope
is strictly less than the right slope, then no Fréchet-differentiable finite-site functional
can locally majorize the piecewise-linear energy and attain it at the kink. Restriction to
one site direction gives an upper contact whose derivative would have to equal both slopes. -/
theorem no_differentiable_upper_contact_at_kink {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (F : (ι → ℝ) → ℝ) (F' : (ι → ℝ) →L[ℝ] ℝ) (D : Set (ι → ℝ)) (ρ₀ : ι → ℝ)
    (Em E0 Ep N₀ : ℝ) (hKink : electronAffinity E0 Ep < ionizationEnergy Em E0)
    (hD : D ∈ 𝓝 ρ₀)
    (hLower : ∀ ρ ∈ D, pieceLinEnergy Em E0 Ep ((∑ k, ρ k) - N₀) ≤ F ρ)
    (hAttain : F ρ₀ = E0) (hN : ∑ k, ρ₀ k = N₀) (hF : HasFDerivAt F F' ρ₀) :
    False := by
  sorry

end Coelestis.Bonding
