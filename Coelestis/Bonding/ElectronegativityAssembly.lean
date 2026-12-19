import Coelestis.Bonding.ChemicalPotentialElectronegativity

/-!
# CB-06 · Electronegativity as minus the electronic chemical potential (assembly)

**Theory.** Parr, Donnelly, Levy and Palke (1978): the electronegativity is minus the Lagrange
multiplier `μ` of the electron-number constraint, and `μ = ∂E/∂N`, so `χ = -μ = -∂E/∂N`. In the
three-point finite-difference form, the slope of the quadratic through `E(N-1)`, `E(N)`,
`E(N+1)` is `μ = -(I + A)/2` and `χ = (I + A)/2`, the Mulliken value.

**Version (reading fixed by the project owner on 2026-12-18).** The finite-site reading:
populations `ρ : ι → ℝ` on a finite nonempty site space, an energy functional `F` with an interior
constrained minimizer, and a ground-state energy `E(N)` that is differentiable at `N₀`; together
with the three-point finite-difference form `-(I + A)/2`. The continuum Hohenberg–Kohn
functional-derivative reading is a separate version and is not covered.

**Setting and assumptions.**
* `electronegativity_finiteSite`: `F` is Fréchet-differentiable at `ρ₀` with derivative `F'`;
  `E(Σ_i ρ_i) ≤ F(ρ)` on a neighbourhood `D` of `ρ₀` with equality `E(N₀) = F(ρ₀)` and
  `Σ_i ρ₀_i = N₀` (as for the constrained minimum energy with an interior minimizer); `E` is
  differentiable at `N₀`. Then there is one multiplier `μ`: every site derivative
  `∂F/∂ρ_i(ρ₀)` equals `μ`, `F'(v) = μ Σ_i v_i`, `∂E/∂N(N₀) = μ`, and `-∂E/∂N(N₀) = -μ`.
* `electronegativity_threePoint`: real numbers `E(N-1)`, `E(N)`, `E(N+1)` with
  `I = E(N-1) - E(N)` and `A = E(N) - E(N+1)`; the three-point quadratic has slope
  `μ = -(I + A)/2` at `N`, and minus its slope is `(I + A)/2`, the Mulliken electronegativity.

The differentiability of `E` at `N₀` is an explicit hypothesis: it fails at integer `N` for the
exact piecewise-linear `E(N)` (DF-11).

**Proof sketch.** Assembly of existing results. The multiplier, the envelope identity and
`χ = -μ` come from `electronegativity_eq_neg_multiplier` (CB-17.5, built on CB-17.3 and
CB-17.4); the equal site derivatives follow by evaluating `F'(v) = μ Σ v_i` at the unit vectors.
The three-point form comes from `threePointQuad_hasDerivAt` (CB-07.3) and
`mulliken_eq_neg_chemPotential` (CB-07.7).

**Not covered.** The continuum Euler equation `δF/δρ(r) + v(r) = μ` with the Hohenberg–Kohn
functional; existence and differentiability of minimizers; the derivative discontinuity of the
exact `E(N)` at integer `N` (DF-11).

Catalogue id CB-06 (CB-06.1, CB-06.2). Covering entries: CB-17 (CB-17.3 to CB-17.5),
CB-07 (CB-07.3, CB-07.7); charge-transfer consequences are CB-07.8, CB-09.6 and CB-17.1, CB-17.2.
-/

namespace Coelestis.Bonding

open Filter Topology

/-- **(CB-06.1) Finite-site Parr–Donnelly–Levy–Palke identity.** Under the envelope hypotheses
(an interior constrained minimizer `ρ₀` of a functional `F` differentiable there, with the
energy `E(N)` bounded above by the constrained energies near `ρ₀`, attained at `ρ₀`, and
differentiable at `N₀ = Σ ρ₀`), the electron-number constraint has one Lagrange multiplier `μ`:
all site derivatives equal `μ`, `F'(v) = μ Σ v_i`, `μ = ∂E/∂N(N₀)`, and the electronegativity
`-∂E/∂N(N₀)` equals `-μ`. -/
theorem electronegativity_finiteSite {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : (ι → ℝ) → ℝ) (F' : (ι → ℝ) →L[ℝ] ℝ) (E : ℝ → ℝ) (D : Set (ι → ℝ)) (ρ₀ : ι → ℝ)
    (N₀ : ℝ) (hD : D ∈ 𝓝 ρ₀) (hLower : ∀ ρ ∈ D, E (∑ i, ρ i) ≤ F ρ)
    (hAttain : E N₀ = F ρ₀) (hN : ∑ i, ρ₀ i = N₀) (hF : HasFDerivAt F F' ρ₀)
    (hE : DifferentiableAt ℝ E N₀) :
    ∃ μ : ℝ, (∀ i, F' (Pi.single i 1) = μ) ∧ (∀ v : ι → ℝ, F' v = μ * ∑ i, v i) ∧
      deriv E N₀ = μ ∧ -deriv E N₀ = -μ := by
  obtain ⟨μ, hμ, hd, hχ⟩ :=
    electronegativity_eq_neg_multiplier F F' E D ρ₀ N₀ hD hLower hAttain hN hF hE
  refine ⟨μ, fun i => ?_, hμ, hd.deriv, hχ⟩
  rw [hμ]
  simp

/-- **(CB-06.2) Three-point finite-difference form.** With `I = E(N-1) - E(N)` and
`A = E(N) - E(N+1)`, the three-point quadratic model of `E` has slope
`μ = -(I + A)/2` at `N`, and minus this slope is `(I + A)/2`, the Mulliken electronegativity. -/
theorem electronegativity_threePoint (Em E0 Ep : ℝ) :
    HasDerivAt (threePointQuad Em E0 Ep)
        (chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep)) 0 ∧
      chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep) =
        -(ionizationEnergy Em E0 + electronAffinity E0 Ep) / 2 ∧
      -deriv (threePointQuad Em E0 Ep) 0 =
        (ionizationEnergy Em E0 + electronAffinity E0 Ep) / 2 ∧
      -deriv (threePointQuad Em E0 Ep) 0 =
        mullikenElectronegativity (ionizationEnergy Em E0) (electronAffinity E0 Ep) := by
  have hd := (threePointQuad_hasDerivAt Em E0 Ep 0).2
  have hm := mulliken_eq_neg_chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep)
  have hμ : chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep) =
      -(ionizationEnergy Em E0 + electronAffinity E0 Ep) / 2 := rfl
  have hval : -deriv (threePointQuad Em E0 Ep) 0 =
      (ionizationEnergy Em E0 + electronAffinity E0 Ep) / 2 := by
    rw [hd.deriv]; ring
  exact ⟨hμ ▸ hd, hμ, hval, hval.trans hm.1.symm⟩

end Coelestis.Bonding
