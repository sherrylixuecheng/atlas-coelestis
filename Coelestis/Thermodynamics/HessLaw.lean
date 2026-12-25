import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# TH-41 · Hess's law of constant heat summation

**Theory.** Enthalpy is a state function, so the enthalpy change of a reaction depends only on
the initial and final states and not on the route. At fixed temperature and pressure each
species `i` has a molar enthalpy `H i`, and a reaction with signed stoichiometric coefficients
`ν` (products positive, reactants negative) has enthalpy change `Δ_rH = Σᵢ νᵢ Hᵢ`. Hence:

* the enthalpy change of a linear combination of reactions is the same linear combination of
  their enthalpy changes (`reactionEnthalpy_linear_combination`);
* two pathways (finite families of steps, each with a multiplier) with the same net reaction
  have the same total enthalpy change (`hess_path_independent`);
* with the standard enthalpy of formation `Δ_fH(i) = H i - Σₑ n i e · H_ref e` of each species
  from its elements in their reference states (`n i e` moles of reference species of element `e`
  per mole of `i`, for example `1/2` mole of `O₂` per mole of `H₂O`), every reaction that
  conserves each element satisfies `Δ_rH = Σᵢ νᵢ Δ_fH(i)` (`reactionEnthalpy_eq_sum_formation`).

**Setting and assumptions.** A finite species set `ι` and a finite element set `ε` at one fixed
temperature and pressure; molar enthalpies `H : ι → ℝ` and reference-state enthalpies
`Href : ε → ℝ` are arbitrary real numbers (the state-function assumption is that one number per
species suffices). Element conservation of the reaction is the explicit hypothesis
`hBalance`. Stoichiometric coefficients and multipliers are real, so fractional coefficients
are allowed.

**Version.** Ideal bookkeeping at a single `(T, p)`: enthalpies of mixing, of phase changes not
listed as separate species, and the temperature dependence of `Δ_rH` (Kirchhoff, TH-19/TH-44)
are not modelled.

**Proof sketch.** `ν ↦ Σᵢ νᵢ Hᵢ` is linear; the formation identity follows by exchanging the
two finite sums and using element balance.

**Not covered.** Derivation of the state-function property from the first law, non-ideal
mixtures, and measured data.

Direction 18 (thermodynamics). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

open Finset

/-- Reaction enthalpy `Σᵢ νᵢ Hᵢ` of the signed stoichiometry `ν` from species enthalpies `H`. -/
def reactionEnthalpy {ι : Type*} [Fintype ι] (H : ι → ℝ) (ν : ι → ℝ) : ℝ :=
  ∑ i, ν i * H i

/-- **Hess's law (additivity).** The enthalpy change of a linear combination of reactions is the
same linear combination of their enthalpy changes. -/
theorem reactionEnthalpy_linear_combination {ι κ : Type*} [Fintype ι] (H : ι → ℝ)
    (s : Finset κ) (c : κ → ℝ) (ν : κ → ι → ℝ) :
    reactionEnthalpy H (∑ j ∈ s, c j • ν j) = ∑ j ∈ s, c j * reactionEnthalpy H (ν j) := by
  unfold reactionEnthalpy
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Hess's law (path independence).** Two pathways, each a finite family of reaction steps
with multipliers, that have the same net reaction have the same total enthalpy change. -/
theorem hess_path_independent {ι κ κ' : Type*} [Fintype ι] (H : ι → ℝ)
    (s : Finset κ) (c : κ → ℝ) (ν : κ → ι → ℝ)
    (s' : Finset κ') (c' : κ' → ℝ) (ν' : κ' → ι → ℝ)
    (hSameNet : ∑ j ∈ s, c j • ν j = ∑ j ∈ s', c' j • ν' j) :
    ∑ j ∈ s, c j * reactionEnthalpy H (ν j) = ∑ j ∈ s', c' j * reactionEnthalpy H (ν' j) := by
  rw [← reactionEnthalpy_linear_combination, ← reactionEnthalpy_linear_combination, hSameNet]

/-- Enthalpy of formation of species `i` from the reference states of its elements:
`H i - Σₑ n i e · Href e`, where `n i e` is the amount of the reference species of element `e`
per mole of `i`. -/
def formationEnthalpy {ι ε : Type*} [Fintype ε] (H : ι → ℝ) (Href : ε → ℝ) (n : ι → ε → ℝ)
    (i : ι) : ℝ :=
  H i - ∑ e, n i e * Href e

/-- **Reaction enthalpy from enthalpies of formation.** For a reaction that conserves every
element, `Δ_rH = Σᵢ νᵢ Δ_fH(i)`. -/
theorem reactionEnthalpy_eq_sum_formation {ι ε : Type*} [Fintype ι] [Fintype ε]
    (H : ι → ℝ) (Href : ε → ℝ) (n : ι → ε → ℝ) (ν : ι → ℝ)
    (hBalance : ∀ e, ∑ i, ν i * n i e = 0) :
    reactionEnthalpy H ν = ∑ i, ν i * formationEnthalpy H Href n i := by
  unfold reactionEnthalpy formationEnthalpy
  have hRef : ∑ i, ν i * ∑ e, n i e * Href e = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    have h := hBalance e
    calc ∑ i, ν i * (n i e * Href e) = (∑ i, ν i * n i e) * Href e := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h, zero_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, hRef, sub_zero]

end Coelestis.Thermodynamics
