import Coelestis.NuclearPhysics.TwoNucleonExchange
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tests for NP-12 · Generalized Pauli principle for two nucleons

One-dimensional complex factors provide nonzero witnesses for restricted channel spaces.
An independent pure-tensor calculation tests the exchange maps for two choices of isospin.
The deuteron checks include both allowed channels and a Pauli-allowed channel of the wrong parity.
-/

namespace Coelestis.NuclearPhysics.Test

open scoped TensorProduct

private noncomputable def state : ℂ ⊗[ℂ] (ℂ ⊗[ℂ] ℂ) := (1 : ℂ) ⊗ₜ ((1 : ℂ) ⊗ₜ (1 : ℂ))

private theorem state_ne_zero : state ≠ 0 := by
  intro hZero
  have h : (1 : ℂ) = 0 := by
    simpa [state] using congrArg (fun x => TensorProduct.lid ℂ ℂ
      (TensorProduct.lid ℂ (ℂ ⊗[ℂ] ℂ) x)) hZero
  exact one_ne_zero h

private noncomputable def identity : ℂ →ₗ[ℂ] ℂ := LinearMap.id

/-- `L=0, S=1, T=0`: symmetric orbital and spin factors and antisymmetric isospin. -/
example : twoNucleonExchange identity identity (-identity) state = -state := by
  simp [twoNucleonExchange, identity, state, TensorProduct.tmul_neg]

/-- `L=0, S=1, T=1`: changing the isospin sign changes total exchange to `+1`. -/
example : twoNucleonExchange identity identity identity state = state := by
  simp [twoNucleonExchange, identity, TensorProduct.map_id]

/-- The hypotheses have a nonzero witness, and the exchange test recovers the odd sum. -/
example : Odd (0 + 1 + 0 : ℕ) := by
  apply (twoNucleonExchange_antisymmetric_iff (L := 0) (S := 1) (T := 0)
    (orbital := identity) (spin := identity) (isospin := -identity)
    (by intro x; norm_num [identity]) (by intro x; norm_num [identity])
    (by intro x; norm_num [identity]) state_ne_zero).mp
  simp [twoNucleonExchange, identity, state, TensorProduct.tmul_neg]

/-- The ³S₁ and ³D₁ channels satisfy all deuteron inputs. -/
example : ∀ L ∈ ({0, 2} : Set ℕ),
    1 ≤ 1 ∧ 0 ≤ 1 ∧ Even L ∧ L ≤ 1 + 1 ∧ 1 ≤ L + 1 ∧ 1 ≤ L + 1 ∧ Odd (L + 1 + 0) := by
  intro L hL
  apply (deuteron_channels_iff L 1 0).mpr
  simpa using hL

/-- The ¹P₁ channel with `T=0` has odd `L+S+T` and the wrong orbital parity. -/
example : Odd (1 + 0 + 0 : ℕ) ∧ ¬ Even (1 : ℕ) := by decide

end Coelestis.NuclearPhysics.Test

/-!
## Tests for NP-12 · exchange signs from the two-spin-½ swap

Known answers: the swap sends `↑ ⊗ ↓` to `↓ ⊗ ↑` and negates the singlet generator
`↑ ⊗ ↓ - ↓ ⊗ ↑`; on the triplet vector `↑ ⊗ ↑` the derived NP-12 sign is `+1`.
Witnesses: the triplet generator `↑ ⊗ ↑` is a nonzero vector (a linear functional sends it to
`1`), and the identity orbital map satisfies the orbital hypothesis with `L = 0`, so in the
deuteron-type channel every nonzero `L = 0` state is antisymmetric.

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics.Test

open scoped TensorProduct
open CoelestisShared.NP12PairSwap

example : pairSwap (up ⊗ₜ[ℂ] down) = down ⊗ₜ[ℂ] up := pairSwap_tmul up down

example : pairSwap (up ⊗ₜ[ℂ] down - down ⊗ₜ[ℂ] up) = -(up ⊗ₜ[ℂ] down - down ⊗ₜ[ℂ] up) :=
  pairSwap_of_mem_singlet (Submodule.subset_span rfl)

example : tripletSwap ⟨up ⊗ₜ[ℂ] up, Submodule.subset_span (Set.mem_insert _ _)⟩ =
    ⟨up ⊗ₜ[ℂ] up, Submodule.subset_span (Set.mem_insert _ _)⟩ := by
  rw [np12_tripletSwap_sign]
  norm_num

example : (up ⊗ₜ[ℂ] up : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ≠ 0 := by
  intro hZero
  have hEval := congrArg (fun t => TensorProduct.lid ℂ ℂ
    (TensorProduct.map (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
      (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) t)) hZero
  simp [up] at hEval

example {ψ : ℂ ⊗[ℂ] (↥triplet ⊗[ℂ] ↥singlet)} (hψ : ψ ≠ 0) :
    twoNucleonExchange (Spin := ↥triplet) (Iso := ↥singlet) LinearMap.id tripletSwap singletSwap ψ =
      -ψ :=
  (np12_spinTriplet_isospinSinglet_antisymmetric_iff (L := 0) (fun x => by simp) hψ).mpr
    ⟨0, rfl⟩

end Coelestis.NuclearPhysics.Test

/-!
## Tests for NP-12 · orbital parity of partial waves

Known answer: the `L = 1` partial wave `r ↦ r₀` is odd under `r ↦ -r`. Witness: the constant
`L = 0` wave times the triplet vector `↑ ⊗ ↑` times the singlet generator is a nonzero state of
the deuteron-type channel (an evaluation functional sends it to `1`), so the fully derived
theorem applies to it and gives antisymmetry.

Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.NuclearPhysics.Test

open scoped TensorProduct
open CoelestisShared.NP12PairSwap CoelestisShared.NP12OrbitalParity

/-- The constant `S`-wave. -/
noncomputable def np12Wave0 : partialWave 0 :=
  ⟨fun _ => 1, Submodule.subset_span ⟨fun _ => 1, 1, MvPolynomial.isHomogeneous_one _ _,
    by simp, by funext r; simp⟩⟩

/-- The `P`-wave `r ↦ r₀`. -/
noncomputable def np12Wave1 : partialWave 1 :=
  ⟨fun r => ((r 0 : ℝ) : ℂ), Submodule.subset_span ⟨fun _ => 1, MvPolynomial.X 0,
    MvPolynomial.isHomogeneous_X _ _,
    by rw [Fin.sum_univ_three]; simp [MvPolynomial.pderiv_X, Pi.single_apply],
    by funext r; simp⟩⟩

/-- Known answer: the `P`-wave is odd. -/
example : orbitalParity 1 np12Wave1 = -np12Wave1 := by
  rw [np12_orbitalParity_sign, pow_one]
  exact neg_one_smul ℂ np12Wave1

/-- Known answer, computed pointwise: inversion of `r ↦ r₀` is `r ↦ -r₀`. -/
example (r : EuclideanSpace ℝ (Fin 3)) :
    spaceInversion (fun r : EuclideanSpace ℝ (Fin 3) => ((r 0 : ℝ) : ℂ)) r = -((r 0 : ℝ) : ℂ) := by
  simp [spaceInversion_apply]

noncomputable def np12PairEval (i j : Fin 2) : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)

noncomputable def np12ChannelEval : ↥(partialWave 0) ⊗[ℂ] (↥triplet ⊗[ℂ] ↥singlet) →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map
    (LinearMap.proj (0 : EuclideanSpace ℝ (Fin 3)) ∘ₗ (partialWave 0).subtype)
    ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
      TensorProduct.map (np12PairEval 0 0 ∘ₗ triplet.subtype) (np12PairEval 0 1 ∘ₗ singlet.subtype))

/-- The deuteron-type `³S₁` state: `S`-wave, spin `↑↑`, isospin singlet. -/
noncomputable def np12Deuteron : ↥(partialWave 0) ⊗[ℂ] (↥triplet ⊗[ℂ] ↥singlet) :=
  np12Wave0 ⊗ₜ[ℂ] ((⟨up ⊗ₜ[ℂ] up, Submodule.subset_span (Set.mem_insert _ _)⟩ : triplet) ⊗ₜ[ℂ]
    (⟨up ⊗ₜ[ℂ] down - down ⊗ₜ[ℂ] up, Submodule.subset_span rfl⟩ : singlet))

theorem np12Deuteron_ne_zero : np12Deuteron ≠ 0 := by
  intro hZero
  have hEval := congrArg np12ChannelEval hZero
  simp [np12ChannelEval, np12PairEval, np12Deuteron, np12Wave0, up, down] at hEval

/-- Witness: the fully derived Pauli principle applies to a genuine nonzero `³S₁` state. -/
example : twoNucleonExchange (O := ↥(partialWave 0)) (Spin := ↥triplet) (Iso := ↥singlet)
    (orbitalParity 0) tripletSwap singletSwap np12Deuteron =
    -np12Deuteron :=
  (np12_partialWave_spinTriplet_isospinSinglet_antisymmetric_iff np12Deuteron_ne_zero).mpr
    ⟨0, rfl⟩

end Coelestis.NuclearPhysics.Test
