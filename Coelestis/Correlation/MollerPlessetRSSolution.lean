import Coelestis.Correlation.MollerPlessetHartreeFock

/-!
# CR-04 · Møller–Plesset energies through second order without an assumed perturbation series (proof)

**Theory.** Møller–Plesset perturbation theory (Møller and Plesset 1934): for the Hartree–Fock
reference determinant `Φ₀` and the partition `H = F + W`, the Rayleigh–Schrödinger energies are
`E⁽⁰⁾ = Σ_{i ∈ occ} ε_i`, `E⁽⁰⁾ + E⁽¹⁾ = ⟨Φ₀|H|Φ₀⟩` and
`E⁽²⁾ = ¼ Σ_{ij ∈ occ} Σ_{ab ∉ occ} |⟨ab||ij⟩|² / (ε_i + ε_j − ε_a − ε_b) ≤ 0`.

**Setting.** As in `Correlation.MollerPlessetHartreeFock`: lean_dft's finite Fock space of `M`
spin orbitals, `N`-electron determinants, unperturbed operator `Σ_p ε_p n_p`, fluctuation
potential MB-32 `mpFluctuation h V ε`.

**What this module adds.** CR-04.9 and CR-04.13/.14 take as input an arbitrary solution `ψ, E` of
the all-order Rayleigh–Schrödinger coefficient equations `RSEquations` (QM-08), hypothesis `hRS`.
Here that input is removed. For the Møller–Plesset partition the aufbau condition already makes
the reference a non-degenerate level of `F` (CR-04.7 `detEnergy_lt_of_aufbau`). Then
* the explicit recursive coefficients `rsState`, `rsEnergy` solve the equations (QM-08.1
  `rsEquations_rsState`), and every solution equals them (QM-08.2 `rsEquations_unique`);
* the Møller–Plesset energies through second order are statements about `rsEnergy`, with no
  perturbation-series input left.

**Assumptions (explicit hypotheses).** `hHerm`: `ham h V` is Hermitian. `haufbau`: `ε_i < ε_a`
for occupied `i` and virtual `a`. `hstat` or `hmin`: the Hartree–Fock condition on `Φ_g`.

**Proof sketch.** `haufbau` gives `Nondegenerate (detEnergy ε) g`; QM-08.1 supplies `hRS` for
`rsState`, `rsEnergy`, which is passed to CR-04.13/.14; QM-08.2 gives uniqueness.

**Not covered.** Convergence of the Møller–Plesset series, which fails in general (see the CR-04
note); the coefficients are formal power-series coefficients. Existence of a Hartree–Fock
minimum; MP3 and higher orders in closed form.

Catalogue id: CR-04 (proposed new propositions, see `catalog-draft.toml`). Written by Claude Opus
5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Matrix QM.ManyBody Coelestis.ManyBody Coelestis.QuantumFoundations
  FQChem.StatePrep.PerturbationTheory

/-- **Møller–Plesset Rayleigh–Schrödinger coefficients exist and are unique.** For an aufbau
reference determinant and any fluctuation potential `W`, the recursive coefficients solve the
Rayleigh–Schrödinger equations for `F + W`, and every solution is the recursive one. -/
theorem mp_rsEquations_existsUnique {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ}
    (ε : σ → ℝ) (W : Matrix (Determinant σ N) (Determinant σ N) ℂ) (g : Determinant σ N)
    (haufbau : ∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a) :
    RSEquations (detEnergy ε) W g (rsState (detEnergy ε) W g) (rsEnergy (detEnergy ε) W g) ∧
      ∀ (ψ : ℕ → Determinant σ N → ℂ) (E : ℕ → ℂ), RSEquations (detEnergy ε) W g ψ E →
        ψ = rsState (detEnergy ε) W g ∧ E = rsEnergy (detEnergy ε) W g := by
  have hnd : Nondegenerate (detEnergy ε) g := fun i hi =>
    ne_of_gt (detEnergy_lt_of_aufbau ε g haufbau i hi)
  exact ⟨rsEquations_rsState _ W g hnd, rsEquations_unique _ W g hnd⟩

variable {M N : ℕ}

/-- **Møller–Plesset through second order for a Hartree–Fock stationary reference, with the
Rayleigh–Schrödinger coefficients constructed.** For a Hermitian second-quantized Hamiltonian and
an aufbau determinant stationary under all orbital rotations, the Rayleigh–Schrödinger energies
`rsEnergy` of `F + W` satisfy: `E⁽⁰⁾ = Σ_{i ∈ occ} ε_i`; `E⁽⁰⁾ + E⁽¹⁾` is the Hartree–Fock energy;
`E⁽²⁾` is the spin-orbital MP2 formula; and `E⁽²⁾ ≤ 0`. -/
theorem moller_plesset_of_hartreeFock_rsEnergy (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N)
    (hHerm : (ham h V).IsHermitian)
    (haufbau : ∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a)
    (hstat : ∀ K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ),
      deriv (fun t : ℝ =>
        hfEnergy h V (rdm1 (slaterState (NormedSpace.exp ((t : ℂ) • K)) g.val))) 0 = 0) :
    rsEnergy (detEnergy ε) (mpFluctuation h V ε) g 0 = ((∑ i ∈ g.val, ε i : ℝ) : ℂ) ∧
      rsEnergy (detEnergy ε) (mpFluctuation h V ε) g 0 +
          rsEnergy (detEnergy ε) (mpFluctuation h V ε) g 1 = ∑ i ∈ g.val, h i i +
        2⁻¹ * ∑ i ∈ g.val, ∑ j ∈ g.val, (V (i, j) (i, j) - V (i, j) (j, i)) ∧
      rsEnergy (detEnergy ε) (mpFluctuation h V ε) g 2 =
        (((1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
          Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) : ℝ) : ℂ) ∧
      (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) ≤ 0 :=
  moller_plesset_of_hartreeFock h V ε g hHerm haufbau hstat _ _
    (mp_rsEquations_existsUnique ε (mpFluctuation h V ε) g haufbau).1

/-- **Møller–Plesset through second order for a Hartree–Fock minimum, with the
Rayleigh–Schrödinger coefficients constructed.** As above, with stationarity replaced by
minimality of the Hartree–Fock energy of `Φ_g` among all rotated determinants `U(u)|Φ_g⟩`. -/
theorem moller_plesset_of_hartreeFock_min_rsEnergy (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N)
    (hHerm : (ham h V).IsHermitian)
    (haufbau : ∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a)
    (hmin : ∀ u ∈ unitaryGroup (Fin M) ℂ,
      hfEnergy h V (rdm1 (slaterState 1 g.val)) ≤ hfEnergy h V (rdm1 (slaterState u g.val))) :
    rsEnergy (detEnergy ε) (mpFluctuation h V ε) g 0 = ((∑ i ∈ g.val, ε i : ℝ) : ℂ) ∧
      rsEnergy (detEnergy ε) (mpFluctuation h V ε) g 0 +
          rsEnergy (detEnergy ε) (mpFluctuation h V ε) g 1 = ∑ i ∈ g.val, h i i +
        2⁻¹ * ∑ i ∈ g.val, ∑ j ∈ g.val, (V (i, j) (i, j) - V (i, j) (j, i)) ∧
      rsEnergy (detEnergy ε) (mpFluctuation h V ε) g 2 =
        (((1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
          Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) : ℝ) : ℂ) ∧
      (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) ≤ 0 :=
  moller_plesset_of_hartreeFock_rsEnergy h V ε g hHerm haufbau
    (hartreeFock_stationary_of_isMin h V g.val hmin)

end Coelestis.Correlation
