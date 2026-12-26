import Coelestis.ManyBody.SlaterCondon
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# CR-04 · Møller–Plesset energies through second order for a Hartree–Fock reference (proof)

**Theory.** Møller–Plesset perturbation theory (Møller and Plesset 1934): for the Hartree–Fock
reference determinant `Φ₀` and the partition `H = F + W`, the energies through second order are
`E⁽⁰⁾ = Σ_{i ∈ occ} ε_i`, `E⁽⁰⁾ + E⁽¹⁾ = ⟨Φ₀|H|Φ₀⟩` (the Hartree–Fock energy) and
`E⁽²⁾ = ¼ Σ_{ij ∈ occ} Σ_{ab ∉ occ} |⟨ab||ij⟩|² / (ε_i + ε_j − ε_a − ε_b) ≤ 0`.

**Setting.** lean_dft's finite Fock space of `M` spin orbitals with the one- plus two-body
Hamiltonian `ham h V`, restricted to the `N`-electron determinants `Determinant (Fin M) N` (MB-32
`hamDet`). The unperturbed operator is `Σ_p ε_p c†_p c_p` for real orbital energies `ε`, and the
fluctuation potential is MB-32 `mpFluctuation h V ε`.

**What this module adds.** CR-04.9 took Brillouin's theorem `⟨Φ_i^a|H|Φ₀⟩ = 0` as a hypothesis, and
MB-32.13 reduced it to the vanishing occupied–virtual Fock block `hFockBlock`. Here that block is
derived from the Hartree–Fock condition itself, by composing lean_dft `fockMatrix_eq_zero`
(Brillouin's theorem, MF-04.3).
* `hartreeFock_stationary_of_isMin`: a determinant whose Hartree–Fock energy is minimal among all
  unitarily rotated determinants `U(u)|Φ_g⟩` is stationary under every rotation `t ↦ e^{tK}`.
* `brillouin_of_hartreeFock`: at a stationary determinant the CR-04 Brillouin hypothesis holds.
* `mp2_spinOrbital_of_hartreeFock`: the spin-orbital MP2 formula at a stationary determinant.
* `moller_plesset_of_hartreeFock`: CR-04.9 with the Brillouin, two-body and Slater–Condon
  hypotheses all discharged, for a Hartree–Fock stationary aufbau determinant.
* `moller_plesset_of_hartreeFock_min`: the same for a Hartree–Fock minimum.

**Assumptions (explicit hypotheses).** `hHerm`: `ham h V` is Hermitian. `haufbau`: `ε_i < ε_a`
for occupied `i` and virtual `a` (a nondegenerate reference). `hstat` or `hmin`: the Hartree–Fock
condition on `Φ_g` in the given orbital basis. `hRS`: a solution of the Rayleigh–Schrödinger
equations of QM-08 for `F + W`.

**Version.** Spin-orbital MP2 in a fixed orthonormal orbital basis, with the
diagonal partition `F = Σ ε_p n_p` for arbitrary real `ε`; the canonical choice `ε_p = F_pp` with a
diagonal Fock matrix is a special case and is not imposed.

**Proof sketch.** At a minimum, `t ↦ E_HF(e^{tK}Φ_g)` has a local minimum at `0` because every
`e^{tK}` is unitary, so its derivative there is `0` (Mathlib `IsLocalMin.deriv_eq_zero`, which
needs no differentiability). lean_dft `fockMatrix_eq_zero` turns stationarity into `F_ai = 0`,
which is `hFockBlock` of MB-32.7, .12 and .13.

**Not covered.** Existence of a Hartree–Fock minimum (compactness of the unitary group) and
of a determinant satisfying `haufbau`; determinants in a rotated orbital basis (lean_dft
`brillouin` for general `u`, without rotating `h` and `V`); identification of `ε` with the Fock
diagonal; MP3 and higher orders; convergence of the series, which fails in general (see the CR-04
note); open-shell and spin-adapted variants.

Catalogue id: CR-04 (new propositions CR-04.10 to CR-04.14). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Matrix QM.ManyBody Coelestis.ManyBody Coelestis.QuantumFoundations

variable {M N : ℕ}

/-- **CR-04.10 · A Hartree–Fock minimum is stationary.** If the Hartree–Fock energy of `Φ_s` is
not larger than that of any rotated determinant `U(u)|s⟩`, then the energy along every one-parameter
rotation `t ↦ e^{tK}` (`K` anti-Hermitian) has zero derivative at `t = 0`. -/
theorem hartreeFock_stationary_of_isMin (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (s : Finset (Fin M))
    (hmin : ∀ u ∈ unitaryGroup (Fin M) ℂ,
      hfEnergy h V (rdm1 (slaterState 1 s)) ≤ hfEnergy h V (rdm1 (slaterState u s))) :
    ∀ K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ),
      deriv (fun t : ℝ => hfEnergy h V (rdm1 (slaterState (NormedSpace.exp ((t : ℂ) • K)) s)))
        0 = 0 := by
  intro K hK
  apply IsLocalMin.deriv_eq_zero
  refine Filter.Eventually.of_forall fun t => ?_
  have h0 : NormedSpace.exp (((0 : ℝ) : ℂ) • K) = 1 := by
    rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  show hfEnergy h V (rdm1 (slaterState (NormedSpace.exp (((0 : ℝ) : ℂ) • K)) s)) ≤
    hfEnergy h V (rdm1 (slaterState (NormedSpace.exp ((t : ℂ) • K)) s))
  rw [h0]
  exact hmin _ (exp_mem_unitaryGroup hK t)

/-- **CR-04.11 · Brillouin hypothesis of CR-04.8/.9 from the Hartree–Fock condition.** For a
Hermitian Hamiltonian and a determinant `Φ_g` stationary under all orbital rotations, `H` does not
couple `Φ_g` to any single substitution, for every choice of orbital energies `ε`. -/
theorem brillouin_of_hartreeFock (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N)
    (hHerm : (ham h V).IsHermitian)
    (hstat : ∀ K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ),
      deriv (fun t : ℝ =>
        hfEnergy h V (rdm1 (slaterState (NormedSpace.exp ((t : ℂ) • K)) g.val))) 0 = 0) :
    ∀ s, excitationRank g s = 1 → mpHamiltonian (detEnergy ε) (mpFluctuation h V ε) s g = 0 :=
  brillouin_singles h V ε g fun _ hi _ ha => fockMatrix_eq_zero h V hHerm hstat hi ha

/-- **CR-04.12 · Spin-orbital MP2 formula at a Hartree–Fock stationary determinant.** -/
theorem mp2_spinOrbital_of_hartreeFock (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N)
    (hHerm : (ham h V).IsHermitian)
    (hstat : ∀ K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ),
      deriv (fun t : ℝ =>
        hfEnergy h V (rdm1 (slaterState (NormedSpace.exp ((t : ℂ) • K)) g.val))) 0 = 0) :
    mp2Energy (detEnergy ε) (mpFluctuation h V ε) g =
      (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) :=
  mp2_spinOrbital_of_slaterCondon h V ε g fun _ hi _ ha => fockMatrix_eq_zero h V hHerm hstat hi ha

/-- **CR-04.13 · Møller–Plesset through second order for a Hartree–Fock stationary reference.**
For a Hermitian second-quantized Hamiltonian, an aufbau determinant that is stationary under all
orbital rotations, and any solution of the Rayleigh–Schrödinger equations for `F + W`:
`E⁽⁰⁾ = Σ_{i ∈ occ} ε_i`; `E⁽⁰⁾ + E⁽¹⁾` is the Hartree–Fock energy `⟨Φ_g|H|Φ_g⟩` in Slater–Condon
form; `E⁽²⁾` is the spin-orbital MP2 formula; and `E⁽²⁾ ≤ 0`. No matrix-element hypothesis remains. -/
theorem moller_plesset_of_hartreeFock (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N)
    (hHerm : (ham h V).IsHermitian)
    (haufbau : ∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a)
    (hstat : ∀ K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ),
      deriv (fun t : ℝ =>
        hfEnergy h V (rdm1 (slaterState (NormedSpace.exp ((t : ℂ) • K)) g.val))) 0 = 0)
    (ψ : ℕ → Determinant (Fin M) N → ℂ) (E : ℕ → ℂ)
    (hRS : RSEquations (detEnergy ε) (mpFluctuation h V ε) g ψ E) :
    E 0 = ((∑ i ∈ g.val, ε i : ℝ) : ℂ) ∧
      E 0 + E 1 = ∑ i ∈ g.val, h i i +
        2⁻¹ * ∑ i ∈ g.val, ∑ j ∈ g.val, (V (i, j) (i, j) - V (i, j) (j, i)) ∧
      E 2 = (((1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) : ℝ) : ℂ) ∧
      (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) ≤ 0 :=
  moller_plesset_of_slaterCondon h V ε g hHerm haufbau
    (fun _ hi _ ha => fockMatrix_eq_zero h V hHerm hstat hi ha) ψ E hRS

/-- **CR-04.14 · Møller–Plesset through second order for a Hartree–Fock minimum.** As CR-04.13,
with stationarity replaced by minimality of the Hartree–Fock energy of `Φ_g` among all rotated
determinants `U(u)|Φ_g⟩`. -/
theorem moller_plesset_of_hartreeFock_min (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N)
    (hHerm : (ham h V).IsHermitian)
    (haufbau : ∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a)
    (hmin : ∀ u ∈ unitaryGroup (Fin M) ℂ,
      hfEnergy h V (rdm1 (slaterState 1 g.val)) ≤ hfEnergy h V (rdm1 (slaterState u g.val)))
    (ψ : ℕ → Determinant (Fin M) N → ℂ) (E : ℕ → ℂ)
    (hRS : RSEquations (detEnergy ε) (mpFluctuation h V ε) g ψ E) :
    E 0 = ((∑ i ∈ g.val, ε i : ℝ) : ℂ) ∧
      E 0 + E 1 = ∑ i ∈ g.val, h i i +
        2⁻¹ * ∑ i ∈ g.val, ∑ j ∈ g.val, (V (i, j) (i, j) - V (i, j) (j, i)) ∧
      E 2 = (((1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) : ℝ) : ℂ) ∧
      (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) ≤ 0 :=
  moller_plesset_of_hartreeFock h V ε g hHerm haufbau
    (hartreeFock_stationary_of_isMin h V g.val hmin) ψ E hRS

end Coelestis.Correlation
