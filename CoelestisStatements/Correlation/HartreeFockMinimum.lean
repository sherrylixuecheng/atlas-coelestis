import CoelestisStatements.Correlation.MollerPlessetRSSolution
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# CR-04 · Existence of a Hartree–Fock minimum among rotated determinants (statement)

**Theory.** Spin-orbital Hartree–Fock in a finite orbital basis: minimize the Hartree–Fock energy
of `U(u)|s⟩` over all unitary orbital rotations `u ∈ U(M)`. `U(M)` is compact and the energy is
continuous, so a minimizer `w` exists. In the rotated basis, with integrals `h' = wᴴ h w` and
`V' = (w ⊗ w)ᴴ V (w ⊗ w)`, the minimizing determinant is the reference `|s⟩`. There the hypotheses
`hmin` (CR-04.14/.16) and `hstat` (CR-04.11–.13/.15) hold, and `ham h' V'` is Hermitian when
`ham h V` is.

**Setting.** lean_dft's finite Fock space of `M` spin orbitals, `ham h V`, `slaterState u s`,
`rdm1` and `hfEnergy`; `w ⊗ₖ w` is Mathlib's Kronecker product on pair indices.

**Assumptions.** None for existence. Brillouin's theorem and the Møller–Plesset corollary assume
`hHerm` (`ham h V` Hermitian); the corollary also assumes the aufbau gap `haufbau` for the chosen
orbital energies `ε`.

**Version.** This is a separate statement in the rotated basis. The existing CR-04.10–.16 keep the
fixed basis unchanged.

**Not covered.** An aufbau gap at the minimizer; uniqueness of the minimizer; `ε` equal to the
Fock diagonal; convergence of the Møller–Plesset series, which fails in general.

Catalogue id: CR-04 (proposed CR-04.17 to CR-04.20).
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Matrix QM.ManyBody Coelestis.ManyBody Coelestis.QuantumFoundations
open scoped Kronecker

variable {M : ℕ}

/-- **Existence of a Hartree–Fock minimum.** For every occupation `s` some unitary `w` minimizes
the Hartree–Fock energy of `U(u)|s⟩` over all unitaries `u`. -/
theorem exists_hartreeFock_minimum (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (s : Finset (Fin M)) :
    ∃ w ∈ unitaryGroup (Fin M) ℂ, ∀ u ∈ unitaryGroup (Fin M) ℂ,
      hfEnergy h V (rdm1 (slaterState w s)) ≤ hfEnergy h V (rdm1 (slaterState u s)) := by
  sorry

/-- **A Hartree–Fock minimum exists, and the hypotheses `hmin`, `hstat` hold in its basis.** For
every Hamiltonian data `h`, `V` and occupation `s` there is a unitary `w` such that
1. `U(w)|s⟩` minimizes the Hartree–Fock energy among all `U(u)|s⟩`;
2. with the rotated integrals `h' = wᴴ h w`, `V' = (w⊗w)ᴴ V (w⊗w)`, the energy of `|s⟩` is the same
   minimum value;
3. `hmin` of CR-04.14 holds for `h'`, `V'` and `|s⟩`;
4. `hstat` of CR-04.11–.13 holds for `h'`, `V'` and `|s⟩`;
5. stationarity holds at `U(w)|s⟩` in the original basis, in lean_dft's form for general `u`. -/
theorem hartreeFock_min_rotated (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (s : Finset (Fin M)) :
    ∃ w ∈ unitaryGroup (Fin M) ℂ,
      (∀ u ∈ unitaryGroup (Fin M) ℂ,
        hfEnergy h V (rdm1 (slaterState w s)) ≤ hfEnergy h V (rdm1 (slaterState u s))) ∧
      hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (rdm1 (slaterState 1 s)) =
        hfEnergy h V (rdm1 (slaterState w s)) ∧
      (∀ u ∈ unitaryGroup (Fin M) ℂ,
        hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (rdm1 (slaterState 1 s)) ≤
          hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (rdm1 (slaterState u s))) ∧
      (∀ K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ),
        deriv (fun t : ℝ => hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w))
          (rdm1 (slaterState (NormedSpace.exp ((t : ℂ) • K)) s))) 0 = 0) ∧
      (∀ K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ),
        deriv (fun t : ℝ =>
          hfEnergy h V (rdm1 (slaterState (w * NormedSpace.exp ((t : ℂ) • K)) s))) 0 = 0) := by
  sorry

/-- **Brillouin's theorem at a Hartree–Fock minimum, in the original basis.** For a Hermitian
Hamiltonian, there is a minimizing unitary `w` such that `H` does not couple `U(w)|s⟩` to any
single substitution `U(w)|s \ {i} ∪ {a}⟩`. -/
theorem brillouin_of_hartreeFock_minimum (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (hHerm : (ham h V).IsHermitian)
    (s : Finset (Fin M)) :
    ∃ w ∈ unitaryGroup (Fin M) ℂ,
      (∀ u ∈ unitaryGroup (Fin M) ℂ,
        hfEnergy h V (rdm1 (slaterState w s)) ≤ hfEnergy h V (rdm1 (slaterState u s))) ∧
      ∀ i ∈ s, ∀ a ∉ s,
        inner ℂ (slaterState w (insert a (s.erase i))) (toFockCLM (ham h V) (slaterState w s)) =
          0 := by
  sorry

/-- **Møller–Plesset through second order at a Hartree–Fock minimum, in its rotated basis.** For a
Hermitian Hamiltonian and any occupation `g` there is a minimizing unitary `w` such that, for every
choice of orbital energies `ε` with the aufbau gap, CR-04.16 holds for the rotated integrals
`h' = wᴴ h w`, `V' = (w⊗w)ᴴ V (w⊗w)` and the reference `|g⟩`, with no Hartree–Fock hypothesis. -/
theorem moller_plesset_of_hartreeFock_minimum {N : ℕ} (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (hHerm : (ham h V).IsHermitian)
    (g : Determinant (Fin M) N) :
    ∃ w ∈ unitaryGroup (Fin M) ℂ,
      (∀ u ∈ unitaryGroup (Fin M) ℂ,
        hfEnergy h V (rdm1 (slaterState w g.val)) ≤ hfEnergy h V (rdm1 (slaterState u g.val))) ∧
      ∀ ε : Fin M → ℝ, (∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a) →
        rsEnergy (detEnergy ε) (mpFluctuation (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) ε) g 0 =
            ((∑ i ∈ g.val, ε i : ℝ) : ℂ) ∧
          rsEnergy (detEnergy ε) (mpFluctuation (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) ε) g 0 +
              rsEnergy (detEnergy ε)
                (mpFluctuation (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) ε) g 1 =
            ∑ i ∈ g.val, (wᴴ * h * w) i i + 2⁻¹ * ∑ i ∈ g.val, ∑ j ∈ g.val,
              (((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (i, j) (i, j) -
                ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (i, j) (j, i)) ∧
          rsEnergy (detEnergy ε) (mpFluctuation (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) ε) g 2 =
            (((1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
              Complex.normSq (antisymmetrizedIntegral ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) i j a b) /
                (ε i + ε j - ε a - ε b) : ℝ) : ℂ) ∧
          (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
            Complex.normSq (antisymmetrizedIntegral ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) i j a b) /
              (ε i + ε j - ε a - ε b) ≤ 0 := by
  sorry

end Coelestis.Correlation
