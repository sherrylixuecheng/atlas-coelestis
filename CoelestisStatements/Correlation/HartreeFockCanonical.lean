import CoelestisStatements.Correlation.HartreeFockMinimum
import QM.ManyBody.HartreeFockAufbau
import Mathlib.Analysis.Matrix.Spectrum

/-!
# CR-04 · Canonical orbitals at a finite Hartree–Fock minimum

For Hermitian one- and two-body integrals, a minimizing reference admits canonical orbitals with
real Fock eigenvalues. The occupied and virtual blocks diagonalize independently, preserving the
reference density and its minimizing energy. If these eigenvalues have a strict occupied–virtual
gap, the second-order Rayleigh–Schrödinger coefficient is the spin-orbital MP2 sum.

Proof sketch: Brillouin stationarity eliminates the cross blocks. The Hermitian matrix spectral
theorem supplies the two unitary changes of basis. The Fock matrix is covariant under a simultaneous
rotation of its integrals and density because it is the coefficient of the linear term of the
Hartree–Fock functional. CR-04.16 then gives the energy coefficient in the canonical basis.

The gap is an explicit condition. Zero one- and two-body integrals give a flat Fock spectrum.

Catalogue: CR-04.21–.23.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Matrix QM.ManyBody Coelestis.ManyBody Coelestis.QuantumFoundations
open scoped Kronecker

variable {M N : ℕ}

/-- A finite Hartree–Fock minimizer has an orthonormal orbital basis with the same occupied
density and a diagonal Fock matrix. -/
theorem exists_canonical_hartreeFock_minimum (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hh : h.IsHermitian) (hV : V.IsHermitian) (s : Finset (Fin M)) :
    ∃ w ∈ unitaryGroup (Fin M) ℂ, ∃ ε : Fin M → ℝ,
      (∀ u ∈ unitaryGroup (Fin M) ℂ,
        hfEnergy h V (rdm1 (slaterState w s)) ≤ hfEnergy h V (rdm1 (slaterState u s))) ∧
      fockMatrix (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) s =
        diagonal (fun i => (ε i : ℂ)) := by
  sorry

/-- For an arbitrary canonical Hartree–Fock reference with strictly separated occupied and virtual
Fock eigenvalues, the recursive coefficients recover the reference energy through first order and
the nonpositive spin-orbital MP2 sum at second order. -/
theorem moller_plesset_of_canonical_hartreeFock (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hh : h.IsHermitian) (hV : V.IsHermitian) (g : Determinant (Fin M) N) (ε : Fin M → ℝ)
    (hcanon : fockMatrix h V g.val = diagonal (fun i => (ε i : ℂ)))
    (hgap : ∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a) :
    let E := rsEnergy (detEnergy ε) (mpFluctuation h V ε) g
    let E₂ := (1 / 4 : ℝ) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
      Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b)
    E 0 = ((∑ i ∈ g.val, ε i : ℝ) : ℂ) ∧
      E 0 + E 1 = ∑ i ∈ g.val, h i i +
        2⁻¹ * ∑ i ∈ g.val, ∑ j ∈ g.val, (V (i, j) (i, j) - V (i, j) (j, i)) ∧
      E 2 = (E₂ : ℂ) ∧ E₂ ≤ 0 := by
  sorry

/-- With both occupied and virtual orbitals, zero integrals give no strict canonical Fock gap. -/
theorem zero_integrals_no_canonical_gap (s : Finset (Fin M))
    (i a : Fin M) (hi : i ∈ s) (ha : a ∉ s) (ε : Fin M → ℝ)
    (hcanon : fockMatrix 0 0 s = diagonal (fun p => (ε p : ℂ))) :
    ¬ (∀ j ∈ s, ∀ b ∉ s, ε j < ε b) := by
  sorry

end Coelestis.Correlation
