import QM.ManyBody.SCF.OptimalDamping

/-!
# MF-12 · A Roothaan two-cycle for a repulsive interaction

Four spin orbitals `0 = 1↑, 1 = 1↓, 2 = 2↑, 3 = 2↓`, two electrons, zero one-body matrix, and the
on-site repulsion `U > 0` between the two spin orbitals of one site. The interaction is diagonal,
nonnegative and exchange symmetric. The two projectors with a doubly occupied site exchange under
exact Roothaan steps: the Fock matrix of each is `U` on its own site and zero on the other.
Hence nonconvergence of the Roothaan iteration does not require an attractive interaction.

For a diagonal interaction with vanishing `V_{aa,aa}` and a diagonal density, only the direct
terms of the Fock matrix survive (`fockMat_diagonal`).

Catalogue: MF-12 (complements MF-12.2). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.MeanField

open Matrix Set Filter QM.ManyBody

open scoped Topology ComplexOrder

/-- The site carrying each of the four spin orbitals. -/
def spinOrbitalSite : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- On-site repulsion weights in the product basis. -/
noncomputable def onsiteWeight (U : ℝ) (p : Fin 4 × Fin 4) : ℂ :=
  if p.1 ≠ p.2 ∧ spinOrbitalSite p.1 = spinOrbitalSite p.2 then (U : ℂ) else 0

/-- The projector in which site `x` is doubly occupied. -/
def doublyOccupied (x : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (fun j => if spinOrbitalSite j = x then 1 else 0)

/-- Fock matrix of a diagonal density for a symmetric diagonal interaction without self terms. -/
theorem fockMat_diagonal {M : ℕ} (w : Fin M × Fin M → ℂ) (hSymm : ∀ i j, w (i, j) = w (j, i))
    (hSelf : ∀ i, w (i, i) = 0) (d : Fin M → ℂ) :
    fockMat 0 (Matrix.diagonal w) (Matrix.diagonal d) =
      Matrix.diagonal (fun a => ∑ i, w (i, a) * d i) := by
  sorry

/-- The Fock energy at a doubly occupied site is `U` times the population of that site. -/
theorem onsite_fockPairing (U : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℂ) :
    fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 0) Q =
        U * ((Q 0 0).re + (Q 1 1).re) ∧
      fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 1) Q =
        U * ((Q 2 2).re + (Q 3 3).re) := by
  sorry

/-- **Repulsive Roothaan two-cycle.** For every `U > 0` there is an alternating sequence of
admissible projectors, each an exact Roothaan step from the previous one with a strictly lower
Fock energy than staying put, that has no limit. -/
theorem roothaan_repulsive_two_cycle {U : ℝ} (hU : 0 < U) :
    ∃ D : ℕ → Matrix (Fin 4) (Fin 4) ℂ, D 0 ≠ D 1 ∧ (∀ k, D (k + 2) = D k) ∧
      (¬ ∃ A, Tendsto D atTop (𝓝 A)) ∧
      ∀ k, D k ∈ hfDensitySet 4 2 ∧ D k * D k = D k ∧
        IsMinOn (fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (D k))
          (hfDensitySet 4 2) (D (k + 1)) ∧
        fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (D k) (D (k + 1)) <
          fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (D k) (D k) := by
  sorry

end Coelestis.MeanField
