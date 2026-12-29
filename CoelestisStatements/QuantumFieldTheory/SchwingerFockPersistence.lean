import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.UnitaryGroup
import CoelestisStatements.QuantumFieldTheory.SchwingerDiracFourGridAssembly

/-!
# Finite independent fermion-pair vacuum persistence (QF-25)

Each channel has one electron and one positron mode, with occupation basis
ordered as empty, positron, electron, and both. A normalized pair of
complex amplitudes defines an even unitary on this four-state space.
The tensor matrix acts on the full finite occupation space, including
configurations with unpaired particles. Its vacuum matrix element gives the
no-pair probability. The two identical Dirac spin channels in each
longitudinal bin give the square of the one-channel factor.

The transition probability in a channel is matched to the asymptotic
four-spinor scattering weight. The independent-channel scattering model is
used here. A derivation of the phases and of the many-body scattering
operator from finite-time field dynamics, a physical joint continuum limit,
and the renormalized effective-action interpretation are separate.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace Coelestis.QuantumFieldTheory

/-- The one-channel pair rotation fixes the singly occupied states and
takes the empty state to `α |empty⟩ + β |both⟩`. -/
def schwingerPairGate (α β : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![α, 0, 0, -star β; 0, 1, 0, 0; 0, 0, 1, 0; β, 0, 0, star α]

/-- The independent pair gates on finite fermionic occupation coordinates.
A configuration assigns the occupations of both species in each channel. -/
noncomputable def schwingerFockGate {ι : Type*} [Fintype ι] (α β : ι → ℂ) :
    Matrix (ι → Fin 4) (ι → Fin 4) ℂ :=
  Matrix.of fun m n => ∏ i, schwingerPairGate (α i) (β i) (m i) (n i)

/-- The squared overlap of the outgoing state from the empty configuration
with that same configuration. -/
noncomputable def schwingerFockPersistence {ι : Type*} [Fintype ι] (α β : ι → ℂ) : ℝ :=
  Complex.normSq (schwingerFockGate α β (fun _ => 0) (fun _ => 0))

/-- Normalized channel amplitudes give a unitary on the full finite
occupation space. -/
theorem schwinger_fock_gate_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : ι → ℂ) (hNorm : ∀ i, Complex.normSq (α i) + Complex.normSq (β i) = 1) :
    schwingerFockGate α β ∈ Matrix.unitaryGroup (ι → Fin 4) ℂ := by
  sorry

/-- For normalized amplitudes the finite Fock vacuum probability is the
product of one minus the pair-transition probability in each channel. -/
theorem schwinger_fock_persistence_eq_prod {ι : Type*} [Fintype ι] (α β : ι → ℂ)
    (hNorm : ∀ i, Complex.normSq (α i) + Complex.normSq (β i) = 1) :
    schwingerFockPersistence α β = ∏ i, (1 - Complex.normSq (β i)) := by
  sorry

/-- The finite Fock overlap for both spin channels realizes the box product
with occupations fixed by the normalized four-spinor scattering modes. -/
theorem schwinger_dirac_four_fock_persistence
    (b m L px py : ℝ) (hb : 0 < b) (bins : Finset ℕ)
    (occupation : ℕ → ℝ → ℝ → ℝ)
    (hScattering : IsSchwingerDiracFourGridOccupation b m L occupation) :
    ∃ α β : ({k : ℕ // k ∈ bins} × Fin 2) → ℂ,
      (∀ i, Complex.normSq (β i) = occupation i.1.val px py) ∧
      schwingerFockGate α β ∈ Matrix.unitaryGroup (({k : ℕ // k ∈ bins} × Fin 2) → Fin 4) ℂ ∧
      schwingerFockPersistence α β = spinorVacuumProduct bins (fun _ => 2)
        (fun k => schwingerModeOccupation b m px py) := by
  sorry

end Coelestis.QuantumFieldTheory
