import CoelestisStatements.QuantumFieldTheory.SchwingerDiracRelativePhases

/-!
# Finite-time Dirac evolution on a fermion-pair Fock space (QF-25)

Fix one spin and momentum channel in a constant longitudinal field.
Use the four occupations in the existing pair gate. After interpreting
a missing negative-energy fermion as a positron, the diagonal kinetic
operator is p times the sum of the electron and positron occupations
minus one. The constant sets the energy of both singly occupied states
to zero. The transverse mass couples the vacuum and the pair through
the corresponding two canonical creation or annihilation operators.

For a normalized solution of the Dirac block, its components and their
conjugates give a fundamental matrix of the four-state Schrödinger
equation. The propagator obtained by matching this matrix at the initial
time is unitary and solves the equation on all four occupations. In the
reflection-fixed asymptotic frames, its transfer matrix is the previously
derived complex pair gate. The Dirac mode and vacuum overlap are those
used in Cohen and McGady, arXiv:0807.1117, Secs. II–III. The field here
uses the constant sweep on the entire time axis.

The theorem concerns one finite pair channel. Growth of the mode set
together with the field duration and renormalization of the effective
action are outside its scope.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped BigOperators Topology Matrix

namespace Coelestis.QuantumFieldTheory

/-- The finite electron–positron Hamiltonian, with energy zero on the
two singly occupied states. -/
noncomputable def schwingerPairHamiltonian (p M : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a := schwingerPairAnn 0
  let d := schwingerPairAnn 1
  (p : ℂ) • (aᴴ * a + dᴴ * d - 1) + (M : ℂ) • (aᴴ * dᴴ + d * a)

/-- The canonical quadratic Hamiltonian reproduces the swapped Dirac block
on the empty and doubly occupied states and annihilates the two odd states. -/
theorem schwinger_pair_hamiltonian_matrix (p M : ℝ) :
    schwingerPairHamiltonian p M =
      !![-(p : ℂ), 0, 0, (M : ℂ); 0, 0, 0, 0; 0, 0, 0, 0; (M : ℂ), 0, 0, (p : ℂ)] := by
  sorry

/-- The time propagator on all four pair occupations, with initial time s. -/
noncomputable def schwingerDiracPairPropagator (u v : ℝ → ℂ) (s t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  schwingerPairGate (v t) (u t) * (schwingerPairGate (v s) (u s))ᴴ

/-- In the finite pair occupation representation the propagator has the
identity initial value, is unitary, and satisfies the canonical
time-dependent Schrödinger equation in every matrix entry. -/
theorem schwinger_pair_dirac_propagator (b k M s : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : Complex.normSq (u s) + Complex.normSq (v s) = 1) :
    schwingerDiracPairPropagator u v s s = 1 ∧
    ∀ t, schwingerDiracPairPropagator u v s t ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
      ∀ i j, HasDerivAt (fun w => schwingerDiracPairPropagator u v s w i j)
        (-Complex.I * (schwingerPairHamiltonian (k + b * t) M *
          schwingerDiracPairPropagator u v s t) i j) t := by
  sorry

/-- Transport from the incoming frame at s to the outgoing frame at t.
The out-frame columns use the conjugate of the reflected incoming mode. -/
noncomputable def schwingerDiracFramedPairTransfer
    (b k : ℝ) (u v : ℝ → ℂ) (s t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let r := schwingerDiracReflectTime b k
  let out := schwingerPairGate (star (u (r t))) (star (v (r t)))
  outᴴ * schwingerDiracPairPropagator u v s t * schwingerPairGate (v s) (u s)

/-- The two-endpoint Schrödinger propagator, expressed in the previously
fixed incoming and outgoing frames, has the exact complex Schwinger gate
as its transfer matrix for every initial and final time. -/
theorem schwinger_dirac_reflected_fock_transition (b k M : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : Complex.normSq (u (-k / b)) + Complex.normSq (v (-k / b)) = 1)
    (hIncoming : Tendsto v atBot (𝓝 0)) (s t : ℝ) :
    schwingerDiracFramedPairTransfer b k u v s t =
      schwingerPairGate (schwingerDiracRelativeAlpha b k u v)
        (schwingerDiracRelativeBeta b k u v) := by
  sorry

end Coelestis.QuantumFieldTheory
