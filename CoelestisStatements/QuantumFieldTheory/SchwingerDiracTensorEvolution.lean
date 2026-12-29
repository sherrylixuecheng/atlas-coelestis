import CoelestisStatements.QuantumFieldTheory.SchwingerDiracPairEvolution

/-!
# Finite independent-channel Dirac Fock evolution (QF-25)

An arbitrary finite set of electron–positron pair channels evolves in a
constant longitudinal field. Each channel carries its own longitudinal
momentum and transverse mass. The canonical Hamiltonian is the sum of the
one-channel quadratic Hamiltonians acting on their respective factors.
These channel operators preserve fermion parity. On the product of the
four-state occupation bases the tensor product of the one-channel
propagators solves this sum Hamiltonian on the full finite space.

The same propagator between the incoming and outgoing tensor frames
has the exact complex Schwinger vacuum amplitude and persistence factors.
Cohen and McGady (arXiv:0807.1117, Secs. II–III) provide the independent
momentum and spin channels, their two-level equations, and the
vacuum-overlap interpretation. The field here has a constant sweep.
A joint large-volume and field-duration limit for switched fields and
the renormalized effective-action identity are separate.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators Matrix

namespace Coelestis.QuantumFieldTheory

/-- Matrix of a tensor product in the full finite occupation basis. -/
noncomputable def schwingerTensorMatrix {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin 4) (Fin 4) ℂ) : Matrix (ι → Fin 4) (ι → Fin 4) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

/-- Sum of the canonical pair Hamiltonians embedded on their own channels. -/
noncomputable def schwingerDiracTensorHamiltonian {ι : Type*}
    [Fintype ι] [DecidableEq ι] (p M : ι → ℝ) : Matrix (ι → Fin 4) (ι → Fin 4) ℂ :=
  ∑ i, schwingerTensorMatrix (Function.update (fun _ => 1) i (schwingerPairHamiltonian (p i) (M i)))

/-- The finite tensor propagator from time s to time t. -/
noncomputable def schwingerDiracTensorPropagator {ι : Type*}
    [Fintype ι] (u v : ι → ℝ → ℂ) (s t : ℝ) : Matrix (ι → Fin 4) (ι → Fin 4) ℂ :=
  schwingerTensorMatrix (fun i => schwingerDiracPairPropagator (u i) (v i) s t)

/-- The initial value, unitarity and Schrödinger equation on every
occupation of the full finite electron–positron system. -/
theorem schwinger_dirac_tensor_evolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b s : ℝ) (hb : 0 < b) (k M : ι → ℝ) (u v : ι → ℝ → ℂ)
    (hMode : ∀ i, IsSchwingerDiracMode b (k i) (M i) (u i) (v i))
    (hNorm : ∀ i, Complex.normSq (u i s) + Complex.normSq (v i s) = 1) :
    schwingerDiracTensorPropagator u v s s = 1 ∧
      ∀ t, schwingerDiracTensorPropagator u v s t ∈ Matrix.unitaryGroup (ι → Fin 4) ℂ ∧
        ∀ x y, HasDerivAt (fun w => schwingerDiracTensorPropagator u v s w x y)
          (-Complex.I * (schwingerDiracTensorHamiltonian (fun i => k i + b * t) M *
            schwingerDiracTensorPropagator u v s t) x y) t := by
  sorry

/-- Tensor propagator written in the reflected outgoing and incoming frames. -/
noncomputable def schwingerDiracFramedTensorTransfer {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (b : ℝ) (k : ι → ℝ) (u v : ι → ℝ → ℂ) (s t : ℝ) :
    Matrix (ι → Fin 4) (ι → Fin 4) ℂ :=
  let out := schwingerTensorMatrix (fun i => schwingerPairGate
    (star (u i (schwingerDiracReflectTime b (k i) t)))
    (star (v i (schwingerDiracReflectTime b (k i) t))))
  let incoming := schwingerTensorMatrix (fun i => schwingerPairGate (v i s) (u i s))
  outᴴ * schwingerDiracTensorPropagator u v s t * incoming

/-- Transport between the tensor scattering frames gives the actual tensor
gate and its complex and squared vacuum overlaps. -/
theorem schwinger_dirac_tensor_scattering {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b s t : ℝ) (hb : 0 < b) (k M : ι → ℝ) (u v : ι → ℝ → ℂ)
    (hMode : ∀ i, IsSchwingerDiracMode b (k i) (M i) (u i) (v i))
    (hNorm : ∀ i, Complex.normSq (u i (-k i / b)) + Complex.normSq (v i (-k i / b)) = 1)
    (hIncoming : ∀ i, Tendsto (v i) atBot (𝓝 0)) :
    let α := fun i => schwingerDiracRelativeAlpha b (k i) (u i) (v i)
    let β := fun i => schwingerDiracRelativeBeta b (k i) (u i) (v i)
    let S := schwingerDiracFramedTensorTransfer b k u v s t
    S = schwingerFockGate α β ∧
    S (fun _ => 0) (fun _ => 0) = ∏ i, α i ∧
    Complex.normSq (S (fun _ => 0) (fun _ => 0)) =
      ∏ i, (1 - Real.exp (-Real.pi * M i ^ 2 / b)) := by
  sorry

end Coelestis.QuantumFieldTheory
