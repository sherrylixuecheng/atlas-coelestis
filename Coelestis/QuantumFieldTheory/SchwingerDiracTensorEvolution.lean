import Coelestis.QuantumFieldTheory.SchwingerDiracPairEvolution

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

private theorem schwinger_tensor_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    schwingerTensorMatrix (ι := ι) (fun _ => 1) = 1 := by
  ext x y
  simp only [schwingerTensorMatrix, Matrix.of_apply, Matrix.one_apply,
    Fintype.prod_boole, funext_iff]

private theorem schwinger_tensor_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → Matrix (Fin 4) (Fin 4) ℂ) :
    schwingerTensorMatrix A * schwingerTensorMatrix B =
      schwingerTensorMatrix (fun i => A i * B i) := by
  ext x y
  let f (i : ι) (j : Fin 4) := A i (x i) j * B i j (y i)
  calc
    (schwingerTensorMatrix A * schwingerTensorMatrix B) x y =
        ∑ z : ι → Fin 4, ∏ i, f i (z i) := by
      simp only [schwingerTensorMatrix, Matrix.of_apply, Matrix.mul_apply,
        ← Finset.prod_mul_distrib, f]
    _ = ∏ i, ∑ j, f i j := (Fintype.prod_sum f).symm
    _ = schwingerTensorMatrix (fun i => A i * B i) x y := by
      simp only [schwingerTensorMatrix, Matrix.of_apply, Matrix.mul_apply, f]

private theorem schwinger_tensor_star {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin 4) (Fin 4) ℂ) :
    (schwingerTensorMatrix A)ᴴ = schwingerTensorMatrix (fun i => (A i)ᴴ) := by
  ext x y
  simp only [schwingerTensorMatrix, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]

private theorem schwinger_tensor_local_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (H : Matrix (Fin 4) (Fin 4) ℂ) (A : ι → Matrix (Fin 4) (Fin 4) ℂ)
    (x y : ι → Fin 4) :
    (schwingerTensorMatrix (Function.update (fun _ => 1) i H) * schwingerTensorMatrix A) x y =
      (H * A i) (x i) (y i) * ∏ j ∈ Finset.univ.erase i, A j (x j) (y j) := by
  rw [schwinger_tensor_mul]
  change (∏ j, (Function.update (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℂ)) i H j * A j) (x j) (y j)) = _
  calc
    _ = ∏ j, Function.update (fun j => A j (x j) (y j)) i ((H * A i) (x i) (y i)) j := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp
      · simp [Function.update_of_ne hj, hj, Matrix.one_mul]
    _ = _ := by rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]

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
  let A (w : ℝ) (i : ι) := schwingerDiracPairPropagator (u i) (v i) s w
  have hSingle (i : ι) := schwinger_pair_dirac_propagator b (k i) (M i) s hb
    (u i) (v i) (hMode i) (hNorm i)
  constructor
  · change schwingerTensorMatrix (A s) = 1
    have hA : A s = fun _ => 1 := funext fun i => (hSingle i).1
    rw [hA, schwinger_tensor_one]
  intro t
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    change schwingerTensorMatrix (A t) * (schwingerTensorMatrix (A t))ᴴ = 1
    rw [schwinger_tensor_star, schwinger_tensor_mul]
    have hA : (fun i => A t i * (A t i)ᴴ) = fun _ => 1 :=
      funext fun i => Matrix.mem_unitaryGroup_iff.mp ((hSingle i).2 t).1
    rw [hA, schwinger_tensor_one]
  intro x y
  let H (i : ι) := schwingerPairHamiltonian (k i + b * t) (M i)
  have hDerivative := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => ((hSingle i).2 t).2 (x i) (y i))
  change HasDerivAt (fun w => ∏ i, A w i (x i) (y i)) _ t
  apply hDerivative.congr_deriv
  have hSum :
      (schwingerDiracTensorHamiltonian (fun i => k i + b * t) M *
        schwingerDiracTensorPropagator u v s t) x y =
        ∑ i, (H i * A t i) (x i) (y i) *
          ∏ j ∈ Finset.univ.erase i, A t j (x j) (y j) := by
    unfold schwingerDiracTensorHamiltonian
    rw [Finset.sum_mul]
    simp only [Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => schwinger_tensor_local_mul i (H i) (A t) x y
  rw [hSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (∏ j ∈ Finset.univ.erase i, A t j (x j) (y j)) *
    (-Complex.I * (H i * A t i) (x i) (y i)) = _
  ring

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
  dsimp only
  have hTransfer : schwingerDiracFramedTensorTransfer b k u v s t =
      schwingerFockGate
        (fun i => schwingerDiracRelativeAlpha b (k i) (u i) (v i))
        (fun i => schwingerDiracRelativeBeta b (k i) (u i) (v i)) := by
    unfold schwingerDiracFramedTensorTransfer schwingerDiracTensorPropagator
    dsimp only
    rw [schwinger_tensor_star, schwinger_tensor_mul, schwinger_tensor_mul]
    unfold schwingerFockGate
    change schwingerTensorMatrix (fun i => schwingerDiracFramedPairTransfer b (k i) (u i) (v i) s t) = _
    apply congrArg schwingerTensorMatrix
    funext i
    exact schwinger_dirac_reflected_fock_transition b (k i) (M i) hb
      (u i) (v i) (hMode i) (hNorm i) (hIncoming i) s t
  refine ⟨hTransfer, ?_, ?_⟩
  · rw [hTransfer]
    rfl
  · rw [hTransfer]
    exact (schwinger_dirac_scattering_fock_amplitude b hb k M u v hMode hNorm hIncoming).2.2.2

end Coelestis.QuantumFieldTheory
