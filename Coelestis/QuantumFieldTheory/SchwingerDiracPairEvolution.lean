import Coelestis.QuantumFieldTheory.SchwingerDiracRelativePhases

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

private theorem schwinger_pairAnn_electron :
    schwingerPairAnn 0 = !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext m n
  fin_cases m <;> fin_cases n <;>
    simp only [schwingerPairAnn, Matrix.submatrix_apply, QM.ManyBody.ann_apply]
  all_goals
    first
    | rw [if_pos (by decide)]
      norm_num [QM.ManyBody.jwSign, QM.ManyBody.below, schwingerPairConfig,
        Finset.filter_singleton, Fin.lt_def, Matrix.cons_val_two, Matrix.cons_val_three]
    | rw [if_neg (by decide)]
      rfl

private theorem schwinger_pairAnn_positron :
    schwingerPairAnn 1 = !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0] := by
  ext m n
  fin_cases m <;> fin_cases n <;>
    simp only [schwingerPairAnn, Matrix.submatrix_apply, QM.ManyBody.ann_apply]
  all_goals
    first
    | rw [if_pos (by decide)]
      norm_num [QM.ManyBody.jwSign, QM.ManyBody.below, schwingerPairConfig,
        Finset.filter_singleton, Fin.lt_def, Matrix.cons_val_two, Matrix.cons_val_three]
    | rw [if_neg (by decide)]
      rfl

/-- The canonical quadratic Hamiltonian reproduces the swapped Dirac block
on the empty and doubly occupied states and annihilates the two odd states. -/
theorem schwinger_pair_hamiltonian_matrix (p M : ℝ) :
    schwingerPairHamiltonian p M =
      !![-(p : ℂ), 0, 0, (M : ℂ); 0, 0, 0, 0; 0, 0, 0, 0; (M : ℂ), 0, 0, (p : ℂ)] := by
  unfold schwingerPairHamiltonian
  dsimp only
  rw [schwinger_pairAnn_electron, schwinger_pairAnn_positron]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three, smul_eq_mul]

/-- The time propagator on all four pair occupations, with initial time s. -/
noncomputable def schwingerDiracPairPropagator (u v : ℝ → ℂ) (s t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  schwingerPairGate (v t) (u t) * (schwingerPairGate (v s) (u s))ᴴ

private theorem schwinger_pairGate_mul_star (α β : ℂ)
    (hNorm : Complex.normSq α + Complex.normSq β = 1) :
    schwingerPairGate α β * star (schwingerPairGate α β) = 1 := by
  have hsum : (Complex.normSq α : ℂ) + (Complex.normSq β : ℂ) = 1 := by
    exact_mod_cast hNorm
  have hα : α * star α = (Complex.normSq α : ℂ) := Complex.mul_conj α
  have hβ : β * star β = (Complex.normSq β : ℂ) := Complex.mul_conj β
  have hα' : star α * α = (Complex.normSq α : ℂ) := (mul_comm _ _).trans hα
  have hβ' : star β * β = (Complex.normSq β : ℂ) := (mul_comm _ _).trans hβ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schwingerPairGate, Matrix.mul_apply, Matrix.star_apply,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three] <;> try ring
  · simpa only [starRingEnd_apply, hα, hβ'] using hsum
  · simpa only [starRingEnd_apply, hβ, hα'] using
      (add_comm (Complex.normSq β : ℂ) (Complex.normSq α : ℂ)).trans hsum

open Coelestis.ExcitedStates

private theorem schwinger_phase_center (b k M : ℝ) (hb : 0 < b) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v) :
    IsLandauZenerSolution 1 (2 * b) M (fun t => u (t - k / b)) (fun t => v (t - k / b)) := by
  intro t
  obtain ⟨hu, hv⟩ := schwinger_centered_spinor_system b k M hb u v
    (fun t => (hMode t).1) (fun t => (hMode t).2) t
  constructor
  · refine hu.congr_deriv ?_
    push_cast
    ring
  · refine hv.congr_deriv ?_
    push_cast
    ring

private theorem schwinger_pair_evolution_norm (b k M s : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v) (t : ℝ) :
    Complex.normSq (u t) + Complex.normSq (v t) =
      Complex.normSq (u s) + Complex.normSq (v s) := by
  simpa only [add_sub_cancel_right, Complex.sq_norm] using
    landauZener_norm_conserved (schwinger_phase_center b k M hb u v hMode)
      (s + k / b) (t + k / b)

private theorem schwinger_pair_frame_deriv (b k M : ℝ) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v) (t : ℝ) (i j : Fin 4) :
    HasDerivAt (fun w => schwingerPairGate (v w) (u w) i j)
      (-Complex.I * (schwingerPairHamiltonian (k + b * t) M *
        schwingerPairGate (v t) (u t)) i j) t := by
  obtain ⟨hu, hv⟩ := hMode t
  rw [schwinger_pair_hamiltonian_matrix]
  fin_cases i <;> fin_cases j <;>
    simp [schwingerPairGate, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
  all_goals
    first
    | exact hasDerivAt_const t _
    | exact hu.congr_deriv (by push_cast; ring)
    | exact hv.congr_deriv (by push_cast; ring)
    | exact hu.star.neg.congr_deriv (by
        simp only [Complex.star_def, map_neg, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        ring)
    | exact hv.star.congr_deriv (by
        simp only [Complex.star_def, map_neg, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        ring)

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
  let F (t : ℝ) := schwingerPairGate (v t) (u t)
  have hF (t : ℝ) : F t ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    exact schwinger_pairGate_mul_star (v t) (u t)
      (by rw [add_comm, schwinger_pair_evolution_norm b k M s hb u v hMode t, hNorm])
  have hStar : (F s)ᴴ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (hF s)
  refine ⟨(hF s).2, fun t => ⟨Submonoid.mul_mem _ (hF t) hStar, ?_⟩⟩
  intro i j
  let H := schwingerPairHamiltonian (k + b * t) M
  change HasDerivAt (fun w => (F w * (F s)ᴴ) i j)
    (-Complex.I * (H * (F t * (F s)ᴴ)) i j) t
  rw [← Matrix.mul_assoc]
  change HasDerivAt (fun w => ∑ q : Fin 4, F w i q * (F s)ᴴ q j)
    (-Complex.I * ∑ q : Fin 4, (H * F t) i q * (F s)ᴴ q j) t
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro q _
  simpa only [mul_assoc] using
    (schwinger_pair_frame_deriv b k M u v hMode t i q).mul_const ((F s)ᴴ q j)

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
  let r := schwingerDiracReflectTime b k
  let α := schwingerDiracRelativeAlpha b k u v
  let β := schwingerDiracRelativeBeta b k u v
  let F (w : ℝ) := schwingerPairGate (v w) (u w)
  let G := schwingerPairGate (star (u (r t))) (star (v (r t)))
  have hNormAll (w : ℝ) : Complex.normSq (u w) + Complex.normSq (v w) = 1 :=
    (schwinger_pair_evolution_norm b k M (-k / b) hb u v hMode w).trans hNorm
  have hF : F s ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    exact schwinger_pairGate_mul_star (v s) (u s) (by rw [add_comm, hNormAll])
  have hG : G ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    exact schwinger_pairGate_mul_star _ _
      (by simpa only [Complex.star_def, Complex.normSq_conj] using hNormAll (r t))
  obtain ⟨hu, hv⟩ :=
    (schwinger_dirac_relative_scattering_amplitudes b k M hb u v hMode hNorm hIncoming).2.2.2.2.1 t
  simp only [Complex.star_def] at hu hv
  have hu' := congrArg star hu
  have hv' := congrArg star hv
  simp only [Complex.star_def, map_mul, map_add, map_sub, Complex.conj_conj] at hu' hv'
  have hChange : F t = G * schwingerPairGate α β := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, G, schwingerPairGate, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.cons_val_two, Matrix.cons_val_three]
    · linear_combination hv
    · linear_combination -hu'
    · linear_combination hu
    · linear_combination hv'
  have hs : (F s)ᴴ * F s = 1 := (Matrix.mem_unitaryGroup_iff'.mp hF)
  have ht : Gᴴ * G = 1 := (Matrix.mem_unitaryGroup_iff'.mp hG)
  change Gᴴ * (F t * (F s)ᴴ) * F s = schwingerPairGate α β
  rw [Matrix.mul_assoc Gᴴ, Matrix.mul_assoc (F t), hs, Matrix.mul_one, hChange,
    ← Matrix.mul_assoc, ht, Matrix.one_mul]

end Coelestis.QuantumFieldTheory
