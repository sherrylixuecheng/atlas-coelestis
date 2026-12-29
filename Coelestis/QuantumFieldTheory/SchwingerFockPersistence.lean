import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.UnitaryGroup
import Coelestis.QuantumFieldTheory.SchwingerDiracFourGridAssembly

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

/-- Normalized channel amplitudes give a unitary on the full finite
occupation space. -/
theorem schwinger_fock_gate_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : ι → ℂ) (hNorm : ∀ i, Complex.normSq (α i) + Complex.normSq (β i) = 1) :
    schwingerFockGate α β ∈ Matrix.unitaryGroup (ι → Fin 4) ℂ := by
  classical
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext m n
  let coeff (i : ι) (k : Fin 4) : ℂ :=
    schwingerPairGate (α i) (β i) (m i) k *
      star (schwingerPairGate (α i) (β i) (n i) k)
  have hEntry (i : ι) :
      (∑ k : Fin 4, coeff i k) =
        (1 : Matrix (Fin 4) (Fin 4) ℂ) (m i) (n i) := by
    simpa only [coeff, Matrix.mul_apply, Matrix.star_apply] using
      congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A (m i) (n i))
        (schwinger_pairGate_mul_star (α i) (β i) (hNorm i))
  calc
    (schwingerFockGate α β * star (schwingerFockGate α β)) m n =
        ∑ x : ι → Fin 4, ∏ i, coeff i (x i) := by
      simp only [coeff, Matrix.mul_apply, Matrix.star_apply, schwingerFockGate,
        Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ k : Fin 4, coeff i k := (Fintype.prod_sum coeff).symm
    _ = (1 : Matrix (ι → Fin 4) (ι → Fin 4) ℂ) m n := by
      simp only [hEntry, Matrix.one_apply, Fintype.prod_boole, funext_iff]

/-- For normalized amplitudes the finite Fock vacuum probability is the
product of one minus the pair-transition probability in each channel. -/
theorem schwinger_fock_persistence_eq_prod {ι : Type*} [Fintype ι] (α β : ι → ℂ)
    (hNorm : ∀ i, Complex.normSq (α i) + Complex.normSq (β i) = 1) :
    schwingerFockPersistence α β = ∏ i, (1 - Complex.normSq (β i)) := by
  have hAmplitude :
      schwingerFockGate α β (fun _ => 0) (fun _ => 0) = ∏ i, α i := rfl
  rw [schwingerFockPersistence, hAmplitude, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  linarith [hNorm i]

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
  let p := schwingerModeOccupation b m px py
  have hOccupation (k : ℕ) : occupation k px py = p := by
    obtain ⟨ψ, hMode, hNorm, hIncoming, hOutgoing⟩ := hScattering k px py
    exact tendsto_nhds_unique hOutgoing
      (schwinger_dirac_four_scattering_occupation b (2 * Real.pi * (k : ℝ) / L)
        m px py hb ψ hMode hNorm hIncoming)
  have hp : 0 ≤ p := Real.exp_nonneg _
  have hpOne : p ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
        (by positivity)) hb.le
  let α : ({k : ℕ // k ∈ bins} × Fin 2) → ℂ := fun _ => (Real.sqrt (1 - p) : ℝ)
  let β : ({k : ℕ // k ∈ bins} × Fin 2) → ℂ := fun _ => (Real.sqrt p : ℝ)
  have hα (i : {k : ℕ // k ∈ bins} × Fin 2) : Complex.normSq (α i) = 1 - p := by
    exact (Complex.normSq_ofReal _).trans (Real.mul_self_sqrt (sub_nonneg.mpr hpOne))
  have hβ (i : {k : ℕ // k ∈ bins} × Fin 2) : Complex.normSq (β i) = p := by
    exact (Complex.normSq_ofReal _).trans (Real.mul_self_sqrt hp)
  have hNorm (i : {k : ℕ // k ∈ bins} × Fin 2) :
      Complex.normSq (α i) + Complex.normSq (β i) = 1 := by
    rw [hα i, hβ i, sub_add_cancel]
  refine ⟨α, β, fun i => (hβ i).trans (hOccupation i.1.val).symm,
    schwinger_fock_gate_unitary α β hNorm, ?_⟩
  rw [schwinger_fock_persistence_eq_prod α β hNorm]
  calc
    (∏ i : {k : ℕ // k ∈ bins} × Fin 2, (1 - Complex.normSq (β i))) =
        ∏ _i : {k : ℕ // k ∈ bins} × Fin 2, (1 - p) := by
      exact Finset.prod_congr rfl (fun i _ => congrArg (fun x : ℝ => 1 - x) (hβ i))
    _ = spinorVacuumProduct bins (fun _ => 2) (fun _ => schwingerModeOccupation b m px py) := by
      simp only [Fintype.prod_prod_type, Fin.prod_univ_two, ← pow_two, spinorVacuumProduct]
      exact Finset.prod_coe_sort bins (fun _ => (1 - p) ^ 2)

end Coelestis.QuantumFieldTheory
