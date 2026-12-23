import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Strain derivative on a periodic tight-binding ring (BS-19)

A ring with n+1 sites has a strain-dependent band bottom V and nonnegative
nearest-neighbour bond coefficient t. Its quadratic form sums the squared
neighbour differences with cyclic indexing. The constant state has zero
bond energy and gives the bottom of the normalized Rayleigh quotient for
every strain. Consequently the derivative per reference volume is V' divided
by that volume. This is a one-particle finite lattice with scalar strain;
interacting electrons and the continuum periodic Hamiltonian are separate.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- Squared lattice norm of amplitudes on the periodic ring. -/
noncomputable def ringNormSq {n : ℕ} (u : Fin (n + 1) → ℂ) : ℝ :=
  ∑ i, ‖u i‖^2

/-- Rayleigh quotient of an on-site energy and a periodic bond Laplacian. -/
noncomputable def periodicRingRayleigh {n : ℕ} (V t : ℝ) (u : Fin (n + 1) → ℂ) : ℝ :=
  (V * ringNormSq u + t * (∑ i, ‖u (i + 1) - u i‖^2)) / ringNormSq u

/-- The constant state attains the minimum for every nonnegative hopping coefficient. -/
theorem periodic_ring_ground_energy (n : ℕ) (V t : ℝ) (hT : 0 ≤ t) :
    IsLeast ((periodicRingRayleigh V t) '' {u : Fin (n + 1) → ℂ | 0 < ringNormSq u}) V := by
  have hNorm : ringNormSq (fun _ : Fin (n + 1) => (1 : ℂ)) = n + 1 := by
    simp [ringNormSq]
  have hPos : 0 < (n : ℝ) + 1 := by positivity
  constructor
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · simpa only [Set.mem_setOf_eq, hNorm] using hPos
    · simp [periodicRingRayleigh, hNorm, hPos.ne']
  · rintro _ ⟨u, hu, rfl⟩
    change 0 < ringNormSq u at hu
    apply (le_div_iff₀ hu).mpr
    exact le_add_of_nonneg_right (mul_nonneg hT (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- At a positive reference volume, the exact ground-energy branch has
the stress derivative given by the on-site term. -/
theorem periodic_ring_strain_stress (n : ℕ) (V t : ℝ → ℝ) (s dV volume : ℝ)
    (hT : ∀ ε, 0 ≤ t ε) (hV : HasDerivAt V dV s) (hVolume : 0 < volume) :
    let energy := fun ε : ℝ => sInf ((periodicRingRayleigh (V ε) (t ε)) ''
      {u : Fin (n + 1) → ℂ | 0 < ringNormSq u})
    HasDerivAt (fun ε => energy ε / volume) (dV / volume) s := by
  intro energy
  have hEnergy : energy = V :=
    funext fun ε => (periodic_ring_ground_energy n (V ε) (t ε) (hT ε)).csInf_eq
  rw [hEnergy]
  exact hV.div_const volume

end Coelestis.SolidElectronic
