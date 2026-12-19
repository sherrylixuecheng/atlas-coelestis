import QM.Finite.Bands.Bloch
import ForMathlib.Analysis.Matrix.HermitianCFC

/-!
# BS-11 · Electron density and occupied momentum volume on a finite periodic grid

At zero temperature a non-interacting fermionic Hamiltonian fills each one-particle state
with energy strictly below the chemical potential. Count this as the trace of its spectral
occupation projector. The normalized count equals the sum of occupied momentum fractions
across all bands, counting spin in the orbital index when present. The proof specializes the
translation-invariant trace decomposition from BS-01 and counts eigenvalues in each Bloch block.
States exactly at the chemical potential are excluded by the strict filling convention.
The continuum Fermi volume, partial occupation at the chemical potential and the interacting
Luttinger theorem are outside this model.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Matrix Finset QM.Finite

/-- One-particle occupation as a function of energy at zero temperature. -/
noncomputable def fermiStep (μ E : ℝ) : ℝ :=
  if E < μ then 1 else 0

variable {d L : ℕ} [NeZero L] {m : Type*} [Fintype m] [DecidableEq m]

private theorem trace_fermiStep {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    (cfc (fermiStep μ) A).trace.re =
      ((Finset.univ.filter fun j => hA.eigenvalues j < μ).card : ℝ) := by
  have hb (j : n) : A *ᵥ WithLp.ofLp (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : ℂ) • WithLp.ofLp (hA.eigenvectorBasis j) := by
    rw [hA.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [hA.trace_cfc hA.eigenvectorBasis (E := hA.eigenvalues) hb (fermiStep μ)]
  simp only [Complex.re_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (Complex.ofReal (fermiStep μ (hA.eigenvalues j))).re = _
  rw [Complex.ofReal_re]
  unfold fermiStep
  split_ifs <;> norm_num

/-- Electron count per periodic cell equals the occupied fraction of the k-grid summed over bands.
The eigenvalues at each momentum are taken in Mathlib's Hermitian eigenvalue enumeration. -/
theorem electronDensity_eq_occupiedGridFraction
    {H : Matrix ((Fin d → ZMod L) × m) ((Fin d → ZMod L) × m) ℂ}
    (hT : IsTranslationInvariant H) (hH : H.IsHermitian) (μ : ℝ) :
    (cfc (fermiStep μ) H).trace.re / (Fintype.card (Fin d → ZMod L) : ℝ) =
      ∑ j : m, ((Finset.univ.filter fun k : Fin d → ZMod L =>
        (blochBlock_isHermitian hT hH (kPoint k)).eigenvalues j < μ).card : ℝ) /
        (Fintype.card (Fin d → ZMod L) : ℝ) := by
  rw [trace_cfc_eq_sum_kGrid hT hH, Complex.re_sum, ← Finset.sum_div]
  congr 1
  simp only [trace_fermiStep (blochBlock_isHermitian hT hH _), Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_comm

end Coelestis.SolidElectronic
