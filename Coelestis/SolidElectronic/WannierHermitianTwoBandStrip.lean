import Coelestis.SolidElectronic.TwoBandGappedProjector
import Coelestis.SolidElectronic.WannierStripOverlap

/-!
# BS-10 · A uniform lower-band projector from a Hermitian two-band gap

The lower off-diagonal coefficient is obtained from the upper coefficient
by conjugating at reflected momentum. A nonzero real-axis discriminant
is equivalent to a nonzero centered Hamiltonian there. Compact
periodicity extends its positive real part to a uniform complex strip,
on which the explicit projector is holomorphic, periodic, idempotent
and has rank one as witnessed by its trace. The section of its image
and the extension to more than two bands are separate steps.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix ComplexConjugate

namespace Coelestis.SolidElectronic

/-- Schwarz reflection of the upper off-diagonal entry. -/
def wannierHermitianReflection (b : ℂ → ℂ) (z : ℂ) : ℂ := conj (b (conj z))

theorem wannier_hermitian_discriminant_re (a b : ℂ → ℂ) (x : ℝ)
    (ha : (a x).im = 0) :
    (a x ^ 2 + b x * wannierHermitianReflection b x).re =
      (a x).re ^ 2 + ‖b x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [wannierHermitianReflection, pow_two, Complex.mul_re, Complex.add_re, ha]
  <;> ring

theorem wannier_hermitian_two_band_strip (a b : ℂ → ℂ)
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hpa : Function.Periodic a (2 * Real.pi : ℂ))
    (hpb : Function.Periodic b (2 * Real.pi : ℂ))
    (hReal : ∀ x : ℝ, (a x).im = 0)
    (hGap : ∀ x : ℝ, a x ≠ 0 ∨ b x ≠ 0) :
    let c := wannierHermitianReflection b
    let P := fun z => twoBandLowerProjector (a z) (b z) (c z)
    Function.Periodic P (2 * Real.pi : ℂ) ∧
      ∃ d : ℝ, 0 < d ∧
        ∀ z : ℂ, |z.im| ≤ d →
          P z * P z = P z ∧ (P z).trace = 1 ∧
          twoBandCentered (a z) (b z) (c z) * P z =
            (-Complex.sqrt (a z ^ 2 + b z * c z)) • P z ∧
          (∀ i j, DifferentiableAt ℂ (fun w => P w i j) z) := by
  let c := wannierHermitianReflection b
  let Δ := fun z => a z ^ 2 + b z * c z
  have hc : Differentiable ℂ c := by
    intro z
    change DifferentiableAt ℂ (fun w : ℂ => conj (b (conj w))) z
    simpa only [Function.comp_def, Complex.conj_conj] using (hb (conj z)).conj_conj
  have hpc : Function.Periodic c (2 * Real.pi : ℂ) := by
    intro z
    have hcPeriod : conj (2 * Real.pi : ℂ) = (2 * Real.pi : ℂ) := by
      rw [map_mul, show conj (2 : ℂ) = 2 by exact map_ofNat (starRingEnd ℂ) 2,
        Complex.conj_ofReal]
    change conj (b (conj (z + (2 * Real.pi : ℂ)))) = conj (b (conj z))
    rw [map_add, hcPeriod, hpb]
  have hpΔ : Function.Periodic Δ ((2 * Real.pi : ℝ) : ℂ) := by
    intro z
    push_cast
    simp only [Δ, hpa z, hpb z, hpc z]
  have hpos (x : ℝ) : 0 < (Δ x).re := by
    change 0 < (a x ^ 2 + b x * wannierHermitianReflection b x).re
    rw [wannier_hermitian_discriminant_re a b x (hReal x)]
    rcases hGap x with h | h
    · have hre : (a x).re ≠ 0 := fun hz => h (Complex.ext (by simpa using hz) (by simp [hReal x]))
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hre) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
  obtain ⟨d, δ, hd, hδ, hstrip⟩ := wannier_overlap_uniform_strip Δ (2 * Real.pi)
    (by positivity) ((ha.continuous.pow 2).add (hb.continuous.mul hc.continuous)) hpΔ hpos
  refine ⟨?_, d, hd, fun z hz => ?_⟩
  · intro z
    change twoBandLowerProjector (a _) (b _) (c _) = twoBandLowerProjector (a z) (b z) (c z)
    rw [hpa z, hpb z, hpc z]
  · have hg : 0 < (Δ z).re := hδ.trans_le (hstrip z hz)
    obtain ⟨hh, ht, he⟩ := twoBand_lower_projector (a z) (b z) (c z) hg
    exact ⟨hh, ht, he, twoBand_lower_projector_differentiableAt a b c z (ha z) (hb z) (hc z) hg⟩

end Coelestis.SolidElectronic
