import Mathlib

/-!
# MR-15 · Uniform large-band-gap power bound from a photon moment

An affine upper bound on the admissible voltage and an integrable
first energy moment of the incident photon spectrum bound output
power by a spectral tail independent of voltage. That tail tends
to zero as the band gap diverges. The hypotheses apply to other
nonnegative spectra as well. The affine open-circuit estimate for
the two-temperature Planck model and numerical optimization remain
separate.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.MaterialsResponse

theorem radiative_band_gap_power_tail (s : ℝ → ℝ) (a b g₀ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg₀ : 0 ≤ g₀)
    (hs : ∀ e, g₀ ≤ e → 0 ≤ s e)
    (hInt : IntegrableOn s (Ioi g₀))
    (hMom : IntegrableOn (fun e => (a + b * e) * s e) (Ioi g₀))
    (v d : ℝ → ℝ) (hv : ∀ g, g₀ ≤ g → 0 ≤ v g ∧ v g ≤ a + b * g)
    (hd : ∀ g, g₀ ≤ g → 0 ≤ d g)
    (hOut : ∀ g, g₀ ≤ g →
      0 ≤ v g * ((∫ e in Ioi g, s e) - d g * (Real.exp (v g) - 1))) :
    Tendsto (fun g => v g * ((∫ e in Ioi g, s e) - d g * (Real.exp (v g) - 1)))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_integral_Ioi_zero (μ := volume) (f := fun e => (a + b * e) * s e) tendsto_id) ?_ ?_
  · filter_upwards [eventually_ge_atTop g₀] with g hg using hOut g hg
  · filter_upwards [eventually_ge_atTop g₀] with g hg
    have hsInt := hInt.mono_set (Ioi_subset_Ioi hg)
    have hmInt := hMom.mono_set (Ioi_subset_Ioi hg)
    have hEmission : 0 ≤ d g * (Real.exp (v g) - 1) :=
      mul_nonneg (hd g hg) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hv g hg).1))
    calc
      _ ≤ v g * (∫ e in Ioi g, s e) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hEmission) (hv g hg).1
      _ = ∫ e in Ioi g, v g * s e := by rw [integral_const_mul]
      _ ≤ _ := by
        apply integral_mono_ae (hsInt.const_mul _) hmInt
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with e he
        exact mul_le_mul_of_nonneg_right
          ((hv g hg).2.trans (add_le_add_right
            (mul_le_mul_of_nonneg_left he.le hb) a)) (hs e (hg.trans he.le))

end Coelestis.MaterialsResponse
