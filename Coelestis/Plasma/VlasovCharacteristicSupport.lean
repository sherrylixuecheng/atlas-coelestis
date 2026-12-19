import Mathlib

/-!
# PL-15 · Characteristic support and velocity moments under a bounded force

A differentiable Vlasov velocity characteristic on [0,t] whose acceleration
has norm at most M moves at most Mt in velocity space. If the initial measure
is supported in the velocity ball of radius R, every transported velocity
moment is bounded by the initial mass times (R+Mt)^m. The integral is written
on the initial labels, allowing arbitrary nonnegative finite measures.
Existence of the self-consistent flow and a usable bound on its field are
outside this conditional estimate.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set
/-- Integrate the acceleration envelope directly along a characteristic. -/
theorem vlasov_velocity_displacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v a : ℝ → E) (M t : ℝ) (ht : 0 ≤ t)
    (hv : ∀ s ∈ Icc 0 t, HasDerivAt v (a s) s)
    (ha : ∀ s ∈ Ico 0 t, ‖a s‖ ≤ M) :
    ‖v t - v 0‖ ≤ M * t := by
  simpa using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hv s hs).hasDerivWithinAt) ha t (right_mem_Icc.mpr ht)

/-- Propagate moments of the characteristic velocity under an initial support bound. -/
theorem vlasov_characteristic_moment_bound {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Z) [IsFiniteMeasure μ] (v a : Z → ℝ → E) (M R t : ℝ) (m : ℕ)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hv : ∀ z s, s ∈ Icc 0 t → HasDerivAt (v z) (a z s) s)
    (ha : ∀ z s, s ∈ Ico 0 t → ‖a z s‖ ≤ M)
    (hSupport : ∀ᵐ z ∂μ, ‖v z 0‖ ≤ R)
    (hMoment : Integrable (fun z => ‖v z t‖ ^ m) μ) :
    (∫ z, ‖v z t‖ ^ m ∂μ) ≤ μ.real univ * (R + M * t) ^ m := by
  have hPoint : (fun z => ‖v z t‖ ^ m) ≤ᵐ[μ] fun _ => (R + M * t) ^ m := by
    filter_upwards [hSupport] with z hz
    have h := vlasov_velocity_displacement (v z) (a z) M t ht (hv z) (ha z)
    have hvBound : ‖v z t‖ ≤ R + M * t := by
      calc
        ‖v z t‖ = ‖v z t - v z 0 + v z 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖v z t - v z 0‖ + ‖v z 0‖ := norm_add_le _ _
        _ ≤ R + M * t := by linarith
    exact pow_le_pow_left₀ (norm_nonneg _) hvBound m
  simpa [integral_const, smul_eq_mul] using
    (integral_mono_ae hMoment (integrable_const ((R + M * t) ^ m)) hPoint)

end Coelestis.Plasma
