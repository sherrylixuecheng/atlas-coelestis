import Coelestis.Astrophysics.RedshiftLightPropagation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for AC-30: redshift from the propagation of successive crests

* Static universe `a ≡ 1`, `c = 1`, `χ = 2`: the arrival time is `T s = s + 2` and the
  crest-interval ratio is `1` (no redshift).
* Milne model `a(t) = t` (Physlib `FLRW.milne` with `c = 1`): with comoving distance `χ = 1` the
  crest emitted at `s > 0` arrives at `T s = e s`, since `∫_s^{e s} dτ / τ = 1`. Both FLRW
  hypotheses hold together, and the crest-interval ratio at `tₑ = 1` tends to the known value
  `e = a(e) / a(1)`.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Filter Set Cosmology
open scoped Topology

/-- Static universe: hypotheses satisfied, known derivative `1`. -/
example : HasDerivAt (fun s : ℝ => s + 2) 1 0 := by
  have h : HasDerivAt (fun s : ℝ => s + 2) ((1 : ℝ) / 1) 0 :=
    radial_null_arrival_hasDerivAt (I := Set.univ) (a := fun _ => (1 : ℝ))
      (T := fun s : ℝ => s + 2) (c := 1) (χ := 2) (tₑ := 0) isOpen_univ Set.ordConnected_univ
      continuousOn_const (fun _ _ => one_pos) one_pos (Set.mem_univ _)
      (Filter.Eventually.of_forall fun s => ⟨Set.mem_univ _, by
        show (1 : ℝ) * ∫ _ in s..s + 2, (1 : ℝ) / 1 = 2
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring⟩)
  rwa [div_one] at h

private def unitLightSpeed : SpeedOfLight := ⟨1, one_pos⟩

/-- Milne model: crests emitted near `tₑ = 1` across comoving distance `1` arrive at `e s`; the
limiting crest-interval ratio is `1 + z = e`. -/
example :
    Tendsto (fun δ : ℝ => (Real.exp 1 * (1 + δ) - Real.exp 1 * 1) / δ) (𝓝[≠] 0)
      (𝓝 (Real.exp 1)) := by
  have hArrival : ∀ᶠ s in 𝓝 (1 : ℝ),
      (⟨Real.exp 1 * s⟩ : Time) ∈ (FLRW.milne unitLightSpeed).I ∧
        (FLRW.milne unitLightSpeed).comovingDistance unitLightSpeed ⟨s⟩ ⟨Real.exp 1 * s⟩ = 1 := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with s hs
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) < Real.exp 1 * s
      positivity
    · change (unitLightSpeed : ℝ) *
          ∫ τ in s..Real.exp 1 * s, 1 / ((unitLightSpeed : ℝ) * τ) = 1
      rw [show (unitLightSpeed : ℝ) = 1 from rfl]
      simp only [one_mul]
      rw [integral_one_div_of_pos hs (by positivity), mul_div_assoc, div_self hs.ne', mul_one,
        Real.log_exp]
  have h : Tendsto (fun δ : ℝ => (Real.exp 1 * (1 + δ) - Real.exp 1 * 1) / δ) (𝓝[≠] 0)
      (𝓝 (1 + (FLRW.milne unitLightSpeed).redshift ⟨Real.exp 1 * 1⟩ ⟨1⟩)) :=
    flrw_one_add_redshift_eq_crest_interval_ratio (FLRW.milne unitLightSpeed) unitLightSpeed
      (T := fun s : ℝ => Real.exp 1 * s) (tₑ := 1) (by change (0 : ℝ) < 1; exact one_pos)
      hArrival
  have hKnown : 1 + (FLRW.milne unitLightSpeed).redshift ⟨Real.exp 1 * 1⟩ ⟨1⟩ = Real.exp 1 := by
    rw [FLRW.one_add_redshift]
    change (unitLightSpeed : ℝ) * (Real.exp 1 * 1) / ((unitLightSpeed : ℝ) * 1) = Real.exp 1
    rw [show (unitLightSpeed : ℝ) = 1 from rfl]
    ring
  rwa [hKnown] at h

end Coelestis.Astrophysics
