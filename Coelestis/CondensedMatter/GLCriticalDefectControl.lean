import Coelestis.CondensedMatter.GLSurfaceEnergySign
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Whole-line L² control of critical Ginzburg–Landau defects (CD-106)

In the smooth planar interface class used by `glInterfaceEnergies`, the
critical Gibbs energy equals the sum of the squared whole-line L² norms of
the two first-order Bogomolny defects. The interval square identity and the
vanishing endpoint correction imply global integrability of the squares,
which is not an input. Since the critical infimum is zero, both defects
converge strongly to zero in L² along every minimizing sequence.

The estimates concern the two defects and do not assert convergence or
compactness of the profiles.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Coelestis.CondensedMatter

/-- The magnetic first-order defect in the critical planar convention. -/
noncomputable def glCriticalMagneticDefect (f dA : ℝ → ℝ) (x : ℝ) : ℝ :=
  dA x - (1 - f x ^ 2) / Real.sqrt 2

/-- The order-parameter first-order defect in the critical planar convention. -/
noncomputable def glCriticalGradientDefect (f df A : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * df x + A x * f x

/-- The witnesses defining an admissible critical whole-line interface energy,
with the actual profile and its derivatives retained. -/
structure GLCriticalInterfaceWithEnergy (f df A dA : ℝ → ℝ) (E : ℝ) : Prop where
  field_deriv : ∀ x, HasDerivAt f (df x) x
  potential_deriv : ∀ x, HasDerivAt A (dA x) x
  field_deriv_continuous : Continuous df
  potential_deriv_continuous : Continuous dA
  field_left : Tendsto f atBot (𝓝 1)
  field_right : Tendsto f atTop (𝓝 0)
  potential_left : Tendsto A atBot (𝓝 0)
  magnetic_left : Tendsto dA atBot (𝓝 0)
  magnetic_right : Tendsto dA atTop (𝓝 (1 / Real.sqrt 2))
  correction_left : Tendsto (fun x => A x * f x ^ 2) atBot (𝓝 0)
  correction_right : Tendsto (fun x => A x * f x ^ 2) atTop (𝓝 0)
  energy_limit : Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ),
    glPlanarDensity (1 / Real.sqrt 2) (f x) (df x) (A x) (dA x)) atTop (𝓝 E)

private theorem gl_lpNorm_sq (g : ℝ → ℝ) (hg : MemLp g 2 volume) :
    lpNorm g 2 volume ^ 2 = ∫ x, g x ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← one_div]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (g x))]

/-- Both defects are square-integrable and their squared L² norms sum to the
critical whole-line energy. -/
theorem gl_critical_interface_defect_energy
    (f df A dA : ℝ → ℝ) (E : ℝ) (h : GLCriticalInterfaceWithEnergy f df A dA E) :
    MemLp (glCriticalMagneticDefect f dA) 2 volume ∧
    MemLp (glCriticalGradientDefect f df A) 2 volume ∧
    lpNorm (glCriticalMagneticDefect f dA) 2 volume ^ 2 +
      lpNorm (glCriticalGradientDefect f df A) 2 volume ^ 2 = E := by
  let B := glCriticalMagneticDefect f dA
  let G := glCriticalGradientDefect f df A
  let Q (x : ℝ) := B x ^ 2 + G x ^ 2
  have hQ (x : ℝ) : 0 ≤ Q x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h.field_deriv x).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun x => (h.potential_deriv x).continuousAt
  have hdf := h.field_deriv_continuous
  have hdA := h.potential_deriv_continuous
  have hBc : Continuous B := by unfold B glCriticalMagneticDefect; fun_prop
  have hGc : Continuous G := by unfold G glCriticalGradientDefect; fun_prop
  have hQc : Continuous Q := (hBc.pow 2).add (hGc.pow 2)
  have hCritical : (((1 / Real.sqrt 2 : ℝ) ^ 2)⁻¹ - 2) = 0 := by
    norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hNeg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hNat
  have hEdge := ((h.correction_right.comp hNat).sub (h.correction_left.comp hNeg)).const_mul
    (Real.sqrt 2)
  have hSquares : Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ), Q x) atTop (𝓝 E) := by
    have hSum := h.energy_limit.add hEdge
    rw [sub_zero, mul_zero, add_zero] at hSum
    refine hSum.congr (fun n => ?_)
    simpa only [hCritical, zero_mul, add_zero, Function.comp_apply, Q, B, G, glCriticalMagneticDefect,
      glCriticalGradientDefect] using
      glPlanar_integrated_bogomolny (1 / Real.sqrt 2) (-(n : ℝ)) (n : ℝ) f df A dA
        h.field_deriv h.potential_deriv hdf hdA
  have hCover : AECover volume atTop (fun n : ℕ => Ioc (-(n : ℝ)) (n : ℝ)) :=
    aecover_Ioc hNeg hNat
  have hLocal (n : ℕ) : IntegrableOn Q (Ioc (-(n : ℝ)) (n : ℝ)) :=
    (hQc.intervalIntegrable _ _).1
  have hSetLimit : Tendsto (fun n : ℕ => ∫ x in Ioc (-(n : ℝ)) (n : ℝ), Q x) atTop (𝓝 E) := by
    refine hSquares.congr (fun n => ?_)
    exact intervalIntegral.integral_of_le (neg_le_self (Nat.cast_nonneg n : 0 ≤ (n : ℝ)))
  have hQInt : Integrable Q :=
    hCover.integrable_of_integral_tendsto_of_nonneg_ae E hLocal (ae_of_all _ hQ) hSetLimit
  have hBInt : Integrable (fun x => B x ^ 2) :=
    hQInt.mono' (hBc.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg (G x)))
  have hGInt : Integrable (fun x => G x ^ 2) :=
    hQInt.mono' (hGc.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_left (sq_nonneg (B x)))
  have hBp : MemLp B 2 volume := (memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).mpr hBInt
  have hGp : MemLp G 2 volume := (memLp_two_iff_integrable_sq hGc.aestronglyMeasurable).mpr hGInt
  refine ⟨hBp, hGp, ?_⟩
  change lpNorm B 2 volume ^ 2 + lpNorm G 2 volume ^ 2 = E
  rw [gl_lpNorm_sq B hBp, gl_lpNorm_sq G hGp, ← integral_add hBInt hGInt]
  exact hCover.integral_eq_of_tendsto E hQInt hSetLimit

/-- Actual profiles along a minimizing sequence have first-order defects
converging strongly to zero in whole-line L². -/
theorem gl_critical_minimizing_sequence_defects_tendsto_zero
    (f df A dA : ℕ → ℝ → ℝ) (E : ℕ → ℝ)
    (hProfiles : ∀ n, GLCriticalInterfaceWithEnergy (f n) (df n) (A n) (dA n) (E n))
    (hMin : Tendsto E atTop (𝓝 (sInf (glInterfaceEnergies (1 / Real.sqrt 2))))) :
    Tendsto (fun n => lpNorm (glCriticalMagneticDefect (f n) (dA n)) 2 volume) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (glCriticalGradientDefect (f n) (df n) (A n)) 2 volume) atTop (𝓝 0) := by
  rw [gl_surface_energy_critical_zero] at hMin
  have hSqrt : Tendsto (fun n => Real.sqrt (E n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hMin.sqrt
  have hBound (n : ℕ) :
      lpNorm (glCriticalMagneticDefect (f n) (dA n)) 2 volume ≤ Real.sqrt (E n) ∧
      lpNorm (glCriticalGradientDefect (f n) (df n) (A n)) 2 volume ≤ Real.sqrt (E n) := by
    have hEnergy := (gl_critical_interface_defect_energy (f n) (df n) (A n) (dA n)
      (E n) (hProfiles n)).2.2
    have hNonneg : 0 ≤ E n := by rw [← hEnergy]; positivity
    constructor
    · apply (Real.le_sqrt lpNorm_nonneg hNonneg).mpr
      nlinarith only [hEnergy, sq_nonneg (lpNorm (glCriticalGradientDefect (f n) (df n) (A n)) 2 volume)]
    · apply (Real.le_sqrt lpNorm_nonneg hNonneg).mpr
      nlinarith only [hEnergy, sq_nonneg (lpNorm (glCriticalMagneticDefect (f n) (dA n)) 2 volume)]
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSqrt
      (fun _ => lpNorm_nonneg) (fun n => (hBound n).1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSqrt
      (fun _ => lpNorm_nonneg) (fun n => (hBound n).2)⟩

end Coelestis.CondensedMatter
