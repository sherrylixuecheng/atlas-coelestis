import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Cold-ion Bohm entrance criterion (PL-20)

Let x be the potential energy drop divided by the ion mass times the square
of its entrance speed. Cold-ion energy and number flux give the normalized
ion density (sqrt(1+2x))⁻¹. Boltzmann electrons have normalized density
exp(−a x), with a = M u²/T and T the positive electron temperature in energy
units. A positive-ion sheath requires nonnegative net charge on the sheath
side of the quasineutral edge. Its one-sided slope must then be nonnegative,
giving the Bohm threshold. The theorem is a necessary condition for this model.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open scoped NNReal

/-- Normalized charge density, using normalized drop x and ratio a = M u²/T. -/
noncomputable def bohmCharge (a x : ℝ) : ℝ :=
  (Real.sqrt (1 + 2 * x))⁻¹ - Real.exp (-a * x)

/-- Normalized cold-ion density from energy and particle-flux conservation.
The positive velocity ratio s uses the incoming branch of the ion flow. -/
theorem bohm_ion_density_of_flux_energy {x ni s : ℝ} (hs : 0 < s)
    (hEnergy : s ^ 2 = 1 + 2 * x) (hFlux : ni * s = 1) :
    ni = (Real.sqrt (1 + 2 * x))⁻¹ := by
  rw [← hEnergy, Real.sqrt_sq_eq_abs, abs_of_pos hs, inv_eq_one_div]
  exact (eq_div_iff hs.ne').2 hFlux

/-- The charge vanishes at the edge and its derivative there is a − 1. -/
theorem bohm_charge_edge (a : ℝ) :
    bohmCharge a 0 = 0 ∧ HasDerivAt (bohmCharge a) (a - 1) 0 := by
  refine ⟨by simp [bohmCharge], ?_⟩
  have hAffine : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 1
  have hSqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + 2 * x)) 1 0 := by
    have hAt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 + 2 * (0 : ℝ))))
        (1 + 2 * (0 : ℝ)) := Real.hasDerivAt_sqrt (by norm_num)
    convert HasDerivAt.comp 0 (h := fun x : ℝ => 1 + 2 * x) hAt hAffine using 1
    · rfl
    · norm_num
  have hIon : HasDerivAt (fun x : ℝ => (Real.sqrt (1 + 2 * x))⁻¹) (-1) 0 := by
    simpa only [Pi.inv_apply, mul_zero, add_zero, Real.sqrt_one, one_pow, div_one]
      using hSqrt.fun_inv (by simp)
  have hElec : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (-a) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_mul (-a)).exp using 1 <;> simp
  convert hIon.sub hElec using 1
  · rfl
  · ring

/-- A quasineutral entrance with a right-sided local minimum of the net
charge has entrance speed at least the ion sound speed sqrt(T/M). -/
theorem bohm_entrance_speed {M T u : ℝ} (hM : 0 < M) (hT : 0 < T) (hu : 0 < u)
    (hSheath : IsLocalMinOn (bohmCharge (M * u ^ 2 / T)) (Set.Ici 0) 0) :
    Real.sqrt (T / M) ≤ u := by
  have hdir : (1 : ℝ) ∈ tangentConeAt ℝ≥0 (Set.Ici 0 : Set ℝ) 0 := by
    simpa using sub_mem_posTangentConeAt_of_openSegment_subset
      ((convex_Ici (0 : ℝ)).openSegment_subset
        (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl)
        (show (1 : ℝ) ∈ Set.Ici 0 from by norm_num))
  have hd := (bohm_charge_edge (M * u ^ 2 / T)).2.hasFDerivAt.hasFDerivWithinAt (s := Set.Ici (0 : ℝ))
  have hh := hSheath.hasFDerivWithinAt_nonneg hd hdir
  have hA : 0 ≤ M * u ^ 2 / T - 1 := by simpa using hh
  have hMul : T ≤ M * u ^ 2 := by
    have h := (le_div_iff₀ hT).mp (show 1 ≤ M * u ^ 2 / T from by linarith)
    simpa using h
  exact (Real.sqrt_le_iff).2 ⟨hu.le, (div_le_iff₀ hM).2 (by simpa [mul_comm] using hMul)⟩

end Coelestis.Plasma
