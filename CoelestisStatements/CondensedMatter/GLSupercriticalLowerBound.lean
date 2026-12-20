import CoelestisStatements.CondensedMatter.GLInterfaceInfimum

/-!
# CD-20 · An unconditional lower bound and the interface-energy sign

A second completion of squares bounds the density below by the derivative
of `-√2 arctan A`. This primitive is bounded, including on the normal
end where the magnetic potential can diverge. The bound applies to all
admissible competitors and all κ. Together with the existing sign
estimates it gives a finite negative infimum above the critical parameter.
Attainment away from criticality is a separate variational problem.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.CondensedMatter

theorem gl_planar_arctan_lower (κ f df A dA : ℝ) :
    -Real.sqrt 2 * (1 / (1 + A ^ 2) * dA) ≤ glPlanarDensity κ f df A dA := by
  let q : ℝ := A ^ 2 / (1 + A ^ 2)
  have hden : 0 < 1 + A ^ 2 := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hqA : q ≤ A ^ 2 := (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg (A ^ 2)])
  have hQ : q + 1 / (1 + A ^ 2) = 1 := by
    unfold q
    field_simp [hden.ne'] <;> ring
  have hr : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hpot : q ^ 2 / 2 ≤ (1 - f ^ 2) ^ 2 / 2 + A ^ 2 * f ^ 2 := by
    nlinarith only [sq_nonneg (1 - f ^ 2 - q), mul_nonneg (sub_nonneg.mpr hqA) (sq_nonneg f),
      mul_nonneg hq (sub_nonneg.mpr hq1)]
  have hkin := sq_nonneg (dA - Real.sqrt 2 * q / 2)
  have hrsq : (Real.sqrt 2 * q / 2) ^ 2 = q ^ 2 / 2 := by
    rw [div_pow, mul_pow, hr]
    ring
  have hkin' : 0 ≤ dA ^ 2 - Real.sqrt 2 * q * dA + q ^ 2 / 2 := by
    rw [← hrsq]
    convert hkin using 1 <;> ring
  have he : -Real.sqrt 2 * (1 / (1 + A ^ 2) * dA) =
      Real.sqrt 2 * q * dA - Real.sqrt 2 * dA := by
    linear_combination -(Real.sqrt 2 * dA) * hQ
  rw [he, glPlanarDensity]
  linarith only [hpot, hkin', show 0 ≤ (κ ^ 2)⁻¹ * df ^ 2 by positivity]

theorem gl_interface_energy_lower (κ : ℝ) {E : ℝ} (hE : E ∈ glInterfaceEnergies κ) :
    -(Real.sqrt 2 * Real.pi) ≤ E := by
  obtain ⟨f, df, A, dA, hf, ha, hdf, hda, _, _, _, _, _, _, _, hlim⟩ := hE
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have ca : Continuous A := continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt
  let g (x : ℝ) := -Real.sqrt 2 * (1 / (1 + A x ^ 2) * dA x)
  have cg : Continuous g := by
    unfold g
    exact continuous_const.mul ((continuous_const.div (continuous_const.add (ca.pow 2))
      (fun x => (show 0 < 1 + A x ^ 2 by positivity).ne')).mul hda)
  have cd : Continuous (fun x => glPlanarDensity κ (f x) (df x) (A x) (dA x)) := by
    unfold glPlanarDensity
    fun_prop
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  let l := -(n : ℝ)
  let r := (n : ℝ)
  have hlr : l ≤ r := by dsimp [l, r]; linarith [Nat.cast_nonneg n (α := ℝ)]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ Set.uIcc l r) =>
      ((Real.hasDerivAt_arctan (A x)).comp x (ha x)).const_mul (-Real.sqrt 2))
    (cg.intervalIntegrable l r)
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hlr
    (cg.intervalIntegrable l r) (cd.intervalIntegrable l r)
    (fun x _ => gl_planar_arctan_lower κ (f x) (df x) (A x) (dA x))
  change (∫ x in l..r, g x) = _ at hFTC
  change (∫ x in l..r, g x) ≤ ∫ x in l..r, glPlanarDensity κ (f x) (df x) (A x) (dA x)
    at hmono
  rw [hFTC] at hmono
  have hb : Real.arctan (A r) - Real.arctan (A l) ≤ Real.pi := by
    linarith only [Real.arctan_lt_pi_div_two (A r), Real.neg_pi_div_two_lt_arctan (A l)]
  have hs := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg 2)
  exact (show -(Real.sqrt 2 * Real.pi) ≤
      -Real.sqrt 2 * Real.arctan (A r) - -Real.sqrt 2 * Real.arctan (A l) by linarith).trans hmono

theorem gl_interface_energies_bddBelow (κ : ℝ) : BddBelow (glInterfaceEnergies κ) :=
  ⟨-(Real.sqrt 2 * Real.pi), fun _ hE => gl_interface_energy_lower κ hE⟩

theorem gl_supercritical_infimum_strictly_negative {κ : ℝ} (h : 1 / Real.sqrt 2 < κ) :
    sInf (glInterfaceEnergies κ) < 0 :=
  gl_supercritical_infimum_neg h (gl_interface_energies_bddBelow κ)

end Coelestis.CondensedMatter
