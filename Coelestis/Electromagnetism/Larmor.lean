import Conjectures.PerdewSunFx.N2Bridge.SphereProjection
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# EL-13 · Larmor formula for the power radiated by a slowly moving accelerated charge

The radiation field `E_rad = q/(4π ε₀ c² r) n̂ × (n̂ × a)` of a slowly moving accelerated charge is
taken as input; from it we prove that its Poynting flux is `q² a² sin² θ / (16π² ε₀ c³ r²)` and that
the total radiated power through any sphere is Larmor's `P = q² a² / (6π ε₀ c³)`. Statements, setting
and what is not covered: `CoelestisStatements/Electromagnetism/Larmor.lean`.

**Proof sketch.** The vector triple product `u × (v × w) = (u·w) v − (v·u) w` (Mathlib
`cross_cross_eq_smul_sub_smul'`) gives `n × (n × a) = (n·a) n − a` for a unit `n`, hence
transversality and `|E_rad|² ∝ |a|² − (n·a)² = |a|² sin² θ`, and `E × (n × E) = |E|² n` for `E ⊥ n`,
so `S = ε₀ c |E|² n`. For the solid-angle integral, `sin² θ = 1 − (n·â)²` and Archimedes' hat-box
theorem `∫_{S²} f(n·â) dΩ = 2π ∫_{−1}^{1} f(z) dz` (FormalChem
`PerdewSunFx.N2.sphereArea_integral_inner`) give `2π · 4/3 = 8π/3`.

Catalogue id EL-13 (propositions EL-13.1 – EL-13.5).
-/

namespace Coelestis.Electromagnetism

open Real MeasureTheory Matrix
open scoped InnerProductSpace

/-- The nonrelativistic radiation electric field of a point charge `q` with acceleration `a`, seen at
distance `r` in direction `n`: `E_rad = q / (4π ε₀ c² r) · n × (n × a)`. -/
noncomputable def larmorField (q ε₀ c r : ℝ) (n a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (q / (4 * π * ε₀ * c ^ 2 * r)) • WithLp.toLp 2 (n.ofLp ⨯₃ (n.ofLp ⨯₃ a.ofLp))

/-- The radiation magnetic field `B_rad = (1/c) n × E` accompanying a radiation electric field `E`
travelling in direction `n`. -/
noncomputable def radiationMagneticField (c : ℝ) (n E : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / c) • WithLp.toLp 2 (n.ofLp ⨯₃ E.ofLp)

/-- The Poynting vector `S = (1/μ₀) E × B`, written with `1/μ₀ = ε₀ c²`. -/
noncomputable def poyntingVector (ε₀ c : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (ε₀ * c ^ 2) • WithLp.toLp 2 (E.ofLp ⨯₃ B.ofLp)

/-- The radial energy flux `S · n` of the radiation field of the accelerated charge at distance `r`
in direction `n`. -/
noncomputable def larmorFlux (q ε₀ c r : ℝ) (n a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪poyntingVector ε₀ c (larmorField q ε₀ c r n a)
      (radiationMagneticField c n (larmorField q ε₀ c r n a)), n⟫_ℝ

/-- The total power radiated through the sphere of radius `r` around the charge:
`P = ∮ (S · n) r² dΩ`, with `dΩ` the surface measure of the unit sphere. -/
noncomputable def larmorPower (q ε₀ c r : ℝ) (a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, larmorFlux q ε₀ c r n.val a * r ^ 2
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- EL-13.1 · In the radiation zone the Poynting vector of a transverse field points along the
direction of propagation with magnitude `ε₀ c |E|²`: for a field `E ⊥ n` (with `n` the unit
propagation direction; the identity itself needs only `E ⊥ n`), `S = ε₀ c |E|² n`. -/
theorem poyntingVector_radiation {ε₀ c : ℝ} (hc : c ≠ 0) {n E : EuclideanSpace ℝ (Fin 3)}
    (hperp : ⟪n, E⟫_ℝ = 0) :
    poyntingVector ε₀ c E (radiationMagneticField c n E) = (ε₀ * c * ‖E‖ ^ 2) • n := by
  have hdot : n.ofLp ⬝ᵥ E.ofLp = 0 := by
    rw [← hperp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  have hEE : E.ofLp ⬝ᵥ E.ofLp = ‖E‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; rfl
  unfold poyntingVector radiationMagneticField
  ext i
  simp only [WithLp.ofLp_smul, map_smul, cross_cross_eq_smul_sub_smul',
    hdot, hEE, PiLp.smul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, zero_mul, sub_zero]
  field_simp

/-- The vector triple product `n × (n × a) = (n·a) n − (n·n) a` on Euclidean 3-space. -/
private lemma toLp_cross_cross (n a : EuclideanSpace ℝ (Fin 3)) :
    (WithLp.toLp 2 (n.ofLp ⨯₃ (n.ofLp ⨯₃ a.ofLp)) : EuclideanSpace ℝ (Fin 3)) =
      ⟪n, a⟫_ℝ • n - ⟪n, n⟫_ℝ • a := by
  have hdot (u v : EuclideanSpace ℝ (Fin 3)) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [cross_cross_eq_smul_sub_smul', hdot, hdot]
  rfl

/-- For a unit vector `n` and `a ≠ 0`, `|a|² sin² θ = |a|² − (n·a)²`. -/
private lemma norm_sq_mul_sin_sq_angle {n a : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (ha : a ≠ 0) :
    ‖a‖ ^ 2 * Real.sin (InnerProductGeometry.angle n a) ^ 2 = ‖a‖ ^ 2 - ⟪n, a⟫_ℝ ^ 2 := by
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  rw [Real.sin_sq, InnerProductGeometry.cos_angle, hn, one_mul]
  field_simp

/-- EL-13.2 · The radiation field is transverse, `E_rad · n = 0`, and its strength is
`|E_rad| = |q| |a| sin θ / (4π ε₀ c² r)`: `|E_rad|² = (q / (4π ε₀ c² r))² |a|² sin² θ`. -/
theorem larmorField_transverse_and_norm_sq (q ε₀ c r : ℝ) {n a : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (ha : a ≠ 0) :
    ⟪n, larmorField q ε₀ c r n a⟫_ℝ = 0 ∧
      ‖larmorField q ε₀ c r n a‖ ^ 2 =
        (q / (4 * π * ε₀ * c ^ 2 * r)) ^ 2 * ‖a‖ ^ 2 * Real.sin (InnerProductGeometry.angle n a) ^ 2 := by
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  unfold larmorField
  rw [toLp_cross_cross, hnn, one_smul]
  refine ⟨?_, ?_⟩
  · rw [inner_smul_right, inner_sub_right, inner_smul_right, hnn, mul_one, sub_self, mul_zero]
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc (_ ^ 2) (‖a‖ ^ 2), norm_sq_mul_sin_sq_angle hn ha,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    congr 1
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hnn,
      real_inner_comm a n, conj_trivial]
    ring

/-- EL-13.3 · Angular distribution of the radiated energy flux:
`S · n = q² |a|² / (16 π² ε₀ c³ r²) · sin² θ`. -/
theorem larmorFlux_eq {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    {n a : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (ha : a ≠ 0) :
    larmorFlux q ε₀ c r n a =
      q ^ 2 * ‖a‖ ^ 2 / (16 * π ^ 2 * ε₀ * c ^ 3 * r ^ 2) *
        Real.sin (InnerProductGeometry.angle n a) ^ 2 := by
  obtain ⟨hperp, hnorm⟩ := larmorField_transverse_and_norm_sq q ε₀ c r hn ha
  unfold larmorFlux
  rw [poyntingVector_radiation hc.ne' hperp, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one, hnorm]
  field_simp
  ring

/-- EL-13.4 · The solid-angle integral `∫ sin² θ dΩ = 8π/3` over the unit sphere, `θ` measured
from any fixed nonzero axis `a`. -/
theorem integral_sin_sq_angle_sphere {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) :
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Real.sin (InnerProductGeometry.angle n.val a) ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 8 * π / 3 := by
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  let w : PerdewSunFx.N2.UnitSphere3 :=
    ⟨‖a‖⁻¹ • a, mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ ha'])⟩
  have hpt (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      Real.sin (InnerProductGeometry.angle n.val a) ^ 2 = 1 - ⟪n.val, w.val⟫_ℝ ^ 2 := by
    have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    rw [Real.sin_sq, InnerProductGeometry.cos_angle, hn, one_mul]
    simp only [w, real_inner_smul_right]
    field_simp
  simp_rw [hpt]
  have H := PerdewSunFx.N2.sphereArea_integral_inner w (fun z => 1 - z ^ 2) (by fun_prop)
  rw [PerdewSunFx.N2.sphereArea] at H
  rw [H, intervalIntegral.integral_sub (by simp) (by simp), integral_pow]
  norm_num
  ring

/-- EL-13.5 · Larmor formula: the total power radiated through any sphere around a slowly moving
charge `q` with acceleration `a` is `P = q² |a|² / (6π ε₀ c³)`. -/
theorem larmor_power {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (a : EuclideanSpace ℝ (Fin 3)) :
    larmorPower q ε₀ c r a = q ^ 2 * ‖a‖ ^ 2 / (6 * π * ε₀ * c ^ 3) := by
  unfold larmorPower
  by_cases ha : a = 0
  · subst ha
    have h0 (n : EuclideanSpace ℝ (Fin 3)) : larmorFlux q ε₀ c r n 0 = 0 := by
      simp [larmorFlux, larmorField, poyntingVector]
    simp [h0]
  · have hpt (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        larmorFlux q ε₀ c r n.val a * r ^ 2 =
          q ^ 2 * ‖a‖ ^ 2 / (16 * π ^ 2 * ε₀ * c ^ 3 * r ^ 2) * r ^ 2 *
            Real.sin (InnerProductGeometry.angle n.val a) ^ 2 := by
      rw [larmorFlux_eq hε₀ hc hr (mem_sphere_zero_iff_norm.mp n.2) ha]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_sin_sq_angle_sphere ha]
    field_simp
    ring

end Coelestis.Electromagnetism
