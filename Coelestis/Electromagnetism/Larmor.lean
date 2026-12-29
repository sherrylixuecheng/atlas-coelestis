import Conjectures.PerdewSunFx.N2Bridge.SphereProjection
import Coelestis.Electromagnetism.LienardWiechert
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

The appended section derives `E_rad` itself: at zero retarded velocity, `E = −∇Φ − ∂ₜA` of the
EL-14 Liénard–Wiechert potentials is the Coulomb field plus `larmorField`, by the chain rule through
EL-14's derivatives of the retarded time.

Catalogue id EL-13 (propositions EL-13.1 – EL-13.6).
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


-- ==== appended: R-EL13 (Claude Opus 5.5 medium, 2026-12-26) ====

/-! ### The radiation field from the Liénard–Wiechert potentials

`larmorField` above is taken as input. Here it is obtained from the Liénard–Wiechert potentials
`Φ = lwScalarField`, `A = lwVectorField` of EL-14 by differentiation. Version: trajectory with a
global Lipschitz bound `k < c`, observer off the worldline, `z` differentiable and `ż` differentiable
at the retarded time `τ = t_r(x, t)`, and retarded velocity `ż(τ) = 0` (the instantaneous-rest form
of the slowly-moving Larmor setting); spatial derivatives along the coordinate axes. Then
`E = −∇Φ − ∂ₜA` is exactly the Coulomb field `q n / (4π ε₀ R²)` plus the radiation field
`q/(4π ε₀ c² R) n × (n × a) = larmorField q ε₀ c R n a`, the only `1/R` part, with `R = ‖x − z τ‖`,
`n = (x − z τ)/R` and `a = z̈(τ)`. The chain rule uses EL-14's `∂ₜ t_r = 1/κ` and
`∇ₓ t_r = −(x − z τ)/(c R κ)`, with `κ = 1` at zero retarded velocity. Not covered: the field at
nonzero retarded velocity (Liénard's general field), the magnetic field `B = ∇ × A`. -/

section FromLienardWiechert

open scoped NNReal

/-- The electric field `E = −∇Φ − ∂ₜA` of the Liénard–Wiechert potentials (EL-14) at the event
`(x, t)`, component by component, with `∂ᵢ` the derivative along the `i`-th coordinate axis. -/
noncomputable def lwElectricField (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c ε₀ q t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i =>
    -deriv (fun h : ℝ => lwScalarField z (x + h • EuclideanSpace.single i 1) c ε₀ q t) 0 -
      deriv (fun s : ℝ => lwVectorField z x c ε₀ q s i) t

/-- Derivative of the norm along a curve that avoids the origin. -/
private theorem lw_hasDerivAt_norm {X : ℝ → EuclideanSpace ℝ (Fin 3)}
    {X' : EuclideanSpace ℝ (Fin 3)} {h₀ : ℝ} (hX : HasDerivAt X X' h₀) (hne : X h₀ ≠ 0) :
    HasDerivAt (fun h => ‖X h‖) (⟪X h₀, X'⟫_ℝ / ‖X h₀‖) h₀ := by
  have hR : 0 < ‖X h₀‖ := norm_pos_iff.2 hne
  have hsq := hX.norm_sq.sqrt (pow_ne_zero 2 hR.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at hsq
  convert hsq using 1
  field_simp

/-- Derivative of the Liénard–Wiechert expressions along a curve `(X h, τ h)` of observation points
and emission times, at a parameter where the emission velocity is zero. -/
private theorem lw_potentials_hasDerivAt_rest {z : ℝ → EuclideanSpace ℝ (Fin 3)}
    {ε₀ c q h₀ τ' : ℝ} (hε₀ : 0 < ε₀)
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ → ℝ} {X' : EuclideanSpace ℝ (Fin 3)}
    (hX : HasDerivAt X X' h₀) (hτ : HasDerivAt τ τ' h₀) (hne : X h₀ ≠ z (τ h₀))
    (hd : DifferentiableAt ℝ z (τ h₀)) (hd2 : DifferentiableAt ℝ (deriv z) (τ h₀))
    (hv : deriv z (τ h₀) = 0) :
    HasDerivAt (fun h => q / (4 * Real.pi * ε₀ * (‖X h - z (τ h)‖ -
        ⟪X h - z (τ h), deriv z (τ h)⟫_ℝ / c)))
      (-(q / (4 * Real.pi * ε₀)) * (⟪X h₀ - z (τ h₀), X'⟫_ℝ / ‖X h₀ - z (τ h₀)‖ -
        τ' * ⟪X h₀ - z (τ h₀), deriv (deriv z) (τ h₀)⟫_ℝ / c) / ‖X h₀ - z (τ h₀)‖ ^ 2) h₀ ∧
    ∀ i, HasDerivAt (fun h => ((q / (4 * Real.pi * ε₀ * (‖X h - z (τ h)‖ -
        ⟪X h - z (τ h), deriv z (τ h)⟫_ℝ / c)) / c ^ 2) • deriv z (τ h)) i)
      (q / (4 * Real.pi * ε₀ * ‖X h₀ - z (τ h₀)‖) / c ^ 2 * (τ' * deriv (deriv z) (τ h₀) i)) h₀ := by
  have hY : HasDerivAt (fun h => X h - z (τ h)) X' h₀ := by
    have h := hX.sub (hd.hasDerivAt.scomp h₀ hτ)
    rw [hv, smul_zero, sub_zero] at h
    exact h
  have hV : HasDerivAt (fun h => deriv z (τ h)) (τ' • deriv (deriv z) (τ h₀)) h₀ :=
    hd2.hasDerivAt.scomp h₀ hτ
  have hYne : X h₀ - z (τ h₀) ≠ 0 := sub_ne_zero.2 hne
  have hRpos : 0 < ‖X h₀ - z (τ h₀)‖ := norm_pos_iff.2 hYne
  have hN := lw_hasDerivAt_norm hY hYne
  have hI := hY.inner (𝕜 := ℝ) hV
  rw [hv, inner_zero_right, add_zero, real_inner_smul_right] at hI
  have hP := hN.sub (hI.div_const c)
  have hP0 : ‖X h₀ - z (τ h₀)‖ - ⟪X h₀ - z (τ h₀), deriv z (τ h₀)⟫_ℝ / c =
      ‖X h₀ - z (τ h₀)‖ := by
    rw [hv, inner_zero_right, zero_div, sub_zero]
  have hden := hP.const_mul (4 * Real.pi * ε₀)
  have hdenne : 4 * Real.pi * ε₀ * (‖X h₀ - z (τ h₀)‖ -
      ⟪X h₀ - z (τ h₀), deriv z (τ h₀)⟫_ℝ / c) ≠ 0 := by
    rw [hP0]; positivity
  have hΦ := (hasDerivAt_const h₀ q).div hden hdenne
  refine ⟨hΦ.congr_deriv ?_, fun i => ?_⟩
  · simp only [Pi.sub_apply]
    rw [hP0]
    field_simp
    ring
  · have hcomp : HasDerivAt (fun h => (deriv z (τ h)) i) ((τ' • deriv (deriv z) (τ h₀)) i) h₀ :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt h₀ hV)
    have h := (hΦ.div_const (c ^ 2)).mul hcomp
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => ?_)
    · simp only [Pi.sub_apply, Pi.div_apply]
      rw [hP0, hv]
      simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, mul_zero, zero_add]
    · simp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul]

/-- **The radiation field from the Liénard–Wiechert potentials.** For a trajectory with Lipschitz
bound `k < c`, an observer `x ≠ z τ` at the retarded time `τ = t_r(x, t)`, `z` and `ż`
differentiable at `τ`, and zero velocity at `τ`, the field `E = −∇Φ − ∂ₜA` is the Coulomb field
`q n / (4π ε₀ R²)` plus the radiation field `larmorField q ε₀ c R n a = q/(4π ε₀ c² R) n × (n × a)`,
where `R = ‖x − z τ‖` is the retarded distance, `n = (x − z τ)/R` and `a = z̈(τ)`. -/
theorem lw_electricField_eq_coulomb_add_radiation {z : ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {c ε₀ t τ : ℝ} {k : ℝ≥0} (q : ℝ) (hc : 0 < c)
    (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hτ : lwRetardedTime z x c t = τ) (hx : x ≠ z τ) (hd : DifferentiableAt ℝ z τ)
    (hd2 : DifferentiableAt ℝ (deriv z) τ) (hv : deriv z τ = 0) :
    lwElectricField z x c ε₀ q t =
      (q / (4 * π * ε₀ * ‖x - z τ‖ ^ 2)) • (‖x - z τ‖⁻¹ • (x - z τ)) +
        larmorField q ε₀ c ‖x - z τ‖ (‖x - z τ‖⁻¹ • (x - z τ)) (deriv (deriv z) τ) := by
  have hRpos : 0 < ‖x - z τ‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hdτ : DifferentiableAt ℝ z (lwRetardedTime z x c t) := by rw [hτ]; exact hd
  have hxτ : x ≠ z (lwRetardedTime z x c t) := by rw [hτ]; exact hx
  have hτt : HasDerivAt (lwRetardedTime z x c) 1 t := by
    have h := hasDerivAt_lwRetardedTime z x hc hk hz hdτ hxτ
    rw [hτ, hv] at h
    simpa using h
  have hτsp := hasFDerivAt_lwRetardedTime_space z x hc hk hz hdτ hxτ
  rw [hτ, hv] at hτsp
  ext i
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1 with he
  have hXx : HasDerivAt (fun h : ℝ => x + h • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hτx : HasDerivAt (fun h : ℝ => lwRetardedTime z (x + h • e) c t)
      (-((c * ‖x - z τ‖)⁻¹ * (x - z τ) i)) 0 := by
    refine (hτsp.comp_hasDerivAt_of_eq (0 : ℝ) hXx (by simp)).congr_deriv ?_
    simp [he, EuclideanSpace.inner_single_right]
  have hΦx : HasDerivAt (fun h : ℝ => lwScalarField z (x + h • e) c ε₀ q t) _ 0 :=
    (lw_potentials_hasDerivAt_rest (q := q) (c := c) hε₀ hXx hτx
      (by simpa [hτ] using hx) (by simpa [hτ] using hd) (by simpa [hτ] using hd2)
      (by simpa [hτ] using hv)).1
  have hAt : HasDerivAt (fun s : ℝ => lwVectorField z x c ε₀ q s i) _ t :=
    (lw_potentials_hasDerivAt_rest (q := q) (c := c) hε₀ (hasDerivAt_const t x) hτt
      (by simpa [hτ] using hx) (by simpa [hτ] using hd) (by simpa [hτ] using hd2)
      (by simpa [hτ] using hv)).2 i
  have hnn : ⟪‖x - z τ‖⁻¹ • (x - z τ), ‖x - z τ‖⁻¹ • (x - z τ)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hRpos.ne',
      one_pow]
  simp only [lwElectricField, PiLp.toLp_apply]
  rw [← he, hΦx.deriv, hAt.deriv]
  simp only [zero_smul, add_zero, hτ, he, EuclideanSpace.inner_single_right]
  unfold larmorField
  rw [toLp_cross_cross, hnn, one_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, real_inner_smul_left,
    one_mul, conj_trivial]
  field_simp
  ring

end FromLienardWiechert

end Coelestis.Electromagnetism
