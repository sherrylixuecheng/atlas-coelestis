import Coelestis.Electromagnetism.Larmor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# EL-12 · Radiated power of an oscillating electric dipole

A charge `q` with displacement `d(t) = d₀ cos ωt` (dipole moment amplitude `p₀ = q d₀`) radiates the
Larmor flux `|p₀|² ω⁴ cos² ωt sin² θ / (16π² ε₀ c³ r²)`, the instantaneous power
`|p₀|² ω⁴ cos² ωt / (6π ε₀ c³)` and the period-averaged power `|p₀|² ω⁴ / (12π ε₀ c³)`. This is the
nonrelativistic point-dipole limit inherited from EL-13. Statements, setting and what is not covered:
`CoelestisStatements/Electromagnetism/DipoleRadiation.lean`.

**Proof sketch.** Differentiating `cos(ωt) • d₀` twice gives `d̈ = −ω² cos(ωt) • d₀ = −ω² d`. The power
is then EL-13 `larmor_power` with `|d̈|² = ω⁴ cos² ωt |d₀|²`. For the flux, EL-13 `larmorFlux_eq`
applies when `d̈ ≠ 0`, and `sin² θ` is unchanged when `d₀` is scaled by a nonzero real (the angle
becomes `θ` or `π − θ`); when `d̈ = 0` both sides vanish. The period average uses the substitution
`s = ωt` and `∫₀^{2π} cos² s ds = π` (Mathlib `integral_cos_sq`).

Catalogue id EL-12 (propositions EL-12.1 – EL-12.4).
-/

namespace Coelestis.Electromagnetism

open Real MeasureTheory
open scoped InnerProductSpace

/-- The displacement `d(t) = d₀ cos ωt` of a charge oscillating harmonically about the origin with
vector amplitude `d₀` and angular frequency `ω`. -/
noncomputable def dipoleDisplacement (d₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.cos (ω * t) • d₀

/-- The radial energy flux `S · n` at distance `r` in direction `n` at time `t` radiated by a charge
`q` with displacement `d₀ cos ωt`: the Larmor flux of its acceleration `d̈(t)`. -/
noncomputable def dipoleFlux (q ε₀ c r : ℝ) (n d₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) : ℝ :=
  larmorFlux q ε₀ c r n (deriv (deriv (dipoleDisplacement d₀ ω)) t)

/-- The instantaneous total power radiated at time `t` by a charge `q` with displacement
`d₀ cos ωt`: the Larmor power (flux integrated over a sphere of radius `r`) of `d̈(t)`. -/
noncomputable def dipolePower (q ε₀ c r : ℝ) (d₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) : ℝ :=
  larmorPower q ε₀ c r (deriv (deriv (dipoleDisplacement d₀ ω)) t)

/-- The power averaged over one period `T = 2π/ω`: `⟨P⟩ = (1/T) ∫₀^T P(t) dt`. -/
noncomputable def dipoleAveragePower (q ε₀ c r : ℝ) (d₀ : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) : ℝ :=
  ω / (2 * π) * ∫ t in (0 : ℝ)..(2 * π / ω), dipolePower q ε₀ c r d₀ ω t

/-- EL-12.1 · A harmonically oscillating charge has acceleration `d̈(t) = −ω² d(t)`. -/
theorem dipoleDisplacement_deriv_deriv (d₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) :
    deriv (deriv (dipoleDisplacement d₀ ω)) t = -(ω ^ 2) • dipoleDisplacement d₀ ω t := by
  have h1 (t : ℝ) : HasDerivAt (dipoleDisplacement d₀ ω) ((-Real.sin (ω * t) * (ω * 1)) • d₀) t :=
    (((hasDerivAt_id t).const_mul ω).cos).smul_const d₀
  have h2 (t : ℝ) : HasDerivAt (fun t => (-Real.sin (ω * t) * (ω * 1)) • d₀)
      ((-(Real.cos (ω * t) * (ω * 1)) * (ω * 1)) • d₀) t :=
    ((((hasDerivAt_id t).const_mul ω).sin).neg.mul_const (ω * 1)).smul_const d₀
  have hd : deriv (dipoleDisplacement d₀ ω) = fun t => (-Real.sin (ω * t) * (ω * 1)) • d₀ :=
    funext fun t => (h1 t).deriv
  rw [hd, (h2 t).deriv, dipoleDisplacement, smul_smul]
  congr 1
  ring

/-- EL-12.2 · Angular distribution of the dipole radiation: with `p₀ = q d₀`,
`S · n = |p₀|² ω⁴ cos² ωt / (16 π² ε₀ c³ r²) · sin² θ`, `θ` the angle between `n` and `d₀`. -/
theorem dipoleFlux_eq {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (d₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) :
    dipoleFlux q ε₀ c r n d₀ ω t =
      ‖q • d₀‖ ^ 2 * ω ^ 4 * Real.cos (ω * t) ^ 2 / (16 * π ^ 2 * ε₀ * c ^ 3 * r ^ 2) *
        Real.sin (InnerProductGeometry.angle n d₀) ^ 2 := by
  rw [dipoleFlux, dipoleDisplacement_deriv_deriv, dipoleDisplacement, smul_smul]
  set k := -ω ^ 2 * Real.cos (ω * t) with hk
  have hqd : ‖q • d₀‖ ^ 2 = q ^ 2 * ‖d₀‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hk2 : ω ^ 4 * Real.cos (ω * t) ^ 2 = k ^ 2 := by rw [hk]; ring
  rw [hqd, mul_assoc (q ^ 2 * ‖d₀‖ ^ 2), hk2]
  by_cases ha : k • d₀ = 0
  · have h0 : larmorFlux q ε₀ c r n (k • d₀) = 0 := by
      rw [ha]; simp [larmorFlux, larmorField, poyntingVector]
    rw [h0]
    rcases smul_eq_zero.mp ha with hk0 | hd0
    · rw [hk0]; ring
    · rw [hd0]; simp
  · obtain ⟨hk0, hd0⟩ := smul_ne_zero_iff.mp ha
    rw [larmorFlux_eq hε₀ hc hr hn ha, norm_smul, Real.norm_eq_abs]
    have hsin : Real.sin (InnerProductGeometry.angle n (k • d₀)) ^ 2 =
        Real.sin (InnerProductGeometry.angle n d₀) ^ 2 := by
      rcases lt_or_gt_of_ne hk0 with hneg | hpos
      · rw [InnerProductGeometry.angle_smul_right_of_neg _ _ hneg,
          InnerProductGeometry.angle_neg_right, Real.sin_pi_sub]
      · rw [InnerProductGeometry.angle_smul_right_of_pos _ _ hpos]
    rw [hsin, mul_pow, sq_abs]
    ring

/-- EL-12.3 · Instantaneous radiated power of the oscillating dipole, with `p₀ = q d₀`:
`P(t) = |p₀|² ω⁴ cos² ωt / (6 π ε₀ c³)` through any sphere around it. -/
theorem dipolePower_eq {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (d₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) :
    dipolePower q ε₀ c r d₀ ω t =
      ‖q • d₀‖ ^ 2 * ω ^ 4 * Real.cos (ω * t) ^ 2 / (6 * π * ε₀ * c ^ 3) := by
  rw [dipolePower, larmor_power hε₀ hc hr, dipoleDisplacement_deriv_deriv, dipoleDisplacement,
    smul_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    sq_abs]
  ring

/-- EL-12.4 · Period-averaged radiated power of the oscillating electric dipole, with `p₀ = q d₀`:
`⟨P⟩ = |p₀|² ω⁴ / (12 π ε₀ c³)`. -/
theorem dipoleAveragePower_eq {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (d₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ} (hω : 0 < ω) :
    dipoleAveragePower q ε₀ c r d₀ ω = ‖q • d₀‖ ^ 2 * ω ^ 4 / (12 * π * ε₀ * c ^ 3) := by
  have hω0 : ω ≠ 0 := hω.ne'
  unfold dipoleAveragePower
  have hcos : ∫ t in (0 : ℝ)..(2 * π / ω), Real.cos (ω * t) ^ 2 = π / ω := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hω0, integral_cos_sq,
      mul_zero, mul_div_cancel₀ _ hω0]
    simp
    field_simp
  have hint : (∫ t in (0 : ℝ)..(2 * π / ω), dipolePower q ε₀ c r d₀ ω t) =
      ∫ t in (0 : ℝ)..(2 * π / ω),
        Real.cos (ω * t) ^ 2 * (‖q • d₀‖ ^ 2 * ω ^ 4 / (6 * π * ε₀ * c ^ 3)) := by
    congr 1
    funext t
    rw [dipolePower_eq hε₀ hc hr]
    ring
  rw [hint, intervalIntegral.integral_mul_const, hcos]
  field_simp
  ring

end Coelestis.Electromagnetism
