import Coelestis.QuantumFieldTheory.FieldNoetherStressTensor

/-!
QF-161 · Tests for `Coelestis.QuantumFieldTheory.FieldNoetherStressTensor`.

* Non-vacuity: the massless field `φ(t, x) = t` on `ℝ^{1+1}` is `C²` and solves the
  Klein–Gordon equation, so the hypotheses of the Klein–Gordon corollary (and, through it, of the
  general Noether theorem) hold together.
* Known answers: a value of the Klein–Gordon density, the Minkowski signs, the energy density
  `T^0_0 = ½ + ½ m² t²` of `φ = t`, and the potential-energy density `½ m² c²` of a constant field.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- The time coordinate field `φ(t, x) = t` on `ℝ^{1+1}`. -/
private noncomputable def timeField : (Fin 2 → ℝ) → ℝ := fun y => y 0

private lemma timeField_contDiff : ContDiff ℝ 2 timeField :=
  (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2) : ContDiff ℝ 2 fun f : Fin 2 → ℝ => f 0)

private lemma coordPartial_timeField (μ : Fin 2) (y : Fin 2 → ℝ) :
    coordPartial μ timeField y = (Pi.single μ (1 : ℝ) : Fin 2 → ℝ) 0 := by
  have h : HasFDerivAt timeField
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
    hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y
  unfold coordPartial
  rw [h.fderiv]
  rfl

private lemma coordPartial_coordPartial_timeField (μ : Fin 2) (y : Fin 2 → ℝ) :
    coordPartial μ (coordPartial μ timeField) y = 0 := by
  have h : coordPartial μ timeField = fun _ => (Pi.single μ (1 : ℝ) : Fin 2 → ℝ) 0 :=
    funext (coordPartial_timeField μ)
  rw [h]
  unfold coordPartial
  simp

/-- Non-vacuity witness: `φ = t` solves the massless Klein–Gordon equation. -/
private lemma timeField_kleinGordon (y : Fin 2 → ℝ) :
    ∑ μ, minkowskiSign μ * coordPartial μ (coordPartial μ timeField) y +
      (0 : ℝ) ^ 2 * timeField y = 0 := by
  simp [coordPartial_coordPartial_timeField]

/-- The hypotheses of the Klein–Gordon corollary hold together. -/
example (ν : Fin 2) (x : Fin 2 → ℝ) :
    ∑ μ, coordPartial μ (canonicalStress (kgLagrangian 0) kgMomentum timeField μ ν) x = 0 :=
  kleinGordon_canonicalStress_divergence_free 0 timeField timeField_contDiff
    timeField_kleinGordon ν x

/-- Known answer: the Minkowski signs `η = diag(+1, -1)` on `ℝ^{1+1}`. -/
example : minkowskiSign (0 : Fin 2) = 1 ∧ minkowskiSign (1 : Fin 2) = -1 := by
  simp [minkowskiSign]

/-- Known answer: `L_KG(φ = 2, ∂φ = (3, 1); m = 1) = (9 − 1)/2 − 4/2 = 2`. -/
example : kgLagrangian (n := 2) 1 2 ![3, 1] = 2 := by
  norm_num [kgLagrangian, minkowskiSign, Fin.sum_univ_two]

/-- Known answer: the energy density of `φ = t` is `T^0_0 = ½ (∂_t φ)² + ½ m² t² = ½ + ½ m² t²`. -/
example (m : ℝ) (x : Fin 2 → ℝ) :
    canonicalStress (kgLagrangian m) kgMomentum timeField 0 0 x = 1 / 2 + m ^ 2 / 2 * x 0 ^ 2 := by
  rw [kleinGordon_energyDensity, coordPartial_timeField, Fin.sum_univ_one,
    coordPartial_timeField]
  norm_num [timeField, Pi.single_apply]

/-- Known answer: a constant field `c` has energy density `T^0_0 = ½ m² c²`. -/
example (d : ℕ) (m c : ℝ) (x : Fin (d + 1) → ℝ) :
    canonicalStress (kgLagrangian m) kgMomentum (fun _ => c) 0 0 x = m ^ 2 / 2 * c ^ 2 := by
  rw [kleinGordon_energyDensity]
  simp [coordPartial]

end Coelestis.QuantumFieldTheory
