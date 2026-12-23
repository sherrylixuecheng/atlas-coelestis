import Coelestis.Electromagnetism.Poynting

/-!
# Tests for EL-11 · Poynting theorem

1. **The hypotheses can hold together with nonzero fields** (the statements are not vacuous):
   uniform static fields `E = e₀`, `B = e₁` with no current satisfy Faraday's and the
   Ampère–Maxwell law (both sides are zero) and are differentiable everywhere.
2. **Known answers**, computed directly from the definitions, not through the theorems:
   - `E = e₀`, `B = e₁` with `ε₀ = μ₀ = 1`: energy density `u = (1 + 1)/2 = 1`, and the energy flows
     along `E × B = e₂`, perpendicular to both fields;
   - the energy density of a pure electric field is `ε₀ |E|² / 2`.
3. **A worked consequence** (through `poynting_theorem`): a uniform current `J = j` driving the
   uniform field `E(t) = −(t/ε₀) j` with `B = 0` (the field of a capacitor charged at constant
   current, sign as in the Ampère–Maxwell law with `∇ × B = 0`). There is no Poynting flux, so all
   the Joule power goes into the field energy: `∂ₜu = −J · E = t |j|² / ε₀`.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.Test.Poynting

open Coelestis.Electromagnetism Space Time
open scoped InnerProductSpace

/-- The unit coordinate vectors of Euclidean 3-space. -/
private noncomputable abbrev e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

/-- Test 1: uniform static fields `E = e₀`, `B = e₁`, `J = 0` satisfy all hypotheses of
`poynting_theorem` at every point, with `μ₀ = 1`, `ε₀ = 1`. -/
example (t : Time) (x : Space) :
    let E : Time → Space → EuclideanSpace ℝ (Fin 3) := fun _ _ => e 0
    let B : Time → Space → EuclideanSpace ℝ (Fin 3) := fun _ _ => e 1
    let J : Time → Space → EuclideanSpace ℝ (Fin 3) := fun _ _ => 0
    (1 : ℝ) ≠ 0 ∧ E t x ≠ 0 ∧ B t x ≠ 0 ∧
      DifferentiableAt ℝ (E t) x ∧ DifferentiableAt ℝ (B t) x ∧
      DifferentiableAt ℝ (fun s => E s x) t ∧ DifferentiableAt ℝ (fun s => B s x) t ∧
      (∇ ⨯ E t) x = -∂ₜ (fun s => B s x) t ∧
      (∇ ⨯ B t) x = (1 : ℝ) • J t x + (1 : ℝ) • (1 : ℝ) • ∂ₜ (fun s => E s x) t := by
  intro E B J
  refine ⟨one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg (‖·‖) h; simp [E] at this
  · intro h; have := congrArg (‖·‖) h; simp [B] at this
  all_goals simp [E, B, J, Time.deriv_eq, curl_const]

/-- Test 2a: for `E = e₀`, `B = e₁`, `ε₀ = μ₀ = 1` the energy density is `1`. -/
example : emEnergyDensity 1 1 (e 0) (e 1) = 1 := by
  simp [emEnergyDensity]

/-- Test 2b: ... and the Poynting vector is `e₂ = e₀ × e₁`. -/
example : emPoyntingVector 1 (e 0) (e 1) = e 2 := by
  ext i
  fin_cases i <;> simp [emPoyntingVector, e, crossProduct]

/-- Test 2c: the energy density of a pure electric field is `ε₀ |E|² / 2`. -/
example (ε₀ μ₀ : ℝ) (E : EuclideanSpace ℝ (Fin 3)) :
    emEnergyDensity ε₀ μ₀ E 0 = ε₀ * ‖E‖ ^ 2 / 2 := by
  simp [emEnergyDensity]

/-- Test 3: a uniform current `j` charging the uniform field `E(t) = −(t/ε₀) j` (with `B = 0`):
the field energy grows at the Joule rate `∂ₜu = t |j|² / ε₀`. -/
private theorem charging_rate {ε₀ μ₀ : ℝ} (hε₀ : ε₀ ≠ 0) (hμ₀ : μ₀ ≠ 0)
    (j : EuclideanSpace ℝ (Fin 3))
    (t : Time) (x : Space) :
    ∂ₜ (fun s => emEnergyDensity ε₀ μ₀ (-(s.val / ε₀) • j) 0) t = t.val * ‖j‖ ^ 2 / ε₀ := by
  have hdE : ∂ₜ (fun s : Time => -(s.val / ε₀) • j) t = -(1 / ε₀) • j := by
    rw [Time.deriv_eq, fderiv_fun_smul (by fun_prop) (by fun_prop)]
    simp only [div_eq_inv_mul]
    rw [fderiv_fun_neg, fderiv_const_mul (by fun_prop)]
    simp [Time.fderiv_val]
  have H := poynting_theorem (ε₀ := ε₀) hμ₀ (fun s _ => -(s.val / ε₀) • j) (fun _ _ => 0)
    (fun _ _ => j) t x (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by simp [curl_const, Time.deriv_eq]) (by
      simp only [curl_const, Pi.zero_apply]
      rw [hdE, smul_smul, smul_smul]
      field_simp
      simp)
  simp only [emPoyntingVector, WithLp.ofLp_zero, map_zero, smul_zero, WithLp.toLp_zero,
    Space.div_const, Pi.zero_apply, add_zero] at H
  rw [H, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Test 3, concrete: `ε₀ = 2`, `μ₀ = 1`, `j = e₀` gives the Joule rate `t / 2`. -/
example (t : Time) (x : Space) :
    ∂ₜ (fun s => emEnergyDensity 2 1 (-(s.val / 2) • e 0) 0) t = t.val / 2 :=
  (charging_rate (ε₀ := 2) (μ₀ := 1) (by norm_num) (by norm_num) (e 0) t x).trans (by simp [e])

end Coelestis.Electromagnetism.Test.Poynting
