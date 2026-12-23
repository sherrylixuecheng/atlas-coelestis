import Coelestis.Electromagnetism.MaxwellStress

/-!
# Tests for EL-09 · Maxwell stress tensor and conservation of field momentum

1. **The hypotheses can hold together** (the statements are not vacuous):
   - uniform static fields `E = e₀`, `B = e₁` with `ρ = 0`, `J = 0` satisfy all four Maxwell
     equations (both sides zero) with nonzero field momentum `ε₀ E × B = e₂`;
   - a uniform current `J = j` charging the uniform field `E(t) = −(t/ε₀) j` in a uniform
     magnetic field `B = b` (`ρ = 0`) satisfies them with a nonzero current.
2. **Known answers**, computed directly from the definitions, not through the theorems:
   - for a pure field `E = e₀` with `ε₀ = 1`, `T = diag(½, −½, −½)`: tension `ε₀|E|²/2` along the
     field line and pressure `ε₀|E|²/2` across it, off-diagonal entries zero;
   - for `E = e₀`, `B = e₁` with `ε₀ = 1`, the momentum density is `e₂`, and the Lorentz force
     density of `ρ = 1`, `J = e₀` in these fields is `e₀ + e₂`.
3. **A worked consequence** (through `field_momentum_conservation`): in the second witness the
   stress is uniform, so `Σ_j ∂_j T_ij = 0` and all the momentum the field gives the current through
   the force `J × B` comes out of the field momentum: `∂ₜ g = −j × b`.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.MaxwellStressTest

open Coelestis.Electromagnetism Space Time Matrix
open scoped InnerProductSpace

/-- The unit coordinate vectors of Euclidean 3-space. -/
private noncomputable abbrev e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

/-- Test 1a: uniform static fields `E = e₀`, `B = e₁`, `ρ = 0`, `J = 0` satisfy all hypotheses of
`field_momentum_conservation` at every point with `ε₀ = μ₀ = 1`, and carry momentum `e₂ ≠ 0`. -/
example (t : Time) (x : Space) :
    let E : Time → Space → EuclideanSpace ℝ (Fin 3) := fun _ _ => e 0
    let B : Time → Space → EuclideanSpace ℝ (Fin 3) := fun _ _ => e 1
    let J : Time → Space → EuclideanSpace ℝ (Fin 3) := fun _ _ => 0
    let ρ : Time → Space → ℝ := fun _ _ => 0
    (1 : ℝ) ≠ 0 ∧ emMomentumDensity 1 (E t x) (B t x) = e 2 ∧
      DifferentiableAt ℝ (E t) x ∧ DifferentiableAt ℝ (B t) x ∧
      DifferentiableAt ℝ (fun s => E s x) t ∧ DifferentiableAt ℝ (fun s => B s x) t ∧
      (∇ ⬝ E t) x = ρ t x / 1 ∧ (∇ ⬝ B t) x = 0 ∧
      (∇ ⨯ E t) x = -∂ₜ (fun s => B s x) t ∧
      (∇ ⨯ B t) x = (1 : ℝ) • J t x + (1 : ℝ) • (1 : ℝ) • ∂ₜ (fun s => E s x) t := by
  intro E B J ρ
  refine ⟨one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [E, B, emMomentumDensity, e, crossProduct]
  all_goals simp [E, B, J, ρ, Time.deriv_eq, curl_const, Space.div_const]

/-- The time derivative of the charging field `E(t) = −(t/ε₀) j`. -/
private lemma deriv_chargingField (ε₀ : ℝ) (j : EuclideanSpace ℝ (Fin 3)) (t : Time) :
    ∂ₜ (fun s : Time => -(s.val / ε₀) • j) t = -(1 / ε₀) • j := by
  rw [Time.deriv_eq, fderiv_fun_smul (by fun_prop) (by fun_prop)]
  simp only [div_eq_inv_mul]
  rw [fderiv_fun_neg, fderiv_const_mul (by fun_prop)]
  simp [Time.fderiv_val]

/-- Test 1b: a uniform current `j` charging `E(t) = −(t/ε₀) j` in a uniform field `B = b`, with
`ρ = 0`, satisfies the four Maxwell equations at every point (any `ε₀ ≠ 0`, `μ₀`). -/
example {ε₀ μ₀ : ℝ} (hε₀ : ε₀ ≠ 0) (j b : EuclideanSpace ℝ (Fin 3)) (t : Time) (x : Space) :
    let E : Time → Space → EuclideanSpace ℝ (Fin 3) := fun s _ => -(s.val / ε₀) • j
    let B : Time → Space → EuclideanSpace ℝ (Fin 3) := fun _ _ => b
    let J : Time → Space → EuclideanSpace ℝ (Fin 3) := fun _ _ => j
    let ρ : Time → Space → ℝ := fun _ _ => 0
    (∇ ⬝ E t) x = ρ t x / ε₀ ∧ (∇ ⬝ B t) x = 0 ∧
      (∇ ⨯ E t) x = -∂ₜ (fun s => B s x) t ∧
      (∇ ⨯ B t) x = μ₀ • J t x + μ₀ • ε₀ • ∂ₜ (fun s => E s x) t := by
  intro E B J ρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [E, ρ, Space.div_const]
  · simp [B, Space.div_const]
  · simp [E, B, curl_const, Time.deriv_eq]
  · simp only [B, J, E, curl_const, Pi.zero_apply]
    rw [deriv_chargingField, smul_smul, smul_smul]
    field_simp
    simp

/-- Test 2a: for a pure field `E = e₀` (`ε₀ = 1`, `B = 0`) the stress tensor is
`diag(½, −½, −½)`. -/
example (μ₀ : ℝ) : maxwellStress 1 μ₀ (e 0) 0 = Matrix.diagonal ![1 / 2, -1 / 2, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [maxwellStress, e, Matrix.diagonal] <;> norm_num

/-- Test 2b: for `E = e₀`, `B = e₁`, `ε₀ = 1` the field momentum density is `e₂`. -/
example : emMomentumDensity 1 (e 0) (e 1) = e 2 := by
  ext i
  fin_cases i <;> simp [emMomentumDensity, e, crossProduct]

/-- Test 2c: the Lorentz force density of `ρ = 1`, `J = e₀` in `E = e₀`, `B = e₁` is `e₀ + e₂`. -/
example : lorentzForceDensity 1 (e 0) (e 0) (e 1) = e 0 + e 2 := by
  ext i
  fin_cases i <;> simp [lorentzForceDensity, e, crossProduct]

/-- Test 3: in the charging-current witness the stress is uniform, so the field momentum decreases
at exactly the rate the magnetic force `J × B` pushes the current: `∂ₜ g = −j × b`. -/
private lemma charging_momentum_rate {ε₀ μ₀ : ℝ} (hε₀ : ε₀ ≠ 0) (hμ₀ : μ₀ ≠ 0) (j b : EuclideanSpace ℝ (Fin 3)) (t : Time)
    (x : Space) (i : Fin 3) :
    ∂ₜ (fun s => emMomentumDensity ε₀ (-(s.val / ε₀) • j) b) t i = -(j.ofLp ⨯₃ b.ofLp) i := by
  have H := field_momentum_conservation hε₀ hμ₀ (fun s _ => -(s.val / ε₀) • j) (fun _ _ => b)
    (fun _ _ => j) (fun _ _ => 0) t x (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by simp [Space.div_const]) (by simp [Space.div_const])
    (by simp [curl_const, Time.deriv_eq]) (by
      simp only [curl_const, Pi.zero_apply]
      rw [deriv_chargingField, smul_smul, smul_smul]
      field_simp
      simp) i
  simp only at H
  rw [H]
  simp [Space.deriv, lorentzForceDensity]

/-- Test 3, concrete: `ε₀ = μ₀ = 1`, `j = e₀`, `b = e₁`; the field momentum along `e₂` falls at
unit rate, `∂ₜ g₂ = −(e₀ × e₁)₂ = −1`. -/
example (t : Time) (x : Space) :
    ∂ₜ (fun s => emMomentumDensity 1 (-(s.val / 1) • e 0) (e 1)) t 2 = -1 := by
  rw [charging_momentum_rate one_ne_zero one_ne_zero (e 0) (e 1) t x 2]
  simp [e, crossProduct]

end Coelestis.Electromagnetism.MaxwellStressTest
