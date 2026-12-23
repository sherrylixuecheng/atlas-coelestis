import Coelestis.AdvancedQuantum.WignerTheorem

/-!
# Tests for QA-03 · Wigner's theorem

1. **The hypotheses can hold together** for a map that is not additive: on the qubit space `ℂ²`
   the map that flips the sign of one chosen vector `x₀` and fixes all other vectors preserves
   every transition probability.
2. **Known answers**: the conjugation `K` of coordinates in the standard basis of `ℂ²` sends
   `i·|0⟩` to `−i·|0⟩` and conjugates inner products; `e^{iπ} = −1` is the phase used in test 1;
   `K` satisfies the antilinear coefficient relation `AntiAt` in the standard basis.
3. **The theorems applied**: both converse directions (unitary with phases `0, π`, and the
   antiunitary `K`), and Wigner's theorem for these maps.
-/

set_option autoImplicit false

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace Coelestis.AdvancedQuantum.WignerTest

open Coelestis.AdvancedQuantum Coelestis.AdvancedQuantum.WignerAux

/-- The qubit space `ℂ²`. -/
private abbrev Qubit := EuclideanSpace ℂ (Fin 2)

/-- Flip the sign of `x₀` only; for `x₀ ≠ 0` this map is not additive (shown below). -/
private noncomputable def flip (x₀ : Qubit) (x : Qubit) : Qubit := by
  classical exact if x = x₀ then -x else x

/-- Test 2: `e^{iπ} = −1`. -/
private theorem exp_pi_I : Complex.exp ((Real.pi : ℝ) * I) = -1 := by
  rw [Complex.exp_mul_I]; simp

/-- `flip x₀` is the identity up to a phase `0` or `π` on each unit vector. -/
private theorem flip_phase (x₀ : Qubit) :
    ∀ x : Qubit, ‖x‖ = 1 →
      ∃ θ : ℝ, flip x₀ x = Complex.exp (θ * I) • (LinearIsometryEquiv.refl ℂ Qubit) x := by
  intro x _
  classical
  by_cases h : x = x₀
  · exact ⟨Real.pi, by simp [flip, h]⟩
  · exact ⟨0, by simp [flip, h]⟩

/-- Test 1 and 3: the hypothesis of Wigner's theorem holds for `flip x₀` (via the unitary
converse). -/
private theorem flip_preserves (x₀ : Qubit) :
    ∀ x y : Qubit, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪flip x₀ x, flip x₀ y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ :=
  transitionProbability_of_unitary _ _ (flip_phase x₀)

/-- `flip x₀` is not additive when `x₀ ≠ 0` (it is genuinely a map of states, not an
operator). -/
example (x₀ : Qubit) (h : x₀ ≠ 0) : flip x₀ (x₀ + x₀) ≠ flip x₀ x₀ + flip x₀ x₀ := by
  classical
  have h2 : x₀ + x₀ ≠ x₀ := fun e => h (by simpa using e)
  simp only [flip, h2, ite_false, ite_true]
  intro e
  apply h
  have h4 : (4 : ℂ) • x₀ = 0 := by
    rw [show (4 : ℂ) • x₀ = (x₀ + x₀) - (-x₀ + -x₀) by module, e, sub_self]
  exact (smul_eq_zero.1 h4).resolve_left (by norm_num)

/-- Test 3: Wigner's theorem applies to `flip x₀`. -/
example (x₀ : Qubit) :
    (∃ U : Qubit ≃ₗᵢ[ℂ] Qubit, ∀ x : Qubit, ‖x‖ = 1 →
        ∃ θ : ℝ, flip x₀ x = Complex.exp (θ * I) • U x) ∨
    (∃ U : Qubit ≃ₗᵢ⋆[ℂ] Qubit, ∀ x : Qubit, ‖x‖ = 1 →
        ∃ θ : ℝ, flip x₀ x = Complex.exp (θ * I) • U x) :=
  wigner_theorem _ (flip_preserves x₀)

/-- A concrete antiunitary: complex conjugation of coordinates in the standard basis of `ℂ²`. -/
private noncomputable def K : Qubit ≃ₗᵢ⋆[ℂ] Qubit := conjOf (EuclideanSpace.basisFun (Fin 2) ℂ)

/-- Test 2: `K (i·|0⟩) = −i·|0⟩`. -/
example : K (I • EuclideanSpace.single 0 1) = (-I) • EuclideanSpace.single 0 1 := by
  rw [LinearIsometryEquiv.map_smulₛₗ, Complex.conj_I]
  congr 1
  apply eq_of_inner_basis (EuclideanSpace.basisFun (Fin 2) ℂ)
  intro k
  rw [K, inner_conjOf]
  fin_cases k <;> simp [EuclideanSpace.inner_single_left]

/-- Test 2: `K` conjugates inner products, `⟨K x, K y⟩ = conj ⟨x, y⟩`. -/
example (x y : Qubit) : ⟪K x, K y⟫_ℂ = conj ⟪x, y⟫_ℂ := inner_conjOf_conjOf _ x y

/-- Test 3: the antiunitary `K` preserves transition probabilities (antiunitary converse). -/
private theorem K_preserves :
    ∀ x y : Qubit, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪K x, K y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ :=
  transitionProbability_of_antiunitary (fun x => K x) K
    (fun x _ => ⟨0, by simp⟩)

/-- Test 3: Wigner's theorem applies to `K`. -/
example :
    (∃ U : Qubit ≃ₗᵢ[ℂ] Qubit, ∀ x : Qubit, ‖x‖ = 1 →
        ∃ θ : ℝ, K x = Complex.exp (θ * I) • U x) ∨
    (∃ U : Qubit ≃ₗᵢ⋆[ℂ] Qubit, ∀ x : Qubit, ‖x‖ = 1 →
        ∃ θ : ℝ, K x = Complex.exp (θ * I) • U x) :=
  wigner_theorem (fun x => K x) K_preserves

/-- Test 2: `K` is a Wigner map in the sense of the module's `IsWigner`. -/
example : IsWigner (fun x : Qubit => K x) := K_preserves

/-- Test 2: `K` satisfies the antilinear coefficient relation in the standard basis:
`conj ⟨e₀, K x⟩ ⟨eⱼ, K x⟩ = conj (conj ⟨e₀, x⟩ ⟨eⱼ, x⟩)`. -/
example (j : Fin 2) :
    AntiAt (EuclideanSpace.basisFun (Fin 2) ℂ) (EuclideanSpace.basisFun (Fin 2) ℂ) 0
      (fun x : Qubit => K x) j := by
  intro x _
  simp only [K, inner_conjOf, map_mul, Complex.conj_conj]

end Coelestis.AdvancedQuantum.WignerTest
