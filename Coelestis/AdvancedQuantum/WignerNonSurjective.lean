import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Trigonometric

/-!
# QA-03 · Finite dimension cannot be dropped from Wigner's theorem

Setting: a complex Hilbert space with a Hilbert basis indexed by `ℕ`. The unilateral shift
preserves all transition moduli, but it is not a phase times a surjective linear or conjugate-linear
isometry. Hence `wigner_theorem`, whose conclusion provides such a surjective isometry, is false
when `FiniteDimensional ℂ E` is removed.

Proof idea. If `S x` is a phase times `U x` on unit vectors and `U` is onto, then `S` is onto up to
phases; since `S` is linear, it is onto. The shift misses the zeroth basis vector.

Catalogue id QA-03. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.AdvancedQuantum

/-- A linear isometry that agrees up to phases on unit vectors with a surjective norm-preserving map
is surjective. -/
private theorem surjective_of_phase_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : E →ₗᵢ[ℂ] E) (U : E → E) (hSurj : Function.Surjective U) (hNorm : ∀ x, ‖U x‖ = ‖x‖)
    (hPhase : ∀ x, ‖x‖ = 1 → ∃ θ : ℝ, S x = Complex.exp (θ * Complex.I) • U x) :
    Function.Surjective S := by
  intro z
  by_cases hz : z = 0
  · exact ⟨0, by rw [map_zero, hz]⟩
  have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  obtain ⟨y, hy⟩ := hSurj ((‖z‖ : ℂ)⁻¹ • z)
  have hyNorm : ‖y‖ = 1 := by
    rw [← hNorm y, hy, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)
  obtain ⟨θ, hθ⟩ := hPhase y hyNorm
  refine ⟨((‖z‖ : ℂ) * (Complex.exp (θ * Complex.I))⁻¹) • y, ?_⟩
  rw [map_smul, hθ, hy, smul_smul, smul_smul]
  have h : (‖z‖ : ℂ) * (Complex.exp (θ * Complex.I))⁻¹ * Complex.exp (θ * Complex.I) *
      (‖z‖ : ℂ)⁻¹ = 1 := by
    rw [inv_mul_cancel_right₀ (Complex.exp_ne_zero _), mul_inv_cancel₀ hz']
  rw [h, one_smul]

/-- **QA-03 · Obstruction.** A linear isometry that is not onto preserves transition moduli and
violates both alternatives of `wigner_theorem`. -/
theorem nonsurjective_isometry_not_wigner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : E →ₗᵢ[ℂ] E) (hNotSurj : ¬ Function.Surjective S) :
    (∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪S x, S y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) ∧
      ¬ ((∃ U : E ≃ₗᵢ[ℂ] E, ∀ x, ‖x‖ = 1 →
            ∃ θ : ℝ, S x = Complex.exp (θ * Complex.I) • U x) ∨
          (∃ U : E ≃ₗᵢ⋆[ℂ] E, ∀ x, ‖x‖ = 1 →
            ∃ θ : ℝ, S x = Complex.exp (θ * Complex.I) • U x)) := by
  refine ⟨fun x y _ _ => by rw [S.inner_map_map], ?_⟩
  rintro (⟨U, hU⟩ | ⟨U, hU⟩)
  · exact hNotSurj (surjective_of_phase_eq S U U.surjective U.norm_map hU)
  · exact hNotSurj (surjective_of_phase_eq S U U.surjective U.norm_map hU)

/-- **QA-03 · The shift.** On every Hilbert space with a Hilbert basis indexed by `ℕ` there is a
linear isometry that is not onto. -/
theorem exists_nonsurjective_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (b : HilbertBasis ℕ ℂ E) :
    ∃ S : E →ₗᵢ[ℂ] E, ¬ Function.Surjective S := by
  have hw : Orthonormal ℂ (fun n : ℕ => b (n + 1)) :=
    b.orthonormal.comp (fun n : ℕ => n + 1) (add_left_injective 1)
  let shift : lp (fun _ : ℕ => ℂ) 2 →ₗᵢ[ℂ] E := hw.orthogonalFamily.linearIsometry
  refine ⟨shift.comp b.repr.toLinearIsometry, fun hSurj => ?_⟩
  obtain ⟨x, hx⟩ := hSurj (b 0)
  have hSum := hw.orthogonalFamily.hasSum_linearIsometry (b.repr x)
  have hZero : ∀ n : ℕ,
      ⟪b 0, (LinearIsometry.toSpanSingleton ℂ E (hw.1 n)) (b.repr x n)⟫_ℂ = 0 := by
    intro n
    rw [LinearIsometry.toSpanSingleton_apply, inner_smul_right,
      b.orthonormal.2 (Nat.succ_ne_zero n).symm, mul_zero]
  have hInner := (innerSL ℂ (b 0)).hasSum hSum
  have hEq : ⟪b 0, hw.orthogonalFamily.linearIsometry (b.repr x)⟫_ℂ = 0 := by
    refine hInner.unique ?_
    simpa only [innerSL_apply_apply, hZero] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  have hx' : hw.orthogonalFamily.linearIsometry (b.repr x) = b 0 := hx
  rw [hx', inner_self_eq_norm_sq_to_K, b.orthonormal.1 0] at hEq
  norm_num at hEq

/-- **QA-03 · Counterexample.** `wigner_theorem` fails on `ℓ²(ℕ)`: its hypothesis holds for some map
for which neither alternative holds. -/
theorem wigner_theorem_false_on_l2 :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 → lp (fun _ : ℕ => ℂ) 2,
      (∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) ∧
        ¬ ((∃ U : lp (fun _ : ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2, ∀ x, ‖x‖ = 1 →
              ∃ θ : ℝ, T x = Complex.exp (θ * Complex.I) • U x) ∨
            (∃ U : lp (fun _ : ℕ => ℂ) 2 ≃ₗᵢ⋆[ℂ] lp (fun _ : ℕ => ℂ) 2, ∀ x, ‖x‖ = 1 →
              ∃ θ : ℝ, T x = Complex.exp (θ * Complex.I) • U x)) := by
  obtain ⟨S, hS⟩ := exists_nonsurjective_isometry
      (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2))
  exact ⟨S, nonsurjective_isometry_not_wigner S hS⟩

end Coelestis.AdvancedQuantum
