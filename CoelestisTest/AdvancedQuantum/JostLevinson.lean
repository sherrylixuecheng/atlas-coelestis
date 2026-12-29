import Coelestis.AdvancedQuantum.JostLevinson

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Real

namespace Coelestis.AdvancedQuantum

/-- Known answer: with no potential, `F ≡ -1`, the constant `θ = π` is a continuous argument,
there are no bound states and no threshold zero, and the theorem gives winding `0`. -/
example (R : ℝ) (hR : 0 ≤ R) : ∃ θ₀ θ₁ : ℝ, Tendsto (fun _ : ℝ => π) (𝓝[>] 0) (𝓝 θ₀) ∧
    Tendsto (fun _ : ℝ => π) atTop (𝓝 θ₁) ∧ θ₁ - θ₀ = 0 := by
  have hF : ∀ k : ℂ, jostFunction R (fun _ => 0) k = -1 := fun k => by
    rw [jostFunction_eq_neg_one_sub_integral R _ hR continuousOn_const k]
    simp
  obtain ⟨a, b, ha, hb, h⟩ := jostFunction_levinson R (fun _ => 0) hR continuousOn_const
    (fun _ _ => by simp) (fun _ => π) continuousOn_const
    (fun k _ => by rw [hF]; simp [exp_pi_mul_I])
  refine ⟨a, b, ha, hb, ?_⟩
  simpa [hF] using h

/-- Witness: the square well `V = -2` on `[0, 3π/4]` has the bound state `k = i`
(`φ(i, r) = sin r`). A continuous argument `θ` of its Jost function exists, and the Levinson
count gives `θ(∞) - θ(0+) ≥ π`. -/
example : ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧
    (∀ k : ℝ, 0 < k → jostFunction (π - π / 4) (fun _ => -2) k =
      ‖jostFunction (π - π / 4) (fun _ => -2) k‖ * exp (θ k * I)) ∧
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧ π ≤ θ₁ - θ₀ := by
  let R := π - π / 4
  have hR : 0 ≤ R := by dsimp [R]; linarith [Real.pi_pos]
  have hReal : ∀ r ∈ Icc 0 R, ((fun _ => (-2 : ℂ)) r).im = 0 := fun _ _ => by simp
  have hSolution := regularSolution_unique R (fun _ => -2) hR continuousOn_const (I * (1 : ℝ))
    (fun r => (Real.sin r : ℂ)) (fun r => (Real.cos r : ℂ)) (by simp) (by simp)
    (fun r _ => (Real.hasDerivAt_sin r).ofReal_comp.hasDerivWithinAt)
    (fun r _ => by
      have h := (Real.hasDerivAt_cos r).ofReal_comp.hasDerivWithinAt (s := Icc 0 R)
      convert h using 1
      simp only [Complex.ofReal_one, mul_one, I_sq, Complex.ofReal_neg]
      ring)
    R ⟨hR, le_rfl⟩
  have hJost : jostFunction R (fun _ => -2) (I * (1 : ℝ)) = 0 := by
    rw [jostFunction_imaginary_eq_zero_iff, ← hSolution.1, ← hSolution.2]
    simp [R, Real.sin_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  obtain ⟨θ, hθc, hθ⟩ := jostFunction_continuous_arg_exists R _ hR continuousOn_const hReal
  obtain ⟨a, b, ha, hb, h⟩ := jostFunction_levinson R _ hR continuousOn_const hReal θ hθc hθ
  refine ⟨θ, hθc, hθ, a, b, ha, hb, ?_⟩
  have hfin := jostFunction_upper_zeros_finite R _ hR continuousOn_const hReal
  have hpos : 0 < Set.ncard {k : ℂ | 0 < k.im ∧ jostFunction R (fun _ => -2) k = 0} :=
    (Set.ncard_pos hfin).mpr ⟨I * (1 : ℝ), by simp, hJost⟩
  have hN : (1 : ℝ) ≤ Set.ncard {k : ℂ | 0 < k.im ∧ jostFunction R (fun _ => -2) k = 0} := by
    exact_mod_cast hpos
  have he : (0 : ℝ) ≤ if jostFunction R (fun _ => -2) 0 = 0 then 1 / 2 else 0 := by
    split_ifs <;> norm_num
  rw [h]
  nlinarith [Real.pi_pos]

end Coelestis.AdvancedQuantum
