import Coelestis.AdvancedQuantum.JostPhaseShift

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Real

namespace Coelestis.AdvancedQuantum

/-- Known answer: with no potential, `F ≡ -1` (argument `π`), so the exterior wave is the free
wave `sin(k r)/k`, i.e. amplitude `1/k` and phase shift `0`. -/
example (R : ℝ) (hR : 0 ≤ R) (k : ℝ) (hk : 0 < k) (r : ℝ) :
    exteriorRegularSolution R (fun _ => 0) k r = ((1 / k * Real.sin (k * r) : ℝ) : ℂ) := by
  have hF : jostFunction R (fun _ => 0) (k : ℂ) = -1 := by
    rw [jostFunction_eq_neg_one_sub_integral R _ hR continuousOn_const k]
    simp
  have h := exteriorRegularSolution_eq_sin R (fun _ => 0) hR continuousOn_const
    (fun _ _ => by simp) k hk π (by rw [hF]; simp [exp_pi_mul_I]) r
  rw [h, hF]
  simp

/-- Known answer: for `V = 0` the phase shift `δ ≡ 0` with amplitude `1/k` describes the exterior
wave, and the theorem returns `δ(0+) - δ(∞) = 0`: no bound state and no threshold zero. -/
example (R : ℝ) (hR : 0 ≤ R) :
    Set.ncard {k : ℂ | 0 < k.im ∧ jostFunction R (fun _ => 0) k = 0} = 0 := by
  have hF : ∀ k : ℂ, jostFunction R (fun _ => 0) k = -1 := fun k => by
    rw [jostFunction_eq_neg_one_sub_integral R _ hR continuousOn_const k]
    simp
  obtain ⟨a, b, ha, hb, h⟩ := phaseShift_levinson R (fun _ => 0) hR continuousOn_const
    (fun _ _ => by simp) (fun _ => 0) (fun k => 1 / k) continuousOn_const
    (fun k hk => by positivity)
    (fun k hk r _ => by
      rw [exteriorRegularSolution_eq_sin R (fun _ => 0) hR continuousOn_const
        (fun _ _ => by simp) k hk π (by rw [hF]; simp [exp_pi_mul_I]) r, hF]
      simp)
  have ha0 : a = 0 := tendsto_nhds_unique ha tendsto_const_nhds
  have hb0 : b = 0 := tendsto_nhds_unique hb tendsto_const_nhds
  set N := Set.ncard {k : ℂ | 0 < k.im ∧ jostFunction R (fun _ => 0) k = 0} with hNdef
  have hif : (if jostFunction R (fun _ => 0) 0 = 0 then (1 : ℝ) / 2 else 0) = 0 := by
    rw [hF]; norm_num
  rw [ha0, hb0, hif] at h
  have h' : π * (N : ℝ) = 0 := by linarith
  rcases mul_eq_zero.mp h' with h'' | h''
  · exact absurd h'' Real.pi_ne_zero
  · exact_mod_cast h''

/-- Witness: the square well `V = -2` on `[0, 3π/4]` has the bound state `k = i`
(`φ(i, r) = sin r`). A continuous phase shift with positive amplitude exists, and Levinson's
theorem gives `δ(0+) - δ(∞) ≥ π`. -/
example : ∃ δ A : ℝ → ℝ, ContinuousOn δ (Ioi 0) ∧ (∀ k : ℝ, 0 < k → 0 < A k) ∧
    ∃ δ₀ δ₁ : ℝ, Tendsto δ (𝓝[>] 0) (𝓝 δ₀) ∧ Tendsto δ atTop (𝓝 δ₁) ∧ π ≤ δ₀ - δ₁ := by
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
  obtain ⟨δ, A, hδc, hA⟩ := exists_continuous_phaseShift R _ hR continuousOn_const hReal
  obtain ⟨a, b, ha, hb, h⟩ := phaseShift_levinson R _ hR continuousOn_const hReal δ A hδc
    (fun k hk => (hA k hk).1) (fun k hk => (hA k hk).2)
  refine ⟨δ, A, hδc, fun k hk => (hA k hk).1, a, b, ha, hb, ?_⟩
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
