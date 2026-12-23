import Coelestis.Microstructure.GrooveEnergyUniqueness
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Coelestis.Microstructure Set MeasureTheory Filter
open scoped Topology

-- The flat profile realizes the homogeneous boundary and decay assumptions.
example : (∫ _x : ℝ in Ioi 0, (0 : ℝ) * 0) = ∫ _x : ℝ in Ioi 0, (0 : ℝ)^2 := by
  apply groove_biharmonic_energy (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  · intro x _
    exact ⟨hasDerivAt_const x 0, hasDerivAt_const x 0, hasDerivAt_const x 0, hasDerivAt_const x 0⟩
  · rfl
  · rfl
  · simp [Pi.mul_def]
  · simp [Pi.mul_def]
  · simp [Pi.mul_def]
  · simp [Pi.mul_def]
  · simp [Pi.mul_def]

/-! A non-degenerate profile: `u = (3 + 3x + x²) e^{-x}` has root slope and root flux zero,
and its derivatives stay of the form `(a + b x + c x²) e^{-x}`. -/

/-- Quadratic polynomial times `e^{-x}`. -/
private noncomputable def prof (a b c x : ℝ) : ℝ := (a + b * x + c * (x * x)) * Real.exp (-x)

private theorem prof_deriv (a b c x : ℝ) :
    HasDerivAt (prof a b c) (prof (b - a) (2 * c - b) (-c) x) x := by
  have hP : HasDerivAt (fun y : ℝ => a + b * y + c * (y * y)) (b * 1 + c * (1 * x + x * 1)) x :=
    (((hasDerivAt_id' x).const_mul b).const_add a).add
      (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul c)
  have h : HasDerivAt (fun y : ℝ => (a + b * y + c * (y * y)) * Real.exp (-y))
      ((b * 1 + c * (1 * x + x * 1)) * Real.exp (-x) +
        (a + b * x + c * (x * x)) * (Real.exp (-x) * -1)) x :=
    hP.mul (hasDerivAt_neg' x).exp
  exact h.congr_deriv (by simp only [prof]; ring)

private theorem prof_deriv' (a b c a' b' c' x : ℝ) (ha : a' = b - a) (hb : b' = 2 * c - b)
    (hc : c' = -c) : HasDerivAt (prof a b c) (prof a' b' c' x) x := by
  subst ha hb hc
  exact prof_deriv a b c x

private theorem prof_tendsto (a b c : ℝ) : Tendsto (prof a b c) atTop (𝓝 0) := by
  have h := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul a).add
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul b)).add
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul c)
  rw [show a * 0 + b * 0 + c * 0 = (0 : ℝ) by ring] at h
  refine h.congr fun x => ?_
  simp only [prof]
  ring

private theorem integrableOn_pow_exp (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-2 * x)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) (b := 2)
    (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith) (by norm_num) (by norm_num)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one]

private theorem integrableOn_prof_mul (a b c a' b' c' : ℝ) :
    IntegrableOn (prof a b c * prof a' b' c') (Ioi 0) := by
  have I : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k * Real.exp (-2 * x))
      (volume.restrict (Ioi 0)) := fun k => integrableOn_pow_exp k
  have hsum := (I 0).const_mul (a * a')
  have hsum := hsum.add ((I 1).const_mul (a * b' + b * a'))
  have hsum := hsum.add ((I 2).const_mul (a * c' + b * b' + c * a'))
  have hsum := hsum.add ((I 3).const_mul (b * c' + c * b'))
  have hsum := hsum.add ((I 4).const_mul (c * c'))
  refine IntegrableOn.congr_fun hsum (fun x _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Pi.mul_apply, prof]
  rw [show Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) by
    rw [← Real.exp_add]
    congr 1
    ring]
  ring

/-- Known answer: the profile starts at height `3`. -/
example : prof 3 3 1 0 = 3 := by
  norm_num [prof]

/-- MK-30 applied to the nonzero profile `u = (3 + 3x + x²) e^{-x}`, with every hypothesis
(derivative chain, root slope and flux, integrability, far-field decay) discharged. -/
example : (∫ x in Ioi 0, prof 3 3 1 x * prof 3 (-5) 1 x) =
    ∫ x in Ioi 0, (prof (-1) (-1) 1 x) ^ 2 := by
  have hfar₀ := (prof_tendsto 3 3 1).mul (prof_tendsto 0 3 (-1))
  have hfar₁ := (prof_tendsto 0 (-1) (-1)).mul (prof_tendsto (-1) (-1) 1)
  rw [mul_zero] at hfar₀ hfar₁
  exact groove_biharmonic_energy (prof 3 3 1) (prof 0 (-1) (-1)) (prof (-1) (-1) 1)
    (prof 0 3 (-1)) (prof 3 (-5) 1)
    (fun x _ => ⟨prof_deriv' 3 3 1 0 (-1) (-1) x (by norm_num) (by norm_num) (by norm_num),
      prof_deriv' 0 (-1) (-1) (-1) (-1) 1 x (by norm_num) (by norm_num) (by norm_num),
      prof_deriv' (-1) (-1) 1 0 3 (-1) x (by norm_num) (by norm_num) (by norm_num),
      prof_deriv' 0 3 (-1) 3 (-5) 1 x (by norm_num) (by norm_num) (by norm_num)⟩)
    (by norm_num [prof]) (by norm_num [prof])
    (integrableOn_prof_mul 3 3 1 3 (-5) 1) (integrableOn_prof_mul 0 (-1) (-1) 0 3 (-1))
    (integrableOn_prof_mul (-1) (-1) 1 (-1) (-1) 1) hfar₀ hfar₁
