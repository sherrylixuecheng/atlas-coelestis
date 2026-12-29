import Coelestis.Electromagnetism.LorenzGaugePlaneWave

/-!
# Lorenz gauge for a null Fourier mode (EL-07)

Theory. Lorenz gauge condition `∂_μ A^μ = 0` in flat mostly-plus coordinates for a real mode
`A^i = a_i cos (k · x)`. EL-46 treats covectors with `k² ≠ 0`.

Main results.
* `lorenz_gauge_null_mode`: for `k² = 0`, `k ≠ 0` the gauge function
  `χ = -(k · a)/(2 |k|²_eucl) (Σ s_i k_i x_i) cos (k · x)`, with `s` the metric signs, brings the
  mode to Lorenz gauge. The amplitude grows linearly.
* `lorenz_gauge_null_mode_no_sinusoidal`: for `k² = 0`, `k · a ≠ 0` no gauge function
  `α sin (k · x) + β cos (k · x)` works. So the hypothesis `k² ≠ 0` of
  `lorenz_gauge_nonnul_mode` cannot be dropped for gauge functions of that form.
Together with EL-46 and the trivial case `k = 0`, every plane-wave mode has a Lorenz gauge.

Proof sketch. With `μ(x) = Σ s_i k_i x_i` one has `∂_i μ = s_i k_i`; the wave operator applied to
`μ cos (k · x)` gives `-2 |k|²_eucl sin (k · x)` when `k² = 0`. It annihilates `sin` and `cos`.

Not covered: superpositions and general potentials (EL-52), curved backgrounds.

Catalogue id: EL-07. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

private noncomputable def lorenzLinear {n : ℕ} (k x : Fin n → ℝ) : ℝ := ∑ j, k j * x j

private theorem lorenz_linear_shift {n : ℕ} (k x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    lorenzLinear k (x + t • Pi.single i 1) = lorenzLinear k x + t * k i := by
  unfold lorenzLinear
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  simp [Pi.single_apply, mul_ite, mul_left_comm, mul_comm]

private theorem lorenz_linear_trig {n : ℕ} (k x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => Real.cos (lorenzLinear k (x + t • Pi.single i 1)))
      (-(Real.sin (lorenzLinear k x)) * k i) 0 ∧
    HasDerivAt (fun t : ℝ => Real.sin (lorenzLinear k (x + t • Pi.single i 1)))
      (Real.cos (lorenzLinear k x) * k i) 0 := by
  have hArg : HasDerivAt (fun t : ℝ => lorenzLinear k (x + t • Pi.single i 1)) (k i) 0 := by
    simp_rw [lorenz_linear_shift]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (k i)).const_add (lorenzLinear k x)
  have hEval : lorenzLinear k (x + (0 : ℝ) • Pi.single i 1) = lorenzLinear k x := by simp
  have hc := HasDerivAt.comp (h₂ := Real.cos) (h := fun t : ℝ => lorenzLinear k (x + t • Pi.single i 1))
    0 (Real.hasDerivAt_cos _) hArg
  have hs := HasDerivAt.comp (h₂ := Real.sin) (h := fun t : ℝ => lorenzLinear k (x + t • Pi.single i 1))
    0 (Real.hasDerivAt_sin _) hArg
  rw [hEval] at hc hs
  exact ⟨hc, hs⟩

/-- **Null modes have a linearly growing Lorenz gauge.** -/
theorem lorenz_gauge_null_mode {n : ℕ} (k a : Fin n → ℝ) (hk : k ≠ 0)
    (hNull : (∑ i, lorenzSign i * k i ^ 2) = 0) :
    let phase := fun x : Fin n → ℝ => ∑ i, k i * x i
    let ramp := fun x : Fin n → ℝ => ∑ i, (lorenzSign i * k i) * x i
    let gauge := fun x => (-(∑ i, k i * a i) / (2 * ∑ i, k i ^ 2)) *
      (ramp x * Real.cos (phase x))
    let transformed := fun i x => a i * Real.cos (phase x) + lorenzSign i * lorenzPartial gauge x i
    ∀ x, ∑ i, lorenzPartial (transformed i) x i = 0 := by
  intro phase ramp gauge transformed x
  let c := -(∑ i, k i * a i) / (2 * ∑ i, k i ^ 2)
  let w := fun i => lorenzSign i * k i
  have hPartial (y : Fin n → ℝ) (i : Fin n) :
      lorenzPartial gauge y i = c * (w i * Real.cos (phase y) - ramp y * k i * Real.sin (phase y)) := by
    let b := lorenzLinear w y
    let θ := lorenzLinear k y
    have hRamp : HasDerivAt (fun t : ℝ => lorenzLinear w (y + t • Pi.single i 1)) (w i) 0 := by
      simp_rw [lorenz_linear_shift]
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (w i)).const_add b
    have hTrig := lorenz_linear_trig k y i
    unfold lorenzPartial
    change deriv (fun t : ℝ =>
      c * (lorenzLinear w (y + t • Pi.single i 1) * Real.cos (lorenzLinear k (y + t • Pi.single i 1)))) 0 = _
    have hD := (hRamp.mul hTrig.1).const_mul c
    convert hD.deriv using 1
    simp only [zero_smul, add_zero, phase, ramp, lorenzLinear, w]
    ring
  have hTrans (i : Fin n) :
      lorenzPartial (transformed i) x i = -(a i * k i) * Real.sin (phase x) +
        lorenzSign i * c * (-(2 * w i * k i) * Real.sin (phase x) -
          ramp x * k i ^ 2 * Real.cos (phase x)) := by
    have hTrig := lorenz_linear_trig k x i
    have hRamp : HasDerivAt (fun t : ℝ => ramp (x + t • Pi.single i 1)) (w i) 0 := by
      change HasDerivAt (fun t : ℝ => lorenzLinear w (x + t • Pi.single i 1)) (w i) 0
      simp_rw [lorenz_linear_shift]
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (w i)).const_add (ramp x)
    have hSecond := (((hTrig.1.const_mul (w i)).sub ((hRamp.mul_const (k i)).mul hTrig.2)).const_mul c).const_mul (lorenzSign i)
    have hD := (hTrig.1.const_mul (a i)).add hSecond
    unfold lorenzPartial
    simp only [transformed, hPartial]
    convert hD.deriv using 1
    · rfl
    · simp only [zero_smul, add_zero, lorenzLinear, phase]
      ring
  simp_rw [hTrans]
  have hSign (i : Fin n) : lorenzSign i * lorenzSign i = 1 := by
    unfold lorenzSign
    split_ifs <;> norm_num
  have hSummand (i : Fin n) : -(a i * k i) * Real.sin (phase x) +
      lorenzSign i * c * (-(2 * w i * k i) * Real.sin (phase x) - ramp x * k i ^ 2 * Real.cos (phase x)) =
      -Real.sin (phase x) * (k i * a i) - ((2 * c) * Real.sin (phase x)) * k i ^ 2 -
        (c * ramp x * Real.cos (phase x)) * (lorenzSign i * k i ^ 2) := by
    dsimp [w]
    have hs := hSign i
    linear_combination -(2 * c * k i ^ 2 * Real.sin (phase x)) * hs
  simp_rw [hSummand, Finset.sum_sub_distrib, ← Finset.mul_sum, hNull, mul_zero, sub_zero]
  have hSq : 0 < ∑ i, k i ^ 2 := by
    have hNonzero : ∃ i, k i ≠ 0 := by by_contra! h; exact hk (funext h)
    obtain ⟨i, hi⟩ := hNonzero
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  dsimp [c]
  field_simp [hSq.ne']
  ring

/-- **No sinusoidal gauge function works for a null, nontransverse mode.** -/
theorem lorenz_gauge_null_mode_no_sinusoidal {n : ℕ} (k a : Fin n → ℝ)
    (hNull : (∑ i, lorenzSign i * k i ^ 2) = 0) (hLong : (∑ i, k i * a i) ≠ 0) (α β : ℝ) :
    let phase := fun x : Fin n → ℝ => ∑ i, k i * x i
    let gauge := fun x => α * Real.sin (phase x) + β * Real.cos (phase x)
    let transformed := fun i x => a i * Real.cos (phase x) + lorenzSign i * lorenzPartial gauge x i
    ¬ ∀ x, ∑ i, lorenzPartial (transformed i) x i = 0 := by
  intro phase gauge transformed hDiv
  have hPartial (x : Fin n → ℝ) (i : Fin n) :
      lorenzPartial gauge x i = k i * (α * Real.cos (phase x) - β * Real.sin (phase x)) := by
    have hTrig := lorenz_linear_trig k x i
    have hDeriv := (hTrig.2.const_mul α).add (hTrig.1.const_mul β)
    change deriv (fun t : ℝ => α * Real.sin _ + β * Real.cos _) 0 = _
    convert hDeriv.deriv using 1
    · rfl
    · simp only [lorenzLinear, phase]
      ring
  have hTrans (x : Fin n → ℝ) (i : Fin n) :
      lorenzPartial (transformed i) x i =
        -Real.sin (phase x) * (k i * a i) -
          (α * Real.sin (phase x) + β * Real.cos (phase x)) * (lorenzSign i * k i ^ 2) := by
    have hTrig := lorenz_linear_trig k x i
    have hDeriv := (hTrig.1.const_mul (a i)).add
      ((((hTrig.1.const_mul α).sub (hTrig.2.const_mul β)).const_mul (k i)).const_mul (lorenzSign i))
    unfold lorenzPartial
    simp only [transformed, hPartial]
    convert hDeriv.deriv using 1
    · rfl
    · simp only [lorenzLinear, phase]
      ring
  have hK : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hLong (by simp [h])
  obtain ⟨i, hi⟩ := hK
  let x (j : Fin n) : ℝ := if j = i then Real.pi / 2 / k i else 0
  have hPhase : phase x = Real.pi / 2 := by
    simp only [phase, x, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp [hi]
  have h := hDiv x
  simp_rw [hTrans, Finset.sum_sub_distrib, ← Finset.mul_sum, hNull, hPhase,
    Real.sin_pi_div_two, mul_zero, sub_zero, neg_mul, one_mul] at h
  exact hLong (neg_eq_zero.mp h)

end Coelestis.Electromagnetism
