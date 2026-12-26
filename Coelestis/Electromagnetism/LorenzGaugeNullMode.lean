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

Catalogue id: EL-07. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

private lemma linear_form_line {n : ℕ} (c x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => ∑ j, c j * (x + t • Pi.single i (1 : ℝ)) j) (c i) 0 := by
  have hLine (t : ℝ) : (∑ j, c j * (x + t • Pi.single i (1 : ℝ)) j) =
      (∑ j, c j * x j) + c i * t := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
    congr 1
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  simp_rw [hLine]
  simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (c i)).const_add (∑ j, c j * x j))

private lemma metric_sign_sq {n : ℕ} (i : Fin n) : (lorenzSign i : ℝ) * lorenzSign i = 1 := by
  unfold lorenzSign
  split_ifs <;> norm_num

/-- **Null modes have a linearly growing Lorenz gauge.** -/
theorem lorenz_gauge_null_mode {n : ℕ} (k a : Fin n → ℝ) (hk : k ≠ 0)
    (hNull : (∑ i, lorenzSign i * k i ^ 2) = 0) :
    let phase := fun x : Fin n → ℝ => ∑ i, k i * x i
    let ramp := fun x : Fin n → ℝ => ∑ i, (lorenzSign i * k i) * x i
    let gauge := fun x => (-(∑ i, k i * a i) / (2 * ∑ i, k i ^ 2)) *
      (ramp x * Real.cos (phase x))
    let transformed := fun i x => a i * Real.cos (phase x) + lorenzSign i * lorenzPartial gauge x i
    ∀ x, ∑ i, lorenzPartial (transformed i) x i = 0 := by
  let phase := fun x : Fin n → ℝ => ∑ i, k i * x i
  let ramp := fun x : Fin n → ℝ => ∑ i, (lorenzSign i * k i) * x i
  let c : ℝ := -(∑ i, k i * a i) / (2 * ∑ i, k i ^ 2)
  let gauge := fun x => c * (ramp x * Real.cos (phase x))
  let transformed := fun i x => a i * Real.cos (phase x) + lorenzSign i * lorenzPartial gauge x i
  have hNormPos : 0 < ∑ i, k i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    exact sum_pos' (fun j _ => sq_nonneg (k j)) ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩
  have hPhase (x : Fin n → ℝ) (i : Fin n) :
      HasDerivAt (fun t : ℝ => phase (x + t • Pi.single i 1)) (k i) 0 := linear_form_line k x i
  have hRamp (x : Fin n → ℝ) (i : Fin n) :
      HasDerivAt (fun t : ℝ => ramp (x + t • Pi.single i 1)) (lorenzSign i * k i) 0 :=
    linear_form_line (fun j => lorenzSign j * k j) x i
  have hGauge (x : Fin n → ℝ) (i : Fin n) : lorenzPartial gauge x i =
      c * (lorenzSign i * k i * Real.cos (phase x) +
        ramp x * (-Real.sin (phase x) * k i)) := by
    simpa only [lorenzPartial, gauge, zero_smul, add_zero] using
      (((hRamp x i).fun_mul (hPhase x i).cos).const_mul c).deriv
  have hMode (i : Fin n) : transformed i = fun x =>
      (a i + c * k i) * Real.cos (phase x) +
        -(c * (lorenzSign i * k i)) * (ramp x * Real.sin (phase x)) := by
    funext x
    simp only [transformed, hGauge]
    linear_combination (c * k i * Real.cos (phase x)) * metric_sign_sq i
  change ∀ x, ∑ i, lorenzPartial (transformed i) x i = 0
  intro x
  have hDiv (i : Fin n) : lorenzPartial (transformed i) x i =
      (-Real.sin (phase x)) * (k i * a i + 2 * c * k i ^ 2) +
        (-(c * ramp x * Real.cos (phase x))) * (lorenzSign i * k i ^ 2) := by
    rw [hMode]
    have h := (((hPhase x i).cos.const_mul (a i + c * k i)).fun_add
      (((hRamp x i).fun_mul (hPhase x i).sin).const_mul
        (-(c * (lorenzSign i * k i))))).deriv
    simp only [zero_smul, add_zero] at h
    rw [lorenzPartial, h]
    linear_combination (-(c * k i ^ 2 * Real.sin (phase x))) * metric_sign_sq i
  simp_rw [hDiv]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hNull, mul_zero, add_zero, sum_add_distrib,
    ← mul_sum]
  have hCancel : (∑ i, k i * a i) + 2 * c * (∑ i, k i ^ 2) = 0 := by
    dsimp only [c]
    have hne := hNormPos.ne'
    field_simp <;> ring
  rw [hCancel, mul_zero]

/-- **No sinusoidal gauge function works for a null, nontransverse mode.** -/
theorem lorenz_gauge_null_mode_no_sinusoidal {n : ℕ} (k a : Fin n → ℝ)
    (hNull : (∑ i, lorenzSign i * k i ^ 2) = 0) (hLong : (∑ i, k i * a i) ≠ 0) (α β : ℝ) :
    let phase := fun x : Fin n → ℝ => ∑ i, k i * x i
    let gauge := fun x => α * Real.sin (phase x) + β * Real.cos (phase x)
    let transformed := fun i x => a i * Real.cos (phase x) + lorenzSign i * lorenzPartial gauge x i
    ¬ ∀ x, ∑ i, lorenzPartial (transformed i) x i = 0 := by
  let phase := fun x : Fin n → ℝ => ∑ i, k i * x i
  let gauge := fun x => α * Real.sin (phase x) + β * Real.cos (phase x)
  let transformed := fun i x => a i * Real.cos (phase x) + lorenzSign i * lorenzPartial gauge x i
  have hPhase (x : Fin n → ℝ) (i : Fin n) :
      HasDerivAt (fun t : ℝ => phase (x + t • Pi.single i 1)) (k i) 0 := linear_form_line k x i
  have hGauge (x : Fin n → ℝ) (i : Fin n) : lorenzPartial gauge x i =
      α * (Real.cos (phase x) * k i) + β * (-Real.sin (phase x) * k i) := by
    simpa only [lorenzPartial, gauge, zero_smul, add_zero] using
      (((hPhase x i).sin.const_mul α).fun_add ((hPhase x i).cos.const_mul β)).deriv
  have hMode (i : Fin n) : transformed i = fun x =>
      (a i + lorenzSign i * α * k i) * Real.cos (phase x) +
        -(lorenzSign i * β * k i) * Real.sin (phase x) := by
    funext x
    simp only [transformed, hGauge]
    ring
  have hDiv (x : Fin n → ℝ) (i : Fin n) : lorenzPartial (transformed i) x i =
      (-Real.sin (phase x)) * (k i * a i) +
        (-(α * Real.sin (phase x) + β * Real.cos (phase x))) * (lorenzSign i * k i ^ 2) := by
    rw [hMode]
    have h := (((hPhase x i).cos.const_mul (a i + lorenzSign i * α * k i)).fun_add
      ((hPhase x i).sin.const_mul (-(lorenzSign i * β * k i)))).deriv
    simp only [zero_smul, add_zero] at h
    rw [lorenzPartial, h]
    ring
  change ¬ ∀ x, ∑ i, lorenzPartial (transformed i) x i = 0
  intro hAll
  -- a point with phase `π/2`
  have hk : ∃ i, k i ≠ 0 := by
    by_contra hNone
    have hZero (i : Fin n) : k i = 0 := by
      by_contra hi
      exact hNone ⟨i, hi⟩
    apply hLong
    simp [hZero]
  obtain ⟨i, hi⟩ := hk
  let x₀ : Fin n → ℝ := Pi.single i (Real.pi / 2 / k i)
  have hPhase0 : phase x₀ = Real.pi / 2 := by
    change (∑ j, k j * (Pi.single i (Real.pi / 2 / k i) : Fin n → ℝ) j) = Real.pi / 2
    rw [sum_eq_single i]
    · rw [Pi.single_eq_same]
      exact mul_div_cancel₀ _ hi
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero]
    · intro hNot
      exact absurd (mem_univ i) hNot
  have h := hAll x₀
  simp_rw [hDiv] at h
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hNull, mul_zero, add_zero, hPhase0,
    Real.sin_pi_div_two] at h
  exact hLong (by linarith)

end Coelestis.Electromagnetism
