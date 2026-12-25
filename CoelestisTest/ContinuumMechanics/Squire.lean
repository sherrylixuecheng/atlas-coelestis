import Coelestis.ContinuumMechanics.Squire

/-!
# Tests for FL-13 · Squire's theorem

1. **Known answer for the Squire map**: for `(α, β, Re) = (3, 4, 1000)` Squire's wavenumber is
   `α̃ = 5` and the 2D Reynolds number is `R̃e = 3 · 1000 / 5 = 600 ≤ 1000`. FL-13.1 then says the
   Orr–Sommerfeld equation for `(3, 4, 1000)` is the equation for `(5, 0, 600)`.
2. **The hypotheses of FL-13.9 hold in a genuine channel** `[-1, 1]`. For `U ≡ 0` the
   Orr–Sommerfeld operator factors as `L(L + iαRe c)` with `L = D² − k²`. With `k = 1` and `αRe = 1`
   take `φ(y) = cos n · cosh y − cosh 1 · cos (n y)` and `c = −(n² + 1) i`: then
   `Lφ = cosh 1 (n² + 1) cos (n y)` and `L²φ = −cosh 1 (n² + 1)² cos (n y)`, so the equation holds
   on all of `ℝ`. `φ(±1) = 0` for every `n`, and `φ'(±1) = ±(n sin n cosh 1 + sinh 1 cos n)`, which
   vanishes for some `n ∈ [π/2, π]` by the intermediate value theorem (the bracket is
   `π/2 · cosh 1 > 0` at `π/2` and `−sinh 1 < 0` at `π`). `φ(0) = cos n − cosh 1 < 0`, so `φ` is
   nonzero inside the channel. The mode decays (`c.im = −(n² + 1) < 0`), as every mode of the fluid
   at rest must. It is checked at the 3D parameters `(α, β, Re) = (3/5, 4/5, 5/3)` (`k² = 1`,
   `αRe = 1`); FL-13.9 then turns it into the 2D mode at `(α̃, R̃e) = (1, 1)`, and FL-13.10 bounds the
   2D critical Reynolds number for decaying modes by `5/3`.
-/

open Complex

namespace Coelestis.ContinuumMechanics.SquireTest

open Coelestis.ContinuumMechanics

/-- Test 1a: `√(3² + 4²) = 5`. -/
private theorem squireAlpha_3_4 : squireAlpha 3 4 = 5 := by
  unfold squireAlpha
  rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Test 1b: `3 · 1000 / 5 = 600`. -/
private theorem squireReynolds_3_4_1000 : squireReynolds 3 4 1000 = 600 := by
  unfold squireReynolds
  rw [show Real.sqrt (3 ^ 2 + 4 ^ 2) = squireAlpha 3 4 from rfl, squireAlpha_3_4]
  norm_num

/-- Test 1c: the 3D equation for `(3, 4, 1000)` is the 2D equation for `(5, 0, 600)`, and
`600 ≤ 1000`. -/
example (U : ℝ → ℝ) (φ : ℝ → ℂ) (c : ℂ) (y : ℝ) :
    (OrrSommerfeldEq U 3 4 1000 φ c y ↔ OrrSommerfeldEq U 5 0 600 φ c y) ∧
      squireReynolds 3 4 1000 ≤ 1000 := by
  refine ⟨?_, (squireReynolds_pos_le 3 4 1000 (by norm_num) (by norm_num)).2.2⟩
  have h := orrSommerfeldEq_iff_squire U 3 4 1000 φ c y
  rwa [squireAlpha_3_4, squireReynolds_3_4_1000] at h

/-! ### Test 2: a decaying mode of the fluid at rest in the channel `[-1, 1]` -/

/-- The real amplitude `φ(y) = cos n · cosh y − cosh 1 · cos (n y)` and its derivatives. -/
private noncomputable def f₀ (n y : ℝ) : ℝ :=
  Real.cos n * Real.cosh y - Real.cosh 1 * Real.cos (n * y)
private noncomputable def f₁ (n y : ℝ) : ℝ :=
  Real.cos n * Real.sinh y + n * Real.cosh 1 * Real.sin (n * y)
private noncomputable def f₂ (n y : ℝ) : ℝ :=
  Real.cos n * Real.cosh y + n ^ 2 * Real.cosh 1 * Real.cos (n * y)
private noncomputable def f₃ (n y : ℝ) : ℝ :=
  Real.cos n * Real.sinh y - n ^ 3 * Real.cosh 1 * Real.sin (n * y)
private noncomputable def f₄ (n y : ℝ) : ℝ :=
  Real.cos n * Real.cosh y - n ^ 4 * Real.cosh 1 * Real.cos (n * y)

/-- The wall condition `φ'(1) = 0` as an equation for `n`. -/
private noncomputable def wallBracket (n : ℝ) : ℝ :=
  n * Real.sin n * Real.cosh 1 + Real.sinh 1 * Real.cos n

private theorem hasDerivAt_f₀ (n y : ℝ) : HasDerivAt (f₀ n) (f₁ n y) y := by
  have h := ((Real.hasDerivAt_cosh y).const_mul (Real.cos n)).sub
    (((hasDerivAt_id' y).const_mul n).cos.const_mul (Real.cosh 1))
  exact h.congr_deriv (by unfold f₁; ring)

private theorem hasDerivAt_f₁ (n y : ℝ) : HasDerivAt (f₁ n) (f₂ n y) y := by
  have h := ((Real.hasDerivAt_sinh y).const_mul (Real.cos n)).add
    (((hasDerivAt_id' y).const_mul n).sin.const_mul (n * Real.cosh 1))
  exact h.congr_deriv (by unfold f₂; ring)

private theorem hasDerivAt_f₂ (n y : ℝ) : HasDerivAt (f₂ n) (f₃ n y) y := by
  have h := ((Real.hasDerivAt_cosh y).const_mul (Real.cos n)).add
    (((hasDerivAt_id' y).const_mul n).cos.const_mul (n ^ 2 * Real.cosh 1))
  exact h.congr_deriv (by unfold f₃; ring)

private theorem hasDerivAt_f₃ (n y : ℝ) : HasDerivAt (f₃ n) (f₄ n y) y := by
  have h := ((Real.hasDerivAt_sinh y).const_mul (Real.cos n)).sub
    (((hasDerivAt_id' y).const_mul n).sin.const_mul (n ^ 3 * Real.cosh 1))
  exact h.congr_deriv (by unfold f₄; ring)

/-- Complex derivative of a real-valued function seen as complex-valued. -/
private theorem deriv_ofReal_comp {g g' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y) :
    deriv (fun y => (g y : ℂ)) = fun y => (g' y : ℂ) :=
  funext fun y => (hg y).ofReal_comp.deriv

/-- The test amplitude, complex-valued. -/
private noncomputable def φ₀ (n : ℝ) : ℝ → ℂ := fun y => (f₀ n y : ℂ)

/-- The test wave speed `c = −(n² + 1) i`. -/
private noncomputable def c₀ (n : ℝ) : ℂ := -(((n ^ 2 + 1 : ℝ) : ℂ) * I)

/-- Test 2a: for every `n`, `(φ₀ n, c₀ n)` solves the Orr–Sommerfeld equation of the fluid at rest
with `k² = 1`, `αRe = 1` at every point. -/
private theorem orrSommerfeldEq_φ₀ (n y : ℝ) :
    OrrSommerfeldEq (fun _ => 0) 1 0 1 (φ₀ n) (c₀ n) y := by
  unfold OrrSommerfeldEq
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, deriv_const']
  rw [show φ₀ n = fun y => (f₀ n y : ℂ) from rfl, deriv_ofReal_comp (hasDerivAt_f₀ n),
    deriv_ofReal_comp (hasDerivAt_f₁ n), deriv_ofReal_comp (hasDerivAt_f₂ n),
    deriv_ofReal_comp (hasDerivAt_f₃ n)]
  have hA : f₂ n y - f₀ n y = (n ^ 2 + 1) * (Real.cosh 1 * Real.cos (n * y)) := by
    unfold f₂ f₀; ring
  have hB : f₄ n y - 2 * f₂ n y + f₀ n y =
      -((n ^ 2 + 1) ^ 2 * (Real.cosh 1 * Real.cos (n * y))) := by
    unfold f₄ f₂ f₀; ring
  have hA' : (f₂ n y : ℂ) - f₀ n y =
      ((n : ℂ) ^ 2 + 1) * ((Real.cosh 1 * Real.cos (n * y) : ℝ) : ℂ) := by
    exact_mod_cast hA
  have hB' : (f₄ n y : ℂ) - 2 * f₂ n y + f₀ n y =
      -(((n : ℂ) ^ 2 + 1) ^ 2 * ((Real.cosh 1 * Real.cos (n * y) : ℝ) : ℂ)) := by
    exact_mod_cast hB
  unfold c₀
  rw [eq_div_iff (by simp [Complex.I_ne_zero])]
  push_cast
  linear_combination (((n : ℂ) ^ 2 + 1) * I ^ 2) * hA' - hB' +
    (((n : ℂ) ^ 2 + 1) ^ 2 * ((Real.cosh 1 * Real.cos (n * y) : ℝ) : ℂ)) * I_sq

/-- The bracket `n sin n cosh 1 + sinh 1 cos n` has a zero in `[π/2, π]`. -/
private theorem exists_wallBracket_eq_zero : ∃ n : ℝ, wallBracket n = 0 := by
  have hCont : ContinuousOn wallBracket (Set.Icc (Real.pi / 2) Real.pi) := by
    unfold wallBracket; fun_prop
  have hLe : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hSinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have hCosh : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hMem : (0 : ℝ) ∈ Set.Icc (wallBracket Real.pi) (wallBracket (Real.pi / 2)) := by
    unfold wallBracket
    simp only [Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
    constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨n, -, hn⟩ := intermediate_value_Icc' hLe hCont hMem
  exact ⟨n, hn⟩

/-- Test 2b: for a zero `n` of the bracket, `(φ₀ n, c₀ n)` is a mode of the channel `[-1, 1]` at
`(α, β, Re) = (1, 0, 1)`. -/
private theorem isOrrSommerfeldMode_φ₀ {n : ℝ} (hn : wallBracket n = 0) :
    IsOrrSommerfeldMode (-1) 1 (fun _ => 0) 1 0 1 (φ₀ n) (c₀ n) := by
  have hDeriv : deriv (φ₀ n) = fun y => (f₁ n y : ℂ) := deriv_ofReal_comp (hasDerivAt_f₀ n)
  have hf₀ : f₀ n 1 = 0 ∧ f₀ n (-1) = 0 := by
    unfold f₀; constructor <;> simp [Real.cosh_neg, Real.cos_neg] <;> ring
  have hf₁ : f₁ n 1 = 0 ∧ f₁ n (-1) = 0 := by
    unfold wallBracket at hn
    unfold f₁; constructor <;> simp [Real.sinh_neg, Real.sin_neg] <;> linarith
  refine ⟨?_, fun y _ => orrSommerfeldEq_φ₀ n y, ?_, ?_⟩
  · have hRe : ContDiff ℝ 4 (fun y : ℝ => (y : ℂ)) := Complex.ofRealCLM.contDiff
    have hf : ContDiff ℝ 4 (f₀ n) := by unfold f₀; fun_prop
    exact hRe.comp hf
  · simp [φ₀, hDeriv, hf₀.2, hf₁.2]
  · simp [φ₀, hDeriv, hf₀.1, hf₁.1]

/-- The amplitude is nonzero at the centre of the channel: `φ(0) = cos n − cosh 1 < 0`. -/
private theorem φ₀_zero_ne (n : ℝ) : φ₀ n 0 ≠ 0 := by
  have h : f₀ n 0 < 0 := by
    unfold f₀
    simp only [Real.cosh_zero, mul_zero, Real.cos_zero, mul_one]
    linarith [Real.cos_le_one n, (Real.one_lt_cosh (x := 1)).2 one_ne_zero]
  simp only [φ₀, ne_eq, Complex.ofReal_eq_zero]
  exact h.ne

/-- Test 2c: the 3D parameters `(3/5, 4/5, 5/3)` give the same equation (`k² = 1`, `αRe = 1`), so
a decaying mode nonzero inside `[-1, 1]` exists there. -/
private theorem hasMode_3D :
    HasOrrSommerfeldMode (-1) 1 (fun _ => 0) (fun c => c.im < 0) (3 / 5) (4 / 5) (5 / 3) := by
  obtain ⟨n, hn⟩ := exists_wallBracket_eq_zero
  have hMode := isOrrSommerfeldMode_φ₀ hn
  refine ⟨φ₀ n, c₀ n, ⟨hMode.smooth, fun y hy => ?_, hMode.wall_lower, hMode.wall_upper⟩,
    ⟨0, by norm_num, φ₀_zero_ne n⟩, ?_⟩
  · exact (orrSommerfeldEq_congr (by norm_num) (by norm_num)).1 (hMode.eq y hy)
  · simp only [c₀, neg_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero, mul_one]
    nlinarith [sq_nonneg n]

/-- Test 2d (known answer): `√((3/5)² + (4/5)²) = 1` and `(3/5)(5/3)/1 = 1`. -/
private theorem squire_3_5 :
    squireAlpha (3 / 5) (4 / 5) = 1 ∧ squireReynolds (3 / 5) (4 / 5) (5 / 3) = 1 := by
  have h : squireAlpha (3 / 5) (4 / 5) = 1 := by
    unfold squireAlpha
    rw [show (3 / 5 : ℝ) ^ 2 + (4 / 5) ^ 2 = 1 by norm_num, Real.sqrt_one]
  refine ⟨h, ?_⟩
  unfold squireReynolds
  rw [show Real.sqrt ((3 / 5) ^ 2 + (4 / 5) ^ 2) = squireAlpha (3 / 5) (4 / 5) from rfl, h]
  norm_num

/-- Test 2e: FL-13.9 applied to the 3D mode gives the 2D mode at `(α̃, R̃e) = (1, 1)`, and
`R̃e = 1 ≤ 5/3`. -/
example : HasOrrSommerfeldMode (-1) 1 (fun _ => 0) (fun c => c.im < 0) 1 0 1 ∧ (1 : ℝ) ≤ 5 / 3 := by
  obtain ⟨-, -, hle, hMode⟩ := squire_mode (by norm_num) (by norm_num) hasMode_3D
  rw [squire_3_5.1, squire_3_5.2] at hMode
  rw [squire_3_5.2] at hle
  exact ⟨hMode, hle⟩

/-- Test 2f: the 3D set of Reynolds numbers with a decaying mode contains `5/3`, so by FL-13.10 the
2D critical value, which equals the 3D infimum, is at most `5/3`. -/
example :
    sInf {Re : ℝ | 0 < Re ∧ ∃ α, 0 < α ∧
      HasOrrSommerfeldMode (-1) 1 (fun _ => 0) (fun c => c.im < 0) α 0 Re} ≤ 5 / 3 := by
  rw [← squire_criticalReynolds]
  exact csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨by norm_num, 3 / 5, 4 / 5, by norm_num, hasMode_3D⟩

end Coelestis.ContinuumMechanics.SquireTest
