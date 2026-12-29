import Coelestis.ContinuumMechanics.RayleighTaylor

namespace Coelestis.ContinuumMechanics

/-- The heavier upper fluid admits a growing mode with unit real growth exponent. -/
example : ∃ a b : ℝ, 1 * a = 1 ∧ -(1 : ℝ) * b = 1 ∧
    1 * (1 * a + 2) = 3 * (1 * b + 2) :=
  (rayleigh_taylor_growth_sq_iff (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)


-- ==== appended: R-FL18-19-24 (Claude Opus 5.5 medium, 2026-12-25) ====


/-! ### Normal-mode derivation (FL-18.2); Claude Opus 5.5 medium -/

private lemma ex_x (k : ℝ) (lam : ℂ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * k * y + lam * t))
      (Complex.I * k * Complex.exp (Complex.I * k * x + lam * t)) x := by
  have h := (((hasDerivAt_id (x : ℂ)).const_mul (Complex.I * k)).add_const
    (lam * t)).cexp.comp_ofReal
  simp only [id_eq, mul_one] at h
  convert h using 1
  ring

private lemma ex_t (k : ℝ) (lam : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * k * x + lam * s))
      (lam * Complex.exp (Complex.I * k * x + lam * t)) t := by
  have h := (((hasDerivAt_id (t : ℂ)).const_mul lam).const_add
    (Complex.I * k * x)).cexp.comp_ofReal
  simp only [id_eq, mul_one] at h
  convert h using 1
  ring

private lemma ex_z (c z : ℝ) :
    HasDerivAt (fun w : ℝ => Complex.exp (c * w)) (c * Complex.exp (c * z)) z := by
  have h := ((hasDerivAt_id (z : ℂ)).const_mul (c : ℂ)).cexp.comp_ofReal
  simp only [id_eq, mul_one] at h
  convert h using 1
  ring

/-- A mode `A e^{c z} e^{i k x + λ t}` with `c² = k²` is harmonic in `(x, z)`. -/
private lemma ex_laplace (A : ℂ) (c k : ℝ) (lam : ℂ) (hc : c ^ 2 = k ^ 2) (x z t : ℝ) :
    deriv (fun y : ℝ => deriv (fun y' : ℝ => A * Complex.exp (c * z) *
        Complex.exp (Complex.I * k * y' + lam * t)) y) x +
      deriv (fun w : ℝ => deriv (fun w' : ℝ => A * Complex.exp (c * w') *
        Complex.exp (Complex.I * k * x + lam * t)) w) z = 0 := by
  have hx : (fun y : ℝ => deriv (fun y' : ℝ => A * Complex.exp (c * z) *
      Complex.exp (Complex.I * k * y' + lam * t)) y) = fun y : ℝ =>
      A * Complex.exp (c * z) * (Complex.I * k * Complex.exp (Complex.I * k * y + lam * t)) := by
    funext y; exact ((ex_x k lam y t).const_mul _).deriv
  have hz : (fun w : ℝ => deriv (fun w' : ℝ => A * Complex.exp (c * w') *
      Complex.exp (Complex.I * k * x + lam * t)) w) = fun w : ℝ =>
      A * (c * Complex.exp (c * w)) * Complex.exp (Complex.I * k * x + lam * t) := by
    funext w; exact (((ex_z c w).const_mul A).mul_const _).deriv
  rw [hx, hz, (((ex_x k lam x t).const_mul (Complex.I * k)).const_mul _).deriv,
    ((((ex_z c z).const_mul (c : ℂ)).const_mul A).mul_const _).deriv]
  have hc' : (c : ℂ) ^ 2 = (k : ℂ) ^ 2 := by exact_mod_cast hc
  linear_combination (A * Complex.exp (c * z) * Complex.exp (Complex.I * k * x + lam * t)) *
    (hc' + (k : ℂ) ^ 2 * Complex.I_sq)

private lemma ex_bdd (A : ℂ) (c : ℝ) (k : ℝ) (lam : ℂ) (x t z : ℝ) (hcz : c * z ≤ 0) :
    ‖A * Complex.exp (c * z) * Complex.exp (Complex.I * k * x + lam * t)‖ ≤
      ‖A‖ * ‖Complex.exp (Complex.I * k * x + lam * t)‖ := by
  have hE : ‖Complex.exp (c * z)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_one_iff.mpr hcz
  rw [norm_mul, norm_mul]
  calc ‖A‖ * ‖Complex.exp (c * z)‖ * ‖Complex.exp (Complex.I * k * x + lam * t)‖
      ≤ ‖A‖ * 1 * ‖Complex.exp (Complex.I * k * x + lam * t)‖ := by gcongr
    _ = _ := by ring


/-- Non-vacuity of the field-level hypotheses: `ρl = 1`, `ρu = 3`, `g = 2`, `k = 1`,
`σ = 1`, with profiles `e^{z}` below and `-e^{-z}` above. The derived growth rate is
`σ² = (3 - 1)/(3 + 1) · 2 · 1 = 1`. -/
example : (1 : ℝ) ^ 2 = (3 - 1) / (3 + 1) * 2 * 1 := by
  let E : ℝ → ℝ → ℂ := fun x t =>
    Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * x + ((1 : ℝ) : ℂ) * t)
  let fl : ℝ → ℂ := fun z => 1 * Complex.exp (((1 : ℝ) : ℂ) * z)
  let fu : ℝ → ℂ := fun z => -1 * Complex.exp (((-1 : ℝ) : ℂ) * z)
  refine rayleigh_taylor_normal_mode_growth (ρl := 1) (ρu := 3) (g := 2) (k := 1)
    (σ := 1) (η := E)
    (φl := fun x z t => fl z * E x t) (φu := fun x z t => fu z * E x t)
    (fl' := fun z => 1 * (((1 : ℝ) : ℂ) * Complex.exp (((1 : ℝ) : ℂ) * z)))
    (fl'' := fun z => 1 * (((1 : ℝ) : ℂ) *
      (((1 : ℝ) : ℂ) * Complex.exp (((1 : ℝ) : ℂ) * z))))
    (fu' := fun z => -1 * (((-1 : ℝ) : ℂ) * Complex.exp (((-1 : ℝ) : ℂ) * z)))
    (fu'' := fun z => -1 * (((-1 : ℝ) : ℂ) *
      (((-1 : ℝ) : ℂ) * Complex.exp (((-1 : ℝ) : ℂ) * z))))
    one_pos (by norm_num) one_pos (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun z _ => (ex_z 1 z).const_mul _) (fun z _ => ((ex_z 1 z).const_mul _).const_mul _)
    (fun z _ => (ex_z (-1) z).const_mul _)
    (fun z _ => ((ex_z (-1) z).const_mul _).const_mul _)
    (fun x z t _ => ex_laplace _ 1 1 1 (by norm_num) x z t)
    (fun x z t _ => ex_laplace _ (-1) 1 1 (by norm_num) x z t)
    (fun x t => ⟨_, fun z hz => ex_bdd _ 1 1 1 x t z (by linarith)⟩)
    (fun x t => ⟨_, fun z hz => ex_bdd _ (-1) 1 1 x t z (by linarith)⟩)
    (fun x t => ?_) (fun x t => ?_) (fun x t => ?_)
  · simp only [fl, E]
    rw [(((ex_z 1 0).const_mul _).mul_const _).deriv, (ex_t 1 ((1 : ℝ) : ℂ) x t).deriv]
    push_cast
    ring_nf
    simp
  · simp only [fu, E]
    rw [(((ex_z (-1) 0).const_mul _).mul_const _).deriv, (ex_t 1 ((1 : ℝ) : ℂ) x t).deriv]
    push_cast
    ring_nf
    simp
  · simp only [fl, fu, E]
    rw [((ex_t 1 ((1 : ℝ) : ℂ) x t).const_mul _).deriv, ((ex_t 1 ((1 : ℝ) : ℂ) x t).const_mul _).deriv]
    push_cast
    simp only [mul_zero, Complex.exp_zero, mul_one]
    ring

-- ==== appended: R-POOL-3 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Known answer: the interface mode has unit amplitude at the origin. -/
example : rtInterface 1 1 0 0 = 1 := by simp [rtInterface]

/-- Non-vacuity of FL-18.2: ρl = 1, ρu = 3, g = 2, k = 1, σ = 1 (σ² = (3 − 1)/4 · 2 · 1)
admits amplitudes satisfying the pointwise kinematic and pressure conditions. -/
example : ∃ A B : ℝ,
    (∀ x t, deriv (fun z => rtLowerPotential A 1 1 x z t) 0 =
      deriv (fun t' => rtInterface 1 1 x t') t) ∧
    (∀ x t, deriv (fun z => rtUpperPotential B 1 1 x z t) 0 =
      deriv (fun t' => rtInterface 1 1 x t') t) ∧
    (∀ x t, 1 * (deriv (fun t' => rtLowerPotential A 1 1 x 0 t') t + 2 * rtInterface 1 1 x t) =
      3 * (deriv (fun t' => rtUpperPotential B 1 1 x 0 t') t + 2 * rtInterface 1 1 x t)) :=
  ((rayleigh_taylor_normal_mode (ρl := 1) (ρu := 3) (g := 2) (k := 1) (σ := 1)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2).mpr (by norm_num)

end Coelestis.ContinuumMechanics
