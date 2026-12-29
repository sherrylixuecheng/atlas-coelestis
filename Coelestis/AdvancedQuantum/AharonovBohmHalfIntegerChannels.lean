import Coelestis.AdvancedQuantum.AharonovBohmHalfFluxRegular

/-!
# QA-11 · Aharonov–Bohm channels of half-integer order `ν = n + 1/2`

At normalized flux `α = 1/2` the channel `m` has cylindrical order `|m − 1/2| = n + 1/2` with
`n = m − 1` (`m ≥ 1`) or `n = −m` (`m ≤ 0`). The radial equation
`−r² f'' − r f' + ν² f = k² r² f` on `r > 0` becomes, for `g = √r f`, the Riccati–Bessel equation
`g'' = (n(n+1)/r² − k²) g`, whose solutions are elementary.

* **Riccati–Bessel functions.** `abRiccatiBessel n x = A_n(1/x) sin(x − nπ/2) + B_n(1/x) cos(x − nπ/2)`
  with polynomials `A_n, B_n` given by the recurrence `S_{n+1} = ((n+1)/x) S_n − S_n'` from
  `S_0 = sin` (DLMF 10.51.2); it is `x j_n(x) = √(πx/2) J_{n+1/2}(x)` (DLMF 10.47.3, 10.49.2).
* **Existence.** `r^{−1/2} S_n(kr)` solves the radial equation of order `n + 1/2` (`k > 0`).
* **Regular solution, unique up to scale.** Every solution on `r > 0` bounded on `(0, 1]` is a real
  multiple of `r^{−1/2} S_n(kr)`. Proof: the lowering operator `(n+1)/r + d/dr` maps order-`n+1`
  solutions to order-`n` ones and the raising operator `(n+1)/r − d/dr` composed with it is `k²`,
  so by induction every solution is `a S_n(kr) + b C_n(kr)` (`C_n` from `C_0 = cos`); `x^n C_n(x)`
  tends to `(2n−1)!! ≠ 0` and `x^n S_n(x)` to `0` at the origin, so boundedness forces `b = 0`.
* **Large-`r` phase.** `√r f(r) = c (e^{−ikr} + R e^{ikr}) + O(1/r)` with
  `R = abHankelRatio (n + 1/2) = e^{−iπ(n+1)}`; the partial-wave character at half flux is
  `R / abHankelRatio |m|`.

Not covered: the free reference channels `J_{|m|}` (integer order, not elementary), so the
denominator `abHankelRatio |m|` is still the standard Hankel phase; boundedness of
`r^{−1/2} S_n(kr)` at the origin for general `n` (checked for `n = 0, 1`); general flux; the
operator domain and the assembled planar amplitude.

Catalogue: QA-11 (generalizes the half-flux channels `m = 0, 1` of round 1 and QA-58).
-/

set_option autoImplicit false

open Filter Set Complex Polynomial
open scoped Topology ContDiff

namespace Coelestis.AdvancedQuantum

/-- `P(1/x) sin(x − θ) + Q(1/x) cos(x − θ)`. -/
noncomputable def abRiccatiForm (P Q : Polynomial ℝ) (θ x : ℝ) : ℝ :=
  P.eval x⁻¹ * Real.sin (x - θ) + Q.eval x⁻¹ * Real.cos (x - θ)

/-- Coefficient polynomials `(A_n, B_n)` of the Riccati–Bessel function `S_n`, from the raising
recurrence `S_{n+1} = ((n+1)/x) S_n − S_n'`. -/
noncomputable def abRiccatiCoeffs : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1, 0)
  | n + 1 =>
    ((abRiccatiCoeffs n).1 - X ^ 2 * derivative (abRiccatiCoeffs n).2 -
        C ((n : ℝ) + 1) * X * (abRiccatiCoeffs n).2,
      (abRiccatiCoeffs n).2 + C ((n : ℝ) + 1) * X * (abRiccatiCoeffs n).1 +
        X ^ 2 * derivative (abRiccatiCoeffs n).1)

/-- Riccati–Bessel function `S_n(x) = x j_n(x)`, regular solution of
`S'' = (n(n+1)/x² − 1) S`; `S_0 = sin`, `S_1(x) = sin x / x − cos x`. -/
noncomputable def abRiccatiBessel (n : ℕ) (x : ℝ) : ℝ :=
  abRiccatiForm (abRiccatiCoeffs n).1 (abRiccatiCoeffs n).2 ((n : ℝ) * Real.pi / 2) x

/-! ### Derivatives and the raising recurrence -/

/-- Coefficients of the derivative of `abRiccatiForm P Q θ`. -/
private noncomputable def abRiccatiDer (p : Polynomial ℝ × Polynomial ℝ) : Polynomial ℝ × Polynomial ℝ :=
  (-(X ^ 2 * derivative p.1) - p.2, p.1 - X ^ 2 * derivative p.2)

theorem hasDerivAt_abRiccatiForm (p : Polynomial ℝ × Polynomial ℝ) (θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (abRiccatiForm p.1 p.2 θ)
      (abRiccatiForm (abRiccatiDer p).1 (abRiccatiDer p).2 θ x) x := by
  have hinv := hasDerivAt_inv hx
  have hP := (p.1.hasDerivAt x⁻¹).comp x hinv
  have hQ := (p.2.hasDerivAt x⁻¹).comp x hinv
  have hlin : HasDerivAt (fun y : ℝ => y - θ) 1 x := (hasDerivAt_id x).sub_const θ
  have h := (hP.mul hlin.sin).add (hQ.mul hlin.cos)
  unfold abRiccatiForm
  refine h.congr_deriv ?_
  simp only [abRiccatiDer, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, Function.comp]
  field_simp
  ring

/-- Riccati–Bessel family with phase `φ`: `φ = 0` gives `S_n`, `φ = π/2` gives the irregular
companion `C_n` (`C_0 = cos`). -/
private noncomputable def abRB (n : ℕ) (φ x : ℝ) : ℝ :=
  abRiccatiForm (abRiccatiCoeffs n).1 (abRiccatiCoeffs n).2 ((n : ℝ) * Real.pi / 2 - φ) x

/-- Its derivative. -/
private noncomputable def abRB1 (n : ℕ) (φ x : ℝ) : ℝ :=
  abRiccatiForm (abRiccatiDer (abRiccatiCoeffs n)).1 (abRiccatiDer (abRiccatiCoeffs n)).2
    ((n : ℝ) * Real.pi / 2 - φ) x

/-- Its second derivative. -/
private noncomputable def abRB2 (n : ℕ) (φ x : ℝ) : ℝ :=
  abRiccatiForm (abRiccatiDer (abRiccatiDer (abRiccatiCoeffs n))).1
    (abRiccatiDer (abRiccatiDer (abRiccatiCoeffs n))).2 ((n : ℝ) * Real.pi / 2 - φ) x

theorem abRB_zero_phase (n : ℕ) (x : ℝ) : abRB n 0 x = abRiccatiBessel n x := by
  simp [abRB, abRiccatiBessel]

theorem hasDerivAt_abRB (n : ℕ) (φ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (abRB n φ) (abRB1 n φ x) x :=
  hasDerivAt_abRiccatiForm _ _ hx

theorem hasDerivAt_abRB1 (n : ℕ) (φ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (abRB1 n φ) (abRB2 n φ x) x :=
  hasDerivAt_abRiccatiForm _ _ hx

/-- Raising recurrence `S_{n+1} = ((n+1)/x) S_n − S_n'`. -/
theorem abRB_succ (n : ℕ) (φ : ℝ) {x : ℝ} (_hx : x ≠ 0) :
    abRB (n + 1) φ x = ((n : ℝ) + 1) * x⁻¹ * abRB n φ x - abRB1 n φ x := by
  set ψ := x - (((n + 1 : ℕ) : ℝ) * Real.pi / 2 - φ) with hψ
  have hθ : x - ((n : ℝ) * Real.pi / 2 - φ) = ψ + Real.pi / 2 := by rw [hψ]; push_cast; ring
  simp only [abRB, abRB1, abRiccatiForm, abRiccatiDer, abRiccatiCoeffs]
  rw [← hψ, hθ, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  simp only [eval_sub, eval_add, eval_neg, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-! ### Solutions of the Riccati–Bessel equation, raising and lowering -/

/-- `g` solves `g'' = (n(n+1)/r² − k²) g` on `r > 0`, with derivative `g1`. -/
private def abLevelSol (n : ℕ) (k : ℝ) (g g1 : ℝ → ℝ) : Prop :=
  ∀ r, 0 < r → HasDerivAt g (g1 r) r ∧
    HasDerivAt g1 (((n : ℝ) * (n + 1) * r⁻¹ ^ 2 - k ^ 2) * g r) r

theorem abLevelSol_raise {n : ℕ} {k : ℝ} {g g1 : ℝ → ℝ} (hS : abLevelSol n k g g1) :
    abLevelSol (n + 1) k (fun r => ((n : ℝ) + 1) * r⁻¹ * g r - g1 r)
      (fun r => ((n : ℝ) + 1) * r⁻¹ * g1 r + (k ^ 2 - ((n : ℝ) + 1) ^ 2 * r⁻¹ ^ 2) * g r) := by
  intro r hr
  obtain ⟨h1, h2⟩ := hS r hr
  have hi := hasDerivAt_inv hr.ne'
  have hi2 := hi.fun_pow 2
  refine ⟨((hi.const_mul ((n : ℝ) + 1)).mul h1 |>.sub h2).congr_deriv ?_,
    (((hi.const_mul ((n : ℝ) + 1)).mul h2).add
      ((((hi2.const_mul (((n : ℝ) + 1) ^ 2)).const_sub (k ^ 2))).mul h1)).congr_deriv ?_⟩
  · push_cast; field_simp; ring
  · push_cast; field_simp; ring

theorem abLevelSol_lower {n : ℕ} {k : ℝ} {g g1 : ℝ → ℝ} (hS : abLevelSol (n + 1) k g g1) :
    abLevelSol n k (fun r => ((n : ℝ) + 1) * r⁻¹ * g r + g1 r)
      (fun r => ((n : ℝ) + 1) * r⁻¹ * g1 r + (((n : ℝ) + 1) ^ 2 * r⁻¹ ^ 2 - k ^ 2) * g r) := by
  intro r hr
  obtain ⟨h1, h2⟩ := hS r hr
  have hi := hasDerivAt_inv hr.ne'
  have hi2 := hi.fun_pow 2
  refine ⟨((hi.const_mul ((n : ℝ) + 1)).mul h1 |>.add h2).congr_deriv ?_,
    (((hi.const_mul ((n : ℝ) + 1)).mul h2).add
      ((((hi2.const_mul (((n : ℝ) + 1) ^ 2)).sub_const (k ^ 2))).mul h1)).congr_deriv ?_⟩
  · push_cast; field_simp; ring
  · push_cast; field_simp; ring

/-- Derivatives are determined by the function on `r > 0`. -/
theorem abLevelSol_transfer {n : ℕ} {k : ℝ} {g g1 g' g1' : ℝ → ℝ}
    (hS : abLevelSol n k g g1) (hEq : ∀ r, 0 < r → g r = g' r)
    (hD1 : ∀ r, 0 < r → HasDerivAt g' (g1' r) r) :
    abLevelSol n k g' g1' := by
  have hev : ∀ {u v : ℝ → ℝ}, (∀ r, 0 < r → u r = v r) → ∀ r, 0 < r → v =ᶠ[𝓝 r] u :=
    fun {u v} h r hr => by
      filter_upwards [Ioi_mem_nhds hr] with y hy using (h y hy).symm
  have h1 : ∀ r, 0 < r → g1 r = g1' r := fun r hr =>
    ((hS r hr).1.congr_of_eventuallyEq (hev hEq r hr)).unique (hD1 r hr)
  intro r hr
  refine ⟨hD1 r hr, ?_⟩
  have := (hS r hr).2.congr_of_eventuallyEq (hev h1 r hr)
  rwa [hEq r hr] at this

/-! ### Order zero and the explicit family -/

/-- Order zero: every solution of `g'' = −k² g` on `r > 0` is `a sin(kr) + b cos(kr)`
(conserved energy, as in `ab_half_flux_regular_unique`, without the boundedness step). -/
theorem abLevelSol_zero_eq {k : ℝ} (hk : k ≠ 0) {g g1 : ℝ → ℝ} (hS : abLevelSol 0 k g g1) :
    ∃ a b : ℝ, ∀ r, 0 < r → g r = a * Real.sin (k * r) + b * Real.cos (k * r) := by
  have hgD : ∀ r, 0 < r → HasDerivAt g (g1 r) r := fun r hr => (hS r hr).1
  have hg1D : ∀ r, 0 < r → HasDerivAt g1 (-k ^ 2 * g r) r := fun r hr =>
    (hS r hr).2.congr_deriv (by push_cast; ring)
  set G := g1 1 / k with hGdef
  set a := g 1 * Real.sin k + G * Real.cos k with ha
  set b := g 1 * Real.cos k - G * Real.sin k with hb
  set h : ℝ → ℝ := fun r => g r - (a * Real.sin (k * r) + b * Real.cos (k * r)) with hh
  set h1 : ℝ → ℝ := fun r => g1 r - (a * (Real.cos (k * r) * k) - b * (Real.sin (k * r) * k))
    with hh1
  have hhD : ∀ r, 0 < r → HasDerivAt h (h1 r) r := by
    intro r hr
    have hlin : HasDerivAt (fun y : ℝ => k * y) (k * 1) r := (hasDerivAt_id' r).const_mul k
    exact ((hgD r hr).sub ((hlin.sin.const_mul a).add (hlin.cos.const_mul b))).congr_deriv
      (by simp only [hh1]; ring)
  have hh1D : ∀ r, 0 < r → HasDerivAt h1 (-k ^ 2 * h r) r := by
    intro r hr
    have hlin : HasDerivAt (fun y : ℝ => k * y) (k * 1) r := (hasDerivAt_id' r).const_mul k
    exact ((hg1D r hr).sub (((hlin.cos.mul_const k).const_mul a).sub
      ((hlin.sin.mul_const k).const_mul b))).congr_deriv (by simp only [hh]; ring)
  set E : ℝ → ℝ := fun r => h1 r ^ 2 + k ^ 2 * h r ^ 2 with hE
  have hED : ∀ r, 0 < r → HasDerivAt E 0 r := by
    intro r hr
    exact (((hh1D r hr).pow 2).add (((hhD r hr).pow 2).const_mul (k ^ 2))).congr_deriv
      (by push_cast; ring)
  have hE1 : E 1 = 0 := by
    have hsc := Real.sin_sq_add_cos_sq k
    have hGk : g1 1 = k * G := by rw [hGdef]; field_simp
    have hh1' : h 1 = 0 := by
      simp only [hh, ha, hb, mul_one]
      linear_combination (-g 1) * hsc
    have hh11 : h1 1 = 0 := by
      simp only [hh1, ha, hb, mul_one]
      rw [hGk]
      linear_combination (-(k * G)) * hsc
    simp only [hE, hh1', hh11]
    ring
  have hEconst : ∀ r, 0 < r → E r = 0 := by
    intro r hr
    have hdiff : DifferentiableOn ℝ E (Ioi 0) := fun x hx =>
      (hED x (mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
    have hder : (Ioi (0 : ℝ)).EqOn (deriv E) 0 := fun x hx => by
      simpa using (hED x (mem_Ioi.mp hx)).deriv
    have := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hder
      (mem_Ioi.mpr hr) (mem_Ioi.mpr one_pos)
    rw [this, hE1]
  refine ⟨a, b, fun r hr => ?_⟩
  have h0 := hEconst r hr
  simp only [hE] at h0
  have hk2 : 0 < k ^ 2 := by positivity
  have : h r ^ 2 = 0 := by nlinarith [sq_nonneg (h1 r), sq_nonneg (h r)]
  have : h r = 0 := sq_eq_zero_iff.mp this
  simp only [hh] at this
  linarith

/-- The Riccati–Bessel equation `S'' = (n(n+1)/x² − 1) S`, by induction with the raising step. -/
theorem abRB_ode (φ : ℝ) (n : ℕ) : ∀ x, 0 < x →
    abRB2 n φ x = ((n : ℝ) * (n + 1) * x⁻¹ ^ 2 - 1) * abRB n φ x := by
  induction n with
  | zero =>
    intro x _
    simp [abRB2, abRB, abRiccatiForm, abRiccatiDer, abRiccatiCoeffs]
  | succ n ih =>
    have hS : abLevelSol n 1 (abRB n φ) (abRB1 n φ) := fun r hr =>
      ⟨hasDerivAt_abRB n φ hr.ne',
        (hasDerivAt_abRB1 n φ hr.ne').congr_deriv (by rw [ih r hr]; ring)⟩
    have hT := abLevelSol_transfer (abLevelSol_raise hS) (g' := abRB (n + 1) φ)
      (fun r hr => (abRB_succ n φ hr.ne').symm) (fun r hr => hasDerivAt_abRB (n + 1) φ hr.ne')
    intro x hx
    rw [(hasDerivAt_abRB1 (n + 1) φ hx.ne').unique (hT x hx).2]
    ring

/-- `x ↦ S(kx)` (any phase) solves the radial Riccati–Bessel equation of wavenumber `k`. -/
theorem abRB_levelSol (n : ℕ) (φ : ℝ) {k : ℝ} (hk : 0 < k) :
    abLevelSol n k (fun r => abRB n φ (k * r)) (fun r => k * abRB1 n φ (k * r)) := by
  intro r hr
  have hkr : 0 < k * r := mul_pos hk hr
  have hlin : HasDerivAt (fun y : ℝ => k * y) (k * 1) r := (hasDerivAt_id' r).const_mul k
  refine ⟨((hasDerivAt_abRB n φ hkr.ne').comp r hlin).congr_deriv (by ring),
    (((hasDerivAt_abRB1 n φ hkr.ne').comp r hlin).const_mul k).congr_deriv ?_⟩
  rw [abRB_ode φ n _ hkr]
  field_simp

/-- Every solution of order `n` is a combination of the regular and irregular members. -/
theorem abLevelSol_eq_comb {k : ℝ} (hk : 0 < k) (n : ℕ) : ∀ {g g1 : ℝ → ℝ},
    abLevelSol n k g g1 → ∃ a b : ℝ, ∀ r, 0 < r →
      g r = a * abRB n 0 (k * r) + b * abRB n (Real.pi / 2) (k * r) := by
  induction n with
  | zero =>
    intro g g1 hS
    obtain ⟨a, b, h⟩ := abLevelSol_zero_eq hk.ne' hS
    refine ⟨a, b, fun r hr => ?_⟩
    rw [h r hr]
    simp [abRB, abRiccatiForm, abRiccatiCoeffs, Real.sin_add_pi_div_two]
  | succ n ih =>
    intro g g1 hS
    obtain ⟨a, b, hu⟩ := ih (abLevelSol_lower hS)
    have hUD : ∀ r, 0 < r → HasDerivAt
        (fun r => a * abRB n 0 (k * r) + b * abRB n (Real.pi / 2) (k * r))
        (a * (k * abRB1 n 0 (k * r)) + b * (k * abRB1 n (Real.pi / 2) (k * r))) r :=
      fun r hr => ((abRB_levelSol n 0 hk r hr).1.const_mul a).add
        ((abRB_levelSol n (Real.pi / 2) hk r hr).1.const_mul b)
    refine ⟨a / k, b / k, fun r hr => ?_⟩
    have e1 := hu r hr
    have e2 := ((abLevelSol_lower hS r hr).1.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with y hy using (hu y hy).symm)).unique (hUD r hr)
    have hk2 : k ^ 2 * g r = ((n : ℝ) + 1) * r⁻¹ *
        (a * abRB n 0 (k * r) + b * abRB n (Real.pi / 2) (k * r)) -
        k * (a * abRB1 n 0 (k * r) + b * abRB1 n (Real.pi / 2) (k * r)) := by
      linear_combination ((n : ℝ) + 1) * r⁻¹ * e1 - e2
    have hkr : k * r ≠ 0 := (mul_pos hk hr).ne'
    rw [abRB_succ n 0 hkr, abRB_succ n _ hkr]
    have : g r = (k ^ 2)⁻¹ * (k ^ 2 * g r) := by field_simp
    rw [this, hk2]
    field_simp
    ring

/-- Behaviour at the origin: `x^n S(x)` (phase `φ`) extends smoothly to `0` with value
`(2n−1)!! sin φ`. -/
theorem abRB_origin (φ : ℝ) (n : ℕ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < x → F x = x ^ n * abRB n φ x) ∧
      F 0 = (∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1)) * Real.sin φ := by
  induction n with
  | zero =>
    refine ⟨fun x => Real.sin (x + φ), by fun_prop, fun x _ => ?_, by simp⟩
    simp [abRB, abRiccatiForm, abRiccatiCoeffs]
  | succ n ih =>
    obtain ⟨F, hF, hFx, hF0⟩ := ih
    have hd := (contDiff_infty_iff_deriv.mp hF).2
    refine ⟨fun x => (2 * (n : ℝ) + 1) * F x - x * deriv F x,
      (contDiff_const.mul hF).sub (contDiff_id.mul hd), fun x hx => ?_, ?_⟩
    · have hev : F =ᶠ[𝓝 x] fun y => y ^ n * abRB n φ y := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using hFx y hy
      have hD : HasDerivAt F ((n : ℝ) * x ^ (n - 1) * abRB n φ x + x ^ n * abRB1 n φ x) x :=
        ((hasDerivAt_pow n x).mul (hasDerivAt_abRB n φ hx.ne')).congr_of_eventuallyEq hev
      show (2 * (n : ℝ) + 1) * F x - x * deriv F x = _
      rw [hD.deriv, hFx x hx, abRB_succ n φ hx.ne']
      have hxn : x * ((n : ℝ) * x ^ (n - 1)) = n * x ^ n := by
        rcases n with _ | m
        · simp
        · simp only [Nat.add_sub_cancel]; push_cast; ring
      have hxi : x ^ (n + 1) * x⁻¹ = x ^ n := by
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]
      linear_combination (-abRB n φ x) * hxn - ((n : ℝ) + 1) * abRB n φ x * hxi
    · simp only [zero_mul, sub_zero, hF0, Finset.prod_range_succ]
      ring

/-! ### From the radial equation to the Riccati–Bessel equation -/

/-- Liouville conjugation `g = √r f` at order `ν = n + 1/2`. -/
theorem abRadial_levelSol (n : ℕ) (k : ℝ) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ((n : ℝ) + 1 / 2) f r = k ^ 2 * r ^ 2 * f r) :
    abLevelSol n k (fun r => Real.sqrt r * f r)
      (fun r => 1 / (2 * Real.sqrt r) * f r + Real.sqrt r * deriv f r) := by
  intro r hr
  refine ⟨(Real.hasDerivAt_sqrt hr.ne').mul (hDiff r hr).hasDerivAt, ?_⟩
  have hq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hs := Real.hasDerivAt_sqrt hr.ne'
  have h2 : HasDerivAt (fun x => 2 * Real.sqrt x) (2 * (1 / (2 * Real.sqrt r))) r :=
    hs.const_mul 2
  have hinv := h2.inv (by positivity)
  have hd := (hinv.mul (hDiff r hr).hasDerivAt).add (hs.mul (hDiff2 r hr).hasDerivAt)
  have hfun : ((fun x => 2 * Real.sqrt x)⁻¹ * f + (fun x => Real.sqrt x) * deriv f) =
      fun r => 1 / (2 * Real.sqrt r) * f r + Real.sqrt r * deriv f r := by
    funext x; simp [one_div]
  rw [hfun] at hd
  convert hd using 1
  set q := Real.sqrt r with hqdef
  have hr2 : r = q ^ 2 := (Real.sq_sqrt hr.le).symm
  have hE := hRadial r hr
  unfold abRadialKinetic at hE
  have h4 : q ^ 4 = r ^ 2 := by rw [hr2]; ring
  have h2' : q ^ 2 = r := hr2.symm
  have key : deriv (deriv f) r =
      (((n : ℝ) + 1 / 2) ^ 2 * f r - q ^ 2 * deriv f r - k ^ 2 * q ^ 4 * f r) / q ^ 4 := by
    rw [eq_div_iff (by positivity)]
    linear_combination -hE + (deriv (deriv f) r + k ^ 2 * f r) * h4 + deriv f r * h2'
  simp only [Pi.inv_apply]
  rw [key, show r⁻¹ = (q ^ 2)⁻¹ by rw [← hr2]]
  field_simp
  ring

/-- **Regular half-integer-order radial solutions.** For `ν = n + 1/2` and `k > 0`, every
solution of the radial equation on `r > 0` that is twice differentiable there and bounded on
`(0, 1]` is a real multiple of `r^{−1/2} S_n(kr)`. -/
theorem ab_half_integer_regular_unique (n : ℕ) (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ((n : ℝ) + 1 / 2) f r = k ^ 2 * r ^ 2 * f r)
    (hBdd : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) :
    ∃ a : ℝ, ∀ r, 0 < r → f r = a * (r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r)) := by
  obtain ⟨a, b, hab⟩ := abLevelSol_eq_comb hk n (abRadial_levelSol n k f hDiff hDiff2 hRadial)
  obtain ⟨FS, hFS, hFSx, hFS0⟩ := abRB_origin 0 n
  obtain ⟨FC, hFC, hFCx, hFC0⟩ := abRB_origin (Real.pi / 2) n
  obtain ⟨M, hM⟩ := hBdd
  set P := ∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1) with hPdef
  have hP : 0 < P := Finset.prod_pos (fun i _ => by positivity)
  have hrep : ∀ r, 0 < r →
      (k * r) ^ n * (Real.sqrt r * f r) = a * FS (k * r) + b * FC (k * r) := by
    intro r hr
    have hkr : 0 < k * r := mul_pos hk hr
    rw [hFSx _ hkr, hFCx _ hkr, hab r hr]
    ring
  have hc : Continuous (fun r => a * FS (k * r) + b * FC (k * r)) := by
    have := hFS.continuous; have := hFC.continuous; fun_prop
  have hlim1 : Tendsto (fun r => a * FS (k * r) + b * FC (k * r)) (𝓝[>] 0) (𝓝 (b * P)) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    convert this using 2
    simp [hFS0, hFC0]
  have hlim0 : Tendsto (fun r => a * FS (k * r) + b * FC (k * r)) (𝓝[>] 0) (𝓝 0) := by
    have hg : Tendsto (fun r : ℝ => (k * r) ^ n * (Real.sqrt r * M)) (𝓝[>] 0) (𝓝 0) := by
      have hc' : Continuous (fun r : ℝ => (k * r) ^ n * (Real.sqrt r * M)) := by fun_prop
      have := (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
      with r hr1 hr0
    have hr0' : 0 < r := hr0
    have hkn : (0 : ℝ) ≤ (k * r) ^ n := by positivity
    rw [← hrep r hr0', Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hkn,
      abs_of_nonneg (Real.sqrt_nonneg r)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hM r hr0' (le_of_lt hr1)) (Real.sqrt_nonneg r)) hkn
  have hbP : b * P = 0 := tendsto_nhds_unique hlim1 hlim0
  have hb : b = 0 := (mul_eq_zero.mp hbP).resolve_right hP.ne'
  refine ⟨a, fun r hr => ?_⟩
  have h1 := hab r hr
  rw [hb, zero_mul, add_zero, abRB_zero_phase] at h1
  have hq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hpow : r ^ (-(1 / 2) : ℝ) = (Real.sqrt r)⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.sqrt_eq_rpow]
  rw [hpow]
  field_simp
  linarith

/-! ### Existence of the regular profile -/

/-- **Existence.** `r^{−1/2} S_n(kr)` solves the radial equation of order `n + 1/2` on `r > 0`. -/
theorem abRiccatiBessel_radial (n : ℕ) {k : ℝ} (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    abRadialKinetic ((n : ℝ) + 1 / 2)
        (fun x => x ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * x)) r =
      k ^ 2 * r ^ 2 * (r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r)) := by
  have hS := abRB_levelSol n 0 hk
  set G : ℝ → ℝ := fun x => abRB n 0 (k * x) with hG
  set G1 : ℝ → ℝ := fun x => k * abRB1 n 0 (k * x) with hG1
  set f : ℝ → ℝ := fun x => x ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * x) with hf
  have hs : ∀ y, 0 < y → HasDerivAt (fun x => (Real.sqrt x)⁻¹)
      (-(1 / (2 * Real.sqrt y)) / Real.sqrt y ^ 2) y := fun y hy =>
    (Real.hasDerivAt_sqrt hy.ne').inv (Real.sqrt_pos.mpr hy).ne'
  have hfe : ∀ y, 0 < y → f y = (Real.sqrt y)⁻¹ * G y := fun y hy => by
    simp only [hf, hG, abRB_zero_phase, Real.rpow_neg hy.le, Real.sqrt_eq_rpow]
  set f1 : ℝ → ℝ := fun x => -(1 / 2) * (Real.sqrt x)⁻¹ ^ 3 * G x + (Real.sqrt x)⁻¹ * G1 x
    with hf1
  have hD : ∀ y, 0 < y → HasDerivAt f (f1 y) y := fun y hy => by
    have hq : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    refine (((hs y hy).mul (hS y hy).1).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hy] with z hz using hfe z hz
    · simp only [hf1]; field_simp
  have hev : deriv f =ᶠ[𝓝 r] f1 := by
    filter_upwards [Ioi_mem_nhds hr] with y hy using (hD y hy).deriv
  have hD2 := ((((hs r hr).fun_pow 3).const_mul (-(1 / 2 : ℝ))).mul (hS r hr).1).add
    ((hs r hr).mul (hS r hr).2)
  have hdd : deriv (deriv f) r = _ := hev.deriv_eq.trans hD2.deriv
  show abRadialKinetic _ f r = k ^ 2 * r ^ 2 * f r
  unfold abRadialKinetic
  rw [hdd, (hD r hr).deriv, hfe r hr]
  simp only [hf1]
  set q := Real.sqrt r with hqdef
  have hq : 0 < q := Real.sqrt_pos.mpr hr
  have hr2 : r = q ^ 2 := (Real.sq_sqrt hr.le).symm
  rw [show r⁻¹ = (q ^ 2)⁻¹ by rw [← hr2]]
  rw [hr2]
  have hq2 : q ^ 2 * q⁻¹ ^ 2 = 1 := by field_simp
  field_simp
  linear_combination (-3 * G (q ^ 2)) * hq2

/-! ### Large-`r` asymptotics -/

theorem abRiccatiCoeffs_eval_zero (n : ℕ) :
    (abRiccatiCoeffs n).1.eval 0 = 1 ∧ (abRiccatiCoeffs n).2.eval 0 = 0 := by
  induction n with
  | zero => simp [abRiccatiCoeffs]
  | succ n ih => simp [abRiccatiCoeffs, ih.1, ih.2]

theorem abPoly_eval_sub_le (P : Polynomial ℝ) :
    ∃ K, ∀ t, 0 ≤ t → t ≤ 1 → |P.eval t - P.eval 0| ≤ K * t := by
  obtain ⟨Q, hQ⟩ : X ∣ P - C (P.eval 0) := by
    rw [X_dvd_iff]; simp [coeff_zero_eq_eval_zero]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Q.continuous (R := ℝ)).continuousOn
  refine ⟨K, fun t ht0 ht1 => ?_⟩
  have h := congrArg (eval t) hQ
  simp only [eval_sub, eval_C, eval_mul, eval_X] at h
  rw [h, abs_mul, abs_of_nonneg ht0, mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa using hK t ⟨ht0, ht1⟩) ht0

/-- `S(x) = sin(x − nπ/2 + φ) + O(1/x)` for `x ≥ 1`. -/
theorem abRB_asymp (n : ℕ) (φ : ℝ) : ∃ K, ∀ x, 1 ≤ x →
    |abRB n φ x - Real.sin (x - (n : ℝ) * Real.pi / 2 + φ)| ≤ K / x := by
  obtain ⟨KA, hA⟩ := abPoly_eval_sub_le (abRiccatiCoeffs n).1
  obtain ⟨KB, hB⟩ := abPoly_eval_sub_le (abRiccatiCoeffs n).2
  obtain ⟨h0A, h0B⟩ := abRiccatiCoeffs_eval_zero n
  refine ⟨KA + KB, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have ht0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  have ht1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hA' := hA _ ht0 ht1
  rw [h0A] at hA'
  have hB' := hB _ ht0 ht1
  rw [h0B, sub_zero] at hB'
  have e : abRB n φ x - Real.sin (x - (n : ℝ) * Real.pi / 2 + φ) =
      ((abRiccatiCoeffs n).1.eval x⁻¹ - 1) * Real.sin (x - ((n : ℝ) * Real.pi / 2 - φ)) +
        (abRiccatiCoeffs n).2.eval x⁻¹ * Real.cos (x - ((n : ℝ) * Real.pi / 2 - φ)) := by
    simp only [abRB, abRiccatiForm]
    rw [show x - (n : ℝ) * Real.pi / 2 + φ = x - ((n : ℝ) * Real.pi / 2 - φ) by ring]
    ring
  rw [e]
  have hKA : 0 ≤ KA * x⁻¹ := (abs_nonneg _).trans hA'
  calc _ ≤ |(abRiccatiCoeffs n).1.eval x⁻¹ - 1| * |Real.sin (x - ((n : ℝ) * Real.pi / 2 - φ))| +
        |(abRiccatiCoeffs n).2.eval x⁻¹| * |Real.cos (x - ((n : ℝ) * Real.pi / 2 - φ))| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ KA * x⁻¹ * 1 + KB * x⁻¹ * 1 :=
        add_le_add (mul_le_mul hA' (Real.abs_sin_le_one _) (abs_nonneg _) hKA)
          (mul_le_mul hB' (Real.abs_cos_le_one _) (abs_nonneg _) ((abs_nonneg _).trans hB'))
    _ = (KA + KB) / x := by ring

/-- `sin(x − nπ/2) = c (e^{−ix} + R e^{ix})` with `R = abHankelRatio (n + 1/2)`. -/
theorem abSin_hankel (n : ℕ) (x : ℝ) :
    ((Real.sin (x - (n : ℝ) * Real.pi / 2) : ℝ) : ℂ) =
      I / 2 * Complex.exp ((((n : ℝ) * Real.pi / 2 : ℝ) : ℂ) * I) *
        (Complex.exp (-((x : ℝ) : ℂ) * I) +
          abHankelRatio ((n : ℝ) + 1 / 2) * Complex.exp (((x : ℝ) : ℂ) * I)) := by
  set N := Complex.exp ((((n : ℝ) * Real.pi / 2 : ℝ) : ℂ) * I) with hN
  set M := Complex.exp (-((((n : ℝ) * Real.pi / 2 : ℝ) : ℂ) * I)) with hM
  have hNM : N * M = 1 := by rw [hN, hM, ← Complex.exp_add]; simp
  have h1 : Complex.exp (-(((x - (n : ℝ) * Real.pi / 2 : ℝ)) : ℂ) * I) =
      Complex.exp (-((x : ℝ) : ℂ) * I) * N := by
    rw [hN, ← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp ((((x - (n : ℝ) * Real.pi / 2 : ℝ)) : ℂ) * I) =
      Complex.exp (((x : ℝ) : ℂ) * I) * M := by
    rw [hM, ← Complex.exp_add]; congr 1; push_cast; ring
  have h3 : abHankelRatio ((n : ℝ) + 1 / 2) = -(M * M) := by
    unfold abHankelRatio
    rw [show -((((Real.pi * ((n : ℝ) + 1 / 2 + 1 / 2)) : ℝ)) : ℂ) * I =
        -((((n : ℝ) * Real.pi / 2 : ℝ) : ℂ) * I) + -((((n : ℝ) * Real.pi / 2 : ℝ) : ℂ) * I) +
          -((Real.pi : ℂ) * I) by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_neg ((Real.pi : ℂ) * I),
      Complex.exp_pi_mul_I, hM]
    ring
  rw [Complex.ofReal_sin, Complex.sin, h1, h2, h3]
  linear_combination (I / 2 * M * Complex.exp (((x : ℝ) : ℂ) * I)) * hNM

/-- **Half-integer channel phase.** At flux `1/2`, in a channel `m` of order
`|m − 1/2| = n + 1/2` (`m = n + 1` or `m = −n`), every regular radial solution satisfies
`√r f(r) = c (e^{−ikr} + R e^{ikr}) + O(1/r)` as `r → ∞`, with `R` the Hankel ratio of order
`|m − 1/2|`, and the partial-wave character of `AharonovBohmAbelScattering` is `R` divided by
the free Hankel ratio of order `|m|`. -/
theorem ab_half_integer_channel_out_in (n : ℕ) (m : ℤ) (hm : m = (n : ℤ) + 1 ∨ m = -(n : ℤ))
    (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic |(m : ℝ) - 1 / 2| f r = k ^ 2 * r ^ 2 * f r)
    (hBdd : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) :
    (∃ c : ℂ, (fun r : ℝ => ((Real.sqrt r * f r : ℝ) : ℂ) -
        c * (Complex.exp (-((k * r : ℝ) : ℂ) * I) +
          abHankelRatio |(m : ℝ) - 1 / 2| * Complex.exp (((k * r : ℝ) : ℂ) * I)))
        =O[atTop] (fun r : ℝ => r⁻¹)) ∧
    abPlanarCharacter (1 / 2) m = abHankelRatio |(m : ℝ) - 1 / 2| / abHankelRatio |(m : ℝ)| := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hν : |(m : ℝ) - 1 / 2| = (n : ℝ) + 1 / 2 := by
    rcases hm with rfl | rfl
    · push_cast
      rw [abs_of_pos (by linarith)]
      ring
    · push_cast
      rw [abs_of_neg (by linarith)]
      ring
  refine ⟨?_, abPlanarCharacter_eq_hankelRatio _ _⟩
  rw [hν] at hRadial ⊢
  obtain ⟨a, ha⟩ := ab_half_integer_regular_unique n k hk f hDiff hDiff2 hRadial hBdd
  obtain ⟨K, hK⟩ := abRB_asymp n 0
  refine ⟨(a : ℂ) * (I / 2 * Complex.exp ((((n : ℝ) * Real.pi / 2 : ℝ) : ℂ) * I)), ?_⟩
  refine Asymptotics.IsBigO.of_bound (|a| * K / k) ?_
  filter_upwards [eventually_ge_atTop (1 / k), eventually_gt_atTop 0] with r hr hr0
  have hkr : 1 ≤ k * r := by
    rw [div_le_iff₀ hk] at hr; linarith
  have hpow : r ^ (-(1 / 2) : ℝ) = (Real.sqrt r)⁻¹ := by
    rw [Real.rpow_neg hr0.le, Real.sqrt_eq_rpow]
  have hq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hsf : Real.sqrt r * f r = a * abRiccatiBessel n (k * r) := by
    rw [ha r hr0, hpow]; field_simp
  have hsin := abSin_hankel n (k * r)
  have hK' := hK (k * r) hkr
  rw [abRB_zero_phase, add_zero] at hK'
  rw [hsf, show (a : ℂ) * (I / 2 * Complex.exp ((((n : ℝ) * Real.pi / 2 : ℝ) : ℂ) * I)) *
      (Complex.exp (-((k * r : ℝ) : ℂ) * I) +
        abHankelRatio ((n : ℝ) + 1 / 2) * Complex.exp (((k * r : ℝ) : ℂ) * I)) =
      ((a * Real.sin (k * r - (n : ℝ) * Real.pi / 2) : ℝ) : ℂ) by
        push_cast at hsin ⊢; linear_combination (-(a : ℂ)) * hsin]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)]
  calc |a| * |abRiccatiBessel n (k * r) - Real.sin (k * r - (n : ℝ) * Real.pi / 2)|
      ≤ |a| * (K / (k * r)) := mul_le_mul_of_nonneg_left hK' (abs_nonneg a)
    _ = |a| * K / k * r⁻¹ := by field_simp

end Coelestis.AdvancedQuantum
