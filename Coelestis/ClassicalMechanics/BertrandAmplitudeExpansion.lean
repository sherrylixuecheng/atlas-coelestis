import Coelestis.ClassicalMechanics.BertrandApsidalClosure
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# CM-11 · Bertrand: the second Bertrand condition from closure at finite amplitude

**Theory.** Step 2 of Bertrand's theorem (1873): among power laws `F = k r ^ p` with `p + 3 > 0`,
closure of all bounded orbits near a circle forces `β² = p + 3 ∈ {1, 4}`, i.e. the inverse-square
law (`p = -2`) or the harmonic law (`p = 1`). Here this is derived from the second-order
(Lindstedt–Poincaré) amplitude expansion of Binet's equation, replacing the cubic isochrony
input `hiso` of CM-11.4 / CM-11.7.

**Setting.** Binet's equation `u'' + u = J(u)` in the orbital angle, normalized so that `u = 1` is
the circular orbit (`J(1) = 1`), with `J(1 + x) = 1 + J₁ x + J₂ x²/2 + J₃ x³/6 + o(x³)` and
`β² = 1 - J₁ > 0`. In the stretched angle `φ = ω θ` the ansatz is
`u = 1 + ε cos φ + ε² x₂(φ) + ε³ x₃(φ)`, `ω = β + ω₂ ε²`, with `2π`-periodic `C²` corrections.

1. `lindstedt_third_order_frequency`: if the order-`ε²` and order-`ε³` equations hold with
   periodic solutions, then `24 β³ ω₂ = -(10 α₂² + 9 β² α₃)` (`α₂ = J₂/2`, `α₃ = J₃/6`). Proof:
   periodic Green identity `∫(f'' + f) g = ∫ f (g'' + g)` over one period with test functions
   `1`, `cos²` and `cos` (no explicit solving, no secular term).
2. `lindstedt_hierarchy_of_residual`: if the ansatz solves Binet's equation to `o(ε³)` at every
   `φ`, the order-`ε²` and order-`ε³` equations hold.
3. `power_law_lindstedt_frequency`: for `J(u) = u ^ (-p - 2)` (Taylor expansion proved from
   Mathlib's `taylor_isLittleO`), `24 ω₂ = -β (β² - 1)(β² - 4)`; so the apsidal angle
   `π / (β + ω₂ ε²) = π/β + π (β² - 1)(β² - 4) ε² / (24 β) + o(ε²)`.
4. `frequency_correction_zero_of_amplitude_closure`: if the radial frequency `Ω(ε)` of the orbit of
   amplitude `ε` is continuous, positive, every apsidal angle `π / Ω(ε)` is a rational multiple of
   `π`, and `Ω(ε) = β + ω₂ ε² + o(ε²)`, then `ω₂ = 0`.
5. `bertrand_exponent_of_amplitude_closure`: 3 + 4 give `p = -2` or `p = 1`.
6. `bertrand_of_amplitude_closure`: CM-11.7 with `hiso` replaced by 2–5 at the circular orbit of
   radius `1`, for the Binet right-hand side `J(u) = c F(1/u) / u²`, `c F(1) = 1`.

**Assumptions not derived here.** That the true orbit has the stated third-order amplitude
expansion (`hres`: the Lindstedt–Poincaré ansatz is an `o(ε³)` solution) and that its true radial
frequency is `β + ω₂ ε² + o(ε²)` with the same `ω₂` (`hexp`) are hypotheses; they are the
asymptotic validity of Lindstedt–Poincaré, not proved here. The step "every bounded orbit near the
circle closes ⇒ `π / Ω(ε) ∈ ℚ π`" is the closure hypothesis itself. The reduction from Newton's
equations to Binet's equation stays outside the scope, as in CM-11.1–CM-11.7.

See Bertrand (1873), translated by Santos, Soares and Tort (2011); Landau and Lifshitz,
*Mechanics*, §28 (anharmonic frequency shift); Goldstein, Poole and Safko, Appendix A.
-/

namespace Coelestis.ClassicalMechanics

open Filter Topology Asymptotics

/-- Periodic Green identity on one period: `∫ (f'' + f) g = ∫ f (g'' + g)` over `[0, 2π]`. -/
private theorem periodic_green {f f' f'' g g' g'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'')
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hg'' : Continuous g'')
    (hfp : f (2 * Real.pi) = f 0) (hf'p : f' (2 * Real.pi) = f' 0)
    (hgp : g (2 * Real.pi) = g 0) (hg'p : g' (2 * Real.pi) = g' 0) :
    ∫ x in (0 : ℝ)..2 * Real.pi, (f'' x + f x) * g x =
      ∫ x in (0 : ℝ)..2 * Real.pi, f x * (g'' x + g x) := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have cf' : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have cg' : Continuous g' := continuous_iff_continuousAt.2 fun x => (hg' x).continuousAt
  have e1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * Real.pi)
    (fun x _ => hg x) (fun x _ => hf' x) (cg'.intervalIntegrable _ _) (hf''.intervalIntegrable _ _)
  have e2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * Real.pi)
    (fun x _ => hf x) (fun x _ => hg' x) (cf'.intervalIntegrable _ _) (hg''.intervalIntegrable _ _)
  have L : ∫ x in (0 : ℝ)..2 * Real.pi, (f'' x + f x) * g x =
      (∫ x in (0 : ℝ)..2 * Real.pi, g x * f'' x) + ∫ x in (0 : ℝ)..2 * Real.pi, f x * g x := by
    rw [← intervalIntegral.integral_add (f := fun x => g x * f'' x) (g := fun x => f x * g x)
      ((cg.mul hf'').intervalIntegrable _ _) ((cf.mul cg).intervalIntegrable _ _)]
    congr 1; ext x; ring
  have R : ∫ x in (0 : ℝ)..2 * Real.pi, f x * (g'' x + g x) =
      (∫ x in (0 : ℝ)..2 * Real.pi, f x * g'' x) + ∫ x in (0 : ℝ)..2 * Real.pi, f x * g x := by
    rw [← intervalIntegral.integral_add (f := fun x => f x * g'' x) (g := fun x => f x * g x)
      ((cf.mul hg'').intervalIntegrable _ _) ((cf.mul cg).intervalIntegrable _ _)]
    congr 1; ext x; ring
  have S : ∫ x in (0 : ℝ)..2 * Real.pi, g' x * f' x = ∫ x in (0 : ℝ)..2 * Real.pi, f' x * g' x := by
    congr 1; ext x; ring
  rw [L, R, e1, e2, hfp, hf'p, hgp, hg'p, S]
  ring

private theorem integral_cos_sq_period : ∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x ^ 2 = Real.pi := by
  rw [integral_cos_sq]; simp

private theorem integral_cos_four_period :
    ∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x ^ 4 = 3 * Real.pi / 4 := by
  have h := integral_cos_pow (a := 0) (b := 2 * Real.pi) (n := 2)
  norm_num at h
  rw [h]
  ring

/-- **Lindstedt–Poincaré solvability at third order.** Write the Binet equation about the circular
orbit `u = 1` in the stretched angle `φ = ω θ` as `ω² x'' + β² x = α₂ x² + α₃ x³ + …` and expand
`x = ε cos φ + ε² x₂ + ε³ x₃`, `ω = β + ε² ω₂`. If the order-`ε²` and order-`ε³` equations
have `2π`-periodic `C²` solutions `x₂`, `x₃`, then the frequency correction is fixed:
`24 β³ ω₂ = -(10 α₂² + 9 β² α₃)` (absence of secular terms). -/
theorem lindstedt_third_order_frequency {β ω₂ α₂ α₃ : ℝ} (hβ : 0 < β)
    {x₂ x₂' x₂'' x₃ x₃' x₃'' : ℝ → ℝ}
    (hx₂ : ∀ φ, HasDerivAt x₂ (x₂' φ) φ) (hx₂' : ∀ φ, HasDerivAt x₂' (x₂'' φ) φ)
    (hx₂c : Continuous x₂'')
    (hx₃ : ∀ φ, HasDerivAt x₃ (x₃' φ) φ) (hx₃' : ∀ φ, HasDerivAt x₃' (x₃'' φ) φ)
    (hx₃c : Continuous x₃'')
    (hp₂ : Function.Periodic x₂ (2 * Real.pi)) (hp₂' : Function.Periodic x₂' (2 * Real.pi))
    (hp₃ : Function.Periodic x₃ (2 * Real.pi)) (hp₃' : Function.Periodic x₃' (2 * Real.pi))
    (h₂ : ∀ φ, β ^ 2 * (x₂'' φ + x₂ φ) = α₂ * Real.cos φ ^ 2)
    (h₃ : ∀ φ, β ^ 2 * (x₃'' φ + x₃ φ) - 2 * β * ω₂ * Real.cos φ =
      2 * α₂ * Real.cos φ * x₂ φ + α₃ * Real.cos φ ^ 3) :
    24 * β ^ 3 * ω₂ = -(10 * α₂ ^ 2 + 9 * β ^ 2 * α₃) := by
  have hb : β ^ 2 ≠ 0 := by positivity
  have cx₂ : Continuous x₂ := continuous_iff_continuousAt.2 fun φ => (hx₂ φ).continuousAt
  have b₂ : x₂ (2 * Real.pi) = x₂ 0 := by simpa using hp₂ 0
  have b₂' : x₂' (2 * Real.pi) = x₂' 0 := by simpa using hp₂' 0
  have b₃ : x₃ (2 * Real.pi) = x₃ 0 := by simpa using hp₃ 0
  have b₃' : x₃' (2 * Real.pi) = x₃' 0 := by simpa using hp₃' 0
  have e₂ : ∀ x, x₂'' x + x₂ x = α₂ / β ^ 2 * Real.cos x ^ 2 := by
    intro x; field_simp; linear_combination h₂ x
  -- test function 1
  have G1 := periodic_green (g := fun _ => (1 : ℝ)) (g' := fun _ => 0) (g'' := fun _ => 0)
    hx₂ hx₂' hx₂c (fun x => hasDerivAt_const x _) (fun x => hasDerivAt_const x _)
    continuous_const b₂ b₂' rfl rfl
  simp only [mul_one, zero_add] at G1
  simp_rw [e₂] at G1
  rw [intervalIntegral.integral_const_mul, integral_cos_sq_period] at G1
  -- test function cos²
  have hc2 : ∀ x, HasDerivAt (fun x => Real.cos x ^ 2) (-(2 * Real.sin x * Real.cos x)) x := by
    intro x
    exact ((Real.hasDerivAt_cos x).pow 2).congr_deriv (by simp; ring)
  have hc2' : ∀ x, HasDerivAt (fun x => -(2 * Real.sin x * Real.cos x))
      (2 * Real.sin x ^ 2 - 2 * Real.cos x ^ 2) x := by
    intro x
    exact (((Real.hasDerivAt_sin x).const_mul 2).mul (Real.hasDerivAt_cos x)).neg.congr_deriv
      (by ring)
  have G2 := periodic_green hx₂ hx₂' hx₂c hc2 hc2' (by fun_prop) b₂ b₂'
    (by simp) (by simp)
  have e₂c : ∀ x, (x₂'' x + x₂ x) * Real.cos x ^ 2 = α₂ / β ^ 2 * Real.cos x ^ 4 := by
    intro x; rw [e₂]; ring
  have e₂r : ∀ x, x₂ x * (2 * Real.sin x ^ 2 - 2 * Real.cos x ^ 2 + Real.cos x ^ 2) =
      2 * x₂ x - 3 * (x₂ x * Real.cos x ^ 2) := by
    intro x; linear_combination (2 * x₂ x) * Real.sin_sq_add_cos_sq x
  simp_rw [e₂c, e₂r] at G2
  rw [intervalIntegral.integral_const_mul, integral_cos_four_period,
    intervalIntegral.integral_sub (f := fun x => 2 * x₂ x)
      (g := fun x => 3 * (x₂ x * Real.cos x ^ 2))
      ((continuous_const.mul cx₂).intervalIntegrable _ _)
      ((continuous_const.mul (cx₂.mul (by fun_prop))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← G1] at G2
  set K := ∫ x in (0 : ℝ)..2 * Real.pi, x₂ x * Real.cos x ^ 2 with hKdef
  have hA : α₂ / β ^ 2 * β ^ 2 = α₂ := div_mul_cancel₀ _ hb
  have hK : K * β ^ 2 = 5 * α₂ * Real.pi / 12 := by
    linear_combination (β ^ 2 / 3) * G2 + (5 * Real.pi / 12) * hA
  -- third order, test function cos
  have G3 := periodic_green (g := Real.cos) (g' := fun x => -Real.sin x)
    (g'' := fun x => -Real.cos x) hx₃ hx₃' hx₃c Real.hasDerivAt_cos
    (fun x => (Real.hasDerivAt_sin x).neg) (by fun_prop) b₃ b₃' (by simp) (by simp)
  simp only [neg_add_cancel, mul_zero, intervalIntegral.integral_zero] at G3
  have e₃ : ∀ x, β ^ 2 * ((x₃'' x + x₃ x) * Real.cos x) =
      2 * α₂ * (x₂ x * Real.cos x ^ 2) + α₃ * Real.cos x ^ 4 + 2 * β * ω₂ * Real.cos x ^ 2 := by
    intro x; linear_combination Real.cos x * h₃ x
  have hz : ∫ x in (0 : ℝ)..2 * Real.pi, β ^ 2 * ((x₃'' x + x₃ x) * Real.cos x) = 0 := by
    rw [intervalIntegral.integral_const_mul, G3, mul_zero]
  simp_rw [e₃] at hz
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_four_period, integral_cos_sq_period] at hz
  rotate_left
  · exact (by fun_prop : Continuous fun x => 2 * α₂ * (x₂ x * Real.cos x ^ 2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x => α₃ * Real.cos x ^ 4).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x =>
      2 * α₂ * (x₂ x * Real.cos x ^ 2) + α₃ * Real.cos x ^ 4).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x => 2 * β * ω₂ * Real.cos x ^ 2).intervalIntegrable _ _
  have hpi : (24 * β ^ 3 * ω₂) * Real.pi = (-(10 * α₂ ^ 2 + 9 * β ^ 2 * α₃)) * Real.pi := by
    linear_combination 12 * β ^ 2 * hz - 24 * α₂ * hK
  exact mul_right_cancel₀ Real.pi_ne_zero hpi

private theorem eq_of_tendsto_off_zero {f g : ℝ → ℝ} {a : ℝ} (hf : Tendsto f (𝓝[≠] 0) (𝓝 a))
    (hg : Continuous g) (heq : ∀ ε, ε ≠ 0 → f ε = g ε) : g 0 = a := by
  have hg' : Tendsto f (𝓝[≠] 0) (𝓝 (g 0)) :=
    ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun ε hε => (heq ε hε).symm)
  exact tendsto_nhds_unique hg' hf

/-- **Order equations from the amplitude expansion.** Let `J` be the right-hand side of the
normalized Binet equation `u'' + u = J(u)` (circular orbit `u = 1`), with third-order Taylor
coefficients `J₁, J₂, J₃` at `1` and `β² = 1 - J₁`. Suppose the Lindstedt–Poincaré ansatz
`u = 1 + X`, `X = ε cos φ + ε² x₂ + ε³ x₃`, angular frequency `ω = β + ω₂ ε²` (so `u'' = ω² X''`)
satisfies the Binet equation up to `o(ε³)` at every `φ`. Then the order-`ε²` and order-`ε³`
equations of `lindstedt_third_order_frequency` hold with `α₂ = J₂/2`, `α₃ = J₃/6`. -/
theorem lindstedt_hierarchy_of_residual {J : ℝ → ℝ} {J₁ J₂ J₃ β ω₂ : ℝ}
    (hβ : β ^ 2 = 1 - J₁)
    (hJ : (fun x => J (1 + x) - (1 + J₁ * x + J₂ / 2 * x ^ 2 + J₃ / 6 * x ^ 3)) =o[𝓝 0]
      fun x => x ^ 3)
    {x₂ x₂'' x₃ x₃'' : ℝ → ℝ}
    (hres : ∀ φ, (fun ε : ℝ =>
        (β + ω₂ * ε ^ 2) ^ 2 * (-(ε * Real.cos φ) + ε ^ 2 * x₂'' φ + ε ^ 3 * x₃'' φ)
          + (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))
          - J (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))) =o[𝓝 0] fun ε => ε ^ 3) :
    ∀ φ, β ^ 2 * (x₂'' φ + x₂ φ) = J₂ / 2 * Real.cos φ ^ 2 ∧
      β ^ 2 * (x₃'' φ + x₃ φ) - 2 * β * ω₂ * Real.cos φ =
        2 * (J₂ / 2) * Real.cos φ * x₂ φ + J₃ / 6 * Real.cos φ ^ 3 := by
  intro φ
  set c := Real.cos φ
  set y₂ := x₂ φ
  set y₃ := x₃ φ
  set z₂ := x₂'' φ
  set z₃ := x₃'' φ
  set X : ℝ → ℝ := fun ε => ε * c + ε ^ 2 * y₂ + ε ^ 3 * y₃ with hXdef
  have hXc : Continuous X := by fun_prop
  have hX0 : Tendsto X (𝓝 0) (𝓝 0) := by simpa [X] using hXc.tendsto 0
  have hT := hJ.comp_tendsto hX0
  have hXO : (fun ε => X ε ^ 3) =O[𝓝 0] fun ε : ℝ => ε ^ 3 := by
    have hY : (fun ε : ℝ => (c + ε * y₂ + ε ^ 2 * y₃) ^ 3) =O[𝓝 0] fun _ => (1 : ℝ) :=
      ((by fun_prop : Continuous fun ε : ℝ => (c + ε * y₂ + ε ^ 2 * y₃) ^ 3).tendsto 0).isBigO_one ℝ
    have := (isBigO_refl (fun ε : ℝ => ε ^ 3) (𝓝 0)).mul hY
    refine this.congr (fun ε => ?_) (fun ε => ?_)
    · simp only [X]; ring
    · ring
  have hTo := hT.trans_isBigO hXO
  set C : ℝ → ℝ := fun ε => (β + ω₂ * ε ^ 2) ^ 2 * (-(ε * c) + ε ^ 2 * z₂ + ε ^ 3 * z₃)
      + β ^ 2 * X ε - J₂ / 2 * X ε ^ 2 - J₃ / 6 * X ε ^ 3 with hCdef
  have hC : C =o[𝓝 0] fun ε => ε ^ 3 := by
    refine ((hres φ).add hTo).congr (fun ε => ?_) (fun _ => rfl)
    simp only [Function.comp, C, X]
    linear_combination (-(ε * c + ε ^ 2 * y₂ + ε ^ 3 * y₃)) * hβ
  have hdiv : Tendsto (fun ε => C ε / ε ^ 3) (𝓝[≠] 0) (𝓝 0) :=
    hC.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  -- second order
  set G₂ : ℝ → ℝ := fun ε => β ^ 2 * (z₂ + y₂) - J₂ / 2 * (c + ε * y₂ + ε ^ 2 * y₃) ^ 2
      + ε * (β ^ 2 * (z₃ + y₃) + 2 * β * ω₂ * (-c + ε * z₂ + ε ^ 2 * z₃)
        - J₃ / 6 * (c + ε * y₂ + ε ^ 2 * y₃) ^ 3)
      + ε ^ 3 * ω₂ ^ 2 * (-c + ε * z₂ + ε ^ 2 * z₃) with hG₂
  have hCG₂ : ∀ ε, C ε = ε ^ 2 * G₂ ε := by
    intro ε; simp only [C, X, G₂]; ring
  have hA : G₂ 0 = 0 := by
    refine eq_of_tendsto_off_zero (f := fun ε => C ε / ε ^ 3 * ε) ?_ (by fun_prop) ?_
    · simpa using hdiv.mul ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)
    · intro ε hε; rw [hCG₂]; field_simp
  have hA' : β ^ 2 * (z₂ + y₂) - J₂ / 2 * c ^ 2 = 0 := by simpa [G₂] using hA
  -- third order
  set G₃ : ℝ → ℝ := fun ε => -(J₂ / 2) * (2 * c * (y₂ + ε * y₃) + ε * (y₂ + ε * y₃) ^ 2)
      + β ^ 2 * (z₃ + y₃) + 2 * β * ω₂ * (-c + ε * z₂ + ε ^ 2 * z₃)
      - J₃ / 6 * (c + ε * y₂ + ε ^ 2 * y₃) ^ 3 + ε ^ 2 * ω₂ ^ 2 * (-c + ε * z₂ + ε ^ 2 * z₃)
      with hG₃
  have hCG₃ : ∀ ε, C ε = ε ^ 3 * G₃ ε := by
    intro ε; simp only [C, X, G₃]; linear_combination ε ^ 2 * hA'
  have hB : G₃ 0 = 0 := by
    refine eq_of_tendsto_off_zero (f := fun ε => C ε / ε ^ 3) hdiv (by fun_prop) ?_
    intro ε hε; rw [hCG₃]; field_simp
  have hB' : -(J₂ / 2) * (2 * c * y₂) + β ^ 2 * (z₃ + y₃) + 2 * β * ω₂ * (-c)
      - J₃ / 6 * c ^ 3 = 0 := by simpa [G₃] using hB
  constructor
  · linear_combination hA'
  · linear_combination hB'

/-- Third-order Taylor expansion of `u ↦ u ^ a` at `u = 1`. -/
private theorem rpow_taylor_three (a : ℝ) :
    (fun x : ℝ => (1 + x) ^ a - (1 + a * x + a * (a - 1) / 2 * x ^ 2
      + a * (a - 1) * (a - 2) / 6 * x ^ 3)) =o[𝓝 0] fun x => x ^ 3 := by
  have hc : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) (fun u : ℝ => u ^ a) (Set.Ioi 0) :=
    fun u hu => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hu)).contDiffWithinAt
  have ht := taylor_isLittleO (convex_Ioi 0) (Set.mem_Ioi.2 one_pos) hc
  rw [isOpen_Ioi.nhdsWithin_eq (Set.mem_Ioi.2 one_pos)] at ht
  have hk : Tendsto (fun x : ℝ => 1 + x) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (1 : ℝ)
  have hcoef : ∀ k : ℕ, iteratedDerivWithin k (fun u : ℝ => u ^ a) (Set.Ioi 0) 1 =
      (descPochhammer ℝ k).eval a := by
    intro k
    rw [iteratedDerivWithin_of_isOpen_eq_iterate isOpen_Ioi (Set.mem_Ioi.2 one_pos),
      Real.iter_deriv_rpow_const]
    simp
  refine (ht.comp_tendsto hk).congr (fun x => ?_) (fun x => ?_)
  · simp only [Function.comp, taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      hcoef, smul_eq_mul]
    simp [descPochhammer_succ_right]
    ring
  · simp

/-- **Power-law frequency correction.** For the power law `F = k r ^ p` with `p + 3 > 0`, the
normalized Binet right-hand side is `J(u) = u ^ (-p - 2)` and `β = √(p + 3)`. If the third-order
Lindstedt–Poincaré ansatz (periodic `C²` corrections `x₂`, `x₃`) solves the Binet equation to
`o(ε³)`, then `24 ω₂ = -β (β² - 1)(β² - 4)`: the amplitude correction of the radial frequency,
and hence of the apsidal angle `π / (β + ω₂ ε²)`, is proportional to `(β² - 1)(β² - 4)`. -/
theorem power_law_lindstedt_frequency {p β ω₂ : ℝ} (hp : 0 < p + 3)
    (hβ : β = Real.sqrt (p + 3))
    {x₂ x₂' x₂'' x₃ x₃' x₃'' : ℝ → ℝ}
    (hx₂ : ∀ φ, HasDerivAt x₂ (x₂' φ) φ) (hx₂' : ∀ φ, HasDerivAt x₂' (x₂'' φ) φ)
    (hx₂c : Continuous x₂'')
    (hx₃ : ∀ φ, HasDerivAt x₃ (x₃' φ) φ) (hx₃' : ∀ φ, HasDerivAt x₃' (x₃'' φ) φ)
    (hx₃c : Continuous x₃'')
    (hp₂ : Function.Periodic x₂ (2 * Real.pi)) (hp₂' : Function.Periodic x₂' (2 * Real.pi))
    (hp₃ : Function.Periodic x₃ (2 * Real.pi)) (hp₃' : Function.Periodic x₃' (2 * Real.pi))
    (hres : ∀ φ, (fun ε : ℝ =>
        (β + ω₂ * ε ^ 2) ^ 2 * (-(ε * Real.cos φ) + ε ^ 2 * x₂'' φ + ε ^ 3 * x₃'' φ)
          + (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))
          - (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ)) ^ (-p - 2)) =o[𝓝 0]
        fun ε => ε ^ 3) :
    24 * ω₂ = -(β * (β ^ 2 - 1) * (β ^ 2 - 4)) := by
  have hβpos : 0 < β := hβ ▸ Real.sqrt_pos.mpr hp
  have hβ2 : β ^ 2 = p + 3 := hβ ▸ Real.sq_sqrt hp.le
  set a := -p - 2 with ha
  have hord := lindstedt_hierarchy_of_residual (J := fun u => u ^ a) (J₁ := a)
    (J₂ := a * (a - 1)) (J₃ := a * (a - 1) * (a - 2)) (by rw [hβ2, ha]; ring)
    (rpow_taylor_three a) hres
  have h := lindstedt_third_order_frequency hβpos hx₂ hx₂' hx₂c hx₃ hx₃' hx₃c hp₂ hp₂' hp₃ hp₃'
    (fun φ => (hord φ).1) (fun φ => (hord φ).2)
  have hp' : p = β ^ 2 - 3 := by linarith
  rw [ha, hp'] at h
  have hb3 : β ^ 3 ≠ 0 := by positivity
  apply mul_left_cancel₀ hb3
  linear_combination h

private theorem const_of_rat_valued_Ioo {h : ℝ → ℝ} {δ : ℝ}
    (hh : ContinuousOn h (Set.Ioo (-δ) δ))
    (hrat : ∀ ε ∈ Set.Ioo (-δ) δ, ∃ q : ℚ, h ε = q) {a b : ℝ}
    (ha : a ∈ Set.Ioo (-δ) δ) (hb : b ∈ Set.Ioo (-δ) δ) : h a = h b := by
  by_contra hne
  have key : ∀ {s t : ℝ}, s ∈ Set.Ioo (-δ) δ → t ∈ Set.Ioo (-δ) δ → ¬ h s < h t := by
    intro s t hs ht hst
    obtain ⟨r, hr, hsr, hrt⟩ := exists_irrational_btwn hst
    have hpre : IsPreconnected (h '' Set.Ioo (-δ) δ) := isPreconnected_Ioo.image h hh
    obtain ⟨w, hw, rfl⟩ := hpre.Icc_subset ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ ⟨hsr.le, hrt.le⟩
    obtain ⟨q, hq⟩ := hrat w hw
    exact hr ⟨q, hq.symm⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key ha hb hlt
  · exact key hb ha hgt

/-- **Closure at finite amplitude kills the frequency correction.** Let `Ω(ε) > 0` be the radial
angular frequency (in the orbital angle) of the bounded orbit of amplitude `ε`, continuous for
`|ε| < δ`, with apsidal angle `π / Ω(ε)`. If every such orbit closes (each apsidal angle is a
rational multiple of `π`) and `Ω(ε) = β + ω₂ ε² + o(ε²)`, then `ω₂ = 0`. -/
theorem frequency_correction_zero_of_amplitude_closure {Ω : ℝ → ℝ} {β ω₂ δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn Ω (Set.Ioo (-δ) δ)) (hpos : ∀ ε ∈ Set.Ioo (-δ) δ, 0 < Ω ε)
    (hclose : ∀ ε ∈ Set.Ioo (-δ) δ, ∃ q : ℚ, Real.pi / Ω ε = q * Real.pi)
    (hexp : Tendsto (fun ε => (Ω ε - (β + ω₂ * ε ^ 2)) / ε ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    ω₂ = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hhc : ContinuousOn (fun ε => (Ω ε)⁻¹) (Set.Ioo (-δ) δ) :=
    hcont.inv₀ fun ε hε => (hpos ε hε).ne'
  have hrat : ∀ ε ∈ Set.Ioo (-δ) δ, ∃ q : ℚ, (Ω ε)⁻¹ = q := by
    intro ε hε
    obtain ⟨q, hq⟩ := hclose ε hε
    refine ⟨q, ?_⟩
    have hpi : Real.pi * (Ω ε)⁻¹ = Real.pi * q := by
      rw [← div_eq_mul_inv, hq, mul_comm]
    exact mul_left_cancel₀ Real.pi_ne_zero hpi
  have hconst : ∀ ε ∈ Set.Ioo (-δ) δ, Ω ε = Ω 0 := by
    intro ε hε
    exact inv_injective (const_of_rat_valued_Ioo hhc hrat hε h0)
  have hev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ε ∈ Set.Ioo (-δ) δ :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) hδ)
  -- the constant value is `β`
  have hcβ : Ω 0 - β = 0 := by
    have h1 : Tendsto (fun ε => (Ω ε - (β + ω₂ * ε ^ 2)) / ε ^ 2 * ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hexp.mul (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    refine eq_of_tendsto_off_zero (g := fun ε => Ω 0 - (β + ω₂ * ε ^ 2))
      (h1.congr' ?_) (by fun_prop) (fun _ _ => rfl) |>.symm.trans ?_ |>.symm
    · filter_upwards [hev, self_mem_nhdsWithin] with ε hε hne
      have hne' : ε ≠ 0 := hne
      rw [hconst ε hε]; field_simp
    · simp
  have h2 : Tendsto (fun ε => (Ω ε - (β + ω₂ * ε ^ 2)) / ε ^ 2) (𝓝[≠] 0) (𝓝 (-ω₂)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with ε hε hne
    rw [hconst ε hε]
    have hne1 : ε ≠ 0 := hne
    have hne' : ε ^ 2 ≠ 0 := pow_ne_zero 2 hne1
    field_simp
    linear_combination -hcβ
  have := tendsto_nhds_unique h2 hexp
  linarith

/-- **Bertrand exponents from finite-amplitude closure (power law).** For `F = k r ^ p` with
`p + 3 > 0` and `β = √(p + 3)`, if the third-order Lindstedt–Poincaré ansatz solves the Binet
equation to `o(ε³)` with frequency correction `ω₂`, and the true radial frequency
`Ω(ε) = β + ω₂ ε² + o(ε²)` of every bounded orbit of small amplitude gives a closed orbit, then
`p = -2` (inverse square) or `p = 1` (harmonic). -/
theorem bertrand_exponent_of_amplitude_closure {p β ω₂ δ : ℝ} {Ω : ℝ → ℝ}
    (hp : 0 < p + 3) (hβ : β = Real.sqrt (p + 3))
    {x₂ x₂' x₂'' x₃ x₃' x₃'' : ℝ → ℝ}
    (hx₂ : ∀ φ, HasDerivAt x₂ (x₂' φ) φ) (hx₂' : ∀ φ, HasDerivAt x₂' (x₂'' φ) φ)
    (hx₂c : Continuous x₂'')
    (hx₃ : ∀ φ, HasDerivAt x₃ (x₃' φ) φ) (hx₃' : ∀ φ, HasDerivAt x₃' (x₃'' φ) φ)
    (hx₃c : Continuous x₃'')
    (hp₂ : Function.Periodic x₂ (2 * Real.pi)) (hp₂' : Function.Periodic x₂' (2 * Real.pi))
    (hp₃ : Function.Periodic x₃ (2 * Real.pi)) (hp₃' : Function.Periodic x₃' (2 * Real.pi))
    (hres : ∀ φ, (fun ε : ℝ =>
        (β + ω₂ * ε ^ 2) ^ 2 * (-(ε * Real.cos φ) + ε ^ 2 * x₂'' φ + ε ^ 3 * x₃'' φ)
          + (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))
          - (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ)) ^ (-p - 2)) =o[𝓝 0]
        fun ε => ε ^ 3)
    (hδ : 0 < δ) (hcont : ContinuousOn Ω (Set.Ioo (-δ) δ))
    (hpos : ∀ ε ∈ Set.Ioo (-δ) δ, 0 < Ω ε)
    (hclose : ∀ ε ∈ Set.Ioo (-δ) δ, ∃ q : ℚ, Real.pi / Ω ε = q * Real.pi)
    (hexp : Tendsto (fun ε => (Ω ε - (β + ω₂ * ε ^ 2)) / ε ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    p = -2 ∨ p = 1 := by
  have hω := power_law_lindstedt_frequency hp hβ hx₂ hx₂' hx₂c hx₃ hx₃' hx₃c hp₂ hp₂' hp₃ hp₃'
    hres
  have h0 := frequency_correction_zero_of_amplitude_closure hδ hcont hpos hclose hexp
  have hβpos : 0 < β := hβ ▸ Real.sqrt_pos.mpr hp
  have hβ2 : β ^ 2 = p + 3 := hβ ▸ Real.sq_sqrt hp.le
  rw [h0] at hω
  have hprod : β * ((β ^ 2 - 1) * (β ^ 2 - 4)) = 0 := by linear_combination hω
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hβpos.ne') with h | h
  · left; linarith
  · right; linarith

/-- **Bertrand's classification without the isochrony input.** As
`bertrand_of_near_circular_closure` (CM-11.7), but the cubic isochrony hypothesis is replaced by
closure of finite-amplitude orbits about the circular orbit of radius `1`: with `c F(1) = 1`,
`J(u) = c F(1/u) / u²` and `β = √(3 + F'(1)/F(1))`, the third-order Lindstedt–Poincaré ansatz
solves `u'' + u = J(u)` to `o(ε³)` with frequency correction `ω₂`, and the true radial frequency
`Ω(ε) = β + ω₂ ε² + o(ε²)` gives closed orbits for all small amplitudes. Then `F = k / r²` or
`F = k r`. -/
theorem bertrand_of_amplitude_closure {F F' Ω : ℝ → ℝ} {c ω₂ δ : ℝ}
    (hF : ∀ r, 0 < r → 0 < F r)
    (hderiv : ∀ r, 0 < r → HasDerivAt F (F' r) r)
    (hcont : ContinuousOn F' (Set.Ioi 0))
    (hstable : ∀ r, 0 < r → 0 < 3 + r * F' r / F r)
    (hclose : ∀ r, 0 < r →
      ∃ q : ℚ, Real.pi / Real.sqrt (3 + r * F' r / F r) = q * Real.pi)
    (hcirc : c * F 1 = 1)
    {x₂ x₂' x₂'' x₃ x₃' x₃'' : ℝ → ℝ}
    (hx₂ : ∀ φ, HasDerivAt x₂ (x₂' φ) φ) (hx₂' : ∀ φ, HasDerivAt x₂' (x₂'' φ) φ)
    (hx₂c : Continuous x₂'')
    (hx₃ : ∀ φ, HasDerivAt x₃ (x₃' φ) φ) (hx₃' : ∀ φ, HasDerivAt x₃' (x₃'' φ) φ)
    (hx₃c : Continuous x₃'')
    (hp₂ : Function.Periodic x₂ (2 * Real.pi)) (hp₂' : Function.Periodic x₂' (2 * Real.pi))
    (hp₃ : Function.Periodic x₃ (2 * Real.pi)) (hp₃' : Function.Periodic x₃' (2 * Real.pi))
    (hres : ∀ φ, (fun ε : ℝ =>
        (Real.sqrt (3 + F' 1 / F 1) + ω₂ * ε ^ 2) ^ 2
            * (-(ε * Real.cos φ) + ε ^ 2 * x₂'' φ + ε ^ 3 * x₃'' φ)
          + (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))
          - c * F (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))⁻¹
            * ((1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))⁻¹) ^ 2) =o[𝓝 0]
        fun ε => ε ^ 3)
    (hδ : 0 < δ) (hΩc : ContinuousOn Ω (Set.Ioo (-δ) δ))
    (hΩpos : ∀ ε ∈ Set.Ioo (-δ) δ, 0 < Ω ε)
    (hΩclose : ∀ ε ∈ Set.Ioo (-δ) δ, ∃ q : ℚ, Real.pi / Ω ε = q * Real.pi)
    (hexp : Tendsto (fun ε => (Ω ε - (Real.sqrt (3 + F' 1 / F 1) + ω₂ * ε ^ 2)) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 0)) :
    ∃ k : ℝ, 0 < k ∧
      ((∀ r : ℝ, 0 < r → F r = k / r ^ (2 : ℕ)) ∨ (∀ r : ℝ, 0 < r → F r = k * r)) := by
  obtain ⟨p, hp3, hd⟩ :=
    constant_log_slope_of_near_circular_closure hF hderiv hcont hstable hclose
  have hp : p = F' 1 / F 1 := by
    have huniq := (hd 1 one_pos).unique (hderiv 1 one_pos)
    have hF1 := (hF 1 one_pos).ne'
    rw [← huniq]
    field_simp
  obtain ⟨k, hk, hpow⟩ := central_force_power_law_of_constant_slope hF hd
  have hck : c * k = 1 := by simpa [hpow 1 one_pos] using hcirc
  -- the Binet right-hand side is `u ^ (-p - 2)` for `u > 0`
  have hJ : ∀ u : ℝ, 0 < u → c * F u⁻¹ * (u⁻¹) ^ 2 = u ^ (-p - 2) := by
    intro u hu
    rw [hpow u⁻¹ (inv_pos.mpr hu), Real.inv_rpow hu.le,
      show (-p - 2) = -p + (-2 : ℝ) by ring, Real.rpow_add hu, Real.rpow_neg hu.le,
      Real.rpow_neg hu.le, Real.rpow_two, inv_pow]
    linear_combination ((u ^ p)⁻¹ * (u ^ 2)⁻¹) * hck
  have hres' : ∀ φ, (fun ε : ℝ =>
        (Real.sqrt (p + 3) + ω₂ * ε ^ 2) ^ 2
            * (-(ε * Real.cos φ) + ε ^ 2 * x₂'' φ + ε ^ 3 * x₃'' φ)
          + (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ))
          - (1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ)) ^ (-p - 2)) =o[𝓝 0]
        fun ε => ε ^ 3 := by
    intro φ
    have hu : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < 1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ) := by
      have hcont1 : Continuous fun ε : ℝ =>
          1 + (ε * Real.cos φ + ε ^ 2 * x₂ φ + ε ^ 3 * x₃ φ) := by fun_prop
      exact continuousAt_const.eventually_lt hcont1.continuousAt (by simp)
    refine (hres φ).congr' ?_ EventuallyEq.rfl
    filter_upwards [hu] with ε hε
    rw [hJ _ hε, hp, add_comm (F' 1 / F 1) 3]
  have hexp' : Tendsto (fun ε => (Ω ε - (Real.sqrt (p + 3) + ω₂ * ε ^ 2)) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    rw [hp, add_comm (F' 1 / F 1) 3]; exact hexp
  rcases bertrand_exponent_of_amplitude_closure hp3 rfl hx₂ hx₂' hx₂c hx₃ hx₃' hx₃c
      hp₂ hp₂' hp₃ hp₃' hres' hδ hΩc hΩpos hΩclose hexp' with h2 | h1
  · refine ⟨k, hk, Or.inl fun r hr => ?_⟩
    rw [hpow r hr, h2, Real.rpow_neg hr.le, Real.rpow_two, div_eq_mul_inv]
  · refine ⟨k, hk, Or.inr fun r hr => ?_⟩
    rw [hpow r hr, h1, Real.rpow_one]

end Coelestis.ClassicalMechanics
