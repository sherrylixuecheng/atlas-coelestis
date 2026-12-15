import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# CM-11 · Closed orbits and a conditional force-law classification

The inverse-square case uses the angular Binet equation for a positive reciprocal radius
with nonzero angular momentum. The harmonic case uses Cartesian time equations with one
positive frequency. Both yield periodic orbits by uniqueness of the scalar oscillator,
proved from its conserved quadratic energy.

For the necessity direction, a constant logarithmic slope of the force magnitude
implies the power law `k * r ^ p`. In the inverse-radius variable normalized to the circular solution,
the right-hand side of Binet's equation is `u ^ a` with `a = -p - 2`.
We assume the vanishing of the first nonlinear frequency correction in the form
`5 J''(1)^2 + 3 (1 - J'(1)) J'''(1) = 0`, with the power-law Taylor coefficients
substituted. Factoring gives the two Bertrand exponents. Deriving the constant logarithmic slope and frequency-correction hypotheses from
closure for general smooth central forces is outside these statements. The reduction from Newton's equations to the angular Binet equation
is also outside the scope. See Bertrand (1873), translated by Santos, Soares and Tort
(2011), and Goldstein, Poole and Safko, §3.6.
-/

namespace Coelestis.ClassicalMechanics

private theorem oscillator_formula {x v : ℝ → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-(ω ^ 2) * x t) t) (t : ℝ) :
    x t = x 0 * Real.cos (ω * t) + (v 0 / ω) * Real.sin (ω * t) := by
  let f : ℝ → ℝ := fun s => x 0 * Real.cos (ω * s) + (v 0 / ω) * Real.sin (ω * s)
  let g : ℝ → ℝ := fun s => -(x 0 * ω) * Real.sin (ω * s) + v 0 * Real.cos (ω * s)
  have ht (s : ℝ) := (hasDerivAt_id s).const_mul ω
  have df (s : ℝ) : HasDerivAt f (g s) s := by
    apply (((ht s).cos.const_mul (x 0)).add ((ht s).sin.const_mul (v 0 / ω))).congr_deriv
    simp [g]
    field_simp
  have dg (s : ℝ) : HasDerivAt g (-(ω ^ 2) * f s) s := by
    apply (((ht s).sin.const_mul (-(x 0 * ω))).add ((ht s).cos.const_mul (v 0))).congr_deriv
    simp [f]
    field_simp
    ring
  let e : ℝ → ℝ := fun s => (v s - g s) ^ 2 + ω ^ 2 * (x s - f s) ^ 2
  have de (s : ℝ) : HasDerivAt e 0 s := by
    apply ((((hv s).sub (dg s)).pow 2).add
      ((((hx s).sub (df s)).pow 2).const_mul (ω ^ 2))).congr_deriv
    simp only [Pi.sub_apply]
    ring
  have he : e t = e 0 := is_const_of_deriv_eq_zero
    (fun s => (de s).differentiableAt) (fun s => (de s).deriv) t 0
  have hzero : e 0 = 0 := by simp [e, f, g]
  have h := he.trans hzero
  have hsq : (v t - g t) ^ 2 + (ω * (x t - f t)) ^ 2 = 0 := by
    simpa only [e, mul_pow] using h
  have hd : ω * (x t - f t) = 0 := by nlinarith only [hsq, sq_nonneg (v t - g t)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hω.ne')

private theorem oscillator_periodic {x v : ℝ → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-(ω ^ 2) * x t) t) :
    Function.Periodic x (2 * Real.pi / ω) := by
  intro t
  rw [oscillator_formula hω hx hv (t + 2 * Real.pi / ω), oscillator_formula hω hx hv t]
  have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
    field_simp
  rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- A positive reciprocal-radius solution of the inverse-square Binet equation gives a
periodic polar position, with period one full revolution in the polar angle. -/
theorem inverseSquare_polar_periodic {u v : ℝ → ℝ} {c : ℝ} (_hc : 0 < c)
    (hu : ∀ θ, 0 < u θ) (hpos : ∀ θ, HasDerivAt u (v θ) θ)
    (hvel : ∀ θ, HasDerivAt v (c - u θ) θ) :
    Function.Periodic (fun θ => ((u θ)⁻¹ * Real.cos θ, (u θ)⁻¹ * Real.sin θ))
      (2 * Real.pi) ∧ (∀ θ, 0 < (u θ)⁻¹) := by
  refine ⟨?_, fun θ => inv_pos.mpr (hu θ)⟩
  let x : ℝ → ℝ := fun θ => u θ - c
  have hx (θ : ℝ) : HasDerivAt x (v θ) θ := (hpos θ).sub_const c
  have hv (θ : ℝ) : HasDerivAt v (-((1 : ℝ) ^ 2) * x θ) θ := by
    apply (hvel θ).congr_deriv
    simp [x]
  have h := oscillator_periodic (by norm_num : 0 < (1 : ℝ)) hx hv
  intro θ
  have hrad : u (θ + 2 * Real.pi) = u θ := by
    have ht := h θ
    simp only [div_one, x] at ht
    linarith
  simp only [hrad, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Two Cartesian coordinates satisfying the same harmonic equation in time
form a periodic position, with a common positive period. -/
theorem harmonic_cartesian_periodic {x y vx vy : ℝ → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hx : ∀ t, HasDerivAt x (vx t) t)
    (hy : ∀ t, HasDerivAt y (vy t) t)
    (hvx : ∀ t, HasDerivAt vx (-(ω ^ 2) * x t) t)
    (hvy : ∀ t, HasDerivAt vy (-(ω ^ 2) * y t) t) :
    Function.Periodic (fun t => (x t, y t)) (2 * Real.pi / ω) ∧
      0 < 2 * Real.pi / ω := by
  refine ⟨?_, div_pos (by positivity [Real.pi_pos]) hω⟩
  intro t
  exact Prod.ext (oscillator_periodic hω hx hvx t) (oscillator_periodic hω hy hvy t)

/-- A positive radial force magnitude with constant logarithmic slope on positive radii
is a power law. For the near-circular Binet frequency, the squared frequency ratio
is three plus this slope. -/
theorem central_force_power_law_of_constant_slope {F : ℝ → ℝ} {p : ℝ}
    (hF : ∀ r, 0 < r → 0 < F r)
    (hderiv : ∀ r, 0 < r → HasDerivAt F (p * F r / r) r) :
    ∃ k : ℝ, 0 < k ∧ ∀ r : ℝ, 0 < r → F r = k * r ^ p := by
  let G : ℝ → ℝ := fun r => F r * r ^ (-p)
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt G 0 r := by
    apply ((hderiv r hr).mul (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hr.ne'))).congr_deriv
    rw [Real.rpow_sub_one hr.ne']
    ring
  refine ⟨F 1, hF 1 one_pos, fun r hr => ?_⟩
  have hconst : G r = G 1 := isOpen_Ioi.is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) hr (Set.mem_Ioi.mpr (by norm_num))
  simpa [G, Real.rpow_neg hr.le, ← div_eq_mul_inv,
    div_eq_iff (Real.rpow_pos_of_pos hr p).ne'] using hconst

/-- Among attractive power laws with a stable circular linearization, the cubic
isochrony condition selects the inverse-square and harmonic laws. -/
theorem bertrand_power_law_of_cubic_isochrony {p k : ℝ} (_hk : 0 < k)
    (hstable : 0 < p + 3)
    (hiso :
      let a := -p - 2
      5 * (a * (a - 1)) ^ 2 + 3 * (1 - a) * (a * (a - 1) * (a - 2)) = 0) :
    (∀ r : ℝ, 0 < r → k * r ^ p = k / r ^ (2 : ℕ)) ∨
    (∀ r : ℝ, 0 < r → k * r ^ p = k * r) := by
  dsimp at hiso
  have hfactor : 2 * (p + 3) ^ 2 * (p + 2) * (p - 1) = 0 := by
    linear_combination hiso
  have hnonzero : 2 * (p + 3) ^ 2 ≠ 0 := by positivity
  have hroots : p + 2 = 0 ∨ p - 1 = 0 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · exact Or.inl ((mul_eq_zero.mp h).resolve_left hnonzero)
    · exact Or.inr h
  rcases hroots with h | h
  · left
    have hp : p = -(2 : ℝ) := by linarith
    intro r hr
    simp [hp, Real.rpow_neg hr.le, div_eq_mul_inv]
  · right
    have hp : p = 1 := by linarith
    intro r _
    rw [hp, Real.rpow_one]

end Coelestis.ClassicalMechanics
