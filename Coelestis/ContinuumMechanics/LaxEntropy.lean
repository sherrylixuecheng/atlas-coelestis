import Coelestis.ContinuumMechanics.RankineHugoniot

/-!
# FL-16 · Lax entropy condition for shocks of a scalar conservation law (proof)

Proof of the statements in `CoelestisStatements/ContinuumMechanics/LaxEntropy.lean`, under the same
names: for a strictly convex `C¹` flux and a shock satisfying the Rankine–Hugoniot relation between
distinct states, Lax's condition `f′(u⁺) < s < f′(u⁻)` holds iff `u⁻ > u⁺`.

Proof sketch:
1. FL-16.1: the Rankine–Hugoniot theorem FL-09.2 (`rankine_hugoniot`) turns the weak-solution
   hypothesis into `s (u⁺ − u⁻) = f(u⁺) − f(u⁻)`; divide by `u⁺ − u⁻ ≠ 0`.
2. FL-16.2: by the mean value theorem (Mathlib `exists_deriv_eq_slope`) there is `c` strictly between
   the two states with `f′(c) = s`. Strict convexity makes `f′` strictly increasing (Mathlib
   `StrictConvexOn.strictMonoOn_deriv`). If `u⁺ < c < u⁻` then `f′(u⁺) < s < f′(u⁻)`; if
   `u⁻ < c < u⁺` then `s < f′(u⁺)`, so Lax's condition fails.
3. FL-16.3: combine 1 (in its Rankine–Hugoniot form) with 2.

Reuses FL-09 (`IsWeakSolution`, `shockProfile`, `rankine_hugoniot` from
`Coelestis.ContinuumMechanics.RankineHugoniot`) and Mathlib. Catalogue id FL-16 (propositions
FL-16.1, FL-16.2, FL-16.3).
-/

namespace Coelestis.ContinuumMechanics

open Function Set

/-- **Shock speed is the secant slope** (FL-16.1). -/
theorem shock_speed_eq_slope (f : ℝ → ℝ) (s : ℝ) (uL uR : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (huL : ContDiff ℝ 1 (uncurry uL)) (huR : ContDiff ℝ 1 (uncurry uR))
    (hL : ∀ t x, x < s * t → deriv (fun τ => uL τ x) t + deriv (fun y => f (uL t y)) x = 0)
    (hR : ∀ t x, s * t < x → deriv (fun τ => uR τ x) t + deriv (fun y => f (uR t y)) x = 0)
    (hweak : IsWeakSolution f (shockProfile s uL uR)) (t : ℝ)
    (hjump : uL t (s * t) ≠ uR t (s * t)) :
    s = (f (uR t (s * t)) - f (uL t (s * t))) / (uR t (s * t) - uL t (s * t)) := by
  have hRH := (rankine_hugoniot f s uL uR hf huL huR hL hR).1 hweak t
  rw [eq_div_iff (sub_ne_zero.2 hjump.symm)]
  exact hRH

/-- **Lax entropy condition for a convex flux** (FL-16.2). -/
theorem lax_condition_iff (f : ℝ → ℝ) (hconv : StrictConvexOn ℝ univ f) (hf : ContDiff ℝ 1 f)
    (uL uR s : ℝ) (hne : uL ≠ uR) (hRH : s * (uR - uL) = f uR - f uL) :
    (deriv f uR < s ∧ s < deriv f uL) ↔ uR < uL := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hmono : StrictMonoOn (deriv f) univ :=
    hconv.strictMonoOn_deriv (fun x _ => hfd x)
  -- mean value theorem between `a < b`, with the secant slope identified as `s`
  have mvt : ∀ a b : ℝ, a < b → s * (b - a) = f b - f a → ∃ c ∈ Ioo a b, deriv f c = s := by
    intro a b hab hs
    obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope f hab hf.continuous.continuousOn
      (fun x _ => (hfd x).differentiableWithinAt)
    refine ⟨c, hc, ?_⟩
    rw [hdc, ← hs, mul_div_assoc, div_self (sub_ne_zero.2 hab.ne'), mul_one]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- upward jump `uL < uR`: then `s < f′(uR)`, so Lax fails
    obtain ⟨c, ⟨hc1, hc2⟩, hdc⟩ := mvt uL uR hlt hRH
    have h2 : s < deriv f uR := hdc ▸ hmono trivial trivial hc2
    constructor
    · rintro ⟨h, -⟩; exact absurd (h.trans h2) (lt_irrefl _)
    · intro h; exact absurd (h.trans hlt) (lt_irrefl _)
  · -- downward jump `uR < uL`
    obtain ⟨c, ⟨hc1, hc2⟩, hdc⟩ := mvt uR uL hgt (by linarith)
    refine ⟨fun _ => hgt, fun _ => ⟨?_, ?_⟩⟩
    · exact hdc ▸ hmono trivial trivial hc1
    · exact hdc ▸ hmono trivial trivial hc2

/-- **Admissible shocks of a convex conservation law** (FL-16.3). -/
theorem lax_entropy_shock (f : ℝ → ℝ) (hconv : StrictConvexOn ℝ univ f) (s : ℝ)
    (uL uR : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (huL : ContDiff ℝ 1 (uncurry uL)) (huR : ContDiff ℝ 1 (uncurry uR))
    (hL : ∀ t x, x < s * t → deriv (fun τ => uL τ x) t + deriv (fun y => f (uL t y)) x = 0)
    (hR : ∀ t x, s * t < x → deriv (fun τ => uR τ x) t + deriv (fun y => f (uR t y)) x = 0)
    (hweak : IsWeakSolution f (shockProfile s uL uR)) (t : ℝ)
    (hjump : uL t (s * t) ≠ uR t (s * t)) :
    (deriv f (uR t (s * t)) < s ∧ s < deriv f (uL t (s * t))) ↔
      uR t (s * t) < uL t (s * t) :=
  lax_condition_iff f hconv hf _ _ s hjump
    ((rankine_hugoniot f s uL uR hf huL huR hL hR).1 hweak t)

private theorem burgers_strictConvex : StrictConvexOn ℝ univ burgers := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hsq : 0 < (x - y) ^ 2 := by positivity
  have hb' : b = 1 - a := by linarith
  subst hb'
  simp only [burgers, smul_eq_mul]
  nlinarith [mul_pos (mul_pos ha hb) hsq]

private theorem burgers_deriv (u : ℝ) : deriv burgers u = u := by
  have : HasDerivAt burgers u u := by
    show HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u
    simpa using (hasDerivAt_pow 2 u).div_const 2
  exact this.deriv

/-- The Burgers shock between constant states `a`, `b` at speed `(a + b)/2` is a weak solution. -/
private theorem burgers_shock_weak (a b : ℝ) :
    IsWeakSolution burgers (shockProfile ((a + b) / 2) (const2 a) (const2 b)) := by
  rw [rankine_hugoniot burgers _ (const2 a) (const2 b) burgers_contDiff (const2_contDiff a)
    (const2_contDiff b) (fun t x _ => const2_pde burgers a t x) (fun t x _ => const2_pde burgers b t x)]
  intro t
  simp only [const2, burgers]
  ring

/-- A Burgers shock `a → b` (`a ≠ b`) is Lax-admissible iff it jumps down. -/
theorem burgers_lax_iff (a b : ℝ) (hab : a ≠ b) :
    (b < (a + b) / 2 ∧ (a + b) / 2 < a) ↔ b < a := by
  have h := lax_entropy_shock burgers burgers_strictConvex ((a + b) / 2) (const2 a) (const2 b)
    burgers_contDiff (const2_contDiff a) (const2_contDiff b) (fun t x _ => const2_pde burgers a t x)
    (fun t x _ => const2_pde burgers b t x) (burgers_shock_weak a b) 0 (by simpa [const2] using hab)
  simpa [const2, burgers_deriv] using h

end Coelestis.ContinuumMechanics
