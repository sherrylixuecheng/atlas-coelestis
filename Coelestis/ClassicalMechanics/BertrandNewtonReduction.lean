import Coelestis.ClassicalMechanics.BertrandAllOrbitClosure
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# CM-11 · Bertrand: the reduction from Newton's equations to Binet's equation

**Theory.** Bertrand's theorem (1873): if every bounded orbit of an attractive central force is
closed, the force is `k / r²` or `k r`. CM-11.18 proved the classification from closure of the
solutions of the normalized Binet equation `v'' + v = F(r₀/v) / (F(r₀) v²)` near each circular
orbit. Here the hypothesis is moved to Newton's equations of motion, so no Binet-form input remains.

**Setting.** A particle of unit mass (or `F` the force per unit mass) in the plane, in polar
coordinates `(r(t), θ(t))`, under the attractive central force of magnitude `F(r)`:
`r'' = r θ'² - F(r)` and `r² θ' = L` (the integrated angular equation, angular momentum `L ≠ 0`).
A bounded orbit has `a ≤ r(t) ≤ b` with `a > 0`; it is closed if the motion is periodic: after
some `T > 0`, `r(t + T) = r(t)` and `θ(t + T) = θ(t) + 2π m`, `m ∈ ℤ`.

1. `binet_of_newton`: for a bounded orbit (`0 < r ≤ R`), `θ` is a bijection of `ℝ` and
   `u(θ(t)) = 1 / r(t)` defines a twice-differentiable `u` with `u'' + u = F(1/u) / (L² u²)`.
2. `newton_of_binet` (converse): a solution of Binet's equation with `0 < a ≤ u ≤ b` is the
   reciprocal radius of a Newtonian orbit, by inverting `t(φ) = ∫₀^φ dφ' / (L u²)`.
3. `newton_closed_of_binet_periodic`: a `2π`-periodic `u` gives a periodic motion
   (`t ↦ θ⁻¹(θ(t) + 2π) - t` has zero derivative).
4. `bertrand_of_newton_orbit_closure`: Bertrand's theorem with closure of the bounded Newtonian
   orbits as the only closure input: (2) turns each normalized Binet solution near a circular orbit
   into a bounded Newtonian orbit, whose closure makes the Binet solution `2π m`-periodic, and
   CM-11.18 applies.

Helpers: `exists_inverse_of_deriv_ge` (a function with derivative `≥ c > 0` has a differentiable
inverse) and `angle_inverse_of_bounded`.

**Assumptions not derived here.** Newton's vector equation `x'' = -F(|x|) x / |x|` is taken in polar
form (with the angular equation already integrated to `r² θ' = L`); the lift of a Cartesian orbit to
a continuous polar angle is not formalized. `F > 0`, `C⁴` on `(0, ∞)` and stability of every
circular orbit (`3 + r F'/F > 0`) are hypotheses, as in CM-11.18.
-/

namespace Coelestis.ClassicalMechanics

open Filter Topology Set Real

/-- A differentiable `f : ℝ → ℝ` with `f' ≥ c > 0` is a bijection whose inverse is differentiable
with derivative `1 / f'`. -/
theorem exists_inverse_of_deriv_ge {f f' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hge : ∀ x, c ≤ f' x) :
    ∃ g : ℝ → ℝ, (∀ y, f (g y) = y) ∧ (∀ x, g (f x) = x) ∧
      ∀ y, HasDerivAt g (f' (g y))⁻¹ y := by
  have hdiff : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hderiv : ∀ x, deriv f x = f' x := fun x => (hf x).deriv
  have hmono : StrictMono f := strictMono_of_deriv_pos fun x => by rw [hderiv]; linarith [hge x]
  have hgrow : ∀ ⦃x y⦄, x ≤ y → c * (y - x) ≤ f y - f x :=
    mul_sub_le_image_sub_of_le_deriv hdiff fun x => by rw [hderiv]; exact hge x
  have hsurj : Function.Surjective f := by
    refine hdiff.continuous.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ?_
        (tendsto_atTop_add_const_left atTop (f 0) (tendsto_id.const_mul_atTop hc))
      filter_upwards [eventually_ge_atTop 0] with x hx
      have := hgrow hx
      simp only [id, sub_zero] at this ⊢
      linarith
    · refine tendsto_atBot_mono' atBot ?_
        (tendsto_atBot_add_const_left atBot (f 0) (tendsto_id.const_mul_atBot hc))
      filter_upwards [eventually_le_atBot 0] with x hx
      have := hgrow hx
      simp only [id, zero_sub] at this ⊢
      linarith
  set g := Function.surjInv hsurj with hg_def
  have hfg : ∀ y, f (g y) = y := Function.surjInv_eq hsurj
  have hgf : ∀ x, g (f x) = x := fun x => hmono.injective (hfg (f x))
  have hgmono : Monotone g := by
    intro a b hab
    by_contra hlt
    have := hmono (lt_of_not_ge hlt)
    rw [hfg, hfg] at this
    linarith
  have hgcont : Continuous g :=
    hgmono.continuous_of_surjective fun x => ⟨f x, hgf x⟩
  refine ⟨g, hfg, hgf, fun y => ?_⟩
  exact HasDerivAt.of_local_left_inverse hgcont.continuousAt (hf (g y))
    (by linarith [hge (g y)]) (Eventually.of_forall hfg)

/-- **The orbital angle of a bounded orbit is invertible.** If `r² θ' = L ≠ 0` and
`0 < r ≤ R`, then `θ` is a bijection of `ℝ` whose inverse has derivative `1 / θ'`. -/
theorem angle_inverse_of_bounded {r θ ω : ℝ → ℝ} {L R : ℝ} (hL : L ≠ 0)
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hang : ∀ t, r t ^ 2 * ω t = L)
    (hpos : ∀ t, 0 < r t) (hbdd : ∀ t, r t ≤ R) :
    ∃ g : ℝ → ℝ, (∀ φ, θ (g φ) = φ) ∧ (∀ t, g (θ t) = t) ∧
      ∀ φ, HasDerivAt g (ω (g φ))⁻¹ φ := by
  have hω : ∀ t, ω t = L / r t ^ 2 := fun t => by
    rw [← hang t]; field_simp [(hpos t).ne']
  have hR : 0 < R := (hpos 0).trans_le (hbdd 0)
  rcases lt_or_gt_of_ne hL with hneg | hposL
  · have hc : 0 < -L / R ^ 2 := div_pos (by linarith) (by positivity)
    obtain ⟨g₁, h1, h2, h3⟩ := exists_inverse_of_deriv_ge (f := fun t => -θ t)
      (f' := fun t => -ω t) hc (fun t => (hθ t).neg) fun t => by
        rw [hω, ← neg_div]
        exact div_le_div_of_nonneg_left (by linarith) (pow_pos (hpos t) 2)
          (pow_le_pow_left₀ (hpos t).le (hbdd t) 2)
    refine ⟨fun φ => g₁ (-φ), fun φ => by have := h1 (-φ); simp at this; linarith,
      fun t => by simpa using h2 t, fun φ => ?_⟩
    have h4 : HasDerivAt (fun φ => g₁ (-φ)) ((-ω (g₁ (-φ)))⁻¹ * -1) φ :=
      (h3 (-φ)).comp φ (hasDerivAt_neg φ)
    exact h4.congr_deriv (by rw [inv_neg]; ring)
  · have hc : 0 < L / R ^ 2 := div_pos hposL (by positivity)
    exact exists_inverse_of_deriv_ge hc hθ fun t => by
      rw [hω]
      exact div_le_div_of_nonneg_left hposL.le (pow_pos (hpos t) 2)
        (pow_le_pow_left₀ (hpos t).le (hbdd t) 2)

/-- **Binet's equation from Newton's equations.** Let a particle of unit mass move in the plane
under an attractive central force of magnitude `F(r)`, in polar coordinates `(r(t), θ(t))`:
`r'' = r θ'² - F(r)` and `r² θ' = L` (conservation of angular momentum, `L ≠ 0`). If the orbit is
bounded, `0 < r(t) ≤ R`, then the angle `θ` is a bijection of `ℝ` and the reciprocal radius as a
function of the angle, `u(θ(t)) = 1 / r(t)`, is twice differentiable and satisfies Binet's
equation `u'' + u = F(1/u) / (L² u²)`. -/
theorem binet_of_newton {F r r' θ ω : ℝ → ℝ} {L R : ℝ} (hL : L ≠ 0)
    (hr : ∀ t, HasDerivAt r (r' t) t) (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hang : ∀ t, r t ^ 2 * ω t = L)
    (hr' : ∀ t, HasDerivAt r' (r t * ω t ^ 2 - F (r t)) t)
    (hpos : ∀ t, 0 < r t) (hbdd : ∀ t, r t ≤ R) :
    Function.Surjective θ ∧ ∃ u u' : ℝ → ℝ, (∀ t, u (θ t) = (r t)⁻¹) ∧
      (∀ φ, HasDerivAt u (u' φ) φ) ∧
      ∀ φ, HasDerivAt u' (F (u φ)⁻¹ / (L ^ 2 * u φ ^ 2) - u φ) φ := by
  have hω : ∀ t, ω t = L / r t ^ 2 := fun t => by
    rw [← hang t]; field_simp [(hpos t).ne']
  obtain ⟨g, hθg, hgθ, hg⟩ := angle_inverse_of_bounded hL hθ hang hpos hbdd
  refine ⟨fun φ => ⟨g φ, hθg φ⟩, fun φ => (r (g φ))⁻¹, fun φ => -r' (g φ) / L,
    fun t => by simp [hgθ], ?_, ?_⟩
  · intro φ
    have h0 : HasDerivAt (fun φ => r (g φ)) (r' (g φ) * (ω (g φ))⁻¹) φ :=
      (hr (g φ)).comp φ (hg φ)
    refine (h0.inv (hpos (g φ)).ne').congr_deriv ?_
    rw [hω]
    have := (hpos (g φ)).ne'
    field_simp
  · intro φ
    have h0 : HasDerivAt (fun φ => r' (g φ))
        ((r (g φ) * ω (g φ) ^ 2 - F (r (g φ))) * (ω (g φ))⁻¹) φ :=
      (hr' (g φ)).comp φ (hg φ)
    refine (h0.neg.div_const L).congr_deriv ?_
    simp only [inv_inv]
    rw [hω]
    have := (hpos (g φ)).ne'
    field_simp
    ring

/-- **Newton's equations from Binet's equation.** A solution of Binet's equation
`u'' + u = F(1/u) / (L² u²)` with `L > 0` and `0 < a ≤ u ≤ b` is the reciprocal radius of a
Newtonian orbit: the time `t(φ) = ∫₀^φ dφ' / (L u²)` is inverted to an increasing angle `θ(t)`, and
`r(t) = 1 / u(θ(t))` solves `r'' = r θ'² - F(r)`, `r² θ' = L`, with `1/b ≤ r ≤ 1/a`. -/
theorem newton_of_binet {F u u' : ℝ → ℝ} {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hu : ∀ φ, HasDerivAt u (u' φ) φ)
    (hu' : ∀ φ, HasDerivAt u' (F (u φ)⁻¹ / (L ^ 2 * u φ ^ 2) - u φ) φ)
    (hab : ∀ φ, a ≤ u φ ∧ u φ ≤ b) :
    ∃ r r' θ ω : ℝ → ℝ, (∀ t, HasDerivAt r (r' t) t) ∧ (∀ t, HasDerivAt θ (ω t) t) ∧
      (∀ t, r t ^ 2 * ω t = L) ∧ (∀ t, HasDerivAt r' (r t * ω t ^ 2 - F (r t)) t) ∧
      (∀ t, b⁻¹ ≤ r t ∧ r t ≤ a⁻¹) ∧ (∀ t, u (θ t) = (r t)⁻¹) ∧ StrictMono θ ∧
      Function.Surjective θ := by
  have hupos : ∀ φ, 0 < u φ := fun φ => ha.trans_le (hab φ).1
  have hb : 0 < b := (hupos 0).trans_le (hab 0).2
  have hucont : Continuous u := continuous_iff_continuousAt.2 fun φ => (hu φ).continuousAt
  set f : ℝ → ℝ := fun φ => (L * u φ ^ 2)⁻¹ with hf_def
  have hfcont : Continuous f :=
    (continuous_const.mul (hucont.pow 2)).inv₀ fun φ => (mul_pos hL (pow_pos (hupos φ) 2)).ne'
  have hτ : ∀ φ, HasDerivAt (fun φ => ∫ s in (0 : ℝ)..φ, f s) (f φ) φ := fun φ =>
    (hfcont.integral_hasStrictDerivAt 0 φ).hasDerivAt
  have hc : 0 < (L * b ^ 2)⁻¹ := by positivity
  obtain ⟨θ, hτθ, hθτ, hθ'⟩ := exists_inverse_of_deriv_ge hc hτ fun φ =>
    inv_anti₀ (mul_pos hL (pow_pos (hupos φ) 2))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hupos φ).le (hab φ).2 2) hL.le)
  have hθ : ∀ t, HasDerivAt θ (L * u (θ t) ^ 2) t := fun t => by
    simpa [hf_def] using hθ' t
  refine ⟨fun t => (u (θ t))⁻¹, fun t => -L * u' (θ t), θ, fun t => L * u (θ t) ^ 2,
    fun t => ?_, hθ, fun t => ?_, fun t => ?_, fun t => ⟨?_, ?_⟩, fun t => by simp,
    strictMono_of_deriv_pos fun t => by
      rw [(hθ t).deriv]; exact mul_pos hL (pow_pos (hupos _) 2),
    fun φ => ⟨_, hθτ φ⟩⟩
  · have h0 : HasDerivAt (fun t => u (θ t)) (u' (θ t) * (L * u (θ t) ^ 2)) t :=
      (hu (θ t)).comp t (hθ t)
    refine (h0.inv (hupos (θ t)).ne').congr_deriv ?_
    have := (hupos (θ t)).ne'
    field_simp
  · have := (hupos (θ t)).ne'
    field_simp
  · have h0 : HasDerivAt (fun t => u' (θ t))
        ((F (u (θ t))⁻¹ / (L ^ 2 * u (θ t) ^ 2) - u (θ t)) * (L * u (θ t) ^ 2)) t :=
      (hu' (θ t)).comp t (hθ t)
    refine (h0.const_mul (-L)).congr_deriv ?_
    have := (hupos (θ t)).ne'
    have := hL.ne'
    field_simp
    ring
  · exact inv_anti₀ (hupos _) (hab _).2
  · exact inv_anti₀ ha (hab _).1

/-- **Periodic Binet orbits are closed Newtonian orbits.** If a bounded Newtonian orbit
(`r² θ' = L ≠ 0`, `0 < r ≤ R`) has reciprocal radius `u(θ(t)) = 1 / r(t)` with `u` periodic of
period `2π`, the motion is periodic: after some time `T > 0` the radius returns and the angle has
advanced by a multiple of `2π`. -/
theorem newton_closed_of_binet_periodic {r θ ω u : ℝ → ℝ} {L R : ℝ} (hL : L ≠ 0)
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hang : ∀ t, r t ^ 2 * ω t = L)
    (hpos : ∀ t, 0 < r t) (hbdd : ∀ t, r t ≤ R) (hur : ∀ t, u (θ t) = (r t)⁻¹)
    (hper : Function.Periodic u (2 * π)) :
    ∃ T > 0, ∃ m : ℤ, ∀ t, r (t + T) = r t ∧ θ (t + T) = θ t + 2 * π * m := by
  obtain ⟨g, hθg, hgθ, hg⟩ := angle_inverse_of_bounded hL hθ hang hpos hbdd
  have hωu : ∀ t, ω t = L * u (θ t) ^ 2 := fun t => by
    rw [hur, ← hang t]; field_simp [(hpos t).ne']
  have hωg : ∀ φ, ω (g φ) = L * u φ ^ 2 := fun φ => by rw [hωu, hθg]
  have hωne : ∀ t, ω t ≠ 0 := fun t h => hL (by rw [← hang t, h, mul_zero])
  -- `t ↦ g(θ t + 2π) - t` has zero derivative
  have hderiv : ∀ t, HasDerivAt (fun t => g (θ t + 2 * π) - t) 0 t := fun t => by
    have h0 : HasDerivAt (fun t => g (θ t + 2 * π)) ((ω (g (θ t + 2 * π)))⁻¹ * ω t) t :=
      (hg (θ t + 2 * π)).comp t ((hθ t).add_const _)
    refine (h0.sub (hasDerivAt_id t)).congr_deriv ?_
    rw [hωg, hper, ← hωu, inv_mul_cancel₀ (hωne t)]; simp
  have hconst : ∀ t, g (θ t + 2 * π) - t = g (θ 0 + 2 * π) - 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv)
      t 0
  set T := g (θ 0 + 2 * π) with hT
  have hshift : ∀ t, θ (t + T) = θ t + 2 * π ∧ r (t + T) = r t := fun t => by
    have hgt : g (θ t + 2 * π) = t + T := by linarith [hconst t]
    have h1 : θ (t + T) = θ t + 2 * π := by rw [← hgt, hθg]
    refine ⟨h1, inv_injective ?_⟩
    rw [← hur, ← hur, h1, hper]
  have hT0 : T ≠ 0 := fun h => by
    have := (hshift 0).1
    rw [h, add_zero] at this
    linarith [pi_pos]
  rcases lt_or_gt_of_ne hT0 with hneg | hposT
  · refine ⟨-T, by linarith, -1, fun t => ?_⟩
    have h := hshift (t + -T)
    rw [neg_add_cancel_right] at h
    refine ⟨h.2.symm, ?_⟩
    push_cast
    linarith [h.1]
  · exact ⟨T, hposT, 1, fun t => ⟨(hshift t).2, by push_cast; rw [mul_one]; exact (hshift t).1⟩⟩

/-- **Bertrand's theorem (Newton form).** Let a particle of unit mass move under an attractive
central force of magnitude `F(r) > 0`, `C⁴` on `(0, ∞)`, with every circular orbit stable
(`3 + r F'(r)/F(r) > 0`). If every bounded orbit is closed — every solution of
`r'' = r θ'² - F(r)`, `r² θ' = L ≠ 0`, with `a ≤ r(t) ≤ b` for some `a > 0`, returns after a time
`T > 0` to the same radius with the angle advanced by `2π m`, `m ∈ ℤ` — then `F = k / r²` or
`F = k r` with `k > 0`. Proof: the normalized Binet solutions near each circular orbit are the
reciprocal radii of bounded Newtonian orbits (`newton_of_binet`), so they are periodic in the angle
and CM-11.18 applies. -/
theorem bertrand_of_newton_orbit_closure {F : ℝ → ℝ}
    (hF : ∀ r, 0 < r → 0 < F r) (hF4 : ContDiffOn ℝ 4 F (Ioi 0))
    (hstable : ∀ r, 0 < r → 0 < 3 + r * deriv F r / F r)
    (hclosed : ∀ (r r' θ ω : ℝ → ℝ) (L : ℝ), L ≠ 0 →
      (∀ t, HasDerivAt r (r' t) t) → (∀ t, HasDerivAt θ (ω t) t) →
      (∀ t, r t ^ 2 * ω t = L) → (∀ t, HasDerivAt r' (r t * ω t ^ 2 - F (r t)) t) →
      (∃ a b : ℝ, 0 < a ∧ ∀ t, a ≤ r t ∧ r t ≤ b) →
      ∃ T > 0, ∃ m : ℤ, ∀ t, r (t + T) = r t ∧ θ (t + T) = θ t + 2 * π * m) :
    ∃ k : ℝ, 0 < k ∧
      ((∀ r : ℝ, 0 < r → F r = k / r ^ (2 : ℕ)) ∨ (∀ r : ℝ, 0 < r → F r = k * r)) := by
  refine bertrand_of_all_orbit_closure hF hF4 hstable fun r₀ hr₀ =>
    ⟨1 / 2, by norm_num, fun v v' hv hv' hnear => ?_⟩
  have hFr₀ := hF r₀ hr₀
  set L := √(r₀ ^ 3 * F r₀) with hL_def
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hL2 : L ^ 2 = r₀ ^ 3 * F r₀ := Real.sq_sqrt (by positivity)
  have hvb : ∀ φ, 1 / 2 < v φ ∧ v φ < 3 / 2 := fun φ => by
    have := abs_lt.1 (hnear φ); constructor <;> linarith
  have hu : ∀ φ, HasDerivAt (fun φ => v φ / r₀) (v' φ / r₀) φ := fun φ => (hv φ).div_const r₀
  have hu' : ∀ φ, HasDerivAt (fun φ => v' φ / r₀)
      (F (v φ / r₀)⁻¹ / (L ^ 2 * (v φ / r₀) ^ 2) - v φ / r₀) φ := fun φ => by
    refine ((hv' φ).div_const r₀).congr_deriv ?_
    have hinv : (v φ / r₀)⁻¹ = r₀ * (v φ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
    have hv0 : v φ ≠ 0 := by linarith [(hvb φ).1]
    rw [hinv, hL2]
    field_simp
  obtain ⟨r, r', θ, ω, hr, hθ, hang, hr', hrb, hur, hmono, hsurj⟩ :=
    newton_of_binet (a := 1 / (2 * r₀)) (b := 3 / (2 * r₀)) hL (by positivity) hu hu' fun φ => by
      constructor
      · rw [div_le_div_iff₀ (by positivity) hr₀]; nlinarith [(hvb φ).1]
      · rw [div_le_div_iff₀ hr₀ (by positivity)]; nlinarith [(hvb φ).2]
  obtain ⟨T, hT, m, hperT⟩ := hclosed r r' θ ω L hL.ne' hr hθ hang hr'
    ⟨(3 / (2 * r₀))⁻¹, (1 / (2 * r₀))⁻¹, by positivity, hrb⟩
  have hm : 0 < m := by
    have h1 := hmono (lt_add_of_pos_right 0 hT)
    rw [(hperT 0).2] at h1
    have : (0 : ℝ) < m := by
      by_contra hle
      have hle' := not_lt.1 hle
      nlinarith [pi_pos]
    exact_mod_cast this
  have hm' : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    have := Int.toNat_of_nonneg hm.le
    exact_mod_cast this
  have hvr : ∀ s, v (θ s) = r₀ * (r s)⁻¹ := fun s => by
    have := hur s
    rw [← this]; field_simp
  refine ⟨m.toNat, by omega, fun φ => ?_⟩
  obtain ⟨t, rfl⟩ := hsurj φ
  rw [hm', ← (hperT t).2, hvr, hvr, (hperT t).1]

end Coelestis.ClassicalMechanics
