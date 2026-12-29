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

-- ==== appended: R-LEDGER-F (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## FL-16.4–FL-16.6 · Lax k-shock conditions for weak shocks of a system

Version: a system `u_t + F(u)_x = 0` with states in a real normed space `E` (for instance
`Fin n → ℝ`), flux `F` with derivative `DF v` at every `v`. The `k`-th characteristic field is an
eigenvalue function `lam` with eigenvector field `r`, `DF v (r v) = lam v • r v`, and `ℓ` is a left
eigenvector of `DF (u 0)` for `lam (u 0)` with `ℓ (r (u 0)) ≠ 0`. A weak `k`-shock family is a curve
`u` with `u 0 = u₋` and tangent `u' 0 = r (u₋)`, and speeds `s`, satisfying the Rankine–Hugoniot
relation `F (u ε) − F (u₋) = s ε • (u ε − u₋)` for `ε` near `0`. Regularity along the curve: `u` and
`s` are differentiable, `u'` is differentiable at `0`, `s'` is continuous at `0`, and the Jacobian
`DF (u ε)`, `lam (u ε)` and `r (u ε)` are differentiable in `ε` at `0`.

* FL-16.4 `hugoniot_speed_derivatives`: `s 0 = lam (u₋)` and `s' 0 = (1/2) (d/dε) lam (u ε)|₀`
  (Lax 1957): the shock speed starts at the characteristic speed with half its rate of change.
* FL-16.5 `lax_k_inequalities_iff`: if the field is genuinely nonlinear at `u₋`
  (`(d/dε) lam (u ε)|₀ ≠ 0`), then for every small `ε ≠ 0` the Lax `k`-inequalities
  `lam (u ε) < s ε < lam (u₋)` hold iff `(d/dε) lam (u ε)|₀ · ε < 0` (the compressive branch).
* FL-16.6 `lax_neighbour_inequalities`: with strict hyperbolicity at `u₋`,
  `lamPrev (u₋) < lam (u₋) < lamNext (u₋)` and `lamNext ∘ u` continuous at `0`, for small `ε` also
  `lamPrev (u₋) < s ε < lamNext (u ε)`.

Not covered: the existence of the Hugoniot curve (implicit function theorem for the
Rankine–Hugoniot relation near `u₋`) and its regularity, which are hypotheses here; the
linearly degenerate fields (contact discontinuities); large shocks.
-/

section LaxKShock

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ε ↦ σ ε • w ε` with `σ` continuous at `0`, `w 0 = 0` and `HasDerivAt w w₁ 0` has derivative
`σ 0 • w₁` at `0`. -/
private lemma hasDerivAt_smul_of_continuousAt_of_zero {σ : ℝ → ℝ} {w : ℝ → E} {w₁ : E}
    (hσ : ContinuousAt σ 0) (hw0 : w 0 = 0) (hw : HasDerivAt w w₁ 0) :
    HasDerivAt (fun ε => σ ε • w ε) (σ 0 • w₁) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hw ⊢
  simp only [zero_add, hw0, smul_zero, sub_zero] at hw ⊢
  have h := (hσ.tendsto.mono_left nhdsWithin_le_nhds).smul hw
  refine h.congr fun t => ?_
  exact smul_comm _ _ _

/-- **FL-16.4 · Speed of weak shocks on the Hugoniot curve (Lax 1957).** Along a Hugoniot curve
of the `k`-th field leaving `u 0` with tangent `r (u 0)`, the shock speed satisfies
`s 0 = lam (u 0)` and `s' 0 = lam₁ / 2`, where `lam₁ = (d/dε) lam (u ε)|₀`. -/
theorem hugoniot_speed_derivatives {F : E → E} {DF : E → E →L[ℝ] E} {lam : E → ℝ} {r : E → E}
    {ℓ : E →L[ℝ] ℝ} {u u' : ℝ → E} {u₂ : E} {s s' : ℝ → ℝ} {A₁ : E →L[ℝ] E} {lam₁ : ℝ} {R₁ : E}
    (hF : ∀ v, HasFDerivAt F (DF v) v)
    (hEig : ∀ v, DF v (r v) = lam v • r v)
    (hLeft : ∀ w, ℓ (DF (u 0) w) = lam (u 0) * ℓ w) (hℓr : ℓ (r (u 0)) ≠ 0)
    (hu : ∀ ε, HasDerivAt u (u' ε) ε) (hu' : HasDerivAt u' u₂ 0) (hTan : u' 0 = r (u 0))
    (hs : ∀ ε, HasDerivAt s (s' ε) ε) (hs' : ContinuousAt s' 0)
    (hRH : ∀ᶠ ε in 𝓝 0, F (u ε) - F (u 0) = s ε • (u ε - u 0))
    (hA : HasDerivAt (fun ε => DF (u ε)) A₁ 0)
    (hLam : HasDerivAt (fun ε => lam (u ε)) lam₁ 0) (hR : HasDerivAt (fun ε => r (u ε)) R₁ 0) :
    s 0 = lam (u 0) ∧ s' 0 = lam₁ / 2 := by
  -- the differentiated Rankine–Hugoniot relation, near `0`
  have hRH1 : ∀ᶠ ε in 𝓝 0, DF (u ε) (u' ε) = s' ε • (u ε - u 0) + s ε • u' ε := by
    obtain ⟨U, hUo, hU0, hUrh⟩ : ∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧
        ∀ ε ∈ U, F (u ε) - F (u 0) = s ε • (u ε - u 0) := by
      obtain ⟨U, hU, hUo, hU0⟩ := mem_nhds_iff.1 hRH
      exact ⟨U, hUo, hU0, hU⟩
    filter_upwards [hUo.mem_nhds hU0] with ε hε
    have hL : HasDerivAt (fun x => F (u x) - F (u 0)) (DF (u ε) (u' ε)) ε := by
      have := (hF (u ε)).comp_hasDerivAt ε (hu ε)
      simpa using this.sub_const (F (u 0))
    have hRt : HasDerivAt (fun x => s x • (u x - u 0)) (s ε • u' ε + s' ε • (u ε - u 0)) ε :=
      (hs ε).smul ((hu ε).sub_const (u 0))
    have hEq : (fun x => F (u x) - F (u 0)) =ᶠ[𝓝 ε] fun x => s x • (u x - u 0) := by
      filter_upwards [hUo.mem_nhds hε] with x hx using hUrh x hx
    rw [hL.unique (hRt.congr_of_eventuallyEq hEq)]
    abel
  -- the value at `0`
  have h0 : DF (u 0) (r (u 0)) = s 0 • r (u 0) := by
    have := hRH1.self_of_nhds
    simpa [hTan] using this
  have hs0 : s 0 = lam (u 0) := by
    have h1 := congrArg ℓ h0
    rw [hLeft, map_smul, smul_eq_mul] at h1
    exact (mul_right_cancel₀ hℓr h1).symm
  refine ⟨hs0, ?_⟩
  -- derivative of the left side at `0`
  have hLd : HasDerivAt (fun ε => DF (u ε) (u' ε)) (A₁ (u' 0) + DF (u 0) u₂) 0 :=
    hA.clm_apply hu'
  have hRd : HasDerivAt (fun ε => s' ε • (u ε - u 0) + s ε • u' ε)
      (s' 0 • u' 0 + (s 0 • u₂ + s' 0 • u' 0)) 0 := by
    have h1 := hasDerivAt_smul_of_continuousAt_of_zero hs' (by simp) ((hu 0).sub_const (u 0))
    exact h1.add ((hs 0).smul hu')
  have h2 : A₁ (u' 0) + DF (u 0) u₂ = s' 0 • u' 0 + (s 0 • u₂ + s' 0 • u' 0) :=
    hLd.unique (hRd.congr_of_eventuallyEq hRH1)
  -- derivative of the eigen relation along the curve at `0`
  have hEd1 : HasDerivAt (fun ε => DF (u ε) (r (u ε))) (A₁ (r (u 0)) + DF (u 0) R₁) 0 :=
    hA.clm_apply hR
  have hEd2 : HasDerivAt (fun ε => lam (u ε) • r (u ε)) (lam (u 0) • R₁ + lam₁ • r (u 0)) 0 :=
    hLam.smul hR
  have h3 : A₁ (r (u 0)) + DF (u 0) R₁ = lam (u 0) • R₁ + lam₁ • r (u 0) :=
    hEd1.unique (hEd2.congr_of_eventuallyEq (Eventually.of_forall fun ε => hEig (u ε)))
  have h2ℓ := congrArg ℓ h2
  have h3ℓ := congrArg ℓ h3
  simp only [map_add, map_smul, smul_eq_mul, hLeft, hTan, hs0] at h2ℓ h3ℓ
  have : (2 * s' 0 - lam₁) * ℓ (r (u 0)) = 0 := by linear_combination h3ℓ - h2ℓ
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hℓr

/-- Sign of a function with nonzero derivative at a zero: on a punctured neighbourhood of `0`,
`0 < c * (ε⁻¹ * f ε)`. -/
private lemma eventually_sign_of_hasDerivAt {f : ℝ → ℝ} {c : ℝ} (hf0 : f 0 = 0)
    (hf : HasDerivAt f c 0) (hc : c ≠ 0) : ∀ᶠ ε in 𝓝[≠] 0, 0 < c * (ε⁻¹ * f ε) := by
  have h := hf.tendsto_slope_zero
  simp only [zero_add, hf0, sub_zero, smul_eq_mul] at h
  have h2 : Tendsto (fun ε => c * (ε⁻¹ * f ε)) (𝓝[≠] 0) (𝓝 (c * c)) := h.const_mul c
  exact h2.eventually (lt_mem_nhds (mul_self_pos.2 hc))

/-- **FL-16.5 · Lax k-inequalities for weak shocks of a genuinely nonlinear field.** Under the
hypotheses of FL-16.4 and genuine nonlinearity `lam₁ ≠ 0`, for all small `ε ≠ 0` the Lax
inequalities `lam (u ε) < s ε < lam (u 0)` hold iff `lam₁ * ε < 0`. -/
theorem lax_k_inequalities_iff {F : E → E} {DF : E → E →L[ℝ] E} {lam : E → ℝ} {r : E → E}
    {ℓ : E →L[ℝ] ℝ} {u u' : ℝ → E} {u₂ : E} {s s' : ℝ → ℝ} {A₁ : E →L[ℝ] E} {lam₁ : ℝ} {R₁ : E}
    (hF : ∀ v, HasFDerivAt F (DF v) v)
    (hEig : ∀ v, DF v (r v) = lam v • r v)
    (hLeft : ∀ w, ℓ (DF (u 0) w) = lam (u 0) * ℓ w) (hℓr : ℓ (r (u 0)) ≠ 0)
    (hu : ∀ ε, HasDerivAt u (u' ε) ε) (hu' : HasDerivAt u' u₂ 0) (hTan : u' 0 = r (u 0))
    (hs : ∀ ε, HasDerivAt s (s' ε) ε) (hs' : ContinuousAt s' 0)
    (hRH : ∀ᶠ ε in 𝓝 0, F (u ε) - F (u 0) = s ε • (u ε - u 0))
    (hA : HasDerivAt (fun ε => DF (u ε)) A₁ 0)
    (hLam : HasDerivAt (fun ε => lam (u ε)) lam₁ 0) (hR : HasDerivAt (fun ε => r (u ε)) R₁ 0)
    (hGNL : lam₁ ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] 0, (lam (u ε) < s ε ∧ s ε < lam (u 0)) ↔ lam₁ * ε < 0 := by
  obtain ⟨hs0, hs'0⟩ := hugoniot_speed_derivatives hF hEig hLeft hℓr hu hu' hTan hs hs' hRH hA
    hLam hR
  have hc : lam₁ / 2 ≠ 0 := div_ne_zero hGNL two_ne_zero
  have h1 := eventually_sign_of_hasDerivAt (f := fun ε => s ε - lam (u 0)) (by simp [hs0])
    (by simpa [hs'0] using (hs 0).sub_const (lam (u 0))) hc
  have h2 := eventually_sign_of_hasDerivAt (f := fun ε => lam (u ε) - s ε) (by simp [hs0])
    (by
      have := hLam.sub (hs 0)
      rw [hs'0] at this
      convert this using 1; ring) hc
  filter_upwards [h1, h2, self_mem_nhdsWithin] with ε e1 e2 hε
  have hε' : ε ≠ 0 := hε
  have key : ∀ a : ℝ, 0 < lam₁ / 2 * (ε⁻¹ * a) → (a < 0 ↔ lam₁ / 2 * ε < 0) := by
    intro a ha
    have hε2 : 0 < ε ^ 2 := lt_of_le_of_ne (sq_nonneg ε) (Ne.symm (pow_ne_zero 2 hε'))
    have hprod : 0 < (lam₁ / 2 * ε) * a := by
      have h := mul_pos ha hε2
      have e : lam₁ / 2 * (ε⁻¹ * a) * ε ^ 2 = (lam₁ / 2 * ε) * a := by field_simp
      rwa [e] at h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · exact ⟨fun h => absurd h (not_lt.2 p2.le), fun h => absurd h (not_lt.2 p1.le)⟩
    · exact ⟨fun _ => p1, fun _ => p2⟩
  rw [← sub_neg (a := lam (u ε)), ← sub_neg (a := s ε), key _ e2, key _ e1, and_self]
  constructor <;> intro h <;> linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **FL-16.6 · The neighbouring Lax inequalities.** If `s` is continuous at `0` with
`s 0 = lam (u 0)`, the field is strictly separated from its neighbours at `u 0`,
`lamPrev (u 0) < lam (u 0) < lamNext (u 0)`, and `lamNext ∘ u` is continuous at `0`, then for all
small `ε`, `lamPrev (u 0) < s ε < lamNext (u ε)`. -/
theorem lax_neighbour_inequalities {u : ℝ → E} {s : ℝ → ℝ} {lam lamPrev lamNext : E → ℝ}
    (hs : ContinuousAt s 0) (hs0 : s 0 = lam (u 0))
    (hPrev : lamPrev (u 0) < lam (u 0)) (hNext : lam (u 0) < lamNext (u 0))
    (hNextc : ContinuousAt (fun ε => lamNext (u ε)) 0) :
    ∀ᶠ ε in 𝓝 0, lamPrev (u 0) < s ε ∧ s ε < lamNext (u ε) := by
  have h1 : ∀ᶠ ε in 𝓝 0, lamPrev (u 0) < s ε :=
    hs.eventually (lt_mem_nhds (by rw [hs0]; exact hPrev))
  have h2 : ∀ᶠ ε in 𝓝 0, s ε - lamNext (u ε) < 0 := by
    have := hs.sub hNextc
    exact this.eventually (gt_mem_nhds (by show s 0 - lamNext (u 0) < 0; rw [hs0]; linarith))
  filter_upwards [h1, h2] with ε a b
  exact ⟨a, by linarith⟩

end LaxKShock

end Coelestis.ContinuumMechanics
