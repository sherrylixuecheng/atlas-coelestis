import LandauDamping.Limit.Existence.Barrier.L2Growth

/-!
# P20 barrier — the two tools item 10 runs on

`_formalization/p20_apriori_barrier.blueprint.md` §6 item 10 needs two things that are not about
Landau damping at all, and this module supplies both so that
`Limit/Existence/Barrier/EnvGrowth.lean` can be about the estimate.

## 1. A scalar Grönwall in **integral** form

`Limit.le_mul_exp_of_integral_le`. Mathlib's Grönwall
(`norm_le_gronwallBound_of_norm_deriv_right_le`) is stated for a function with a right derivative;
the barrier's envelope is not differentiable in any sense that is available — it is a supremum over
`(k, η)` of continuous functions — and what the Duhamel identity delivers is the integral
inequality `Y(t) ≤ Y₀ + ∫₀ᵗ (a + b·Y)`. The bridge is standard: the right-hand side *is*
differentiable, it dominates `Y`, and Mathlib's Grönwall applies to it. The conclusion is then
coarsened from `gronwallBound` to the closed form `(Y₀ + a·σ)·exp(b·σ)`, uniformly on the interval,
which is the shape `eq:P00-continuation` displays.

## 2. The envelope, as a number

`Limit.envSup`. `Limit.EnvBound` is a **`Prop`**, deliberately (`Limit/Existence/Envelope.lean`'s
module docstring), and a Grönwall needs a real-valued function of time. `envSup q0 c` is the least
`S` for which `EnvBound q0 S c` holds — a genuine `sSup` — and it is well behaved *exactly* when
some envelope bound is already known: without one the range is unbounded and `sSup` takes its junk
value `0`. Every lemma below therefore carries an `EnvBound` hypothesis, and none of them can be
stated without one.

⚠ **This is the precise reason the barrier needs an a-priori local bound.** `envSup q0 (w t)` is a
supremum of functions continuous in `t`, hence lower semicontinuous — so `{t | envSup ≤ M}` is
closed, which is the *easy* half of a continuous induction — but nothing makes it upper
semicontinuous, and a bound on `[0, t]` gives no bound on `[t, t + δ]`. See
`Limit/Existence/Barrier/Main.lean` and `DEC-P20-barrier-local-boundedness`.

## Promotion

`Limit.gronwallBound_le_mul_exp` and `Limit.le_mul_exp_of_integral_le` carry **no** Landau-damping
content — they are statements about a real function on an interval — and belong in `AnalysisBase`
beside its other ODE utilities. They are landed here, in the packet that needs them, with a
promotion entry (`PROM-P20-barrier-atoms`, extended in the same commit), exactly as items 1 and 5 of
this blueprint were. `Limit.envSup` is *not* a promotion candidate: it is the least constant of this
repository's `Limit.EnvBound`, which is a `Limit/` notion.

## Interval and regime

Both scalar statements are on `[0, σ]` with `0 ≤ σ` and require `0 ≤ a`, `0 ≤ b`, `0 ≤ Y₀` and
`0 ≤ Y`; nothing is claimed for a sign-changing `Y` or a negative rate. `Limit.envSup`'s lemmas hold
at every `q₀` and every field with an envelope bound.

## Source

No source label: `eq:P00-Y-ode`'s own Grönwall is applied in
`Limit/Existence/Barrier/EnvGrowth.lean`, and these are its two ingredients.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## Coarsening `gronwallBound` to a closed form -/

/-- **Mathlib's `gronwallBound` is dominated by `(δ + ε·x)·exp(K·x)`** at nonnegative data.

The `K = 0` branch is an equality. On the other branch the content is `e^u − 1 ≤ u·e^u` for
`u = K·x ≥ 0`, which is `Real.add_one_le_exp` at `−u` multiplied by `e^u > 0`; the resulting
`(ε/K)(e^{Kx} − 1) ≤ ε·x·e^{Kx}` is where the `1/K` cancels, which is why the closed form has no
`K` in the denominator and is therefore usable uniformly in `K`.

Regime: `0 ≤ K`, `0 ≤ ε`, `0 ≤ x`. `_hδ : 0 ≤ δ` is carried and **unused** — `δ` appears with the
same coefficient `exp(K·x)` on both sides — and is kept so that the hypothesis list reads as the
regime the consumers are in, following the precedent of `FieldTrace.densityTrace_bound`'s `_hq`.

Faithfulness: exact (helper; no source label). -/
theorem gronwallBound_le_mul_exp {δ K ε x : ℝ} (_hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hx : 0 ≤ x) : gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  rcases eq_or_lt_of_le hK with hK0 | hK0
  · rw [← hK0, gronwallBound_K0, zero_mul, Real.exp_zero, mul_one]
  · have hKne : K ≠ 0 := ne_of_gt hK0
    have hu : (0 : ℝ) ≤ K * x := mul_nonneg hK hx
    have hexp : (0 : ℝ) < Real.exp (K * x) := Real.exp_pos _
    -- `e^u − 1 ≤ u·e^u`
    have hkey : Real.exp (K * x) - 1 ≤ (K * x) * Real.exp (K * x) := by
      have h1 : -(K * x) + 1 ≤ Real.exp (-(K * x)) := Real.add_one_le_exp _
      have h2 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add]
        simp
      nlinarith [hexp, h1, h2]
    have hsplit : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
      have hmul : ε / K * (Real.exp (K * x) - 1) ≤ ε / K * ((K * x) * Real.exp (K * x)) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
      have heq : ε / K * ((K * x) * Real.exp (K * x)) = ε * x * Real.exp (K * x) := by
        field_simp
      linarith [hmul, heq.le, heq.ge]
    rw [gronwallBound, if_neg hKne]
    nlinarith [hsplit]

/-! ## The integral-form scalar Grönwall -/

/-- **Grönwall from an integral inequality, with a closed-form conclusion:**

    Y(t) ≤ Y₀ + ∫₀ᵗ (a + b·Y)   on `[0, σ]`   ⟹   Y(t) ≤ (Y₀ + a·σ)·exp(b·σ)   on `[0, σ]` .

`Y` is asked only for continuity and nonnegativity on the interval — no differentiability, which is
the whole point: the barrier's envelope is a supremum and has none.

**How the differentiability is manufactured.** `Y` is first *clamped* to the interval
(`u ↦ Y(max 0 (min σ u))`), which makes it continuous on all of `ℝ` without changing it on `[0, σ]`;
the primitive `Z(x) = Y₀ + ∫₀ˣ (a + b·Y)` of the resulting continuous integrand is then
differentiable everywhere by the fundamental theorem of calculus, dominates `Y` by the hypothesis,
and satisfies `Z' = a + b·Y ≤ a + b·Z`. Mathlib's Grönwall applies to `Z`, and
`Limit.gronwallBound_le_mul_exp` puts the answer in closed form. Clamping is what removes the
endpoint problem that a bare `ContinuousOn` would leave at `x = 0` and `x = σ`.

Regime: `0 ≤ a`, `0 ≤ b`, `0 ≤ Y₀`, `0 ≤ σ`. Faithfulness: exact (helper; no source label). -/
theorem le_mul_exp_of_integral_le {a b Y0 σ : ℝ} {Y : ℝ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hY0 : 0 ≤ Y0) (hσ : 0 ≤ σ) (hYc : ContinuousOn Y (Set.Icc 0 σ))
    (hYnn : ∀ u ∈ Set.Icc (0 : ℝ) σ, 0 ≤ Y u)
    (hYint : ∀ t ∈ Set.Icc (0 : ℝ) σ, Y t ≤ Y0 + ∫ u in (0 : ℝ)..t, (a + b * Y u)) :
    ∀ t ∈ Set.Icc (0 : ℝ) σ, Y t ≤ (Y0 + a * σ) * Real.exp (b * σ) := by
  classical
  -- the clamped curve: continuous on all of `ℝ`, and equal to `Y` on the interval
  set cl : ℝ → ℝ := fun u => max 0 (min σ u) with hcldef
  have hclmem : ∀ u : ℝ, cl u ∈ Set.Icc (0 : ℝ) σ := by
    intro u
    exact ⟨le_max_left _ _, max_le hσ (min_le_left _ _)⟩
  have hclcont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcleq : ∀ u ∈ Set.Icc (0 : ℝ) σ, cl u = u := by
    intro u hu
    simp only [hcldef]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  set Yc : ℝ → ℝ := fun u => Y (cl u) with hYcdef
  have hYccont : Continuous Yc := hYc.comp_continuous hclcont hclmem
  have hYceq : ∀ u ∈ Set.Icc (0 : ℝ) σ, Yc u = Y u := by
    intro u hu
    simp only [hYcdef]
    rw [hcleq u hu]
  have hYcnn : ∀ u : ℝ, 0 ≤ Yc u := fun u => hYnn (cl u) (hclmem u)
  -- the integrand, and its primitive
  set g : ℝ → ℝ := fun u => a + b * Yc u with hgdef
  have hgcont : Continuous g := continuous_const.add (continuous_const.mul hYccont)
  have hgnn : ∀ u : ℝ, 0 ≤ g u := fun u => by
    simp only [hgdef]
    exact add_nonneg ha (mul_nonneg hb (hYcnn u))
  set Z : ℝ → ℝ := fun x => Y0 + ∫ u in (0 : ℝ)..x, g u with hZdef
  have hZderiv : ∀ x : ℝ, HasDerivAt Z (g x) x := by
    intro x
    have hFTC := intervalIntegral.integral_hasDerivAt_right
      (hgcont.intervalIntegrable 0 x)
      (hgcont.stronglyMeasurable.stronglyMeasurableAtFilter (μ := volume) (l := nhds x))
      hgcont.continuousAt
    exact hFTC.const_add Y0
  have hZ0 : Z 0 = Y0 := by
    simp only [hZdef]
    simp
  -- `Z` dominates `Y` on the interval
  have hYZ : ∀ t ∈ Set.Icc (0 : ℝ) σ, Y t ≤ Z t := by
    intro t ht
    have hcongr : (∫ u in (0 : ℝ)..t, (a + b * Y u)) = ∫ u in (0 : ℝ)..t, g u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have humem : u ∈ Set.Icc (0 : ℝ) σ := by
        have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) σ :=
          Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hσ) ht
        exact hsub hu
      simp only [hgdef]
      rw [hYceq u humem]
    have := hYint t ht
    rwa [hcongr] at this
  have hZnn : ∀ x ∈ Set.Icc (0 : ℝ) σ, 0 ≤ Z x := by
    intro x hx
    have hnn : (0 : ℝ) ≤ ∫ u in (0 : ℝ)..x, g u :=
      intervalIntegral.integral_nonneg hx.1 fun u _ => hgnn u
    simp only [hZdef]
    linarith
  -- Mathlib's Grönwall on `Z`
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (f := Z) (f' := g) (δ := Y0)
    (K := b) (ε := a) (a := (0 : ℝ)) (b := σ)
    (fun x _ => ((hZderiv x).continuousAt).continuousWithinAt)
    (fun x _ => (hZderiv x).hasDerivWithinAt)
    (by rw [hZ0, Real.norm_of_nonneg hY0])
    (fun x hx => by
      have hxI : x ∈ Set.Icc (0 : ℝ) σ := Set.Ico_subset_Icc_self hx
      rw [Real.norm_of_nonneg (hgnn x), Real.norm_of_nonneg (hZnn x hxI)]
      simp only [hgdef]
      rw [hYceq x hxI]
      have := hYZ x hxI
      nlinarith [this, hb])
  intro t ht
  have h1 : Y t ≤ Z t := hYZ t ht
  have h2 : Z t ≤ gronwallBound Y0 b a (t - 0) := by
    have := hgron t ht
    rwa [Real.norm_of_nonneg (hZnn t ht)] at this
  have h3 : gronwallBound Y0 b a t ≤ (Y0 + a * t) * Real.exp (b * t) :=
    gronwallBound_le_mul_exp hY0 hb ha ht.1
  have h4 : (Y0 + a * t) * Real.exp (b * t) ≤ (Y0 + a * σ) * Real.exp (b * σ) := by
    have hmul : Real.exp (b * t) ≤ Real.exp (b * σ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hb)
    have hlin : Y0 + a * t ≤ Y0 + a * σ := by nlinarith [ht.2, ha]
    exact mul_le_mul hlin hmul (Real.exp_pos _).le (add_nonneg hY0 (mul_nonneg ha hσ))
  rw [sub_zero] at h2
  linarith

/-! ## The envelope as a number -/

/-- **The least constant of `Limit.EnvBound`**, as a real number:

    envSup q₀ c  =  sup_{k,η} ⟨k,η⟩^{q₀}‖c(k,η)‖ .

`Limit.EnvBound` is a `Prop`, so a Grönwall over time needs this. **Junk-tolerant, and the junk is
the point to watch**: without an `EnvBound` hypothesis the range is unbounded above and `sSup` is
`0`, so every lemma below assumes one and none of them is unconditional. -/
def envSup (q0 : ℝ) (c : MixedCoeffField d d) : ℝ :=
  sSup (Set.range fun p : LatticeVec d × EuclideanSpace ℝ (Fin d) =>
    mixedBracket p.1 p.2 ^ q0 * ‖c p.1 p.2‖)

/-- The defining range is bounded above by any envelope constant, which is what makes `sSup`
meaningful. -/
theorem bddAbove_envSup_range {q0 S : ℝ} {c : MixedCoeffField d d} (h : EnvBound q0 S c) :
    BddAbove (Set.range fun p : LatticeVec d × EuclideanSpace ℝ (Fin d) =>
      mixedBracket p.1 p.2 ^ q0 * ‖c p.1 p.2‖) := by
  refine ⟨S, ?_⟩
  rintro x ⟨p, rfl⟩
  exact h p.1 p.2

/-- **`envSup` is itself an envelope constant.** -/
theorem envBound_envSup {q0 S : ℝ} {c : MixedCoeffField d d} (h : EnvBound q0 S c) :
    EnvBound q0 (envSup q0 c) c := by
  intro k η
  exact le_csSup (bddAbove_envSup_range h) ⟨(k, η), rfl⟩

/-- **`envSup` is the least envelope constant**: any bound dominates it. -/
theorem envSup_le {q0 S : ℝ} {c : MixedCoeffField d d} (h : EnvBound q0 S c) :
    envSup q0 c ≤ S := by
  refine csSup_le ⟨mixedBracket (0 : LatticeVec d) 0 ^ q0 * ‖c 0 0‖, ⟨(0, 0), rfl⟩⟩ ?_
  rintro x ⟨p, rfl⟩
  exact h p.1 p.2

theorem envSup_nonneg {q0 S : ℝ} {c : MixedCoeffField d d} (h : EnvBound q0 S c) :
    0 ≤ envSup q0 c := by
  refine le_trans ?_ (envBound_envSup h 0 0)
  exact mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) _) (norm_nonneg _)

/-- **`envSup` moves by at most the envelope of the difference.** This is the modulus of continuity
that turns a time-Lipschitz field into a continuous `envSup`, and it is the only place the class's
`hlip` is spent in item 10. -/
theorem envSup_le_add_of_sub {q0 S S' D : ℝ} {c c' : MixedCoeffField d d} (_h : EnvBound q0 S c)
    (h' : EnvBound q0 S' c') (hD : EnvBound q0 D (c - c')) :
    envSup q0 c ≤ envSup q0 c' + D := by
  refine csSup_le ⟨mixedBracket (0 : LatticeVec d) 0 ^ q0 * ‖c 0 0‖, ⟨(0, 0), rfl⟩⟩ ?_
  rintro x ⟨p, rfl⟩
  have hw0 : (0 : ℝ) ≤ mixedBracket p.1 p.2 ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hpt : (c - c') p.1 p.2 = c p.1 p.2 - c' p.1 p.2 := rfl
  have hDp := hD p.1 p.2
  rw [hpt] at hDp
  have hbase := envBound_envSup h' p.1 p.2
  have hn : ‖c p.1 p.2‖ ≤ ‖c' p.1 p.2‖ + ‖c p.1 p.2 - c' p.1 p.2‖ := by
    have hadd := norm_add_le (c' p.1 p.2) (c p.1 p.2 - c' p.1 p.2)
    simpa using hadd
  have hmul := mul_le_mul_of_nonneg_left hn hw0
  rw [mul_add] at hmul
  linarith

end

end Limit

end LandauDamping
