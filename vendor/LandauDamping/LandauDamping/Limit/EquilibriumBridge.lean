import LandauDamping.Limit.EquilibriumBridge.Constants

/-!
# R3 -- the equilibrium topology and threshold bridge

`cleanLD.tex`'s `thm:MV` hypothesises the equilibrium through **one displayed inequality in
physical velocity space**,

    sum_{|alpha| <= M0} ||e^{lam0|grad_v|}(v^alpha f0)||_{L2_v} <= delta0,

while `Limit.EquilibriumClass` (`Limit/Admissible.lean:133`) wants a **pointwise** exponential
decay `||f0hat(eta)|| <= C_{f0} e^{-lam0||eta||}`, a Gevrey budget `hG0bd` at the *solution's*
radius `(P.lam1, P.sstar)`, and the smallness threshold `eq:P10a-star`. This packet is that bridge,
and its deliverable is `Limit.equilibriumClass_of_analyticMomentDatum`, below.

This module holds R3 item 4 (the Frechet derivative and the Gevrey budget) and item 6 (the
constructor). The three submodules hold the rest:

* `EquilibriumBridge/Embedding.lean` -- **item 1**, the exponential-weight sup embedding. It was
  already in the repository: `FieldTrace.fiber_sup_le_moment_sum` (`lem:P11-sup`) at Sobolev order
  `0`, Gevrey exponent `1` and the zero spatial mode, where its general weight
  `<k,eta>^r e^{mu<k,eta>^p}` **is** `e^{lam0<eta>}`. **No radius is spent**, so the delivered rate
  is cleanLD's `lam0` itself.
* `EquilibriumBridge/Datum.lean` -- **item 2**, `AnalyticMomentDatum`: cleanLD's `f0` hypothesis as
  a four-field structure, with measurability and smoothness *derived* from it.
* `EquilibriumBridge/Constants.lean` -- **items 3 and 5**, the four explicit constants, the
  threshold `bridgeDelta0`, and `ass:P10a-analytic`'s pointwise decay.

## Item 4: the gradient, and the second radius relation

`hG0bd` wants `e^{lam1<zeta>^{sstar}}(||f0hat|| + <zeta> ||grad f0hat||) <= G0`. Two things are
needed beyond item 3.

**The gradient.** `||grad f0hat(zeta)||` is controlled by the first velocity moments through
`CoordSobolev.norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le` at order `1`, which charges one
factor `d` for expanding a single argument slot in the basis. The coordinate derivatives it asks
for *are* `i^{|beta|} f0 beta 0`, by the datum's naming equation, and those carry item 3's decay via
the shifted family. `norm_fderiv_le_norm_iteratedFDeriv_one` is the one small bridge from `fderiv`
to `iteratedFDeriv R 1`.

**`P.lam1 < lam0`, which is `cleanLD.tex`'s own.** Exponent-`1` analytic decay at radius `lam0`
dominates Gevrey-`sstar` decay at radius `lam1` only for `lam1 < lam0`: with `t := <zeta> >= 1` and
`sstar <= 1` (`P.hsstar`) the Gevrey factor is at most `e^{lam1 t}`, and
`e^{(lam1-lam0)t}(A + B t)` is bounded exactly when `lam1 < lam0`. The blueprint expected this to be
an *added* hypothesis. **It is not**: `thm:MV` opens with "let `lam0 > lam1 > lam2 > 0`" (`:116`).
What is genuinely left to R1 is narrower -- `LDParameters` carries `lam1` but not `lam0`, the
equilibrium's radius being a parameter of the equilibrium rather than of the ambient hierarchy, so
the relation is supplied at the call site instead of read off `P`. Per the blueprint's non-goals no
attempt is made to place `lam0` inside R1's budget, nor to perform R2's `sstar -> s` repair: the
argument uses only `P.hsstar : sstar <= 1` and `0 <= P.lam1`, so it survives R2 changing `sstar`'s
meaning.

## Interval and regime

Nothing here is time-dependent: one equilibrium, one radius `lam0 > 0`, one Sobolev order `q` with
`d < 2q`, and velocity moments to order `q + 1`. cleanLD's `M0` is this `q + 1`, and its
`M0 > d/2 + 1` is this `d < 2q`, on the nose. All estimates are global in `eta` in `R^d`; no
localization and no interval.

## Promotion

`norm_fderiv_le_norm_iteratedFDeriv_one` and `mul_exp_neg_le_inv` are pure Mathlib-shaped facts --
`AnalysisBase` material -- kept here under register entry `PROM-R3-equilibrium-bridge-general`,
which also covers the four general lemmas in `EquilibriumBridge/Embedding.lean`.

## Source

`cleanLD.tex` `thm:MV` (`:105-120`), the `f0` hypothesis; the threshold `eq:P10a-star`;
`_formalization/r3_equilibrium_bridge.blueprint.md`. **Narrows** (does not close)
`MATH-MAIN-equilibrium-public-bridge`: the constructor and the explicit positive `delta0` are here,
the physical-to-coefficient *construction* of `f0` from a smooth `f0(v)` is not.

**And note what that leaves open about this file's own content**: `AnalyticMomentDatum` is not
inhabited anywhere in this repository, so the constructor below is conditional on a bundle nothing
here shows is satisfiable -- see `EquilibriumBridge/Datum.lean`'s "Inhabitation" section, and
`Limit/Admissible.lean`'s own warning that an inhabitation is what makes such a quantifier say
something.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff

variable {d : ℕ}

/-! ## Item 4 — the Fréchet derivative and the Gevrey budget -/

/-- `‖Df(x)‖ ≤ ‖D¹f(x)‖`: the Fréchet derivative is the order-`1` iterated one, evaluated on the
constant tuple. Elementary, and the only bridge needed to reach
`CoordSobolev.norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le` at order `1`. -/
theorem norm_fderiv_le_norm_iteratedFDeriv_one {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (F : EuclideanSpace ℝ (Fin d) → G) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ F x‖ ≤ ‖iteratedFDeriv ℝ 1 F x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hval : iteratedFDeriv ℝ 1 F x (fun _ => v) = fderiv ℝ F x v :=
    iteratedFDeriv_one_apply (fun _ => v)
  calc ‖fderiv ℝ F x v‖ = ‖iteratedFDeriv ℝ 1 F x (fun _ => v)‖ := by rw [hval]
    _ ≤ ‖iteratedFDeriv ℝ 1 F x‖ * ∏ _i : Fin 1, ‖v‖ :=
        (iteratedFDeriv ℝ 1 F x).le_opNorm _
    _ = ‖iteratedFDeriv ℝ 1 F x‖ * ‖v‖ := by simp

/-- **Item 4, the gradient.** `‖∇f̂⁰(ζ)‖ ≤ d·bridgeCgrad·e^{-λ₀⟨ζ⟩}`.

The factor `d` is the one `CoordSobolev.norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le` charges
for expanding one argument slot in the basis; at order `1` it is exactly `d¹`. The coordinate
derivatives it wants are `i^{|β|}f0 β 0` by the naming equation, and those are bounded by
`norm_f0_shift_le_jbr`. -/
theorem norm_fderiv_f0_le {q : ℕ} (hq : d < 2 * q) {lam0 delta0 : ℝ} (hlam0 : 0 ≤ lam0)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (D : AnalyticMomentDatum q lam0 f0)
    (hmom : physicalMomentSum (q + 1) lam0 f0 ≤ delta0)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ) ζ‖
      ≤ (d : ℝ) * bridgeCgrad d q lam0 delta0 * Real.exp (-(lam0 * jbr ζ)) := by
  have hd0 : (0 : ℝ) ≤ delta0 := le_trans (physicalMomentSum_nonneg _ _ _) hmom
  have hM0 : (0 : ℝ) ≤ bridgeCgrad d q lam0 delta0 * Real.exp (-(lam0 * jbr ζ)) :=
    mul_nonneg (bridgeCgrad_nonneg d q hq hd0) (Real.exp_nonneg _)
  have hbd : ∀ β : Fin d → ℕ, (∑ j, β j) = 1 →
      ‖iteratedCoordDerivX β ((fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ)
          ∘ (toEuclid d).toContinuousLinearMap) ((toEuclid d).symm ζ)‖
        ≤ bridgeCgrad d q lam0 delta0 * Real.exp (-(lam0 * jbr ζ)) := by
    intro β hβ
    have hname : iteratedCoordDerivX β ((fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ)
          ∘ (toEuclid d).toContinuousLinearMap)
        = fun z : X d => Complex.I ^ (∑ i, β i) * f0 β 0 (xToEuclidean z) :=
      D.hvelFamily β 0
    rw [hname]
    have hI : ‖Complex.I ^ (∑ i, β i)‖ = 1 := by
      simp [norm_pow, Complex.norm_I]
    rw [norm_mul, hI, one_mul, xToEuclidean_toEuclid_symm]
    exact norm_f0_shift_le_jbr hq hlam0 D hmom (le_of_eq hβ) ζ
  have hmain := CoordSobolev.norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le (n := 1)
    (fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ) D.contDiffE ((toEuclid d).symm ζ) hM0 hbd
  rw [(toEuclid d).apply_symm_apply] at hmain
  refine le_trans (norm_fderiv_le_norm_iteratedFDeriv_one _ ζ) (le_trans hmain ?_)
  rw [pow_one]
  exact le_of_eq (mul_assoc _ _ _).symm

/-- `t·e^{-ct} ≤ 1/c` for `c > 0` and **every real** `t` — the one-line sup of a linear times a
decaying exponential, from `x ≤ e^x`. This is what makes `hG0bd`'s `⟨ζ⟩‖∇f̂⁰(ζ)‖` bounded, and it
is where `P.lam1 < lam0` is spent.

No `0 ≤ t` hypothesis: for `t < 0` the left side is negative and `1/c > 0`, and the proof
(`t ≤ e^{ct}/c`, then multiply by `e^{-ct} > 0`) never needs the sign. -/
theorem mul_exp_neg_le_inv {c t : ℝ} (hc : 0 < c) :
    t * Real.exp (-(c * t)) ≤ 1 / c := by
  have h1 : c * t ≤ Real.exp (c * t) := by linarith [Real.add_one_le_exp (c * t)]
  have hep : (0 : ℝ) < Real.exp (c * t) := Real.exp_pos _
  have h2 : t ≤ Real.exp (c * t) / c := by
    rw [le_div_iff₀ hc]
    linarith [h1]
  calc t * Real.exp (-(c * t)) ≤ (Real.exp (c * t) / c) * Real.exp (-(c * t)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 1 / c := by
        rw [Real.exp_neg, div_mul_eq_mul_div, mul_inv_cancel₀ hep.ne']

/-- **Item 4 — P13 H9 / `ass:P07-f0`'s Gevrey budget.**

`e^{λ₁⟨ζ⟩^{s★}}(‖f̂⁰‖ + ⟨ζ⟩‖∇f̂⁰‖) ≤ bridgeG0`, uniformly in `ζ`.

Generic in the ambient `(P.lam1, P.sstar)`: the only parameter facts used are `P.hsstar : s★ ≤ 1`,
`0 ≤ P.lam1` and the hypothesis `P.lam1 < lam0`. The chain is `⟨ζ⟩^{s★} ≤ ⟨ζ⟩`, then
exponent-`1` analytic decay at radius `λ₀` against the Gevrey factor at radius `λ₁`, leaving
`e^{-(λ₀-λ₁)⟨ζ⟩}(A + B⟨ζ⟩)`, then `mul_exp_neg_le_inv`. -/
theorem bridge_hG0bd {q : ℕ} (hq : d < 2 * q) (P : LDParameters d) {lam0 delta0 : ℝ}
    (hlam0 : 0 ≤ lam0) (hlam1 : P.lam1 < lam0)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (D : AnalyticMomentDatum q lam0 f0)
    (hmom : physicalMomentSum (q + 1) lam0 f0 ≤ delta0)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    Real.exp (P.lam1 * jbr ζ ^ P.sstar)
        * (‖f0 0 0 ζ‖
            + jbr ζ * ‖fderiv ℝ (fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ) ζ‖)
      ≤ bridgeG0 d q lam0 P.lam1 delta0 := by
  have hd0 : (0 : ℝ) ≤ delta0 := le_trans (physicalMomentSum_nonneg _ _ _) hmom
  have hA0 : (0 : ℝ) ≤ bridgeC_f0 d q lam0 delta0 := bridgeC_f0_nonneg d q hq hd0
  have hB0 : (0 : ℝ) ≤ bridgeCgrad d q lam0 delta0 := bridgeCgrad_nonneg d q hq hd0
  have hdB0 : (0 : ℝ) ≤ (d : ℝ) * bridgeCgrad d q lam0 delta0 :=
    mul_nonneg (Nat.cast_nonneg _) hB0
  have ht1 : (1 : ℝ) ≤ jbr ζ := one_le_jbr ζ
  have ht0 : (0 : ℝ) ≤ jbr ζ := by linarith
  have hlam1nn : (0 : ℝ) ≤ P.lam1 := zero_le_lam1 P
  have hc : (0 : ℝ) < lam0 - P.lam1 := by linarith
  -- the Gevrey factor, at exponent `1`
  have hrpow : jbr ζ ^ P.sstar ≤ jbr ζ := by
    have h := Real.rpow_le_rpow_of_exponent_le ht1 P.hsstar
    rwa [Real.rpow_one] at h
  have hgev : Real.exp (P.lam1 * jbr ζ ^ P.sstar) ≤ Real.exp (P.lam1 * jbr ζ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow hlam1nn)
  -- the bracket
  have hbracket : ‖f0 0 0 ζ‖
        + jbr ζ * ‖fderiv ℝ (fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ) ζ‖
      ≤ (bridgeC_f0 d q lam0 delta0
          + (d : ℝ) * bridgeCgrad d q lam0 delta0 * jbr ζ) * Real.exp (-(lam0 * jbr ζ)) := by
    have h1 := norm_f0_zero_le_jbr hq hlam0 D hmom ζ
    have h2 := norm_fderiv_f0_le hq hlam0 D hmom ζ
    have h2' : jbr ζ * ‖fderiv ℝ (fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ) ζ‖
        ≤ jbr ζ * ((d : ℝ) * bridgeCgrad d q lam0 delta0 * Real.exp (-(lam0 * jbr ζ))) :=
      mul_le_mul_of_nonneg_left h2 ht0
    calc ‖f0 0 0 ζ‖ + jbr ζ * ‖fderiv ℝ (fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ) ζ‖
        ≤ bridgeC_f0 d q lam0 delta0 * Real.exp (-(lam0 * jbr ζ))
            + jbr ζ * ((d : ℝ) * bridgeCgrad d q lam0 delta0
                * Real.exp (-(lam0 * jbr ζ))) := add_le_add h1 h2'
      _ = (bridgeC_f0 d q lam0 delta0
            + (d : ℝ) * bridgeCgrad d q lam0 delta0 * jbr ζ)
              * Real.exp (-(lam0 * jbr ζ)) := by ring
  have hbrnn : (0 : ℝ) ≤ (bridgeC_f0 d q lam0 delta0
      + (d : ℝ) * bridgeCgrad d q lam0 delta0 * jbr ζ) * Real.exp (-(lam0 * jbr ζ)) := by
    have : (0 : ℝ) ≤ bridgeC_f0 d q lam0 delta0
        + (d : ℝ) * bridgeCgrad d q lam0 delta0 * jbr ζ := by
      have := mul_nonneg hdB0 ht0
      linarith
    exact mul_nonneg this (Real.exp_nonneg _)
  have hstep : Real.exp (P.lam1 * jbr ζ ^ P.sstar)
        * (‖f0 0 0 ζ‖
            + jbr ζ * ‖fderiv ℝ (fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ) ζ‖)
      ≤ Real.exp (P.lam1 * jbr ζ)
          * ((bridgeC_f0 d q lam0 delta0
              + (d : ℝ) * bridgeCgrad d q lam0 delta0 * jbr ζ)
                * Real.exp (-(lam0 * jbr ζ))) := by
    refine mul_le_mul hgev hbracket ?_ (Real.exp_pos _).le
    have hg0 : (0 : ℝ) ≤ jbr ζ
        * ‖fderiv ℝ (fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ) ζ‖ :=
      mul_nonneg ht0 (norm_nonneg _)
    have := norm_nonneg (f0 0 0 ζ)
    linarith
  refine le_trans hstep ?_
  -- collect the two exponentials
  have hcollect : Real.exp (P.lam1 * jbr ζ)
        * ((bridgeC_f0 d q lam0 delta0
            + (d : ℝ) * bridgeCgrad d q lam0 delta0 * jbr ζ)
              * Real.exp (-(lam0 * jbr ζ)))
      = (bridgeC_f0 d q lam0 delta0 + (d : ℝ) * bridgeCgrad d q lam0 delta0 * jbr ζ)
          * Real.exp (-((lam0 - P.lam1) * jbr ζ)) := by
    have hexp : Real.exp (P.lam1 * jbr ζ) * Real.exp (-(lam0 * jbr ζ))
        = Real.exp (-((lam0 - P.lam1) * jbr ζ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (P.lam1 * jbr ζ)
          * ((bridgeC_f0 d q lam0 delta0
              + (d : ℝ) * bridgeCgrad d q lam0 delta0 * jbr ζ)
                * Real.exp (-(lam0 * jbr ζ)))
        = (bridgeC_f0 d q lam0 delta0 + (d : ℝ) * bridgeCgrad d q lam0 delta0 * jbr ζ)
            * (Real.exp (P.lam1 * jbr ζ) * Real.exp (-(lam0 * jbr ζ))) := by ring
      _ = (bridgeC_f0 d q lam0 delta0 + (d : ℝ) * bridgeCgrad d q lam0 delta0 * jbr ζ)
            * Real.exp (-((lam0 - P.lam1) * jbr ζ)) := by rw [hexp]
  rw [hcollect, bridgeG0]
  -- `(A + B t)e^{-ct} ≤ A + B/c`
  have he1 : Real.exp (-((lam0 - P.lam1) * jbr ζ)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have : (0 : ℝ) ≤ (lam0 - P.lam1) * jbr ζ := mul_nonneg hc.le ht0
    linarith
  have he2 : jbr ζ * Real.exp (-((lam0 - P.lam1) * jbr ζ)) ≤ 1 / (lam0 - P.lam1) :=
    mul_exp_neg_le_inv hc
  calc (bridgeC_f0 d q lam0 delta0 + (d : ℝ) * bridgeCgrad d q lam0 delta0 * jbr ζ)
          * Real.exp (-((lam0 - P.lam1) * jbr ζ))
      = bridgeC_f0 d q lam0 delta0 * Real.exp (-((lam0 - P.lam1) * jbr ζ))
          + (d : ℝ) * bridgeCgrad d q lam0 delta0
              * (jbr ζ * Real.exp (-((lam0 - P.lam1) * jbr ζ))) := by ring
    _ ≤ bridgeC_f0 d q lam0 delta0 * 1
          + (d : ℝ) * bridgeCgrad d q lam0 delta0 * (1 / (lam0 - P.lam1)) :=
        add_le_add (mul_le_mul_of_nonneg_left he1 hA0)
          (mul_le_mul_of_nonneg_left he2 hdB0)
    _ = bridgeC_f0 d q lam0 delta0
          + (d : ℝ) * bridgeCgrad d q lam0 delta0 / (lam0 - P.lam1) := by ring

/-! ## Item 6 — the constructor -/

/-- **THE R3 DELIVERABLE — `Limit.EquilibriumClass` from `cleanLD.tex`'s `f⁰` hypothesis.**

Given the equilibrium's velocity-moment family `f0` satisfying `AnalyticMomentDatum q λ₀ f0`
(cleanLD's structural hypotheses), the displayed bound `physicalMomentSum (q+1) λ₀ f0 ≤ δ₀` at a
`δ₀` below item 5's threshold, and `P.lam1 < λ₀`, **all fifteen fields of `EquilibriumClass` hold**
— with the actual witnesses, not merely `Nonempty`:

* `f0hat := f0 0 0` and `gradf0hat := fderiv ℝ (f0 0 0)`, so `hf0hat` is `rfl`;
* `lam0 := λ₀` — **the radius delivered is cleanLD's own `λ₀`, undiminished** (module docstring);
* `C_f0 := bridgeC_f0 d q λ₀ δ₀`, linear in `δ₀`;
* `G0 := bridgeG0 d q λ₀ P.lam1 δ₀`.

⚠ **What matches `thm:MV` and what does not.**

Matching, and better than the blueprint expected: the delivered rate is cleanLD's `λ₀` itself; the
order condition `d < 2q` at moments of order `≤ q+1` *is* cleanLD's `M₀ > d/2 + 1`;
`hlam1 : P.lam1 < lam0` is cleanLD's own `λ₀ > λ₁ > λ₂ > 0`; `bridgeDelta0`'s dependency list is a
sub-list of cleanLD's; `bridge_hstar` needs no sign hypothesis on `C_W` where cleanLD assumes
`C_w > 0`; and the consumed hypothesis `physicalMomentSum` is written in cleanLD's own
`e^{λ₀|∇_v|}` spelling, the smoothed multiplier appearing only inside the proof, as the factor
`e^{λ₀}` in `bridgeC_f0`.

**The one real divergence.** `f0` is *carried* with its naming equation, not *constructed* from a
smooth physical `f⁰` of `v` by mixed Fourier transform. Two consequences, both recorded rather than
repaired: (i) `thm:MV` quantifies over smooth `f⁰`, whereas this quantifies over a coefficient
family satisfying `AnalyticMomentDatum` — a family the physical construction would have to produce;
and (ii) `FieldTrace.IsVelocityMomentFamily`'s convention `∂^α f̂ = i^{|α|}(f0 α)` carries no `2π`,
so against Mathlib's `𝓕` the family is `f0 α = 𝓕((−2πv)^α f⁰)` and `physicalMomentSum` exceeds
cleanLD's displayed sum by at most `(2π)^{M₀}` — absorbed into `δ₀`, whose dependency list already
contains `M₀`. Building that construction is the remaining half of
`MATH-MAIN-equilibrium-public-bridge`, which this packet narrows rather than closes.

**A `def`, not a `theorem`, and deliberately so.** `EquilibriumClass` is a structure in `Type`, so
a `theorem` cannot produce it; and the blueprint's requirement — "callers need the actual witness
fields (`f0hat`, `C_f0`, …), not just existence" — is met by a `def` and *not* by
`Nonempty (EquilibriumClass …)`, which is the form this deliberately avoids.

Faithfulness: exact on the Fourier side, `partial` against `thm:MV` itself for the carried-family
divergence above. -/
noncomputable def equilibriumClass_of_analyticMomentDatum {q : ℕ} (hq : d < 2 * q)
    (P : LDParameters d)
    (W : LatticeVec d → ℂ) (C_W : ℝ) {lam0 delta0 : ℝ} (hlam0 : 0 < lam0)
    (hlam1 : P.lam1 < lam0) {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (D : AnalyticMomentDatum q lam0 f0)
    (hmom : physicalMomentSum (q + 1) lam0 f0 ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d q lam0 C_W) :
    EquilibriumClass P W C_W f0 :=
  have hd0 : (0 : ℝ) ≤ delta0 := le_trans (physicalMomentSum_nonneg _ _ _) hmom
  { f0hat := fun ξ => f0 0 0 ξ
    gradf0hat := fun ζ => fderiv ℝ (fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ) ζ
    G0 := bridgeG0 d q lam0 P.lam1 delta0
    C_f0 := bridgeC_f0 d q lam0 delta0
    lam0 := lam0
    hf0hat := fun _ => rfl
    hf0vel := D.hvelFamily
    hf0hom := D.hhom
    hgrad := fun ζ => (D.contDiffE.differentiable (by simp) ζ).hasFDerivAt
    hG0bd := bridge_hG0bd hq P hlam0.le hlam1 D hmom
    hf0meas := (D.continuousMoment 0).measurable
    hC_f0 := bridgeC_f0_nonneg d q hq hd0
    hlam0 := hlam0
    hf0dec := norm_f0_zero_le hq hlam0.le D hmom
    hstar := bridge_hstar d q hq hlam0 hd0 hdelta0 }

end Limit

end LandauDamping
