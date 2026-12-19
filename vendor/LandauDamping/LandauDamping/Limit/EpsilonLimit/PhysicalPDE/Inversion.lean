import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Modulation

/-!
# R8 Stage 3 — the two orders of the double inversion agree

`Limit.profileReconstruction` performs the double Fourier inversion in the blueprint's own order:
the lattice series in `k` first, then the continuous inverse transform in `η`.  The opposite order,

    ∑_k (velocitySynthesis (a k) v) · e_k(z) ,

is the same number, and it is the form every *mode-by-mode* consumer wants — in particular
`Limit.bareTrace`, which is stated at one lattice mode at a time.  This module proves the identity.

It is the deferral `MATH-R8-inversion-order-bridge`, and the proof is the one that entry's own
recipe names: `MeasureTheory.integral_tsum_of_summable_integral_norm` against the landed
`HasMixedGevreyDecay.summable_fiberMass` at `n = 0`.  The entry anticipated needing `ℝ≥0∞`
bookkeeping to feed `integral_tsum`; the *real* summability form of the interchange lemma avoids
it entirely, so no `lintegral` appears anywhere below.

## Interval and regime

Every `d`, `z`, `v`, and every coefficient field in a joint Gevrey class `(C, λ, s)` with `λ > 0`
and `s > 0`.  No `s ≤ 1`, no horizon, no time.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis
open scoped FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

namespace HasMixedGevreyDecay

variable {a : MixedCoeffField d d} {C lam s : ℝ}

/-- Each lattice fibre is integrable in the velocity frequency — the `n = 0` case of
`integrable_fiber`, with the trivial weight discarded. -/
theorem integrable_fiber_zero (h : HasMixedGevreyDecay a C lam s) (k : LatticeVec d) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) => ‖a k eta‖) volume := by
  have h0 := h.integrable_fiber k 0
  refine h0.congr (Filter.Eventually.of_forall fun eta => ?_)
  dsimp only
  rw [pow_zero, one_mul]

/-- The velocity integrand of a single fibre is integrable: the character is unimodular. -/
theorem integrable_fiber_velocityMode (h : HasMixedGevreyDecay a C lam s) (k : LatticeVec d)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) => a k eta * velocityMode eta v) volume := by
  refine Integrable.mono' (h.integrable_fiber_zero k)
    (((h.fiber_cont k).mul (continuous_velocityMode_freq v)).aestronglyMeasurable) ?_
  filter_upwards with eta
  rw [norm_mul, norm_velocityMode, mul_one]

/-- The `L¹` mass of one fibre is its `n = 0` moment. -/
theorem integral_norm_fiber (_h : HasMixedGevreyDecay a C lam s) (k : LatticeVec d) :
    (∫ eta : EuclideanSpace ℝ (Fin d), ‖a k eta‖) = fiberMass a 0 k := by
  rw [fiberMass]
  refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
  dsimp only
  rw [pow_zero, one_mul]

/-- **The two orders of the double inversion agree** — the deferral
`MATH-R8-inversion-order-bridge`.

    profileReconstruction a z v = ∑_k (velocitySynthesis (a k) v) · e_k(z) .

The left side sums the lattice series *inside* the velocity integral, the right side *outside*;
the interchange is `integral_tsum_of_summable_integral_norm` against `summable_fiberMass`, and the
character contributes only the constant modulus `(2π)^{-d/2}` to the majorant.

This is the form the density identification needs, since `Limit.bareTrace` is stated mode by
mode. -/
theorem profileReconstruction_eq_tsum (h : HasMixedGevreyDecay a C lam s) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction a z v
      = ∑' k : LatticeVec d, velocitySynthesis (a k) v * fourierMode k z := by
  classical
  -- the termwise integrands
  have hFint : ∀ k : LatticeVec d, Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      a k eta * fourierMode k z * velocityMode eta v) volume := by
    intro k
    have hbase := h.integrable_fiber_velocityMode k v
    have hfun : (fun eta : EuclideanSpace ℝ (Fin d) =>
          a k eta * fourierMode k z * velocityMode eta v)
        = fun eta : EuclideanSpace ℝ (Fin d) =>
            fourierMode k z * (a k eta * velocityMode eta v) := by
      funext eta
      ring
    rw [hfun]
    exact hbase.const_mul _
  -- their masses are summable
  have hmassEq : ∀ k : LatticeVec d,
      (∫ eta : EuclideanSpace ℝ (Fin d), ‖a k eta * fourierMode k z * velocityMode eta v‖)
        = fourierModeNormalization d * fiberMass a 0 k := by
    intro k
    have hcongr : (∫ eta : EuclideanSpace ℝ (Fin d),
          ‖a k eta * fourierMode k z * velocityMode eta v‖)
        = ∫ eta : EuclideanSpace ℝ (Fin d),
            fourierModeNormalization d * ‖a k eta‖ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
      dsimp only
      rw [norm_mul, norm_mul, norm_fourierMode, norm_velocityMode, mul_one]
      ring
    rw [hcongr, integral_const_mul, h.integral_norm_fiber k]
  have hsummass : Summable (fun k : LatticeVec d =>
      ∫ eta : EuclideanSpace ℝ (Fin d), ‖a k eta * fourierMode k z * velocityMode eta v‖) := by
    refine ((h.summable_fiberMass 0).mul_left (fourierModeNormalization d)).congr fun k => ?_
    rw [hmassEq k]
  have hswap : (∑' k : LatticeVec d,
        ∫ eta : EuclideanSpace ℝ (Fin d), a k eta * fourierMode k z * velocityMode eta v)
      = ∫ eta : EuclideanSpace ℝ (Fin d),
          ∑' k : LatticeVec d, a k eta * fourierMode k z * velocityMode eta v :=
    integral_tsum_of_summable_integral_norm hFint hsummass
  -- the pointwise expansion of the integrand
  have hpt : ∀ eta : EuclideanSpace ℝ (Fin d),
      latticeProfile a z eta * velocityMode eta v
        = ∑' k : LatticeVec d, a k eta * fourierMode k z * velocityMode eta v := by
    intro eta
    rw [latticeProfile_def, tsum_mul_right]
  -- the termwise integral
  have hterm : ∀ k : LatticeVec d,
      (∫ eta : EuclideanSpace ℝ (Fin d), a k eta * fourierMode k z * velocityMode eta v)
        = fourierMode k z *
            ∫ eta : EuclideanSpace ℝ (Fin d), a k eta * velocityMode eta v := by
    intro k
    have hpull : (∫ eta : EuclideanSpace ℝ (Fin d),
          fourierMode k z * (a k eta * velocityMode eta v))
        = fourierMode k z *
            ∫ eta : EuclideanSpace ℝ (Fin d), a k eta * velocityMode eta v :=
      integral_const_mul _ _
    rw [← hpull]
    refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
    dsimp only
    ring
  rw [profileReconstruction_def, velocitySynthesis_def]
  have hgoal : (∫ eta : EuclideanSpace ℝ (Fin d), latticeProfile a z eta * velocityMode eta v)
      = ∑' k : LatticeVec d, fourierMode k z *
          ∫ eta : EuclideanSpace ℝ (Fin d), a k eta * velocityMode eta v := by
    have hcongr : (∫ eta : EuclideanSpace ℝ (Fin d),
          latticeProfile a z eta * velocityMode eta v)
        = ∫ eta : EuclideanSpace ℝ (Fin d),
            ∑' k : LatticeVec d, a k eta * fourierMode k z * velocityMode eta v := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
      dsimp only
      exact hpt eta
    rw [hcongr, ← hswap]
    exact tsum_congr fun k => hterm k
  rw [hgoal, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [velocitySynthesis_def]
  ring

/-- Each lattice fibre is integrable. -/
theorem integrable_fiber_fun (h : HasMixedGevreyDecay a C lam s) (k : LatticeVec d) :
    Integrable (a k) volume :=
  (integrable_norm_iff (h.fiber_cont k).aestronglyMeasurable).1 (h.integrable_fiber_zero k)

end HasMixedGevreyDecay

/-! ## The velocity transform inverts the velocity synthesis -/

/-- The dilation that undoes the repo convention's `(2π)⁻¹`: `−2π`. -/
def synthesisDilation : ℝ := -(2 * Real.pi)

theorem synthesisDilation_ne_zero : (synthesisDilation : ℝ) ≠ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [synthesisDilation]
  intro h
  linarith [neg_eq_zero.1 h]

/-- **The synthesis, undilated.**  At the dilated argument `−2π·w` the repo synthesis is Mathlib's
Fourier transform at `w`, scaled by `(2π)^{-d}`. -/
theorem velocitySynthesis_dilation (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (w : EuclideanSpace ℝ (Fin d)) :
    velocitySynthesis g ((synthesisDilation : ℝ) • w)
      = (velocitySynthesisNormalization d : ℂ) * 𝓕 g w := by
  rw [velocitySynthesis_eq_fourier]
  have hw : -(((2 * Real.pi)⁻¹ : ℝ) • ((synthesisDilation : ℝ) • w)) = w := by
    rw [smul_smul, synthesisDilation]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hcalc : ((2 * Real.pi)⁻¹ : ℝ) * -(2 * Real.pi) = -1 := by field_simp
    rw [hcalc, neg_smul, one_smul, neg_neg]
  rw [hw]

/-- If the synthesis is integrable then so is the Fourier transform — the two differ by a
nonzero dilation and a nonzero constant. -/
theorem integrable_fourier_of_velocitySynthesis {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsyn : Integrable (velocitySynthesis g) volume) : Integrable (𝓕 g) volume := by
  have hc : (velocitySynthesisNormalization d : ℂ) ≠ 0 := by
    have : (0 : ℝ) < velocitySynthesisNormalization d := velocitySynthesisNormalization_pos d
    exact_mod_cast this.ne'
  have hcomp : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      velocitySynthesis g ((synthesisDilation : ℝ) • w)) volume :=
    (integrable_comp_smul_iff volume (velocitySynthesis g) synthesisDilation_ne_zero).2 hsyn
  have hfun : (𝓕 g) = fun w : EuclideanSpace ℝ (Fin d) =>
      (velocitySynthesisNormalization d : ℂ)⁻¹ *
        velocitySynthesis g ((synthesisDilation : ℝ) • w) := by
    funext w
    rw [velocitySynthesis_dilation]
    field_simp
  rw [hfun]
  exact hcomp.const_mul _

/-- **Fourier inversion in this repository's velocity convention.**

    ∫_{ℝ^d} (𝒮 g)(v) · e^{−i⟪ξ,v⟫} dv = g(ξ) ,      (𝒮 g)(v) = (2π)^{-d}∫ g(η)e^{i⟪η,v⟫}dη .

Mathlib's `Continuous.fourierInv_fourier_eq` through the single convention bridge
`velocitySynthesis_eq_fourier`, with the dilation `v = −2π·w` absorbed by
`Measure.integral_comp_smul` — whose Jacobian `(2π)^d` cancels the synthesis normalization exactly.
That cancellation is the check that the repo's `2π`-free convention and its `(2π)^{-d}`
normalization are consistent with each other. -/
theorem integral_velocitySynthesis_mul_conjMode {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hcont : Continuous g) (hint : Integrable g volume)
    (hsyn : Integrable (velocitySynthesis g) volume) (xi : EuclideanSpace ℝ (Fin d)) :
    (∫ v : EuclideanSpace ℝ (Fin d),
        velocitySynthesis g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ)))) = g xi := by
  have hc : (velocitySynthesisNormalization d : ℂ) ≠ 0 := by
    have : (0 : ℝ) < velocitySynthesisNormalization d := velocitySynthesisNormalization_pos d
    exact_mod_cast this.ne'
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hcov := MeasureTheory.Measure.integral_comp_smul
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun v : EuclideanSpace ℝ (Fin d) =>
      velocitySynthesis g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))))
    synthesisDilation
  -- the dilated integrand is Mathlib's inversion integrand
  have hdil : ∀ w : EuclideanSpace ℝ (Fin d),
      velocitySynthesis g ((synthesisDilation : ℝ) • w) *
          Complex.exp (-(Complex.I * ((⟪xi, (synthesisDilation : ℝ) • w⟫ : ℝ) : ℂ)))
        = (velocitySynthesisNormalization d : ℂ) *
            ((Real.fourierChar ((⟪w, xi⟫ : ℝ)) : ℂ) * 𝓕 g w) := by
    intro w
    rw [velocitySynthesis_dilation, real_inner_smul_right, Real.fourierChar_apply]
    have hcomm : (⟪w, xi⟫ : ℝ) = (⟪xi, w⟫ : ℝ) := real_inner_comm xi w
    have hexp : (-(Complex.I * (((synthesisDilation : ℝ) * (⟪xi, w⟫ : ℝ) : ℝ) : ℂ)))
        = ((2 * Real.pi * (⟪w, xi⟫ : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [synthesisDilation, hcomm]
      push_cast
      ring
    rw [hexp]
    ring
  have hcircle : ∀ w : EuclideanSpace ℝ (Fin d),
      (Real.fourierChar ((⟪w, xi⟫ : ℝ)) : ℂ) * 𝓕 g w
        = Real.fourierChar ((⟪w, xi⟫ : ℝ)) • 𝓕 g w := fun w => rfl
  have hleft : (∫ w : EuclideanSpace ℝ (Fin d),
        velocitySynthesis g ((synthesisDilation : ℝ) • w) *
          Complex.exp (-(Complex.I * ((⟪xi, (synthesisDilation : ℝ) • w⟫ : ℝ) : ℂ))))
      = (velocitySynthesisNormalization d : ℂ) * g xi := by
    have hcongr : (∫ w : EuclideanSpace ℝ (Fin d),
          velocitySynthesis g ((synthesisDilation : ℝ) • w) *
            Complex.exp (-(Complex.I * ((⟪xi, (synthesisDilation : ℝ) • w⟫ : ℝ) : ℂ))))
        = ∫ w : EuclideanSpace ℝ (Fin d),
            (velocitySynthesisNormalization d : ℂ) *
              (Real.fourierChar ((⟪w, xi⟫ : ℝ)) • 𝓕 g w) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [hdil w, hcircle w]
    have hpull : (∫ w : EuclideanSpace ℝ (Fin d),
          (velocitySynthesisNormalization d : ℂ) *
            (Real.fourierChar ((⟪w, xi⟫ : ℝ)) • 𝓕 g w))
        = (velocitySynthesisNormalization d : ℂ) *
            ∫ w : EuclideanSpace ℝ (Fin d), Real.fourierChar ((⟪w, xi⟫ : ℝ)) • 𝓕 g w :=
      integral_const_mul _ _
    rw [hcongr, hpull, ← Real.fourierInv_eq,
      hcont.fourierInv_fourier_eq hint (integrable_fourier_of_velocitySynthesis hsyn)]
  have hjac : |((synthesisDilation : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹|
      = velocitySynthesisNormalization d := by
    rw [hfr, synthesisDilation, velocitySynthesisNormalization, abs_inv, abs_pow, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [hleft, hjac] at hcov
  have hsm : (velocitySynthesisNormalization d : ℝ) •
        (∫ v : EuclideanSpace ℝ (Fin d),
          velocitySynthesis g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))))
      = (velocitySynthesisNormalization d : ℂ) *
        (∫ v : EuclideanSpace ℝ (Fin d),
          velocitySynthesis g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ)))) :=
    Complex.real_smul
  exact (mul_left_cancel₀ hc (hcov.trans hsm)).symm

/-! ## Stage 3, item 5 — the density is the velocity integral of the solution -/

/-- The character at the free-transport shifted position factors into the character at `x` times
the conjugate velocity character at the trace frequency `t·k`.

This is `latticeChar_mul_velocityMode` at the time `−t`, and it is what turns the velocity integral
of the physical solution into the *forward* transform of each fibre, evaluated on the
characteristic line `η = t k`. -/
theorem fourierMode_sub_smul (t : ℝ) (k : LatticeVec d) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    fourierMode k (x - t • euclideanToX v)
      = Complex.exp (-(Complex.I *
          ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
        * fourierMode k x := by
  have hpt : x + (-t) • euclideanToX v = x - t • euclideanToX v := by
    rw [neg_smul, ← sub_eq_add_neg]
  have hbase := latticeChar_mul_velocityMode (-t) k x v
  rw [hpt] at hbase
  have hmode : velocityMode ((-t) • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) v
      = Complex.exp (-(Complex.I *
          ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))) := by
    rw [velocityMode_def]
    congr 1
    rw [real_inner_smul_left, real_inner_smul_left]
    push_cast
    ring
  rw [hmode] at hbase
  rw [fourierMode_eq_latticeChar, fourierMode_eq_latticeChar, ← hbase]
  ring

namespace HasMixedGevreyDecay

variable {a : MixedCoeffField d d} {C lam s : ℝ}

/-- Each inverted fibre is continuous — `contDiff_velocitySynthesis` at every moment order. -/
theorem continuous_velocitySynthesis_fiber (h : HasMixedGevreyDecay a C lam s)
    (k : LatticeVec d) : Continuous (velocitySynthesis (a k)) :=
  (contDiff_velocitySynthesis (N := ((⊤ : ℕ∞) : ℕ∞))
    (fun n _ => h.integrable_fiber k n)).continuous

/-- **Blueprint Stage 3, item 5.**  The velocity integral of the reconstructed *perturbation*
`h(t,x,v) = g(t, x − t·v, v)` is the inverse Fourier series of `Limit.bareTrace`:

    ∫_{ℝ^d} h(t,x,v) dv = ∑_k â₀(t, k, t·k) e_k(x) = ρ(t,x) − n₀ .

(The equilibrium contributes only the constant `∫f⁰ dv` to `∫F dv`, which is `cleanLD.tex`'s `n₀`
under the mean-zero hypothesis, so this is the density that its `E_f = ∇W ∗ (ρ − n₀)` reads.)

This is `cleanLD.tex`'s `ρ(t,x) = ∫ f dv` identified with P00's `eq:P00-density`
`ρ̂(t,k) = f̂_k(kt)`, and the proof is P00's own derivation read backwards: the free-transport
change of variables turns the position character at `x − t v` into the conjugate velocity character
at the trace frequency `t k` (`fourierMode_sub_smul`), after which the `v`-integral of each mode is
Fourier inversion (`integral_velocitySynthesis_mul_conjMode`) evaluated exactly on the
characteristic line.

⚠ **Two hypotheses, and they are the same missing fact.**  `hsyn` and `hmass` say that the inverted
fibres are integrable in the velocity, with summable masses — i.e. that `F(t,x,·) ∈ L¹_v`, which is
what makes `ρ` exist at all.  This is **not** available from the joint Gevrey decay of `â₀`:
exponential decay in `η` gives smoothness in `v` and nothing else, and decay in `v` is *regularity
in `η`*, i.e. the retained velocity-moment hierarchy `a_α = i^{|α|}∂_η^α a_0` at `|α| ≥ 1`.  The
`ε`-limit carries that hierarchy only as an `L²` norm-closure
(`Limit.IsClosedVelocityMomentFamily`), never pointwise, and `Limit/EpsilonLimit/PointwiseRep.lean`
records the `α = 0`-only scope as a locked decision.  Recorded as
`MATH-R8-velocity-integrability`. -/
theorem integral_pullbackReconstruction (h : HasMixedGevreyDecay a C lam s)
    (hsyn : ∀ k : LatticeVec d, Integrable (velocitySynthesis (a k)) volume)
    (hmass : Summable (fun k : LatticeVec d =>
      ∫ v : EuclideanSpace ℝ (Fin d), ‖velocitySynthesis (a k) v‖))
    (t : ℝ) (x : X d) :
    (∫ v : EuclideanSpace ℝ (Fin d), pullbackReconstruction a t x v)
      = inverseFourierSeries (bareTrace a t) x := by
  classical
  -- each mode's integrand
  have hGint : ∀ k : LatticeVec d, Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      velocitySynthesis (a k) v *
          Complex.exp (-(Complex.I *
            ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
        * fourierMode k x) volume := by
    intro k
    have hcexp : Continuous (fun v : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-(Complex.I *
          ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))) := by
      refine Complex.continuous_exp.comp ?_
      exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (innerSL ℝ (t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)))).continuous)).neg
    have hbase : Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
        velocitySynthesis (a k) v *
          Complex.exp (-(Complex.I *
            ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))) volume := by
      refine Integrable.mono' (hsyn k).norm
        (((h.continuous_velocitySynthesis_fiber k).mul hcexp).aestronglyMeasurable) ?_
      filter_upwards with v
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(Complex.I *
          ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))).re = 0 := by
        simp
      rw [hre, Real.exp_zero, mul_one]
    exact hbase.mul_const _
  -- the masses
  have hnormG : ∀ (k : LatticeVec d) (v : EuclideanSpace ℝ (Fin d)),
      ‖velocitySynthesis (a k) v *
          Complex.exp (-(Complex.I *
            ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
        * fourierMode k x‖
      = ‖velocitySynthesis (a k) v‖ * fourierModeNormalization d := by
    intro k v
    rw [norm_mul, norm_mul, norm_fourierMode, Complex.norm_exp]
    have hre : (-(Complex.I *
        ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))).re = 0 := by
      simp
    rw [hre, Real.exp_zero, mul_one]
  have hGmass : Summable (fun k : LatticeVec d =>
      ∫ v : EuclideanSpace ℝ (Fin d),
        ‖velocitySynthesis (a k) v *
            Complex.exp (-(Complex.I *
              ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
          * fourierMode k x‖) := by
    refine (hmass.mul_right (fourierModeNormalization d)).congr fun k => ?_
    have hcongr : (∫ v : EuclideanSpace ℝ (Fin d),
          ‖velocitySynthesis (a k) v *
              Complex.exp (-(Complex.I *
                ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
            * fourierMode k x‖)
        = ∫ v : EuclideanSpace ℝ (Fin d),
            ‖velocitySynthesis (a k) v‖ * fourierModeNormalization d := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      rw [hnormG k v]
    rw [hcongr, integral_mul_const]
  have hswap : (∑' k : LatticeVec d,
        ∫ v : EuclideanSpace ℝ (Fin d),
          velocitySynthesis (a k) v *
              Complex.exp (-(Complex.I *
                ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
            * fourierMode k x)
      = ∫ v : EuclideanSpace ℝ (Fin d),
          ∑' k : LatticeVec d,
            velocitySynthesis (a k) v *
                Complex.exp (-(Complex.I *
                  ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
              * fourierMode k x :=
    integral_tsum_of_summable_integral_norm hGint hGmass
  -- the pointwise expansion
  have hpt : ∀ v : EuclideanSpace ℝ (Fin d),
      pullbackReconstruction a t x v
        = ∑' k : LatticeVec d,
            velocitySynthesis (a k) v *
                Complex.exp (-(Complex.I *
                  ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
              * fourierMode k x := by
    intro v
    rw [pullbackReconstruction, h.profileReconstruction_eq_tsum (x - t • euclideanToX v) v]
    refine tsum_congr fun k => ?_
    rw [fourierMode_sub_smul]
    ring
  -- each mode's integral is the trace
  have hterm : ∀ k : LatticeVec d,
      (∫ v : EuclideanSpace ℝ (Fin d),
          velocitySynthesis (a k) v *
              Complex.exp (-(Complex.I *
                ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
            * fourierMode k x)
        = bareTrace a t k * fourierMode k x := by
    intro k
    have hpull : (∫ v : EuclideanSpace ℝ (Fin d),
          velocitySynthesis (a k) v *
              Complex.exp (-(Complex.I *
                ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
            * fourierMode k x)
        = (∫ v : EuclideanSpace ℝ (Fin d),
            velocitySynthesis (a k) v *
              Complex.exp (-(Complex.I *
                ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))))
          * fourierMode k x := integral_mul_const _ _
    rw [hpull, integral_velocitySynthesis_mul_conjMode (h.fiber_cont k)
      (h.integrable_fiber_fun k) (hsyn k)
      (t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)))]
    rfl
  have hcongr : (∫ v : EuclideanSpace ℝ (Fin d), pullbackReconstruction a t x v)
      = ∫ v : EuclideanSpace ℝ (Fin d),
          ∑' k : LatticeVec d,
            velocitySynthesis (a k) v *
                Complex.exp (-(Complex.I *
                  ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
              * fourierMode k x :=
    integral_congr_ae (Filter.Eventually.of_forall fun v => hpt v)
  rw [hcongr, ← hswap, inverseFourierSeries_def]
  exact tsum_congr fun k => hterm k

end HasMixedGevreyDecay

/-- **The order bridge at the landed `ε`-limit**, unconditionally. -/
theorem EpsilonLimitSetup.classicalReconstruction_eq_tsum {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    D.classicalReconstruction t x v
      = ∑' k : LatticeVec d, velocitySynthesis (D.limitCoeffRep t k) v * fourierMode k x :=
  (D.hasMixedGevreyDecay_limitCoeffRep ht).profileReconstruction_eq_tsum x v

end

end Limit

end LandauDamping
