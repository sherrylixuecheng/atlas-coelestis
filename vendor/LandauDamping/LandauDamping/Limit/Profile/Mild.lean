import LandauDamping.Limit.Profile.Algebra

/-!
# P10 Layer C — the mild form of `eq:reg-profile` and the density trace

`eq:P10-D-duhamel`'s whole point, in the source's own words, is that "the equation is an ODE in `t`
at each frozen `(k, η)`". On the coefficient carrier that is literally true, so the mild form is a
fundamental theorem of calculus and nothing more (item 15), and the density trace is that identity
pushed through the regularizer `J^♭_ε` and evaluated at `η = t·k` (item 16).

## The `Π_ε`-vs-`σ_ε` correction — blueprint finding F2

`lem:P10-bg-symbol` and `eq:P10-D-step2` write the outer symbol of the traced identity as
`σ_ε(k,ξ)`. Under the landed P11 repair `J^♭_ε = M_{ϑ_ε}Π_ε` (`FieldTrace.Jeps`,
`MATH-P11-repair-intake`) it is **`Π_ε(k)`**, a mode cutoff with no Gaussian factor at all. Items
16, 17 and 18 state the repaired form, and the divergence against the tex is recorded on item 17.

The correction is confirmed by two modules written by earlier packets, not read off the tex:
`Density.bgTrace` (`Gevrey/Density/Repair.lean`) already carries `(Pieps ε k : ℂ)` and no Gaussian,
and `Gevrey/Density/BootstrapImprovement.lean:181–192` already carries `Pieps ε k' * sepsSymbol ε k'
xi` for the *quadratic* term. That asymmetry — `Π_ε` alone for the background term, `Π_ε·σ_ε` for
the quadratic one — is the packet's sharpest fidelity check, and items 17 and 18 reproduce it: the
background term has no outer `S_ε` (its second factor is `∇_v f⁰`), while the quadratic term carries
`eq:reg-profile`'s own outer `S_ε`.

## The two `Complex.I` conventions meet here, and cancel exactly once

`FieldTrace.fieldCoeff` carries `−i k_j Ŵ(k)`; `gradVCoeff` carries `+i η_j`. Their product is the
source's `+k·(ξ − kτ)` (`eq:P10-two-i`). Item 17 is where the two meet, and **the cancellation is
not performed here**: `Density.cdot_fieldSymbol_smul_I` already did it once, inside
`bgTrace_eq_neg_Kflat_mul`, and `run_acceleration.md` §3.3 says once only. Item 17 therefore keeps
both symbols in their landed spelling and `Profile/Volterra.lean` matches them factor by factor.

## Integrability is a hypothesis, and that is what `ass:P10-D` is for

The source derives interval integrability of the right-hand side, and the Fubini interchange, from
`ass:P10-D`'s `C^1`-into-`X_*` hypothesis together with the boundedness of the mixed transform on
`X_*`. On the coefficient carrier there is no `X_*`, so both are carried as explicit hypotheses at
the frozen frequency. That is the weakest form of the source's own assumption.

Items 17 and 18, by contrast, need **no** integrability hypothesis at all: they rewrite an
integrand pointwise, so both sides are Mathlib's junk value `0` together on the divergent branch.

## Interval and regime

`0 ≤ t` throughout (the Duhamel formula's own regime); every `ε`, every `d`, every kernel symbol
`W`. Nothing here is an inequality.

## Source

`IntakeTex/P10_density_volterra_reduction_pedantic.tex`: `eq:P10-D-duhamel` (`:1694`),
`eq:P10-D-step2`, `lem:P10-bg-symbol` (`:1718`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 15 — Duhamel at a frozen frequency -/

/-- **Item 15 — `eq:P10-D-duhamel`: the mild form of `eq:reg-profile` at a frozen `(k, η)`.**

    â_α(t, k, η) = â_α(0, k, η) + ∫_0^t (−(𝓕_ε[â_0(s)]·(∇_vf̂⁰)_α) − regQuadMoment …)(k, η) ds .

`intervalIntegral.integral_eq_sub_of_hasDerivAt` against `heqn`, at every multi-index. The whole
point of the profile formulation: the equation is an ODE in `t` at each frozen frequency, so this is
a fundamental theorem of calculus and nothing more.

faithfulness: weaker: the source derives the interval integrability of the right-hand side from
`ass:P10-D`'s `C^1`-into-`X_*` hypothesis and the boundedness of the mixed transform on `X_*`; on
the coefficient carrier there is no `X_*`, so integrability of the right-hand side at the frozen
`(k, η)` is an explicit hypothesis. It is the weakest form of the source's own assumption and is
exactly what `ass:P10-D` is for. -/
theorem profile_duhamel {P : LDParameters d} {ε : ℝ} {W : LatticeVec d → ℂ}
    (D : RegProfileSolution P ε W) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t)
    (hint : IntervalIntegrable
      (fun s => -(regBg ε W s (D.a s 0) (gradVCoeff D.f0 α)) k η
        - regQuadMoment ε W s (D.a s) α k η) volume 0 t) :
    D.a t α k η = D.a 0 α k η
      + ∫ s in (0 : ℝ)..t, (-(regBg ε W s (D.a s 0) (gradVCoeff D.f0 α)) k η
          - regQuadMoment ε W s (D.a s) α k η) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun r => D.a r α k η)
      (-(regBg ε W s (D.a s 0) (gradVCoeff D.f0 α)) k η
        - regQuadMoment ε W s (D.a s) α k η) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact D.heqn s hs.1 α hα k η
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linear_combination -h

/-- **Item 15 at `α = 0`, in `regQuad` spelling** — the form the trace consumes.

`regQuadMoment_zero` is unconditional, so nothing about this corollary depends on `GATE-E`. The
right-hand side is grouped as `−(regBg + regQuad)` because that is the grouping
`eq:P10-D-step2` and `Density.bgTrace` use.

Faithfulness: same as item 15, at `α = 0`. -/
theorem profile_duhamel_zero {P : LDParameters d} {ε : ℝ} {W : LatticeVec d → ℂ}
    (D : RegProfileSolution P ε W) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 ≤ t)
    (hint : IntervalIntegrable
      (fun s => regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k η
        + regQuad ε W s (D.a s 0) k η) volume 0 t) :
    D.a t 0 k η = D.a 0 0 k η
      - ∫ s in (0 : ℝ)..t, (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k η
          + regQuad ε W s (D.a s 0) k η) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun r => D.a r 0 k η)
      (-(regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k η
        + regQuad ε W s (D.a s 0) k η)) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have h := D.heqn s hs.1 0 (zero_mem_multiIndexLeDeg d (Nat.floor P.m)) k η
    rw [regQuadMoment_zero] at h
    have hval : (-(regBg ε W s (D.a s 0) (gradVCoeff D.f0 0)) k η
        - regQuad ε W s (D.a s 0) k η)
        = -(regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k η
            + regQuad ε W s (D.a s 0) k η) := by ring
    rwa [hval] at h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint.neg
  rw [intervalIntegral.integral_neg] at h
  linear_combination -h

/-! ## Item 16 — the traced mild form -/

/-- **Item 16 — `eq:P10-D-step2`: the mild form traced through `J^♭_ε` at `η = t·k`.**

    ρ̂_ε(t,k) = Π_ε(k)∫Θ_ε(tk − ξ)â_0(0,k,ξ)dξ
                 − ∫_0^t Π_ε(k)∫Θ_ε(tk − ξ)(regBg + regQuad)(s,k,ξ)dξ ds .

Route: item 15 at `α = 0` in `regQuad` spelling (unconditional in `GATE-E`), then apply `J^♭_ε` at
each `ξ`, split the `ξ`-integral, swap the `ξ`- and `s`-integrals under `hFubini`, and evaluate at
`η = t·k`, which is `densityTrace`'s definition by `rfl`.

faithfulness: weaker: `J^♭_ε` is the landed repaired regularizer `M_{ϑ_ε}Π_ε`, so the outer symbol
of the traced identity is `Π_ε(k)` where the source's display carries `σ_ε(k,ξ)`; and the Fubini
interchange the source justifies from `ass:P10-D`'s absolute integrability on `[0,t] × ℝ^d` is
carried here as the explicit hypothesis `hFubini`. -/
theorem profile_duhamel_trace {P : LDParameters d} {ε : ℝ} {W : LatticeVec d → ℂ}
    (D : RegProfileSolution P ε W) (k : LatticeVec d) {t : ℝ} (ht : 0 ≤ t)
    (hint : ∀ ξ : EuclideanSpace ℝ (Fin d), IntervalIntegrable
      (fun s => regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
        + regQuad ε W s (D.a s 0) k ξ) volume 0 t)
    (hi1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * D.a 0 0 k ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hi2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
        * ∫ s in Set.Ioc (0 : ℝ) t,
            (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
              + regQuad ε W s (D.a s 0) k ξ))
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hFubini : Integrable (Function.uncurry
        (fun (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) =>
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                + regQuad ε W s (D.a s 0) k ξ)))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t)))) :
    densityTrace ε (D.a t 0) t k
      = (Pieps ε k : ℂ) * (∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * D.a 0 0 k ξ)
        - ∫ s in (0 : ℝ)..t, (Pieps ε k : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
              * (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                  + regQuad ε W s (D.a s 0) k ξ) := by
  classical
  -- item 15 at `α = 0`, with the time integral written over `Set.Ioc`
  have hduh : ∀ ξ : EuclideanSpace ℝ (Fin d), D.a t 0 k ξ
      = D.a 0 0 k ξ - ∫ s in Set.Ioc (0 : ℝ) t,
          (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
            + regQuad ε W s (D.a s 0) k ξ) := by
    intro ξ
    rw [← intervalIntegral.integral_of_le ht]
    exact profile_duhamel_zero D k ξ ht (hint ξ)
  -- Fubini: the `ξ`-integral of the time integral is the time integral of the `ξ`-integral
  have hswap : (∫ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
          * ∫ s in Set.Ioc (0 : ℝ) t,
              (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                + regQuad ε W s (D.a s 0) k ξ))
      = ∫ s in Set.Ioc (0 : ℝ) t, ∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                + regQuad ε W s (D.a s 0) k ξ) := by
    have hpull : ∀ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * (∫ s in Set.Ioc (0 : ℝ) t,
                (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                  + regQuad ε W s (D.a s 0) k ξ))
          = ∫ s in Set.Ioc (0 : ℝ) t,
              (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
                * (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                    + regQuad ε W s (D.a s 0) k ξ) := fun ξ =>
      (MeasureTheory.integral_const_mul _ _).symm
    rw [integral_congr_ae (Filter.Eventually.of_forall hpull)]
    exact MeasureTheory.integral_integral_swap hFubini
  -- the `ξ`-integral of the Duhamel formula, split
  have hxi : (∫ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * D.a t 0 k ξ)
      = (∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * D.a 0 0 k ξ)
        - ∫ s in Set.Ioc (0 : ℝ) t, ∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
              * (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                  + regQuad ε W s (D.a s 0) k ξ) := by
    have hcongr : (∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * D.a t 0 k ξ)
        = ∫ ξ : EuclideanSpace ℝ (Fin d),
            ((thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * D.a 0 0 k ξ
              - (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
                  * ∫ s in Set.Ioc (0 : ℝ) t,
                      (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                        + regQuad ε W s (D.a s 0) k ξ)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [hduh]
      ring
    rw [hcongr, integral_sub hi1 hi2, hswap]
  -- `intervalIntegral.integral_const_mul` is stated at a general normed division ring, so `rw`
  -- cannot see through the instance path at `ℂ`; `exact` can (AGENTS.md's measured hazard).
  have hpull : (∫ s in (0 : ℝ)..t, (Pieps ε k : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
          * (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
              + regQuad ε W s (D.a s 0) k ξ))
      = (Pieps ε k : ℂ) * ∫ s in (0 : ℝ)..t, ∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                + regQuad ε W s (D.a s 0) k ξ) :=
    intervalIntegral.integral_const_mul _ _
  rw [densityTrace_def, Jeps_apply, hxi, mul_sub, hpull, intervalIntegral.integral_of_le ht]

/-! ## Items 17 and 18 — the two traces -/

/-- **Item 17 — `lem:P10-bg-symbol`: the background term's trace, with the shear sum collapsed.**

    Ĵ^♭_ε(𝓕_ε[b]·∇_vf̂⁰)_k(tk)
      = Π_ε(k) ∫ Θ_ε(tk − ξ) Σ_j Ê_ε[b](τ,k)_j (∇_vf̂⁰)_j(0, ξ − τk) dξ .

Two steps, no analysis: item 6 (`shearDot_of_homogeneous`) collapses the `ℓ`-sum to the single term
`ℓ = k`, because `∇_vf⁰` is spatially homogeneous; then `Jeps_apply` unfolds the regularizer. **No
integrability hypothesis is needed** — the integrand is rewritten pointwise, so both sides are the
junk value `0` together on the divergent branch. The blueprint's `hint` binder is therefore dropped.

With `fieldCoeff`'s `−i k_j` and `gradVCoeff`'s `+i η_j` this display carries the source's
`+k·(ξ − kτ)` of `eq:P10-two-i`; **neither sign is simplified here**, per the module docstring.

faithfulness: weaker: the source's display carries `σ_ε(k,ξ)` as the outer symbol; the landed
`J^♭_ε = M_{ϑ_ε}Π_ε` gives `Π_ε(k)` instead, per the repair recorded in `MATH-P11-repair-intake`,
so the `Ĵ_εΦ` half of `eq:P10-D-step2` carries no Gaussian factor at all. Nothing else differs: the
collapse of the `ℓ`-sum, the equilibrium evaluated at `ξ − τk`, and the `+k·(ξ − kτ)` sign are the
source's, proved rather than asserted. -/
theorem Jeps_regBg_trace (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (hf0hom : ∀ (α : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 → ∀ η, f0 α m η = 0)
    (b : MixedCoeffField d d) (τ t : ℝ) (k : LatticeVec d) :
    Jeps ε (regBg ε W τ b (gradVCoeff f0 0)) k (t • latticeToEuclidean k)
      = (Pieps ε k : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * (∑ j : Fin d, fieldCoeff ε W b τ k j
                * gradVCoeff f0 0 j 0 (ξ - τ • latticeToEuclidean k)) := by
  classical
  have hg : ∀ (j : Fin d) (m : LatticeVec d), m ≠ 0 →
      ∀ η, gradVCoeff f0 0 j m η = 0 := by
    intro j m hm η
    rw [gradVCoeff_apply, hf0hom 0 m hm η]
    simp
  rw [Jeps_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [regBg, shearDot_of_homogeneous τ (fieldCoeff ε W b τ) (gradVCoeff f0 0) hg]

/-- **Item 18 — the quadratic term's trace, with both regularizers.**

    Ĵ^♭_ε(S_ε(𝓕_ε[b]·𝒟ₜS_εb))_k(tk)
      = Π_ε(k) ∫ Θ_ε(tk − ξ) σ_ε(k,ξ) Σ_ℓ (Σ_j Ê_ε[b](τ,ℓ)_j i(ξ − τk)_j)
          σ_ε(k − ℓ, ξ − τℓ) b(k − ℓ, ξ − τℓ) dξ .

`Jeps_apply` and `regQuad_apply`, nothing else. The quadratic half **keeps its `ℓ`-sum** — the
profile is not homogeneous — which is why it is `H^{nl}` and not part of the Volterra kernel.

Faithfulness: exact. **The `Π_ε·σ_ε` product is confirmed against landed Lean, not read off the
tex:** `Gevrey/Density/BootstrapImprovement.lean:181–192` carries exactly
`(Pieps ε k' * sepsSymbol ε k' xi)` for this term — `Π_ε` from `J^♭_ε` times `σ_ε` from the
equation's own outer `S_ε` — while the background term (item 17) carries `Π_ε` alone because its
second factor has no outer `S_ε`. That asymmetry is blueprint finding F2. Here `Π_ε(k)` is written
outside the `ξ`-integral, where it belongs, since it does not depend on `ξ`. -/
theorem Jeps_regQuad_trace (ε : ℝ) (W : LatticeVec d → ℂ) (b : MixedCoeffField d d)
    (τ t : ℝ) (k : LatticeVec d) :
    Jeps ε (regQuad ε W τ b) k (t • latticeToEuclidean k)
      = (Pieps ε k : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * (sepsSymbol ε k ξ : ℂ)
            * ∑' l : LatticeVec d,
                (∑ j : Fin d, fieldCoeff ε W b τ l j * Nonlinear.dtSymbol τ k ξ j)
                  * ((sepsSymbol ε (k - l) (ξ - τ • latticeToEuclidean l) : ℝ) : ℂ)
                  * b (k - l) (ξ - τ • latticeToEuclidean l) := by
  classical
  rw [Jeps_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [regQuad_apply]
  ring

end

end Limit

end LandauDamping
