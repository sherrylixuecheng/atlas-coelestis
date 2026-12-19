import LandauDamping.Gevrey.BootstrapQuantities

/-!
# The dissipation factor `𝖣` and the scalar form of `Diss_ε²`

`def:P01-quantities` writes the dissipation functional as

    `Diss_ε(T)² = ∫₀ᵀ (-λ̇(t)) · 𝖣(t) dt`,
    `𝖣(t) = Σ_{|α| ≤ ⌊m⌋₊} ‖⟨∇⟩^{s/2} B(t,∇)(vᵅ f_ε(t))‖²_{L²}`,

and the landed `LandauDamping.dissIntegrand` is *literally* that product, with the `𝖣` factor
inlined. This module gives the factor its own name (`dissD`) and records the two facts a caller
needs in order to hand it to `EnergyBootstrap.EnergyScalars` as that structure's abstract `D`:

* `dissIntegrand_eq_mul_dissD` — the split `dissIntegrand = (-λ̇) · 𝖣` is `rfl`; and
* `diss_eps_sq_eq_setIntegral` — `Diss_ε(T)²` **equals** the Bochner integral
  `∫_{Ioc 0 T} (-λ̇ τ) · 𝖣(τ) dτ` that `EnergyScalars.dissipation_le` bounds.

The second is what makes the dissipation clause of `thm:P14-main` a theorem rather than a
hypothesis: the identification is *derived* here, from `Real.sq_sqrt`,
`MeasureTheory.integral_eq_lintegral_of_nonneg_ae` and the landed `dissIntegrand_nonneg`, and it
never leaves the coefficient side, so it does not cross the coefficient/physical seam that
`D-5` is about. (Register entry `MATH-P14-diss-carrier` was filed on the opposite assumption and
closed on re-checking; this module is the evidence.)

## Regime

`dissD` and `dissIntegrand_eq_mul_dissD` hold at every real `t` — they are naming lemmas with no
content. `diss_eps_sq_eq_setIntegral` is stated on the **half-open** `Set.Ioc 0 T`, matching
`Diss_ε`'s own integration domain, and its only real hypothesis is the integrability `hint` of the
scalar integrand there. That hypothesis is not a new obligation: it *is* `EnergyScalars`' own
field `intD` at the pinned `dotlam := fun t => -deriv (lam P) t`, `D := dissD P fcoeff`.
Nonnegativity of the integrand on `Ioc 0 T` comes from `dissIntegrand_nonneg`, whose only
hypothesis is `0 ≤ τ`, supplied by `Ioc 0 T ⊆ Ici 0`.
-/

namespace LandauDamping

open CylinderFourier MultiIndex MeasureTheory

variable {d : ℕ}

/-- **The dissipation factor `𝖣(t)`** of `def:P01-quantities`: the velocity-moment sum, over
admissible multi-indices `|α| ≤ ⌊m⌋₊`, of the squared `⟨∇⟩^{s/2} B(t,∇)`-surrogate norms.

This is *exactly* the sum already sitting inside the landed `dissIntegrand`; it is given a name
so that it can be handed to `EnergyBootstrap.EnergyScalars` as that structure's abstract `D`,
which is the substitution `EnergyScalars`' own docstring says P09 must eventually support.

The Sobolev exponent `σ + s/2 + 1` is written out rather than hidden behind an alias: the `+ 1`
is the `B` row of the carrier and the `+ s/2` the extra half-derivative.

Regime: every `P`, `fcoeff` and `t` — the definition needs no sign hypothesis. -/
noncomputable def dissD (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (t : ℝ) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    (weightedCoeffSq
      (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s) (fcoeff t α)).toReal

/-- `𝖣(t) ≥ 0`, at every real `t`. Each summand is an `ENNReal.toReal`, so unlike
`dissIntegrand_nonneg` this needs no `0 ≤ t`: the sign of `-λ̇` is the only thing that does. -/
theorem dissD_nonneg (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (t : ℝ) :
    0 ≤ dissD P fcoeff t :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- **The split `dissIntegrand = (-λ̇) · 𝖣` is definitional.** The landed `dissIntegrand` is
literally `(-deriv (lam P) t) * (that sum)`, so this is `rfl`; it exists only so that the
factorization can be *rewritten with* at a use site instead of unfolded. -/
theorem dissIntegrand_eq_mul_dissD (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (t : ℝ) :
    dissIntegrand P fcoeff t = (-deriv (lam P) t) * dissD P fcoeff t :=
  rfl

/-- **`Diss_ε(T)²` is the scalar Bochner integral `∫_{(0,T]} (-λ̇) · 𝖣`** — the identification
`def:P01-quantities` writes as a definition and which this repo must *derive*, because `Diss_ε`
is built as an `ℝ≥0∞` `lintegral` and `EnergyScalars.dissipation_le` bounds a real integral.

Three steps, each a landed lemma: `Real.sq_sqrt` on the nonnegative `toReal` undoes the square
root; `MeasureTheory.integral_eq_lintegral_of_nonneg_ae` turns the `lintegral` into the Bochner
integral (its nonnegativity side condition is `dissIntegrand_nonneg` on `Ioc 0 T ⊆ Ici 0`, its
measurability side condition is `hint.aestronglyMeasurable`); and `dissIntegrand_eq_mul_dissD`
identifies the integrands.

Regime: the half-open interval `Set.Ioc 0 T`, matching `Diss_ε`'s own domain. `hT` is carried to
match the quantifier ledger of the downstream dissipation clause and is not used: at `T < 0` the
domain is empty and both sides are `0`. -/
theorem diss_eps_sq_eq_setIntegral (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) {T : ℝ} (_hT : 0 ≤ T)
    (hint : IntegrableOn (fun τ => (-deriv (lam P) τ) * dissD P fcoeff τ)
      (Set.Ioc 0 T) volume) :
    Diss_eps P fcoeff T ^ 2
      = ∫ τ in Set.Ioc 0 T, (-deriv (lam P) τ) * dissD P fcoeff τ := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)]
      fun τ => (-deriv (lam P) τ) * dissD P fcoeff τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have h := dissIntegrand_nonneg P fcoeff (le_of_lt hτ.1)
    rwa [dissIntegrand_eq_mul_dissD] at h
  have hbochner :
      ∫ τ in Set.Ioc 0 T, (-deriv (lam P) τ) * dissD P fcoeff τ
        = (∫⁻ τ in Set.Ioc 0 T,
            ENNReal.ofReal ((-deriv (lam P) τ) * dissD P fcoeff τ) ∂volume).toReal :=
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable
  rw [hbochner, Diss_eps, Real.sq_sqrt ENNReal.toReal_nonneg]
  simp only [dissIntegrand_eq_mul_dissD]

end LandauDamping
