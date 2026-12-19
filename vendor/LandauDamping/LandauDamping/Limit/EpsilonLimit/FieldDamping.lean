import LandauDamping.Limit.EpsilonLimit.PointwiseRep

/-!
# R10 carrier (b), Checkpoint 2 — an ε-uniform field bound passes to the ε → 0 limit

`Limit.EpsilonLimitSetup.regFieldCoeff_tendsto` gives, at every time, mode and component,

    fieldCoeff ε Ŵ ((S ε).a t 0) t k j  ⟶  D.limitFieldCoeff t k j    as ε ↓ 0 .

That is a **modewise** convergence, and `cleanLD.tex`'s field display is a bound on a *sum over all
nonzero modes*. This module supplies the missing half: a sum over infinitely many modes is lower
semicontinuous, so a bound that holds at every small ε — **with one and the same constant** — holds
in the limit.

## Why the bound has to be ε-uniform, restated as a proof step

The proof is Fatou, in the only form `ℝ≥0∞` needs: `∑' = ⨆_F ∑_{k ∈ F}` over finite `F`
(`ENNReal.tsum_eq_iSup_sum`), and a *finite* sum of limits is the limit of the finite sums. So each
finite partial sum of the limiting series is a limit of partial sums of the regularized ones, each
of which is `≤ B`; hence every partial sum of the limiting series is `≤ B`, hence so is the tsum.

Every step of that argument consumes the same `B` at every ε. A bound whose constant is produced
after `ε` is fixed gives `B ε`, the filter limit of the partial sums is then `≤ liminf B ε`, and
nothing follows. This is exactly what
`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` calls "quantifier order rather than
a missing convergence", and `Limit.ptwise_density_and_field_bound_uniform_of_classes` is the
statement that supplies the uniform `B`.

## ⚠ What is a hypothesis here, and what that costs

The ε-uniform regularized bound is a **hypothesis** of both theorems below, asked along an
arbitrary approach `eps : ι → ℝ` to `0` from the right. Taking `ι = ℝ` with the identity recovers
the plain `∀ᶠ ε in 𝓝[>] 0` reading; the general form is what a *sequential* approach needs, and a
sequence is what an almost-everywhere-in-`t` regularized bound forces, since the null set moves
with the scale and only countably many of them union to a null set.

It is not a conclusion of this module, and joining it to
`Limit.ptwise_density_and_field_bound_uniform_of_classes` is *not* done in this tree: that theorem
exhibits its own solution at each scale (through `Limit.exists_globalData_of_classes`), whereas
`Limit.EpsilonLimitSetup.S` is a supplied family, and no declaration identifies the two. Until it
does, `MATH-R10-comparator-carrier-gap` carrier (b) stays open with its remaining step named
precisely: *restate `Limit.exists_globalData_of_classes` at a supplied solution.* See
`Limit/GlobalData/PtwiseUniform.lean`'s docstring.

What this module does settle is that no further analysis is needed on the limit side — the passage
is Fatou and nothing more, at the source's own radius `λ₂` and exponent `s`, with no relation
between `λ₁` and `λ₂` anywhere.

## Interval and regime

Every `t` in the setup's own horizon `[0,T]` (as an element of `Set.Icc 0 D.T`), every component
`j`, every nonnegative weight, and any bound `B` valid on some right neighbourhood of `0`. No
hypothesis on `P` beyond what `Limit.EpsilonLimitSetup` already carries.

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), field clause, read at the `ε → 0` limit rather than at a
fixed scale. Register entry `_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap`.

## Main theorems

* `Limit.EpsilonLimitSetup.tsum_weighted_limitFieldCoeff_le` — the Fatou passage at an arbitrary
  nonnegative modewise weight;
* `Limit.EpsilonLimitSetup.gevreyFieldDamping_of_uniform` — the same at `cleanLD.tex`'s own Gevrey
  weight `e^{2λ₂⟨k, tk⟩^s}`, i.e. `thm:MV`'s field display at the limit field.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MultiIndex PeriodicBox

open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- **The ε → 0 passage for a weighted mode sum of the field coefficients.**

If, on some right neighbourhood of `ε = 0`, the weighted sum of the regularized field modes is
bounded by one and the same `B`, then the limiting field obeys the same bound.

The proof is `ENNReal.tsum_eq_iSup_sum` plus a finite-sum limit: nothing here is specific to the
weight, and nothing here is an estimate. What it *is* specific to is the uniformity of `B` — see
the module docstring. The weight is not even asked to be nonnegative: `ENNReal.ofReal` truncates,
so a sign hypothesis would only narrow the statement. -/
theorem EpsilonLimitSetup.tsum_weighted_limitFieldCoeff_le {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) (j : Fin d)
    (w : LatticeVec d → ℝ) {B : ℝ}
    {ι : Type*} {l : Filter ι} [l.NeBot] (eps : ι → ℝ)
    (heps : Tendsto eps l (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)))
    (hunif : ∀ᶠ n in l,
      ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (w k.1 * ‖fieldCoeff (eps n) D.W ((D.S (eps n)).a t 0) (t : ℝ) k.1 j‖ ^ 2)
        ≤ ENNReal.ofReal B) :
    ∑' k : {k : LatticeVec d // k ≠ 0},
        ENNReal.ofReal (w k.1 * ‖D.limitFieldCoeff t k.1 j‖ ^ 2)
      ≤ ENNReal.ofReal B := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  -- the finite partial sum of the limiting series is the limit of the regularized partial sums
  have hmode : ∀ k : {k : LatticeVec d // k ≠ 0},
      Tendsto (fun n : ι =>
          ENNReal.ofReal
            (w k.1 * ‖fieldCoeff (eps n) D.W ((D.S (eps n)).a t 0) (t : ℝ) k.1 j‖ ^ 2))
        l (𝓝 (ENNReal.ofReal (w k.1 * ‖D.limitFieldCoeff t k.1 j‖ ^ 2))) := by
    intro k
    have hf := (D.regFieldCoeff_tendsto t k.1 j).comp heps
    exact ENNReal.tendsto_ofReal (((hf.norm).pow 2).const_mul (w k.1))
  have hsum : Tendsto (fun n : ι =>
        ∑ k ∈ F,
          ENNReal.ofReal
            (w k.1 * ‖fieldCoeff (eps n) D.W ((D.S (eps n)).a t 0) (t : ℝ) k.1 j‖ ^ 2))
      l (𝓝 (∑ k ∈ F, ENNReal.ofReal (w k.1 * ‖D.limitFieldCoeff t k.1 j‖ ^ 2))) :=
    tendsto_finsetSum F fun k _ => hmode k
  -- each regularized partial sum is below the uniform bound
  have hle : ∀ᶠ n in l,
      ∑ k ∈ F,
          ENNReal.ofReal
            (w k.1 * ‖fieldCoeff (eps n) D.W ((D.S (eps n)).a t 0) (t : ℝ) k.1 j‖ ^ 2)
        ≤ ENNReal.ofReal B := by
    filter_upwards [hunif] with n hn
    exact le_trans (ENNReal.sum_le_tsum F) hn
  exact le_of_tendsto hsum hle

/-- **`thm:MV`'s field display at the `ε → 0` limit field.**

    ∑_{k ≠ 0} e^{2λ₂⟨k, tk⟩^s}·‖Ê(t,k)_j‖² ≤ K_F·ε₀² ,

for the limiting field `Ê = D.limitFieldCoeff`, **given** the same bound at every small `ε` at the
regularized fields with the same `K_F·ε₀²` on the right. The radius is the source's own `λ₂` and
the exponent the source's own `s`; no relation between `λ₁` and `λ₂` is used, here or in the
hypothesis.

This is `Limit.EpsilonLimitSetup.tsum_weighted_limitFieldCoeff_le` at
`w k = e^{2λ₂⟨k, tk⟩^s}`, which is positive.

Faithfulness: **weaker** — conditional on the ε-uniform regularized bound, which this tree proves
(`Limit.ptwise_density_and_field_bound_uniform_of_classes`) but at a solution family not yet known
to be `D.S`; see the module docstring and
`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap`. -/
theorem EpsilonLimitSetup.gevreyFieldDamping_of_uniform {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) (j : Fin d) {KF eps0 : ℝ}
    {ι : Type*} {l : Filter ι} [l.NeBot] (eps : ι → ℝ)
    (heps : Tendsto eps l (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)))
    (hunif : ∀ᶠ n in l,
      ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (Real.exp (2 * P.lam2
              * mixedBracket k.1 ((t : ℝ) • latticeToEuclidean k.1) ^ P.s)
            * ‖fieldCoeff (eps n) D.W ((D.S (eps n)).a t 0) (t : ℝ) k.1 j‖ ^ 2)
        ≤ ENNReal.ofReal (KF * eps0 ^ 2)) :
    ∑' k : {k : LatticeVec d // k ≠ 0},
        ENNReal.ofReal (Real.exp (2 * P.lam2
            * mixedBracket k.1 ((t : ℝ) • latticeToEuclidean k.1) ^ P.s)
          * ‖D.limitFieldCoeff t k.1 j‖ ^ 2)
      ≤ ENNReal.ofReal (KF * eps0 ^ 2) :=
  D.tsum_weighted_limitFieldCoeff_le t j
    (fun k => Real.exp (2 * P.lam2 * mixedBracket k ((t : ℝ) • latticeToEuclidean k) ^ P.s))
    eps heps hunif

/-! ## The same display, at the field the physical Vlasov equation actually carries -/

/-- **The limiting field coefficient is the bare field of the totalized representative.**

`Limit.EpsilonLimitSetup.limitFieldCoeff_eq_bare` reads the limit at `limitZeroMoment`, and
`Limit.EpsilonLimitSetup.limitCoeffRep_of_mem` says the totalized real-time representative agrees
with it inside the horizon. Composing them lands on
`Limit.bareFieldCoeff D.W (D.limitCoeffRep t) t k j`, which is exactly the `k`-th Fourier
coefficient of `Limit.physicalField W (D.limitCoeffRep t) t x j` — the field
`Limit.thm_MV_public`'s Vlasov equation is written with. -/
theorem EpsilonLimitSetup.limitFieldCoeff_eq_bare_limitCoeffRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (k : LatticeVec d) (j : Fin d) :
    D.limitFieldCoeff ⟨t, ht⟩ k j = bareFieldCoeff D.W (D.limitCoeffRep t) t k j := by
  rw [D.limitCoeffRep_of_mem ht, D.limitFieldCoeff_eq_bare]

/-- **`thm:MV`'s field display at the physical field of the `ε → 0` solution.**

`Limit.EpsilonLimitSetup.gevreyFieldDamping_of_uniform` restated at
`Limit.bareFieldCoeff D.W (D.limitCoeffRep t)`, i.e. at the Fourier coefficients of
`Limit.physicalField W (D.limitCoeffRep t) t`, which is the electric field appearing in the
everywhere Vlasov equation of `Limit.thm_MV_public`. Same hypothesis, same constant; only the name
of the limiting object changes, by
`Limit.EpsilonLimitSetup.limitFieldCoeff_eq_bare_limitCoeffRep`.

Faithfulness: as `Limit.EpsilonLimitSetup.gevreyFieldDamping_of_uniform`. -/
theorem EpsilonLimitSetup.gevreyFieldDamping_bare_of_uniform {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (j : Fin d) {KF eps0 : ℝ}
    {ι : Type*} {l : Filter ι} [l.NeBot] (eps : ι → ℝ)
    (heps : Tendsto eps l (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)))
    (hunif : ∀ᶠ n in l,
      ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (Real.exp (2 * P.lam2
              * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
            * ‖fieldCoeff (eps n) D.W ((D.S (eps n)).a t 0) t k.1 j‖ ^ 2)
        ≤ ENNReal.ofReal (KF * eps0 ^ 2)) :
    ∑' k : {k : LatticeVec d // k ≠ 0},
        ENNReal.ofReal (Real.exp (2 * P.lam2
            * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
          * ‖bareFieldCoeff D.W (D.limitCoeffRep t) t k.1 j‖ ^ 2)
      ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
  have hrw : ∀ k : LatticeVec d,
      bareFieldCoeff D.W (D.limitCoeffRep t) t k j = D.limitFieldCoeff ⟨t, ht⟩ k j :=
    fun k => (D.limitFieldCoeff_eq_bare_limitCoeffRep ht k j).symm
  simp only [hrw]
  exact D.gevreyFieldDamping_of_uniform ⟨t, ht⟩ j eps heps hunif

end

end Limit

end LandauDamping
