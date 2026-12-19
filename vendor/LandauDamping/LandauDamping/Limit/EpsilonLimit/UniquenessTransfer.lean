import LandauDamping.Limit.CauchyRepair.UniquenessPointwise
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Equation

/-!
# Transferring coefficient-level uniqueness to the classical solution

The handoff document's R9 asks, in its second and third items, for the step that turns a
coefficient-level uniqueness statement into equality of the *physical* solutions: "two classical
solutions have the same coefficient solution", and "upgrade a.e. to everywhere via the classical
representatives' continuity". This file is that step, and only that step.

## What is proved here

Everything the `ε`-limit produces on the physical side — `EpsilonLimitSetup.classicalReconstruction`
and `EpsilonLimitEquationSetup.classicalSolution` — is an **exhibited** function of the single
coefficient field `EpsilonLimitSetup.limitCoeffRep t` (and, for the second, of the equilibrium
`f̂⁰`). So the transfer needs no analysis at all once the coefficient fields are known equal
*pointwise*; the only real content is the upgrade from the `coeffMeasure`-a.e. equality an
`L²`-based uniqueness theorem produces to pointwise equality, and that is
`Limit.eq_of_ae_eq_coeffMeasure_of_continuous_fibre` fed by R8's own continuity witness
`EpsilonLimitSetup.continuous_limitCoeffRep_freq`.

## What is *not* proved here, and must not be read into it

**The converse direction — that a classical solution `F` determines its coefficient field — is not
proved.** `_formalization/r9_scoping.md` calls the two "two views of one already-built bijection
(Fourier inversion)", but this repository exhibits only one leg of that bijection: the synthesis
`profileReconstruction`. There is no landed analysis map back, and no injectivity statement for the
double inversion, so "same `F` implies same coefficients" is an open obligation, recorded as
`MATH-R9-reconstruction-injectivity`.

**No uniqueness of the coefficient field is proved here either.** The hypothesis of every statement
below is that the two coefficient fields already agree a.e.; supplying that for two `ε`-limits with
the same data is the blocked half of R9 (`MATH-R9-order-zero-gronwall`,
`MATH-P15E-nonlinear-graph-identification`).

## Interval and regime

The closed horizon `Set.Icc 0 T` of each setup — the interval on which
`EpsilonLimitSetup.continuous_limitCoeffRep_freq` holds. The two setups need not share a horizon;
each carries its own membership hypothesis at the common time `t`.

## Source

`_formalization/main_theorem_repairs_handoff.md#R9` items 2–3, via
`_formalization/r9_order0_uniqueness.blueprint.md` Stage 3; `IntakeTex/cleanLD.tex`'s classical
solution. Register entries `MATH-MAIN-classical-reconstruction`,
`MATH-R9-reconstruction-injectivity`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## A.e. equality of the limiting representatives is equality -/

/-- **The `α = 0` limiting representatives of two `ε`-limits that agree `coeffMeasure`-a.e. at a
common horizon time agree at every frequency.**

This is the a.e.-to-everywhere upgrade of R9's third item, at the object it is wanted for. Both
fibres are continuous in the velocity frequency
(`EpsilonLimitSetup.continuous_limitCoeffRep_freq`, a uniform limit of continuous functions), the
lattice direction is a counting measure with no nonempty null set, and
`Limit.eq_of_ae_eq_coeffMeasure_of_continuous_fibre` does the rest.

The `unreg_uniqueness`-era reason for stopping at a.e. — "this repository has no continuity witness
for a coefficient family" — is exactly what this discharges.

Faithfulness: exact (helper; no source label). -/
theorem EpsilonLimitSetup.limitCoeffRep_eq_of_ae_eq {P : LDParameters d}
    (D D' : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (ht' : t ∈ Set.Icc (0 : ℝ) D'.T)
    (hae : mixedCoeffUncurry (D.limitCoeffRep t)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (D'.limitCoeffRep t)) :
    D.limitCoeffRep t = D'.limitCoeffRep t := by
  have huncurry : mixedCoeffUncurry (D.limitCoeffRep t)
      = mixedCoeffUncurry (D'.limitCoeffRep t) :=
    eq_of_ae_eq_coeffMeasure_of_continuous_fibre (D.continuous_limitCoeffRep_freq ht)
      (D'.continuous_limitCoeffRep_freq ht') hae
  funext k eta
  exact congrFun huncurry (k, eta)

/-! ## The reconstruction is a function of the coefficient field -/

/-- **Equal `α = 0` representatives give the same reconstructed profile, at every `(x, v)`.**

`EpsilonLimitSetup.classicalReconstruction t` is `profileReconstruction (D.limitCoeffRep t)` by
definition (`EpsilonLimitSetup.classicalReconstruction_def`), an exhibited map from the coefficient
field, so this is a congruence and not an estimate. It is stated because it is the half of R9's
second item that this repository can actually supply — see the module docstring for the converse.

Faithfulness: exact (helper; no source label). -/
theorem EpsilonLimitSetup.classicalReconstruction_eq_of_limitCoeffRep_eq {P : LDParameters d}
    (D D' : EpsilonLimitSetup P) {t : ℝ} (h : D.limitCoeffRep t = D'.limitCoeffRep t)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    D.classicalReconstruction t x v = D'.classicalReconstruction t x v := by
  rw [EpsilonLimitSetup.classicalReconstruction_def, EpsilonLimitSetup.classicalReconstruction_def,
    h]

/-- **R9 items 2–3 composed, at the reconstructed profile.** Two `ε`-limits whose `α = 0`
representatives agree `coeffMeasure`-a.e. at a common horizon time have the *same* reconstructed
profile at every `(x, v)`.

Faithfulness: exact (helper; no source label). -/
theorem EpsilonLimitSetup.classicalReconstruction_eq_of_ae_eq {P : LDParameters d}
    (D D' : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (ht' : t ∈ Set.Icc (0 : ℝ) D'.T)
    (hae : mixedCoeffUncurry (D.limitCoeffRep t)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (D'.limitCoeffRep t))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    D.classicalReconstruction t x v = D'.classicalReconstruction t x v :=
  EpsilonLimitSetup.classicalReconstruction_eq_of_limitCoeffRep_eq D D'
    (D.limitCoeffRep_eq_of_ae_eq D' ht ht' hae) x v

/-! ## The classical solution `F` -/

/-- **The classical solution is determined by the equilibrium and the `α = 0` representative.**

`EpsilonLimitEquationSetup.classicalSolution` is `(2π)^{d/2}` times the sum of the equilibrium's own
double inversion and the free-transport pullback of `profileReconstruction (limitCoeffRep t)`, so
equality of `f̂⁰` and of the representative gives equality of `F` at every `(x, v)` — the exact
sense in which "two classical solutions with the same coefficient solution are the same solution"
holds in this development.

Faithfulness: exact (helper; no source label). -/
theorem EpsilonLimitEquationSetup.classicalSolution_eq_of_limitCoeffRep_eq {P : LDParameters d}
    (D D' : EpsilonLimitEquationSetup P) {t : ℝ}
    (hf0 : D.toEpsilonLimitSetup.f0 = D'.toEpsilonLimitSetup.f0)
    (h : D.toEpsilonLimitSetup.limitCoeffRep t = D'.toEpsilonLimitSetup.limitCoeffRep t)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    D.classicalSolution t x v = D'.classicalSolution t x v := by
  rw [EpsilonLimitEquationSetup.classicalSolution, EpsilonLimitEquationSetup.classicalSolution,
    hf0, h]

/-- **R9 items 2–3 composed, at `cleanLD.tex`'s `F`.** Two `ε`-limits with the same equilibrium
whose `α = 0` representatives agree `coeffMeasure`-a.e. at a common horizon time have the same
classical solution at every `(x, v)`.

This is the transfer R9 exists to provide: *given* coefficient-level uniqueness, physical-space
uniqueness follows with no further analysis. Supplying the hypothesis `hae` for two solutions of
the limiting equation is the separate, still-open half (see the module docstring).

Faithfulness: exact (helper; no source label). -/
theorem EpsilonLimitEquationSetup.classicalSolution_eq_of_ae_eq {P : LDParameters d}
    (D D' : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T)
    (ht' : t ∈ Set.Icc (0 : ℝ) D'.toEpsilonLimitSetup.T)
    (hf0 : D.toEpsilonLimitSetup.f0 = D'.toEpsilonLimitSetup.f0)
    (hae : mixedCoeffUncurry (D.toEpsilonLimitSetup.limitCoeffRep t)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (D'.toEpsilonLimitSetup.limitCoeffRep t))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    D.classicalSolution t x v = D'.classicalSolution t x v :=
  EpsilonLimitEquationSetup.classicalSolution_eq_of_limitCoeffRep_eq D D' hf0
    (D.toEpsilonLimitSetup.limitCoeffRep_eq_of_ae_eq D'.toEpsilonLimitSetup ht ht' hae) x v

end

end Limit

end LandauDamping
