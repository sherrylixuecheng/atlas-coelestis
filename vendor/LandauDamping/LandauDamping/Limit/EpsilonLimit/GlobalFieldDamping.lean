import LandauDamping.Limit.EpsilonLimit.GlobalInstance
import LandauDamping.Limit.EpsilonLimit.UniformField.Display

/-!
# R11 Part C — `thm:MV`'s field display at the **global** coefficient carrier

`Limit.EpsilonLimitSetup.gevreyFieldDamping_bare_of_uniform` lands the field display at one
horizon's limiting representative, for almost every `t` in that horizon.  `thm:MV` states it on
`(0,∞)`.  This module makes the passage.

## Why this is not just "take `T` large"

The horizon is *inside* the object: an `Limit.EpsilonLimitSetup` carries its own `T`, and its
`limitCoeffRep` is only defined there.  A `Limit.GlobalEquationFamily` is the coherent family of
all integer horizons, and `Limit.GlobalEquationFamily.globalCoeff` is the single coefficient field
that restricts to each of them
(`Limit.GlobalEquationFamily.globalCoeff_eq_limitCoeffRep`).  So the display at every horizon is a
statement about **one** object, and the only work is that "almost every `t ∈ (0,n+1]`, for every
`n`" has to become "almost every `t ∈ (0,∞)`" — a countable union of null sets, which is null.

## Why the family has to be supplied from outside

The regularized bound is a statement about a scale family `S`; the display is a statement about
the carrier `H`.  They are the same statement only if `H` is built from that very `S`.  That is
what `Limit.exists_globalEquationFamily_of_family` is for, and it is the whole content of
`MATH-R10-comparator-carrier-gap`: the pinning `((H.horizon n).S eps).a = (S eps).a` is passed in
here as `hHS` and is what every rewrite below runs on.

## Interval and regime

Every `t > 0` outside one null set; every component `j`; the source's own radius `λ₂` and exponent
`s`; the window `(0, ε₁]` of regularization scales, approached along `ε₁/(n+1)`.

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), field clause.

## Main theorems

* `Limit.GlobalEquationFamily.gevreyFieldDamping_global`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- **`thm:MV`'s Landau-damping display at the global carrier, for almost every `t > 0`.**

Given

* a global coefficient carrier `H` whose horizons are pinned to one scale family `S`
  (`hHW`, `hHT`, `hHS` — exactly the conjuncts
  `Limit.exists_globalEquationFamily_of_family` returns), and
* the `ε`-uniform regularized field bound at that family, on the window `(0, ε₁]` and at every
  positive horizon,

the limiting field of `H` obeys

    ∑_{k ≠ 0} e^{2λ₂⟨k, tk⟩^s}·‖Ê(t,k)_j‖²  ≤  K_F·ε₀²

for almost every `t > 0` and every component `j`, at `Limit.bareFieldCoeff W (H.globalCoeff t)` —
the Fourier side of the very field
`Limit.GlobalEquationFamily.globalClassicalSolution`'s Vlasov equation is written with.

The null set is the union over the integer horizons of that horizon's null set, each of which is
the constructed solution's Volterra identity (`GlobalData13.hvolt`).

Interval and regime: almost every `t ∈ (0,∞)`; every `j`; the scale window `(0, ε₁]` with
`0 < ε₁ ≤ 1`.

Faithfulness: **weaker** — the display holds for almost every `t > 0` where the source states it
at every `t`; the null set is the constructed solution's Volterra identity. (Inherited verbatim
from the fixed-horizon display, and this theorem adds no further narrowing: the horizon
restriction of `Limit.exists_epsilonLimitSetup_fieldDamping_of_classes` is **removed**.) -/
theorem GlobalEquationFamily.gevreyFieldDamping_global {P : LDParameters d}
    (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q) (hqm : q ≤ Nat.floor P.m)
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W}
    (hHW : ∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.W = W)
    (hHT : ∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.T = (n : ℝ) + 1)
    (hHS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    {KF eps0 e1 : ℝ} (he1pos : 0 < e1) (he1one : e1 ≤ 1)
    (hbound : ∀ eps : ℝ, 0 < eps → eps ≤ 1 → eps ≤ e1 → ∀ T : ℝ, 0 < T →
      ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), ∀ j : Fin d,
        ∑' k : {k : LatticeVec d // k ≠ 0},
            ENNReal.ofReal (Real.exp (2 * P.lam2
                * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
              * ‖fieldCoeff eps W ((S eps).a t 0) t k.1 j‖ ^ 2)
          ≤ ENNReal.ofReal (KF * eps0 ^ 2)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ j : Fin d,
      ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (Real.exp (2 * P.lam2
              * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
            * ‖bareFieldCoeff W (H.globalCoeff t) t k.1 j‖ ^ 2)
        ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
  classical
  -- the window sequence `ε_m = ε₁/(m+1)`, the countable approach to `0⁺`
  have hseqpos : ∀ m : ℕ, 0 < e1 / ((m : ℝ) + 1) := by
    intro m
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact div_pos he1pos hm
  have hseqE : ∀ m : ℕ, e1 / ((m : ℝ) + 1) ≤ e1 := fun m => windowSeq_le he1pos m
  have hseq1 : ∀ m : ℕ, e1 / ((m : ℝ) + 1) ≤ 1 := fun m => le_trans (hseqE m) he1one
  -- the horizon-`n` display, almost everywhere on `(0, n+1]`
  have hhor : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Set.Ioc (0 : ℝ) ((n : ℝ) + 1) → ∀ j : Fin d,
      ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (Real.exp (2 * P.lam2
              * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
            * ‖bareFieldCoeff W (H.globalCoeff t) t k.1 j‖ ^ 2)
        ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
    intro n
    have hTn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    -- the regularized bound at every member of the window sequence, on this horizon
    have hall : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) ((n : ℝ) + 1))),
        ∀ (m : ℕ) (j : Fin d),
          ∑' k : {k : LatticeVec d // k ≠ 0},
              ENNReal.ofReal (Real.exp (2 * P.lam2
                  * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
                * ‖fieldCoeff (e1 / ((m : ℝ) + 1)) W
                    ((S (e1 / ((m : ℝ) + 1))).a t 0) t k.1 j‖ ^ 2)
            ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
      rw [MeasureTheory.ae_all_iff]
      intro m
      exact hbound (e1 / ((m : ℝ) + 1)) (hseqpos m) (hseq1 m) (hseqE m) ((n : ℝ) + 1) hTn
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hall
    filter_upwards [hall] with t hta htmem j
    -- the horizon-`n` setup, and the membership the Fatou lemma asks for
    have hmemIcc : t ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T := by
      rw [hHT n]
      exact ⟨htmem.1.le, htmem.2⟩
    have hglob : H.globalCoeff t = (H.horizon n).toEpsilonLimitSetup.limitCoeffRep t :=
      H.globalCoeff_eq_limitCoeffRep hq hqm n htmem.1.le hmemIcc
    have hkey := EpsilonLimitSetup.gevreyFieldDamping_bare_of_uniform
      (H.horizon n).toEpsilonLimitSetup hmemIcc j
      (KF := KF) (eps0 := eps0) (fun m : ℕ => e1 / ((m : ℝ) + 1))
      (tendsto_windowSeq he1pos)
      (Eventually.of_forall fun m => by
        have h := hta htmem m j
        simpa only [hHW n, hHS n (e1 / ((m : ℝ) + 1)) t 0] using h)
    simpa only [hHW n, hglob] using hkey
  -- a countable union of null sets is null
  have hallhor : ∀ᵐ t ∂volume, ∀ n : ℕ,
      t ∈ Set.Ioc (0 : ℝ) ((n : ℝ) + 1) → ∀ j : Fin d,
        ∑' k : {k : LatticeVec d // k ≠ 0},
            ENNReal.ofReal (Real.exp (2 * P.lam2
                * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
              * ‖bareFieldCoeff W (H.globalCoeff t) t k.1 j‖ ^ 2)
          ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
    rw [MeasureTheory.ae_all_iff]
    exact hhor
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hallhor] with t hta htpos
  have hle : t ≤ (Nat.ceil t : ℝ) + 1 := by
    have h := Nat.le_ceil t
    linarith
  exact hta (Nat.ceil t) ⟨htpos, hle⟩

end

end Limit

end LandauDamping
