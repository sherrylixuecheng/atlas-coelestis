import LandauDamping.Limit.EpsilonLimit.FieldDamping
import LandauDamping.Limit.EpsilonLimit.UniformField.Bound
import LandauDamping.Limit.DensityThreshold

/-!
# R10 carrier (b), closed — `thm:MV`'s field display at the `ε → 0` limit's own field

The three pieces are in place:

* `Limit.exists_uniform_fieldCoeff_bound_of_classes` — a scale family `S`, a constant `K_F` and a
  threshold `ε_*`, all fixed **before** the scale, with the field display at every regularized
  `S ε` in the window;
* `Limit.epsilonLimitSetupOf` — that *same* `S` as the scale family of a
  `Limit.EpsilonLimitSetup`, so `Limit.EpsilonLimitSetup.limitFieldCoeff` is the limit of that
  family's own fields;
* `Limit.EpsilonLimitSetup.gevreyFieldDamping_of_uniform` — the Fatou passage.

This module composes them. The result is `cleanLD.tex` `thm:MV`'s field display

    ∑_{k ≠ 0} e^{2λ₂⟨k, tk⟩^s}·‖Ê(t,k)_j‖² ≤ K_F·ε₀²

at the **`ε → 0` limit field** — the same carrier as `Limit.thm_MV_public`'s existence, initial
trace and Vlasov clauses, which is what
`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` carrier (b) asks for.

## Why a sequence, and where the null set goes

The regularized bound holds for *almost every* `t ∈ (0,T]` — the null set is
`GlobalData13.hvolt`'s, i.e. the Volterra identity's, not the estimate's — and that null set moves
with `ε`. Only countably many null sets union to a null set, so the passage is taken along the
sequence `ε_n = ε₁/(n+1)`, which lies in the window and tends to `0` from the right
(`Limit.EpsilonLimitSetup.gevreyFieldDamping_of_uniform` is stated along an arbitrary such
approach for exactly this reason). `MeasureTheory.ae_all_iff` does the union.

## The nonempty regularization window

The corrected sufficient threshold is positive at admissible equilibrium data by
`EquilibriumClass.density_eps1_pos`, including when the defect constant is zero.
The construction derives this witness internally.

## What is still carried

Everything `Limit.exists_uniform_fieldCoeff_bound_of_classes` carries — the three analytic licences
of `DEC-P23-headline-licences` (the two scale-dependent ones at the returned family, inside the
existential), `Limit.InitialClass`, the two data bundles, and every regularized-construction
departure — plus, at the returned family, the `Limit.RegClassResidual` of
`MATH-R8-epsilonlimitsetup-uniform-regclass`.

**`Limit.RegEnergyInput` and the `regProfileRhs` interval-integrability licence are no longer
asked (R11 Part C).**  Both are consequences of the family's own **window-uniform Gevrey
envelope**, which `Limit.exists_uniform_fieldCoeff_bound_of_classes` now exports (it was produced
by the construction and discarded): `Limit.regEnergyInput_of_gevWindowRhs` turns the envelope plus
the class into the energy input, and `Limit.regProfileRhs_intervalIntegrable_of_solution` turns it
into the interval integrability.  This is the same derivation
`Limit.exists_epsilonLimitEquationSetup_of_classes` already performed; the two antecedents were
asked here only because the envelope was not exported along this route.  The antecedent list is now
`Limit.exists_globalEquationFamily_of_residual`'s, which is what lets `thm:MV`'s field clause be
conjoined to the public global headline with **no** antecedent growth.

## Interval and regime

Every `T ≥ 0` for the setup; the display at every `T > 0`, every `ε₀ ∈ (0, ε_*]` with `SmallData`
at the datum, almost every `t ∈ (0,T]` and every component `j`. `Limit.s3Admissible P q₀`,
`(N : ℝ) = q₀ + 1`, `0 < C_W`, `γ_W ≥ 1`, `d < 2⌊m⌋`, `P.a < P.s`, `P.a < (3P.s−1)/2`. **No
hypothesis relating `λ₁` and `λ₂`.**

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), field clause, at the `ε → 0` limit. Register entry
`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap`.

## Main theorems

* `Limit.exists_epsilonLimitSetup_fieldDamping_of_classes` — the `EpsilonLimitEquationSetup` at
  the family of `Limit.exists_uniform_fieldCoeff_bound_of_classes`, with `thm:MV`'s field display
  at its own limiting field.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- `ε₁ ≤ 1`, since `Density.eps1` is a `min` with `1`.

Named in `Limit` rather than in `Density` so that it does not introduce a
`LandauDamping.Limit.Density` namespace, which would shadow `LandauDamping.Density` for every
unqualified `Density.…` reference inside `Limit`. -/
theorem eps1_le_one (P : LDParameters d) (C_R gamma C_W' G0 : ℝ) :
    Density.eps1 P C_R gamma C_W' G0 ≤ 1 := by
  rw [Density.eps1]
  exact min_le_left _ _

/-- **The window sequence `ε_n = ε₁/(n+1)`.**  Positive, inside `(0, ε₁]`, and tending to `0` from
the right — the countable approach the almost-everywhere-in-`t` regularized bound forces. -/
theorem tendsto_windowSeq {e1 : ℝ} (he1 : 0 < e1) :
    Tendsto (fun n : ℕ => e1 / (n + 1)) atTop (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun n => ?_)
  · have h : Tendsto (fun n : ℕ => e1 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (e1 * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul e1
    simpa only [mul_zero, mul_one_div] using h
  · exact Set.mem_Ioi.mpr (by positivity)

theorem windowSeq_le {e1 : ℝ} (he1 : 0 < e1) (n : ℕ) : e1 / (n + 1) ≤ e1 := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  calc e1 / ((n : ℝ) + 1) ≤ e1 / 1 := by
        refine div_le_div_of_nonneg_left he1.le zero_lt_one hn
    _ = e1 := div_one e1

set_option maxHeartbeats 1000000 in
-- The conclusion carries a scale family, an `EpsilonLimitEquationSetup` and an a.e. mode-sum
-- display at once, and the proof's structure instance pushes `EpsilonLimitSetup`'s ten fields
-- plus two more through unification against it; 200000 heartbeats is not enough.
/-- **R10 carrier (b), closed — `thm:MV`'s field display at the `ε → 0` limit field.**

From the admissible classes alone the theorem exhibits a scale family `S`, a constant `K_F ≥ 0` and
a threshold `ε_* > 0` — `K_F` and `ε_*` chosen **before** the scale — such that, once the family's
own `Limit.RegClassResidual` is supplied (**only that one antecedent, since R11 Part C**; see the
module docstring for how the energy input and the interval-integrability licence became theorems
of the exported Gevrey envelope), there is a `Limit.EpsilonLimitEquationSetup` **at that family**
— the same *kind* of
object `Limit.thm_MV_public` produces its classical solution from, though not the same term: that
theorem builds its own from a different family — whose limiting field obeys

    ∑_{k ≠ 0} e^{2λ₂⟨k, tk⟩^s}·‖Ê(t,k)_j‖² ≤ K_F·ε₀²

for every `ε₀ ∈ (0, ε_*]` with `SmallData` at the datum, every horizon `T > 0`, almost every
`t ∈ (0,T]` and every component `j`, at the source's own radius `λ₂` and exponent `s`.

The display is written at `Limit.bareFieldCoeff W (D.limitCoeffRep t)`, which is exactly the `k`-th
Fourier coefficient of `Limit.physicalField W (D.limitCoeffRep t) t` — the electric field that
`Limit.thm_MV_public`'s everywhere Vlasov equation is written with. So this is `thm:MV`'s field
display **at that theorem's own `F`**, not at a different object.

`(D.S ε).a = (S ε).a` at every scale is also part of the conclusion, and it is what makes the
previous sentence true: the field the display bounds is the limit of the **same** family the
regularized bound holds at.

Faithfulness: **weaker** — the conclusion holds for almost every `t ∈ (0,T]` where the source
states every `t`, the null set being the constructed solution's Volterra identity
(`GlobalData13.hvolt`); and it carries `DEC-P23-headline-licences`' three analytic licences and
`MATH-R8-epsilonlimitsetup-uniform-regclass`' residual. `MATH-P15D-regclass-globaldata`'s energy
input is **no longer carried**: it is derived from the returned family's window-uniform Gevrey
envelope. Positivity of the regularization threshold is derived from the equilibrium. -/
theorem exists_epsilonLimitSetup_fieldDamping_of_classes (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    {q0 T C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (hT0 : 0 ≤ T)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0) {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (MD : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ) :
    ∃ (S : ∀ eps : ℝ, RegProfileSolution P eps W) (KF epsStar : ℝ),
      0 ≤ KF ∧ 0 < epsStar
        ∧ (∀ eps : ℝ, (S eps).f0 = f0)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ beta : Fin d → ℕ, (S eps).a 0 beta = f_in beta)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
            ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
                GevBound lwin P.s Gwin
                  (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
        ∧ ∀ M : ℝ,
            (∀ eps : ℝ, 0 < eps → RegClassResidual P eps W q0 T M (S eps)) →
            ∃ D : EpsilonLimitEquationSetup P,
              D.toEpsilonLimitSetup.W = W
                ∧ D.toEpsilonLimitSetup.T = T
                ∧ (∀ eps : ℝ, (D.toEpsilonLimitSetup.S eps).f0 = f0)
                ∧ (∀ eps : ℝ, 0 < eps → ∀ alpha : Fin d → ℕ,
                    (D.toEpsilonLimitSetup.S eps).a 0 alpha = f_in alpha)
                ∧ (∀ (eps t : ℝ) (alpha : Fin d → ℕ),
                    (D.toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
                ∧ ∀ eps0 : ℝ, 0 < eps0 → eps0 ≤ epsStar →
                    SmallDataAt P lam' (fun α => mixedCoeffUncurry (f_in α)) eps0 → 0 < T →
                    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
                      t ∈ Set.Icc (0 : ℝ) T → ∀ j : Fin d,
                        ∑' k : {k : LatticeVec d // k ≠ 0},
                            ENNReal.ofReal (Real.exp (2 * P.lam2
                                * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
                              * ‖bareFieldCoeff W
                                  (D.toEpsilonLimitSetup.limitCoeffRep t) t k.1 j‖ ^ 2)
                          ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
  classical
  have heps1pos := EC.density_eps1_pos hCW.le
  -- `K_F` and `ε_*` come out of the datum quantifier; this sibling re-binds them inside its own
  -- conclusion, where they sit after `f_in` (`DEC-R11-fieldclause-constant-order`)
  obtain ⟨KF, epsStar, hKF0, hStar0, hfam⟩ :=
    exists_uniform_fieldCoeff_bound_of_classes P hq has hathr hq0.q0Admissible.1 hCW hgam W hW
      hWconj EC hf0conj hf0meas
  obtain ⟨S, hSf0, hSinit, hSareg, hSvel, _hSconj, hSgev, _hSbudget, hbound⟩ :=
    hfam _ _ _ _ _ _ _ IC MD GD hinconj hNin
  refine ⟨S, KF, epsStar, hKF0, hStar0, hSf0, hSinit, hSgev, ?_⟩
  intro M hres
  -- the epsilon-limit bundle, at this very family
  have Cfam : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps) := by
    intro eps heps
    have hareg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
        ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)) :=
      fun t _ k => hSareg eps heps t k
    have R := hres eps heps
    exact regClass_of_globalData P heps hq hq0.q0Admissible hN hCW hgam hW hWconj
      (fun t _ => hSvel eps heps t) hareg
      (s3RegX_low_of_regClassResidual P R hareg)
      (s3RegX_mid_of_regClassResidual P hq0 R hareg) R
  -- the pair-level energy input and the right-hand side's interval integrability, both from the
  -- family's own window-uniform Gevrey envelope
  have hener : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (S eps) (S eps') := by
    intro eps eps' heps heps'
    exact regEnergyInput_of_gevWindowRhs (Cfam eps heps) (Cfam eps' heps')
      ((hSf0 eps).trans (hSf0 eps').symm) (hSgev eps heps) (hSgev eps' heps')
  refine ⟨{ toEpsilonLimitSetup :=
              epsilonLimitSetupOf P S Cfam hener hSf0 hSinit hT0
                (le_refl (regRemConst d P q0 M C_W gamma N))
            equil := ?_
            rhs_intervalIntegrable := ?_ },
    rfl, rfl, hSf0, hSinit, fun _ _ _ => rfl, ?_⟩
  · change EquilibriumClass P W C_W ((S 0).f0)
    rw [hSf0 0]
    exact EC
  · intro eps heps t ht alpha halpha k eta
    exact regProfileRhs_intervalIntegrable_of_solution (S eps)
      (hSareg eps heps) (hSgev eps heps) ht.1 halpha k eta
  intro eps0 heps0 hthr hsmall hT
  set e1 : ℝ := Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
    (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 with he1def
  -- the window sequence
  have hseqpos : ∀ n : ℕ, 0 < e1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact div_pos heps1pos hn
  have hseqE : ∀ n : ℕ, e1 / ((n : ℝ) + 1) ≤ e1 := fun n => windowSeq_le heps1pos n
  have hseq1 : ∀ n : ℕ, e1 / ((n : ℝ) + 1) ≤ 1 := by
    intro n
    exact le_trans (hseqE n) (by rw [he1def]; exact eps1_le_one P _ _ _ _)
  -- the regularized bound at every member of the sequence, a.e. in `t`
  have key : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), ∀ j : Fin d,
      ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (Real.exp (2 * P.lam2
              * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
            * ‖fieldCoeff (e1 / ((n : ℝ) + 1)) W ((S (e1 / ((n : ℝ) + 1))).a t 0) t k.1 j‖ ^ 2)
        ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
    intro n
    exact hbound (e1 / ((n : ℝ) + 1)) (hseqpos n) (hseq1 n) (hseqE n)
      eps0 heps0 hthr hsmall T hT
  have key' : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), ∀ (n : ℕ) (j : Fin d),
      ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (Real.exp (2 * P.lam2
              * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
            * ‖fieldCoeff (e1 / ((n : ℝ) + 1)) W ((S (e1 / ((n : ℝ) + 1))).a t 0) t k.1 j‖ ^ 2)
        ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
    rw [MeasureTheory.ae_all_iff]
    exact key
  filter_upwards [key'] with t hall
  intro htmem j
  exact EpsilonLimitSetup.gevreyFieldDamping_bare_of_uniform
    (epsilonLimitSetupOf P S Cfam hener hSf0 hSinit hT0
      (le_refl (regRemConst d P q0 M C_W gamma N)))
    htmem j (fun n : ℕ => e1 / ((n : ℝ) + 1)) (tendsto_windowSeq heps1pos)
    (Eventually.of_forall fun n => hall n j)

end

end Limit

end LandauDamping
