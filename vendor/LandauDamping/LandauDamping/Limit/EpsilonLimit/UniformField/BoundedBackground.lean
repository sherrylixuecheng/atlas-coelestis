import LandauDamping.Limit.EpsilonLimit.UniformField.Bound
import LandauDamping.Limit.EquilibriumBridge.ConstructionConstant
import LandauDamping.Limit.EquilibriumBridge.ThresholdMonotonicity

/-!
# Bounded-background ε-uniform field supplier

`Limit.ptwise_density_and_field_bound_uniform_of_classes` proves the field display with a constant
chosen before the scale, but at a solution it exhibits itself.
`Limit.exists_regProfileFamily_globalData_of_classes` produces one family that both carries the
bundle at every window scale *and* is admissible as the `S` field of a `Limit.EpsilonLimitSetup`.
Composing them gives the statement the `ε → 0` passage consumes: an ε-uniform bound on the
regularized **field coefficients of that family**.

## From a "field-mode modulus" to the field itself

`Limit.exists_fieldPtSq_bound_of_globalData` bounds any nonnegative `E` dominated by
`|k|·|Ŵ(k)|·|ρ̂(t,k)|`. The regularized field coefficient is
`Ê_ε(t,k)_j = −i k_j Ŵ(k) ρ̂_ε(t,k)` (`FieldTrace.fieldCoeff`), so

    ‖Ê_ε(t,k)_j‖ = |k_j|·|Ŵ(k)|·|ρ̂_ε(t,k)| ≤ |k|·|Ŵ(k)|·|ρ̂_ε(t,k)| ,

by `CylinderFourier.abs_intCast_le_latticeNorm`. That single inequality is the whole of the
specialization; the bundle's own pinnings (`G.data13.W = Ŵ`, `G.data13.rho` the family's regularized
density trace) are what make `ρ̂` in the estimate and `ρ̂` in the field the same function.

## Interval and regime

Every `ε ∈ (0,1]` below `Density.eps1` at the given equilibrium; every `ε₀ ∈ (0, ε_*]` at
`Limit.epsStarAt` with `SmallData` at the datum; every horizon `T > 0`; almost every `t ∈ (0,T]`
(the null set is `GlobalData13.hvolt`'s, not the estimate's) and every component `j`. `K_F` and
`ε_*` are chosen **before** `ε`.

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), field clause. Register entry
`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap`.

## Main theorems

* `Limit.exists_uniform_fieldCoeff_bound_of_classes`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Canonical constants at numeric bounds

These choices expose the two existential constants used below without mentioning a kernel,
equilibrium, datum, or solution.  They let a source-facing wrapper choose constants before those
objects while reusing the existing estimates verbatim. -/

/-- A canonical global-closure constant at fixed numeric parameters. -/
noncomputable def boundedBackgroundClosureConst (P : LDParameters d)
    {C_R gamma C_W C_W' : ℝ}
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2) (hg : 0 < gamma)
    (hCR0 : 0 ≤ C_R) (hCW : 0 < C_W) : ℝ :=
  Classical.choose (global_bound_uniform (P := P) (C_W' := C_W') hq has hathr hg hCR0 hCW)

/-- The canonical closure constant has the full uniform closure specification. -/
theorem boundedBackgroundClosureConst_spec (P : LDParameters d)
    {C_R gamma C_W C_W' : ℝ}
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2) (hg : 0 < gamma)
    (hCR0 : 0 ≤ C_R) (hCW : 0 < C_W) :
    0 ≤ boundedBackgroundClosureConst (C_W' := C_W') P hq has hathr hg hCR0 hCW ∧
      ∀ {Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ}
        (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2),
        0 ≤ Cb1 → 0 ≤ Cb2 →
        ∀ {mu : ℝ}, lam P 0 ≤ mu → GD.data13.lamin ≤ mu → mu ≤ P.lam1 →
        ∀ eps0 : ℝ, 0 < eps0 →
        eps0 ≤ epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W
          (boundedBackgroundClosureConst (C_W' := C_W') P hq has hathr hg hCR0 hCW) →
        SmallDataAt P mu GD.fincoeff eps0 → ∀ T : ℝ, 0 ≤ T →
          Rho_eps P GD.rhohat T ≤ 2 * Density.KRho d P C_R gamma * eps0 ∧
          Ener_eps P GD.fcoeff T ≤ 2 * KEnerAt d P Cstar Cb1 C_R gamma * eps0 ∧
          Diss_eps P GD.fcoeff T ≤
            Cdiss Cstar Csharp Cb1 Cb2 (Density.KRho d P C_R gamma)
              (KEnerAt d P Cstar Cb1 C_R gamma)
              (epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W
                (boundedBackgroundClosureConst (C_W' := C_W') P hq has hathr hg hCR0 hCW)) * eps0 :=
  Classical.choose_spec
    (global_bound_uniform (P := P) (C_W' := C_W') hq has hathr hg hCR0 hCW)

/-- A canonical field-square constant at fixed numeric energy and density caps. -/
noncomputable def boundedBackgroundFieldConst (P : LDParameters d) (C_R gamma : ℝ)
    {C_W C_W' G0 Brho Enr : ℝ} (hd : 0 < d) (hq : d < 2 * Nat.floor P.m)
    (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2) (hg : 0 < gamma)
    (hCW : 0 < C_W) (hCW' : 0 ≤ C_W') (hG0 : 0 ≤ G0)
    (hBrho : 0 ≤ Brho) (hEnr : 0 ≤ Enr) : ℝ :=
  Classical.choose (exists_fieldPtSq_bound_of_globalData P C_R gamma hd hq has hathr hg hCW
    hCW' hG0 hBrho hEnr)

/-- The canonical field constant is nonnegative. -/
theorem boundedBackgroundFieldConst_nonneg (P : LDParameters d) (C_R gamma : ℝ)
    {C_W C_W' G0 Brho Enr : ℝ} (hd : 0 < d) (hq : d < 2 * Nat.floor P.m)
    (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2) (hg : 0 < gamma)
    (hCW : 0 < C_W) (hCW' : 0 ≤ C_W') (hG0 : 0 ≤ G0)
    (hBrho : 0 ≤ Brho) (hEnr : 0 ≤ Enr) :
    0 ≤ boundedBackgroundFieldConst P C_R gamma hd hq has hathr hg hCW hCW' hG0 hBrho hEnr :=
  (Classical.choose_spec (exists_fieldPtSq_bound_of_globalData P C_R gamma hd hq has hathr hg
    hCW hCW' hG0 hBrho hEnr)).1

/-- The canonical field constant has the full uniform field-square specification. -/
theorem boundedBackgroundFieldConst_spec (P : LDParameters d) (C_R gamma : ℝ)
    {C_W C_W' G0 Brho Enr : ℝ} (hd : 0 < d) (hq : d < 2 * Nat.floor P.m)
    (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2) (hg : 0 < gamma)
    (hCW : 0 < C_W) (hCW' : 0 ≤ C_W') (hG0 : 0 ≤ G0)
    (hBrho : 0 ≤ Brho) (hEnr : 0 ≤ Enr) :
    ∀ {Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ}
      (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2),
      GD.data13.eps ≤ 1 → GD.data13.G0 = G0 → ∀ mu : ℝ,
      GD.data13.lamin ≤ mu → mu ≤ P.lam1 → ∀ eps0 T : ℝ, 0 ≤ eps0 → 0 < T →
      SmallDataAt P mu GD.fincoeff eps0 → Rho_eps P GD.rhohat T ≤ Brho * eps0 →
      Ener_eps P GD.fcoeff T ≤ Enr →
      ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
        ∀ E : LatticeVec d → ℝ, (∀ k, 0 ≤ E k) →
          (∀ k, k ≠ 0 → E k ≤ latticeNorm k * ‖GD.data13.W k‖ * ‖GD.rhohat t k‖) →
          ∑' k : {k : LatticeVec d // k ≠ 0},
              ENNReal.ofReal (Real.exp (2 * P.lam2
                * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s) * E k.1 ^ 2)
            ≤ ENNReal.ofReal
              (boundedBackgroundFieldConst P C_R gamma hd hq has hathr hg hCW hCW' hG0
                hBrho hEnr * eps0 ^ 2) :=
  (Classical.choose_spec (exists_fieldPtSq_bound_of_globalData P C_R gamma hd hq has hathr hg
    hCW hCW' hG0 hBrho hEnr)).2

/-- The bounded-background threshold, expressed only through numeric equilibrium bounds. -/
noncomputable def boundedBackgroundThreshold (P : LDParameters d)
    (C_W C_f0 equilibriumLam0 gamma ThetaCap : ℝ)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2)
    (hgamma : 0 < Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0)
    (hCR : 0 ≤ Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (hCW : 0 < C_W) : ℝ :=
  epsStarAt d P
    (Background.Cstar P.sigma C_W d (Nat.floor P.m) ThetaCap)
    (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
    (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0) C_W
    (boundedBackgroundClosureConst (C_W' := C_W) P hq has hathr hgamma hCR hCW)

/-- The numeric density cap used to pin the bounded-background field constant. -/
noncomputable def boundedBackgroundRhoCap (d : ℕ) (P : LDParameters d)
    (C_W C_f0 equilibriumLam0 : ℝ) : ℝ :=
  2 * Density.KRho d P (Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0)

theorem boundedBackgroundRhoCap_nonneg (d : ℕ) (P : LDParameters d)
    (C_W C_f0 equilibriumLam0 : ℝ) :
    0 ≤ boundedBackgroundRhoCap d P C_W C_f0 equilibriumLam0 := by
  unfold boundedBackgroundRhoCap
  have h := Density.one_le_KRho d P
    (Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0)
  linarith

theorem boundedBackgroundThreshold_pos (P : LDParameters d)
    (C_W C_f0 equilibriumLam0 gamma ThetaCap : ℝ)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2)
    (hgamma : 0 < Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0)
    (hCR : 0 ≤ Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (hCW : 0 < C_W) (hTheta : 0 ≤ ThetaCap) :
    0 < boundedBackgroundThreshold P C_W C_f0 equilibriumLam0 gamma ThetaCap
      hq has hathr hgamma hCR hCW := by
  unfold boundedBackgroundThreshold
  apply epsStarAt_pos d P hq has
  · exact Background.Cstar_nonneg hCW.le hTheta
  · exact CsharpQ_pos P hCW
  · exact CflatQ_pos P hCW
  · exact CTreg_pos d (Nat.floor P.m) P hq
  · exact Cb1Of_nonneg P
  · exact Cb2Of_pos P
  · exact hCR
  · exact hgamma
  · exact hCW
  · exact (boundedBackgroundClosureConst_spec (C_W' := C_W)
      P hq has hathr hgamma hCR hCW).1

/-- The numeric energy cap used to pin the bounded-background field constant. -/
noncomputable def boundedBackgroundEnergyCap (d : ℕ) (P : LDParameters d)
    (C_W C_f0 equilibriumLam0 gamma ThetaCap : ℝ)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2)
    (hgamma : 0 < Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0)
    (hCR : 0 ≤ Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (hCW : 0 < C_W) : ℝ :=
  2 * KEnerAt d P (Background.Cstar P.sigma C_W d (Nat.floor P.m) ThetaCap)
      (Cb1Of P) (Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
      (Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0) *
    boundedBackgroundThreshold P C_W C_f0 equilibriumLam0 gamma ThetaCap
      hq has hathr hgamma hCR hCW

theorem boundedBackgroundEnergyCap_nonneg (d : ℕ) (P : LDParameters d)
    (C_W C_f0 equilibriumLam0 gamma ThetaCap : ℝ)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2)
    (hgamma : 0 < Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0)
    (hCR : 0 ≤ Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (hCW : 0 < C_W) (hTheta : 0 ≤ ThetaCap) :
    0 ≤ boundedBackgroundEnergyCap d P C_W C_f0 equilibriumLam0 gamma ThetaCap
      hq has hathr hgamma hCR hCW := by
  unfold boundedBackgroundEnergyCap
  have hKE : 0 ≤ KEnerAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m) ThetaCap) (Cb1Of P)
      (Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
      (Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0) :=
    (one_le_KEnerAt d P _ _
      (Background.Cstar_nonneg hCW.le hTheta) (Cb1Of_nonneg P)).trans' zero_le_one
  exact mul_nonneg
    (mul_nonneg (by norm_num) hKE)
    (boundedBackgroundThreshold_pos P C_W C_f0 equilibriumLam0 gamma ThetaCap
      hq has hathr hgamma hCR hCW hTheta).le

/-- The field constant pinned entirely by the numeric equilibrium cap. -/
noncomputable def boundedBackgroundPinnedField (P : LDParameters d)
    (C_W C_f0 equilibriumLam0 G0 gamma ThetaCap : ℝ)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2)
    (hgamma : 0 < Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0)
    (hCR : 0 ≤ Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (hCW : 0 < C_W) (hG0 : 0 ≤ G0)
    (hRho : 0 ≤ boundedBackgroundRhoCap d P C_W C_f0 equilibriumLam0)
    (hEner : 0 ≤ boundedBackgroundEnergyCap d P C_W C_f0 equilibriumLam0 gamma ThetaCap
      hq has hathr hgamma hCR hCW) : ℝ :=
  boundedBackgroundFieldConst P
    (Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0)
    P.hd hq has hathr hgamma hCW hCW.le hG0 hRho hEner

/-- The fully pinned field constant, with its cap nonnegativity proofs discharged canonically. -/
noncomputable def boundedBackgroundPinnedFieldDefault (P : LDParameters d)
    (C_W C_f0 equilibriumLam0 G0 gamma ThetaCap : ℝ)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2)
    (hgamma : 0 < Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0)
    (hCR : 0 ≤ Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (hCW : 0 < C_W) (hG0 : 0 ≤ G0) (hTheta : 0 ≤ ThetaCap) : ℝ :=
  boundedBackgroundPinnedField P C_W C_f0 equilibriumLam0 G0 gamma ThetaCap
    hq has hathr hgamma hCR hCW hG0
    (boundedBackgroundRhoCap_nonneg d P C_W C_f0 equilibriumLam0)
    (boundedBackgroundEnergyCap_nonneg d P C_W C_f0 equilibriumLam0 gamma ThetaCap
      hq has hathr hgamma hCR hCW hTheta)

/-- **R10 carrier (b) — the ε-uniform field bound at the ε-limit layer's own family.**

One constant `K_F` and one threshold `ε_*`, **both chosen before the initial datum**, and then, at
every datum admissible over this equilibrium, one family `S` such that at every `ε ∈ (0,1]` below
`Density.eps1` (with that scale's two analytic licences), every `ε₀ ∈ (0,ε_*]` with `SmallData`,
every horizon `T > 0`, almost every `t ∈ (0,T]` and every component `j`,

    ∑_{k ≠ 0} e^{2λ₂⟨k, tk⟩^s}·‖Ê_ε(t,k)_j‖² ≤ K_F·ε₀² .

The family also satisfies the five clauses `Limit.epsilonLimitSetupOf` consumes, so the *same* `S`
can be the scale family of a `Limit.EpsilonLimitSetup` — which is what
`Limit/EpsilonLimit/UniformField/Display.lean` does with it.

## Why `K_F` and `ε_*` sit outside the datum quantifier

`cleanLD.tex`'s `thm:MV` says the constants depend "only on the preceding fixed parameters and on
the displayed analytic bounds for `f^0`", and `AGENTS.md`'s non-negotiable *constants
uniform-by-type* rule says the same thing syntactically: `∃ C, ∀ x, …`, never `∀ x, ∃ C`. The
earlier shape of this theorem bound `K_F` and `ε_*` **after** `f_in`, which left open — as a matter
of what the statement says, not of what the proof does — that they might grow with the datum, and a
datum-dependent `K_F` makes the field display vacuous per datum. They do not: `ε_*` is
`Limit.epsStarAt` at the equilibrium's own constants and `K_F` is
`Limit.exists_fieldPtSq_bound_of_globalData`'s, and neither call sees `f_in`. The binder order below
now records that.

Faithfulness: **weaker** — inherits every disclosure of
`Limit.exists_regProfileFamily_globalData_of_classes` and of
`Limit.exists_fieldPtSq_bound_of_globalData`, in particular the three analytic licences of
`DEC-P23-headline-licences` and the almost-every-`t` conclusion where the source states every `t`
(the null set is the constructed solution's Volterra identity, `GlobalData13.hvolt`). -/
theorem exists_uniform_fieldCoeff_bound_of_classes_bounded_background_pinned (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    {q0 C_W gamma : ℝ}
    (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0)
    (hf0conj : conjRefl (f0 0) = f0 0)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ)
    (ThetaCap : ℝ) (hTheta : bgThetaZero P f0 ≤ ThetaCap) :
    ∃ KF epsStar : ℝ,
      KF = boundedBackgroundPinnedFieldDefault P C_W EC.C_f0 EC.lam0 EC.G0 gamma ThetaCap
        hq has hathr (Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hstar)
        (Volterra.Resolvent.kappa0_nonneg hCW.le EC.hC_f0 EC.hlam0) hCW EC.G0_nonneg
        ((bgThetaZero_nonneg P f0).trans hTheta) ∧
      epsStar = boundedBackgroundThreshold P C_W EC.C_f0 EC.lam0 gamma ThetaCap
        hq has hathr (Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hstar)
        (Volterra.Resolvent.kappa0_nonneg hCW.le EC.hC_f0 EC.hlam0) hCW ∧
      0 ≤ KF ∧ 0 < epsStar ∧
      ∀ (Nin Gf0 Gin lam' : ℝ) (Sf0 Sin : ℕ → ℝ)
        (f_in : (Fin d → ℕ) → MixedCoeffField d d),
        InitialClassAt P lam' f_in →
        MomentData d q0 Sf0 Sin f0 f_in →
        GevData d P Gf0 Gin f0 f_in →
        conjRefl (f_in 0) = f_in 0 →
        mixedL2Norm (f_in 0) ≤ Nin →
      ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
        (∀ eps : ℝ, (S eps).f0 = f0)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ beta : Fin d → ℕ, (S eps).a 0 beta = f_in beta)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
            (eta : EuclideanSpace ℝ (Fin d)),
              (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
            ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
                GevBound lwin P.s Gwin
                  (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
        ∧ (∀ eps : ℝ, 0 < eps → eps ≤ 1 →
            eps ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
              (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
            (∀ k : LatticeVec d,
                Measurable fun t => FieldTrace.densityTrace eps ((S eps).a t 0) t k)
              ∧ (∀ T : ℝ, 0 ≤ T →
                  (∫⁻ t in Set.Ioc (0 : ℝ) T,
                    rhoIntegrand P
                      (fun t k => FieldTrace.densityTrace eps ((S eps).a t 0) t k) t) ≠ ⊤)
              ∧ ∀ eps0 : ℝ, 0 < eps0 → eps0 ≤ epsStar →
                  SmallDataAt P lam' (fun α => mixedCoeffUncurry (f_in α)) eps0 →
                  ∀ T : ℝ, 0 ≤ T →
                    Rho_eps P (fun t k => FieldTrace.densityTrace eps ((S eps).a t 0) t k) T
                        ≤ 2 * Density.KRho d P
                            (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0
                      ∧ Ener_eps P (fun t α => mixedCoeffUncurry ((S eps).a t α)) T
                        ≤ 2 * KEnerAt d P
                            (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                            (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0)
        ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
            eps ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
              (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
            ∀ eps0 : ℝ, 0 < eps0 → eps0 ≤ epsStar →
              SmallDataAt P lam' (fun α => mixedCoeffUncurry (f_in α)) eps0 →
              ∀ T : ℝ, 0 < T →
                ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), ∀ j : Fin d,
                  ∑' k : {k : LatticeVec d // k ≠ 0},
                      ENNReal.ofReal (Real.exp (2 * P.lam2
                          * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
                        * ‖fieldCoeff eps W ((S eps).a t 0) t k.1 j‖ ^ 2)
                    ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
  classical
  have hg : 0 < Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0 :=
    Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hstar
  have hCR0 : 0 ≤ Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0 :=
    Volterra.Resolvent.kappa0_nonneg hCW.le EC.hC_f0 EC.hlam0
  -- the reaction constant, canonically pinned at the numeric bounds
  let C_HL := boundedBackgroundClosureConst (C_W' := C_W) P hq has hathr hg hCR0 hCW
  have hclosure := boundedBackgroundClosureConst_spec (C_W' := C_W)
    P hq has hathr hg hCR0 hCW
  have hC0 : 0 ≤ C_HL := hclosure.1
  let CstarActual := Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0)
  let CstarCap := Background.Cstar P.sigma C_W d (Nat.floor P.m) ThetaCap
  have hThetaCap : 0 ≤ ThetaCap := (bgThetaZero_nonneg P f0).trans hTheta
  have hCstarActual0 : 0 ≤ CstarActual :=
    Background.Cstar_nonneg hCW.le (bgThetaZero_nonneg P f0)
  have hCstarCap0 : 0 ≤ CstarCap := Background.Cstar_nonneg hCW.le hThetaCap
  have hCstarle : CstarActual ≤ CstarCap := by
    exact Cstar_mono_Theta0 hCW.le hTheta
  have heps0pos : 0 < epsStarAt d P
      CstarCap
      (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
      (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL :=
    epsStarAt_pos d P hq has
      hCstarCap0
      (CsharpQ_pos P hCW) (CflatQ_pos P hCW) (CTreg_pos d (Nat.floor P.m) P hq)
      (Cb1Of_nonneg P) (Cb2Of_pos P) hCR0 hg hCW hC0
  have hepsStar_le : epsStarAt d P CstarCap
      (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
      (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL ≤
      epsStarAt d P CstarActual
      (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
      (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL := by
    exact epsStarAt_antitone_Cstar d P hCstarActual0 hCstarCap0 hCstarle
      (Cb1Of_nonneg P) (CflatQ_pos P hCW) (CTreg_pos d (Nat.floor P.m) P hq)
      hq has hCR0 hg hCW hC0
  set Brho : ℝ := 2 * Density.KRho d P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
    (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) with hBrhoDef
  set Enr : ℝ := 2 * KEnerAt d P
      CstarCap
      (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
    * epsStarAt d P
      CstarCap
      (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
      (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL with hEnrDef
  have hKR1 : (1 : ℝ) ≤ Density.KRho d P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) :=
    Density.one_le_KRho d P _ _
  have hKE1 : (1 : ℝ) ≤ KEnerAt d P
      CstarCap
      (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) :=
    one_le_KEnerAt d P _ _ hCstarCap0
      (Cb1Of_nonneg P)
  have hBrho0 : (0 : ℝ) ≤ Brho := by rw [hBrhoDef]; linarith
  have hEnr0 : (0 : ℝ) ≤ Enr := by
    rw [hEnrDef]
    have h2 : (0 : ℝ) ≤ 2 * KEnerAt d P
        CstarCap
        (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) := by linarith
    exact mul_nonneg h2 heps0pos.le
  -- the field constant, canonically pinned before the bundle and scale
  let KF := boundedBackgroundFieldConst P
    (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
    (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
    P.hd hq has hathr hg hCW hCW.le EC.G0_nonneg hBrho0 hEnr0
  have hKF0 : 0 ≤ KF := boundedBackgroundFieldConst_nonneg P
    (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
    (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
    P.hd hq has hathr hg hCW hCW.le EC.G0_nonneg hBrho0 hEnr0
  -- `K_F` and `ε_*` are now fixed; only from here on does the datum enter
  refine ⟨KF, _, ?_, ?_, hKF0, heps0pos, ?_⟩
  · rfl
  · rfl
  intro Nin Gf0 Gin lam' Sf0 Sin f_in IC MD GD hinconj hNin
  -- the family, with its bundle at every window scale
  obtain ⟨S, hSf0, hSinit, hSareg, hSvel, hSconj, _hSeqnR, hSgev, hSbundle⟩ :=
    exists_regProfileFamily_globalData_of_classes P hq hd hCW hgam W hW hWconj EC IC MD GD
      hf0conj hinconj hNin hf0meas
  refine ⟨S, hSf0, hSinit, hSareg, hSvel, hSconj, hSgev, ?_, ?_⟩
  · -- the ε-uniform density and energy budgets at this very family, in `(S eps).a` form
    intro eps heps he1 heL
    obtain ⟨G, hEps, hWeq, hG0eq, hFin, hA, hLam, hfc, hRho⟩ :=
      hSbundle eps heps he1 heL
    have hrhofun : G.rhohat
        = fun (t : ℝ) (k : LatticeVec d) =>
            FieldTrace.densityTrace eps ((S eps).a t 0) t k := by
      funext t k; exact hRho t k
    have hrhofun13 : G.data13.rho
        = fun (t : ℝ) (k : LatticeVec d) =>
            FieldTrace.densityTrace eps ((S eps).a t 0) t k := by
      funext t k; exact hRho t k
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have hfun : (fun t : ℝ => G.data13.rho t k)
          = fun t : ℝ => FieldTrace.densityTrace eps ((S eps).a t 0) t k := by
        funext t; exact hRho t k
      rw [← hfun]
      exact G.data13.hrhomeas k
    · intro T hT
      rw [← hrhofun13]
      exact G.data13.hfinRho T hT
    intro eps0 heps0 hthr hsmall T hT
    have hfincoeff : G.fincoeff = fun α => mixedCoeffUncurry (f_in α) :=
      congrArg (fun fin : (Fin d → ℕ) → MixedCoeffField d d =>
        fun α : Fin d → ℕ => mixedCoeffUncurry (fin α)) hFin
    have hsmall' : SmallDataAt P lam' G.fincoeff eps0 := by rw [hfincoeff]; exact hsmall
    have hthrActual := hthr.trans hepsStar_le
    obtain ⟨hRhoB, hEnerB, _hDissB⟩ :=
      hclosure.2 G (Cb1Of_nonneg P) (Cb2Of_nonneg P) IC.hlamlo hLam.le IC.hlamhi
        eps0 heps0 hthrActual hsmall' T hT
    refine ⟨?_, ?_⟩
    · rw [← hrhofun]; exact hRhoB
    · rw [← hfc]; exact hEnerB
  intro eps heps he1 heL eps0 heps0 hthr hsmall T hT
  obtain ⟨G, hEps, hWeq, hG0eq, hFin, hA, hLam, _hfc, hRho⟩ :=
    hSbundle eps heps he1 heL
  have heps1G : G.data13.eps ≤ 1 := by rw [hEps]; exact he1
  have hfincoeff : G.fincoeff = fun α => mixedCoeffUncurry (f_in α) :=
    congrArg (fun fin : (Fin d → ℕ) → MixedCoeffField d d =>
      fun α : Fin d → ℕ => mixedCoeffUncurry (fin α)) hFin
  have hsmall' : SmallDataAt P lam' G.fincoeff eps0 := by rw [hfincoeff]; exact hsmall
  have hthrActual := hthr.trans hepsStar_le
  obtain ⟨hRhoB, hEnerB, _hDissB⟩ :=
    hclosure.2 G (Cb1Of_nonneg P) (Cb2Of_nonneg P) IC.hlamlo hLam.le IC.hlamhi
      eps0 heps0 hthrActual hsmall' T hT.le
  have hRho' : Rho_eps P G.rhohat T ≤ Brho * eps0 := by rw [hBrhoDef]; exact hRhoB
  have hEner' : Ener_eps P G.fcoeff T ≤ Enr := by
    have hKEle : KEnerAt d P CstarActual (Cb1Of P)
        (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) ≤
        KEnerAt d P CstarCap (Cb1Of P)
        (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) :=
      KEnerAt_le_of_Cstar_le d P _ _ _ (Cb1Of_nonneg P) hCstarle
    have h2 : (0 : ℝ) ≤ 2 * KEnerAt d P
        CstarCap
        (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) := by linarith
    calc
      Ener_eps P G.fcoeff T ≤
          2 * KEnerAt d P CstarActual (Cb1Of P)
            (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0 := hEnerB
      _ ≤ 2 * KEnerAt d P CstarCap (Cb1Of P)
            (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKEle (by norm_num)) heps0.le
      _ ≤ 2 * KEnerAt d P CstarCap (Cb1Of P)
            (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) *
          epsStarAt d P CstarCap (CsharpQ P C_W gamma) (CflatQ P C_W gamma)
            (CTreg d ⌊P.m⌋₊ P) (Cb1Of P) (Cb2Of P)
            (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL :=
        mul_le_mul_of_nonneg_left hthr h2
      _ = Enr := hEnrDef.symm
  have hWG : ∀ k : LatticeVec d, G.data13.W k = W k := fun k => congrFun hWeq k
  filter_upwards [(boundedBackgroundFieldConst_spec P
    (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
    (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
    P.hd hq has hathr hg hCW hCW.le EC.G0_nonneg hBrho0 hEnr0) G
    heps1G hG0eq lam' hLam.le IC.hlamhi eps0 T heps0.le hT
    hsmall' hRho' hEner'] with t hfield
  intro j
  refine hfield (fun k => ‖fieldCoeff eps W ((S eps).a t 0) t k j‖)
    (fun _ => norm_nonneg _) ?_
  intro k hk
  change ‖fieldCoeff eps W ((S eps).a t 0) t k j‖
    ≤ latticeNorm k * ‖G.data13.W k‖ * ‖G.rhohat t k‖
  rw [norm_fieldCoeff_eq, hWG k]
  have hrhoG : G.rhohat t k = FieldTrace.densityTrace eps ((S eps).a t 0) t k := hRho t k
  rw [hrhoG]
  have habs : |((k j : ℤ) : ℝ)| ≤ latticeNorm k := abs_intCast_le_latticeNorm k j
  have hWk : (0 : ℝ) ≤ ‖W k‖ := norm_nonneg _
  have hrk : (0 : ℝ) ≤ ‖FieldTrace.densityTrace eps ((S eps).a t 0) t k‖ := norm_nonneg _
  have habs0 : (0 : ℝ) ≤ |((k j : ℤ) : ℝ)| := abs_nonneg _
  nlinarith [mul_nonneg hWk hrk, mul_le_mul_of_nonneg_right habs (mul_nonneg hWk hrk)]


/-- Compatibility wrapper retaining the original existential interface. -/
theorem exists_uniform_fieldCoeff_bound_of_classes_bounded_background (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    {q0 C_W gamma : ℝ}
    (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0)
    (hf0conj : conjRefl (f0 0) = f0 0)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ)
    (ThetaCap : ℝ) (hTheta : bgThetaZero P f0 ≤ ThetaCap) :
    ∃ KF epsStar : ℝ,
      0 ≤ KF ∧ 0 < epsStar ∧
      ∀ (Nin Gf0 Gin lam' : ℝ) (Sf0 Sin : ℕ → ℝ)
        (f_in : (Fin d → ℕ) → MixedCoeffField d d),
        InitialClassAt P lam' f_in →
        MomentData d q0 Sf0 Sin f0 f_in →
        GevData d P Gf0 Gin f0 f_in →
        conjRefl (f_in 0) = f_in 0 →
        mixedL2Norm (f_in 0) ≤ Nin →
      ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
        (∀ eps : ℝ, (S eps).f0 = f0)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ beta : Fin d → ℕ, (S eps).a 0 beta = f_in beta)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
            (eta : EuclideanSpace ℝ (Fin d)),
              (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
            ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
                GevBound lwin P.s Gwin
                  (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
        ∧ (∀ eps : ℝ, 0 < eps → eps ≤ 1 →
            eps ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
              (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
            (∀ k : LatticeVec d,
                Measurable fun t => FieldTrace.densityTrace eps ((S eps).a t 0) t k)
              ∧ (∀ T : ℝ, 0 ≤ T →
                  (∫⁻ t in Set.Ioc (0 : ℝ) T,
                    rhoIntegrand P
                      (fun t k => FieldTrace.densityTrace eps ((S eps).a t 0) t k) t) ≠ ⊤)
              ∧ ∀ eps0 : ℝ, 0 < eps0 → eps0 ≤ epsStar →
                  SmallDataAt P lam' (fun α => mixedCoeffUncurry (f_in α)) eps0 →
                  ∀ T : ℝ, 0 ≤ T →
                    Rho_eps P (fun t k => FieldTrace.densityTrace eps ((S eps).a t 0) t k) T
                        ≤ 2 * Density.KRho d P
                            (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0
                      ∧ Ener_eps P (fun t α => mixedCoeffUncurry ((S eps).a t α)) T
                        ≤ 2 * KEnerAt d P
                            (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                            (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0)
        ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
            eps ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
              (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
            ∀ eps0 : ℝ, 0 < eps0 → eps0 ≤ epsStar →
              SmallDataAt P lam' (fun α => mixedCoeffUncurry (f_in α)) eps0 →
              ∀ T : ℝ, 0 < T →
                ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), ∀ j : Fin d,
                  ∑' k : {k : LatticeVec d // k ≠ 0},
                      ENNReal.ofReal (Real.exp (2 * P.lam2
                          * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
                        * ‖fieldCoeff eps W ((S eps).a t 0) t k.1 j‖ ^ 2)
                    ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
  obtain ⟨KF, epsStar, -, -, hKF, hstar, hmain⟩ :=
    exists_uniform_fieldCoeff_bound_of_classes_bounded_background_pinned P hq has hathr hd hCW
      hgam W hW hWconj EC hf0conj hf0meas ThetaCap hTheta
  exact ⟨KF, epsStar, hKF, hstar, hmain⟩

end

end Limit

end LandauDamping
