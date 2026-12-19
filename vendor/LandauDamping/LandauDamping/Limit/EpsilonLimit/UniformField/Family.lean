import LandauDamping.Limit.GlobalData.PtwiseUniform
import LandauDamping.Limit.EpsilonLimit.Instance

/-!
# R10 carrier (b) — one scale family carrying both the ε-limit machinery and P14's bundle

`Limit.exists_regProfileFamily_of_classes` builds the scale family the `ε → 0` layer consumes, and
`Limit.exists_globalData_of_classes` builds the `LandauDamping.GlobalData` bundle P14's estimates
consume. Both are built from `Limit.exists_regProfileSolution_globalData13_unconditional`, and
neither knows about the other: the family constructor keeps five of that theorem's twelve clauses
and discards the seven the bundle assembly needs, so the two objects are, formally, unrelated. That
is the *whole* of what
`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` carrier (b) still had open after
the ε-uniform constants were produced (`Limit/GlobalData/PtwiseUniform.lean`): not an estimate, not
a convergence, but the fact that the ε-uniform field bound and
`Limit.EpsilonLimitSetup.limitFieldCoeff` were statements about two different families.

This module removes that. It builds **one** family that

* satisfies the five clauses `Limit.epsilonLimitSetupOf` consumes, so it can be the `S` field of a
  `Limit.EpsilonLimitSetup`, and
* carries, at every scale in the window `(0, ε₁]`, a `LandauDamping.GlobalData` **pinned to that
  family's own member** — `G.data13.A = (S ε).a`, `G.data13.rho` its own regularized density trace —
  so every bundle-level estimate is a statement about the same object the ε-limit is taken of.

The pinning conclusions are not decoration: without `G.data13.A = (S ε).a` the bundle could be any
bundle at all and the two halves would again be unrelated (`run_acceleration.md` §7).

## What this is conditional on

Everything `Limit.exists_globalData_of_classes` is conditional on, unchanged, and the two
scale-dependent licences of `DEC-P23-headline-licences` are asked **inside the window implication,
at this family's own member** — never at an arbitrary pinned solution. Outside the window, and at
nonpositive scales, the family is whatever
`Limit.exists_regProfileSolution_globalData13_unconditional` and
`Limit.exists_regProfileSolution_f0` give; no field of `Limit.EpsilonLimitSetup` and no clause
below constrains it there.

## Interval and regime

Every scale: the five family clauses at every positive one, the bundle at every
`ε ∈ (0,1]` below `Density.eps1` at the given equilibrium. `(d : ℝ) < q₀`, `0 < C_W`, `γ_W ≥ 1`,
`d < 2⌊m⌋`.

## Source

`IntakeTex/P14_global_bootstrap_closure_pedantic.tex`, `sec:P14-conv`, read at a scale family.
Register entry `_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap`.

## Main theorems

* `Limit.exists_regProfileFamily_globalData_of_classes`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- **One scale family, carrying both the ε-limit clauses and P14's bundle.**

The five clauses of `Limit.exists_regProfileFamily_of_classes` — a common equilibrium at every
scale; at every positive scale the given datum at `t = 0` at every velocity-moment order, smooth
order-`0` fibres, full velocity-moment naming, and the order-`0` reflection symmetry — *together
with*, at every scale in `(0,1]` below `Density.eps1`, a `LandauDamping.GlobalData` pinned to that
scale's own member of the family.

The bundle's seven pinnings are the point: `G.data13.A = (S ε).a` and
`G.data13.rho t k = densityTrace ε ((S ε).a t 0) t k` say that P14's estimates at `G` are estimates
about the very family the `ε → 0` limit is taken of.

Faithfulness: **weaker** — inherits
`Limit.exists_regProfileSolution_globalData13_unconditional`'s disclosed departures and
`Limit.globalData_of_solution_of_classes`' three analytic licences verbatim; the two scale-dependent
ones are carried inside the window implication. -/
theorem exists_regProfileFamily_globalData_of_classes (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m)
    {q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0) {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (MD : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ) :
    ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
      (∀ eps : ℝ, (S eps).f0 = f0)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ beta : Fin d → ℕ, (S eps).a 0 beta = f_in beta)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
            (eta : EuclideanSpace ℝ (Fin d)),
              (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (alpha : Fin d → ℕ)
            (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
              HasDerivAt (fun s => (S eps).a s alpha k eta)
                (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha k eta) t)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
            ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
                GevBound lwin P.s Gwin
                  (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
        ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
            eps ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
              (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
            ∃ G : GlobalData P
                (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
                C_W C_W
                (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                (CsharpQ P C_W gamma) (CflatQ P C_W gamma)
                (CTreg d (Nat.floor P.m) P) (kapOf P) (Cb1Of P) (Cb2Of P),
              G.data13.eps = eps
                ∧ G.data13.W = W
                ∧ G.data13.G0 = EC.G0
                ∧ G.data13.fin = f_in
                ∧ G.data13.A = (S eps).a
                ∧ G.data13.lamin = lam'
                ∧ G.fcoeff = (fun (t : ℝ) (α : Fin d → ℕ) => mixedCoeffUncurry ((S eps).a t α))
                ∧ ∀ (t : ℝ) (k : LatticeVec d),
                    G.data13.rho t k = FieldTrace.densityTrace eps ((S eps).a t 0) t k := by
  classical
  have hposex : ∀ eps : ℝ, 0 < eps → ∃ S : RegProfileSolution P eps W,
      S.f0 = f0 ∧ (∀ beta : Fin d → ℕ, S.a 0 beta = f_in beta)
        ∧ (∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
        ∧ (∀ t : ℝ, IsVelocityMomentFamily (S.a t))
        ∧ (∀ (t : ℝ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
            S.a t 0 (-k) (-eta) = conj (S.a t 0 k eta))
        ∧ (∀ (t : ℝ) (alpha : Fin d → ℕ) (k : LatticeVec d)
            (eta : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => S.a s alpha k eta)
              (regProfileRhs eps W S.f0 t (S.a t) alpha k eta) t)
        ∧ (∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
            ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound lwin P.s Gwin (S.a t alpha) ∧
                GevBound lwin P.s Gwin (regProfileRhs eps W S.f0 t (S.a t) alpha))
        ∧ (eps ≤ 1 →
            eps ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
              (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
            ∃ G : GlobalData P
                (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
                C_W C_W
                (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                (CsharpQ P C_W gamma) (CflatQ P C_W gamma)
                (CTreg d (Nat.floor P.m) P) (kapOf P) (Cb1Of P) (Cb2Of P),
              G.data13.eps = eps
                ∧ G.data13.W = W
                ∧ G.data13.G0 = EC.G0
                ∧ G.data13.fin = f_in
                ∧ G.data13.A = S.a
                ∧ G.data13.lamin = lam'
                ∧ G.fcoeff = (fun (t : ℝ) (α : Fin d → ℕ) => mixedCoeffUncurry (S.a t α))
                ∧ ∀ (t : ℝ) (k : LatticeVec d),
                    G.data13.rho t k = FieldTrace.densityTrace eps (S.a t 0) t k) := by
    intro eps heps
    obtain ⟨S, h1, h2, h3, h4, h5, h6, h7, -, h9, h10, h11, h12, h13⟩ :=
      exists_regProfileSolution_globalData13_unconditional P heps hd hCW hgam W hW hWconj MD GD
        EC.hf0hom hf0conj hinconj hNin
    refine ⟨S, h1, h2, h4, h9, h12, h13,
      gevWindowRhs_of_solution P heps hd hCW hgam hW MD GD S h1 h3 h10, fun he1 heL => ?_⟩
    exact globalData_of_solution_of_classes P hq heps he1 hd hCW hgam W hW hWconj EC IC MD GD
      heL hf0meas S h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h13 h12
  choose Spos hSf0 hSinit hSareg hSvel hSconj hSeqnR hSgev hSbundle using hposex
  choose Szero hSzerof0 using
    fun eps : ℝ => exists_regProfileSolution_f0 P eps W EC.hf0vel EC.hf0hom
  refine ⟨fun eps => if heps : 0 < eps then Spos eps heps else Szero eps,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eps
    by_cases heps : 0 < eps
    · simpa only [dif_pos heps] using hSf0 eps heps
    · simpa only [dif_neg heps] using hSzerof0 eps
  · intro eps heps beta
    simpa only [dif_pos heps] using hSinit eps heps beta
  · intro eps heps t k
    simpa only [dif_pos heps] using hSareg eps heps t k
  · intro eps heps t
    simpa only [dif_pos heps] using hSvel eps heps t
  · intro eps heps t k eta
    simpa only [dif_pos heps] using hSconj eps heps t k eta
  · intro eps heps t alpha k eta
    simpa only [dif_pos heps] using hSeqnR eps heps t alpha k eta
  · intro eps heps Twin
    simpa only [dif_pos heps] using hSgev eps heps Twin
  · intro eps heps he1 heL
    simp only [dif_pos heps]
    exact hSbundle eps heps he1 heL

end

end Limit

end LandauDamping
