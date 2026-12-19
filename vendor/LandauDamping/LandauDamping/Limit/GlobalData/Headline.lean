import LandauDamping.Gevrey.GlobalClosure.Main
import LandauDamping.Limit.GlobalData.Assembly

/-!
# P23 Layer J item J4 — `thm:P14-main` with no `GlobalData` hypothesis

`LandauDamping.global_bound` (`Gevrey/GlobalClosure/Main.lean`) proves `thm:P14-main` — the three
bootstrap bounds

    ρ_ε(T) ≤ 2K_ρ ε₀ ,     Ener_ε(T) ≤ 2K_E ε₀ ,     Diss_ε(T) ≤ C_diss ε₀

— conditional on **exactly one** thing: a term of `LandauDamping.GlobalData`. Item J3
(`Limit.exists_globalData_of_classes`) exhibits such a term from the admissible classes alone. This
module composes the two, and the result is **the first statement in this project in which
`thm:P14-main`'s conclusion holds with no `GlobalData` hypothesis** — the three bounds hold at a
coefficient family and a density that this project *constructs* and that the statement itself pins
to the given datum and to `eq:reg-profile`.

## What the conclusion is about, and why it is not vacuous

Rather than quantifying over the bundle, the statement exhibits the two objects the source's own
quantities are functionals of — the velocity-moment family `A` and the density `ρ` — and pins them:

* `∀ α, A 0 α = f_in α` — `A` starts at the given datum, at **every** velocity-moment order;
* `A` solves `eq:reg-profile` on the forward half-line, at the given `ε`, `W` and `f⁰`;
* `∀ t k, ρ t k = FieldTrace.densityTrace ε (A t 0) t k` — `ρ` is `A`'s own regularized density.

`LandauDamping.GlobalData` never appears in the statement. Without the three pinnings the all-zero
family would satisfy it (`run_acceleration.md` §7; `Limit.scatteringData_zero` is the live
precedent), so they are part of the theorem.

## ⚠ What "unconditional" does and does not mean here

**Unconditional on the bundle, not unconditional full stop.** **Three** analytic licences travel
from item J3 into this statement as explicit hypotheses (GATE P23-B branch (B-i),
`DEC-P23-headline-licences`), and no declaration in either repository discharges any of them:

* `hf0meas` — fibrewise measurability of *every* equilibrium velocity moment
  (`MATH-P22-equilibrium-fibre-measurability`);
Forcing measurability and window integrability of the signed forcing pairing are derived inside
the constructed bundle from its forward equation and local analytic envelopes.

⚠ **`hcconj` was a fourth and is now discharged**, not weakened: the reflection symmetry of the
solution's order-`0` moment is clause 12 of
`Limit.exists_regProfileSolution_globalData13_unconditional`, propagated from the datum by ODE
uniqueness (`Limit.conjSymmetric_of_duhamel` at the horizon family). The earlier attribution to
`MATH-P08-conjsym-open` was too pessimistic: that entry is about the *equivalence* "real a.e. ⟺
conjugate-symmetric transform" and its missing Mathlib conjugation law, whereas this licence asked
only for bare conjugate symmetry of one constructed object. `MATH-P08-conjsym-open` itself stands.

Any sentence claiming that `thm:P14-main` is now unconditional, in a docstring, a module page, a
disclosure block or a headline note, is **false**. The correct sentence is: *`global_bound`'s
`GlobalData` hypothesis is discharged; three analytic licences and the regularized-construction
departures remain.*

## The scalar side conditions

`global_bound`'s eight side conditions are all in hand at this instantiation: `hq`, `has`, `hathr`
are this theorem's own binders; `hg` is `Volterra.Resolvent.gammaRes_pos` at
`EquilibriumClass.hlam0` and `EquilibriumClass.hstar` (`eq:P10a-star`'s weak-coupling threshold);
`hCR0` is `Volterra.Resolvent.kappa0_nonneg`; `hCW0` is `hCW`; and `hCb1`/`hCb2` are
`Limit.Cb1Of_nonneg` / `Limit.Cb2Of_nonneg`, both `Real.sqrt_nonneg`.

## Interval and regime

Every horizon `T ≥ 0`, every `ε₀ ∈ (0, ε_*]` at the threshold `Limit.epsStarAt` evaluated at this
packet's own constants, `0 < ε ≤ 1`, `(d : ℝ) < q₀`, `0 < C_W`, `γ_W ≥ 1`, `d < 2⌊m⌋`,
`P.a < P.s`, `P.a < (3P.s − 1)/2`, and `ε ≤ ε₁` (`eq:P13-eps0`).

## Source

`IntakeTex/P14_global_bootstrap_closure_pedantic.tex`, `thm:P14-main` (`:795`, environment opens
`:794`) — *Global regularized nonlinear Landau damping estimates, two-constant form*.

## Main theorems

* `global_bound_of_classes` — J4: `thm:P14-main`'s conclusion at a constructed, pinned solution.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- **P23 item J4 — `thm:P14-main` at a constructed solution, with no `GlobalData` hypothesis.**

    ρ_ε(T) ≤ 2K_ρ ε₀ ,     Ener_ε(T) ≤ 2K_E ε₀ ,     Diss_ε(T) ≤ C_diss ε₀ ,

for every `T ≥ 0` and every `ε₀ ∈ (0, ε_*]` with `SmallData` at the given datum, where the family
`A` and the density `ρ` the three quantities are formed from are **exhibited** and pinned: `A`
starts at `f_in` at every order, solves `eq:reg-profile`, and `ρ` is its regularized density trace.

See the module docstring for what remains conditional — in particular, this is unconditional **on
the bundle**, not unconditional.

Faithfulness: **weaker** — the bounds hold at a solution of the *regularized* profile equation
whose construction inherits `Limit.barrier_regProfileHi`'s five disclosed departures (the
pointwise-envelope carrier `Limit.EnvBound` in place of `X_*` with a horizon-graded constant, the
two-sided window where the source states `[0,T]`, `MATH-P08-Wreal`'s three conjugate symmetries
plus the datum's `L²` size, `(d : ℝ) < q₀`, and the order-`0` `max 1` clamp) together with
`Limit.GevData`'s mode-uniform datum half and `Limit.EquilibriumClass.hstar`'s weak-coupling
threshold (`MATH-P10a-penrose-general`). Only the equilibrium's fibrewise moment measurability
remains explicit; the two solution-dependent analytic facts and order-`0` reflection symmetry are
proved at the constructed solution. -/
theorem global_bound_of_classes (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    {ε q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0) {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (D : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    (heps_le : ε ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ) :
    ∃ (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (rho : ℝ → LatticeVec d → ℂ) (C_HL : ℝ),
      0 ≤ C_HL
        ∧ (∀ α : Fin d → ℕ, A 0 α = f_in α)
        ∧ (∀ t : ℝ, 0 ≤ t → ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
              HasDerivAt (fun s => A s α k η) (regProfileRhs ε W f0 t (A t) α k η) t)
        ∧ (∀ (t : ℝ) (k : LatticeVec d), rho t k = FieldTrace.densityTrace ε (A t 0) t k)
        ∧ (1 : ℝ) ≤ Density.KRho d P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
        ∧ (1 : ℝ) ≤ KEnerAt d P
            (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
            (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
        ∧ 0 < epsStarAt d P
            (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
            (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
            (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL
        ∧ ∀ eps0 : ℝ, 0 < eps0 →
            eps0 ≤ epsStarAt d P
                (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
                (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL →
            SmallDataAt P lam' (fun α => mixedCoeffUncurry (f_in α)) eps0 →
            ∀ T : ℝ, 0 ≤ T →
              Rho_eps P rho T
                  ≤ 2 * Density.KRho d P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0
                ∧ Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T
                  ≤ 2 * KEnerAt d P
                      (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                      (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0
                ∧ Diss_eps P (fun t α => mixedCoeffUncurry (A t α)) T
                  ≤ Cdiss (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                      (CsharpQ P C_W gamma) (Cb1Of P) (Cb2Of P)
                      (Density.KRho d P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0))
                      (KEnerAt d P
                        (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                        (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0))
                      (epsStarAt d P
                        (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                        (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
                        (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL) * eps0 := by
  -- item J3: the bundle, from the admissible classes alone
  obtain ⟨G, _hEps, _hWeq, _hG0eq, hFin, hLam, hInit, hEqn, hRho, -⟩ :=
    exists_globalData_of_classes P hq has hathr hε hε1 hd hCW hgam W hW hWconj EC IC D GD
      hf0conj hinconj hNin heps_le hf0meas
  -- `thm:P14-main`'s six scalar side conditions
  have hg : 0 < Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0 :=
    Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hstar
  have hCR0 : 0 ≤ Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0 :=
    Volterra.Resolvent.kappa0_nonneg hCW.le EC.hC_f0 EC.hlam0
  obtain ⟨C_HL, hC0, hmain⟩ :=
    global_bound G hq has hathr hg hCR0 hCW (Cb1Of_nonneg P) (Cb2Of_nonneg P)
      IC.hlamlo hLam.le IC.hlamhi
  -- the three conclusion clauses `thm:P14-main` states and the printed F1 omitted: without
  -- `0 < ε_*` the smallness block below is satisfiable by no `eps0` at all
  have hKR1 : (1 : ℝ) ≤ Density.KRho d P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) :=
    Density.one_le_KRho d P _ _
  have hKE1 : (1 : ℝ) ≤ KEnerAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
      (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) :=
    one_le_KEnerAt d P _ _ (Background.Cstar_nonneg hCW.le (bgThetaZero_nonneg P f0))
      (Cb1Of_nonneg P)
  have heps0pos : 0 < epsStarAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
      (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
      (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL :=
    epsStarAt_pos d P hq has
      (Background.Cstar_nonneg hCW.le (bgThetaZero_nonneg P f0))
      (CsharpQ_pos P hCW) (CflatQ_pos P hCW) (CTreg_pos d (Nat.floor P.m) P hq)
      (Cb1Of_nonneg P) (Cb2Of_pos P) hCR0 hg hCW hC0
  refine ⟨G.data13.A, G.data13.rho, C_HL, hC0, hInit, hEqn, hRho, hKR1, hKE1, heps0pos, ?_⟩
  intro eps0 heps0 heps hsmall T hT
  have hfincoeff : G.fincoeff = fun α => mixedCoeffUncurry (f_in α) :=
    congrArg (fun fin : (Fin d → ℕ) → MixedCoeffField d d =>
      fun α : Fin d → ℕ => mixedCoeffUncurry (fin α)) hFin
  have hsmall' : SmallDataAt P lam' G.fincoeff eps0 := by
    rw [hfincoeff]
    exact hsmall
  exact hmain eps0 heps0 heps hsmall' T hT

end

end Limit

end LandauDamping
