import LandauDamping.Limit.GlobalData.Headline

/-!
# The ε-free energy budget, per time, at the constructed solution

`_formalization/deferrals.yaml#MATH-R8-epsilonlimitsetup-uniform-regclass` calls its obstruction (1)
EPSILON-UNIFORMITY:

> The construction's own a-priori control is `Limit.barrierHi`, whose rate `Limit.barrierRate` is
> `Σ_ε·C_fld·N̄·(1+σ)·ε⁻¹` and whose value therefore grows like `e^{C/ε}` as `ε → 0`.  No single
> `M` comes from that route.  The epsilon-free budget is P14's `Ener_ε ≤ 2K_E ε₀`.

This module turns that sentence into a theorem.  Two things had to be arranged, and correction (5′)
of the register entry named both:

* **`C_HL` must be bound before `ε`.**  `Limit.global_bound_of_classes` runs `LandauDamping.global_bound`
  at the bundle it has just built, so its reaction constant — and hence its smallness threshold
  `ε_*` — depends on that bundle, i.e. on `ε`.  A family of thresholds is no threshold at all.
  `LandauDamping.global_bound_uniform` binds `C_HL` **before** the bundle (P15 gate G-1, branch (a)),
  so running *it* instead puts `∃ C_HL` outside `∀ ε` and leaves one threshold and one triple of
  headline constants for the whole scale family.
* **`Ener_ε` is a running supremum**, so `Ener_ε(T) ≤ B` bounds the value at a single time only
  through a `BddAbove` witness — the real `sSup` of an unbounded set is `0` and would make the
  hypothesis vacuous.  `LandauDamping.GlobalData.bddAbove_enerFun` is that witness, and it is a
  theorem about the bundle rather than a new assumption: the energy functional is continuous on
  `[0,∞)` and `[0,T]` is compact.

## Why the constant is ε-free

The bound this module returns is

    ∑_{|α| ≤ ⌊m⌋} 𝓔ᴮ_t(v^α f_ε(t))  ≤  2·K_E·ε₀ ,     K_E = KEnerAt d P C_* C_{b,1} κ₀ γ_res ,

and every argument of `KEnerAt` here is built from `(d, P, C_W, γ_W, f⁰)` alone: `C_*` is
`Background.Cstar P.sigma C_W d ⌊P.m⌋ (bgThetaZero P f⁰)`, `C_{b,1}` is `Limit.Cb1Of P`, `κ₀` and
`γ_res` are the equilibrium's resolvent constants.  **`ε` occurs in none of them**, and neither does
the bundle.  That is the whole point: the same numerical `M` serves every positive scale.

## Interval and regime

Every horizon `T ≥ 0` and every `t ∈ [0,T]`; every `ε ∈ (0,1]` below `Density.eps1`; every
`ε₀ ∈ (0, ε_*]` with `SmallData` at the datum. Forcing measurability and signed-pairing
integrability are derived at each constructed scale; `hf0meas` remains explicit.

Two structural clauses travel with the solution — smooth order-`0` fibres and the full
velocity-moment naming — because they are exactly the two hypotheses
`Limit.regClass_of_globalData` spends beyond the residual, and reading them off the same solution as
the budget is what keeps the class layer at one and the same `S`.

## Source

`IntakeTex/P14_global_bootstrap_closure_pedantic.tex`, `thm:P14-main` (`:795`), energy clause, read
at a single time through the running supremum.

## Main results

* `enerFun_le_of_Ener_eps_le` — the `sSup`-to-per-time bridge, at an explicit `BddAbove` witness;
* `exists_regProfileSolution_enerBudget_of_classes` — the ε-free per-time budget at the constructed
  solution, with `C_HL` bound before the scale.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The running supremum, read at one time -/

/-- **`Ener_ε(T) ≤ B` bounds the energy functional at every `t ∈ [0,T]`, given boundedness.**

`Ener_ε` is by definition `sSup (𝖤 '' [0,T])` (`LandauDamping.Ener_eps_eq_sSup_enerFun` is `rfl`),
and Mathlib's real `sSup` returns the junk value `0` on an unbounded set — so without `hbdd` the
hypothesis carries no information at all.  This is the first of the two arithmetic bridges
correction (5′) of `MATH-R8-epsilonlimitsetup-uniform-regclass` records as owed.

Interval and regime: `t ∈ [0,T]`; every `P`, `fcoeff`, `B`. -/
theorem enerFun_le_of_Ener_eps_le (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) {T B t : ℝ}
    (hbdd : BddAbove (EnergyBootstrap.enerFun P fcoeff '' Set.Icc 0 T))
    (hle : Ener_eps P fcoeff T ≤ B) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    EnergyBootstrap.enerFun P fcoeff t ≤ B := by
  have hmem : EnergyBootstrap.enerFun P fcoeff t
      ∈ EnergyBootstrap.enerFun P fcoeff '' Set.Icc 0 T := ⟨t, ht, rfl⟩
  exact le_trans (le_csSup hbdd hmem) hle

/-- **The bundle's own form of `Limit.enerFun_le_of_Ener_eps_le`**, with the `BddAbove` witness supplied
by `LandauDamping.GlobalData.bddAbove_enerFun` — continuity of the energy functional on `[0,∞)`
against compactness of `[0,T]`, so nothing is assumed here.

Interval and regime: `0 ≤ T` and `t ∈ [0,T]`. -/
theorem enerSum_le_of_globalData {P : LDParameters d}
    {C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ}
    (G : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    {T B t : ℝ} (hT : 0 ≤ T) (hle : Ener_eps P G.fcoeff T ≤ B)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P t (G.fcoeff t α) ≤ B :=
  enerFun_le_of_Ener_eps_le P G.fcoeff (G.bddAbove_enerFun hT) hle ht

/-! ## The deliverable -/

/-- **The ε-free per-time energy budget, at the constructed regularized profile solution.**

For one reaction constant `C_HL ≥ 0` chosen **before** the scale, at every `ε ∈ (0,1]` below
`Density.eps1` the admissible classes produce a `Limit.RegProfileSolution` at that scale which
carries the given equilibrium, takes the given datum at `t = 0` at every velocity-moment order, has
a conjugate-symmetric order-`0` moment, and satisfies

    ∑_{|α| ≤ ⌊m⌋} 𝓔ᴮ_t(v^α f_ε(t))  ≤  2·K_E·ε₀      for every t ∈ [0,T], every T ≥ 0

at a constant `K_E = KEnerAt d P C_* C_{b,1} κ₀ γ_res` in which **`ε` does not occur**.  See the
module docstring for why `C_HL` has to be pulled outside the scale quantifier and for the `BddAbove`
step behind "for every `t`".

Interval and regime: every `T ≥ 0`, every `t ∈ [0,T]`, every `ε ∈ (0,1]` below `Density.eps1`, every
`ε₀ ∈ (0, ε_*]` with `SmallData` at the datum; `(d : ℝ) < q₀`, `0 < C_W`, `γ_W ≥ 1`, `d < 2⌊m⌋`,
`P.a < P.s`, `P.a < (3P.s − 1)/2`.

Faithfulness: **weaker** — inherits `Limit.global_bound_of_classes`' disclosed departures verbatim
(the regularized construction's five, `Limit.GevData`'s mode-uniform datum half and
`Limit.EquilibriumClass.hstar`'s weak-coupling threshold) and carries its **three** surviving
analytic input `hf0meas`. -/
theorem exists_regProfileSolution_enerBudget_of_classes (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    {q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0) {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (D : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ε ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
        ∃ S : RegProfileSolution P ε W,
          S.f0 = f0
            ∧ (∀ β : Fin d → ℕ, S.a 0 β = f_in β)
            ∧ (∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
                S.a t 0 (-k) (-η) = conj (S.a t 0 k η))
            ∧ (∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
                  (mixedCoeffUncurry (S.a t α)) ≠ ⊤)
            ∧ (∀ (t : ℝ) (k : LatticeVec d),
                ContDiff ℝ ∞ (fun ζ : X d => S.a t 0 k (xToEuclidean ζ)))
            ∧ (∀ t : ℝ, IsVelocityMomentFamily (S.a t))
            ∧ (∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
                ∀ s ∈ Set.Icc (0 : ℝ) Twin, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                  GevBound lwin P.s Gwin (S.a s α) ∧
                    GevBound lwin P.s Gwin (regProfileRhs ε W S.f0 s (S.a s) α))
            ∧ ∀ eps0 : ℝ, 0 < eps0 →
                eps0 ≤ epsStarAt d P
                    (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                    (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
                    (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                    (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL →
                SmallDataAt P lam' (fun α => mixedCoeffUncurry (f_in α)) eps0 →
                ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Set.Icc (0 : ℝ) T,
                  ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                      gevreyNormB P t (mixedCoeffUncurry (S.a t α))
                    ≤ 2 * KEnerAt d P
                        (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                        (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0 := by
  have hg : 0 < Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0 :=
    Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hstar
  have hCR0 : 0 ≤ Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0 :=
    Volterra.Resolvent.kappa0_nonneg hCW.le EC.hC_f0 EC.hlam0
  -- the reaction constant, bound **before** the scale: P15 gate G-1, branch (a)
  obtain ⟨C_HL, hC0, hmain⟩ :=
    global_bound_uniform (P := P) (C_W' := C_W) hq has hathr hg hCR0 hCW
  refine ⟨C_HL, hC0, ?_⟩
  intro ε hε hε1 heps_le
  obtain ⟨G, -, -, -, hFin, hLam, -, -, -, S, hSf0, hinit, hfc, hconj, hfinS, hareg, hvel,
      hgevwin⟩ :=
    exists_globalData_of_classes P hq has hathr hε hε1 hd hCW hgam W hW hWconj EC IC D GD
      hf0conj hinconj hNin heps_le hf0meas
  refine ⟨S, hSf0, hinit, hconj, hfinS, hareg, hvel, hgevwin, ?_⟩
  intro eps0 heps0 hthr hsmall T hT t ht
  have hfincoeff : G.fincoeff = fun α => mixedCoeffUncurry (f_in α) :=
    congrArg (fun fin : (Fin d → ℕ) → MixedCoeffField d d =>
      fun α : Fin d → ℕ => mixedCoeffUncurry (fin α)) hFin
  have hsmall' : SmallDataAt P lam' G.fincoeff eps0 := by
    rw [hfincoeff]
    exact hsmall
  have hb := hmain G (Cb1Of_nonneg P) (Cb2Of_nonneg P) IC.hlamlo hLam.le IC.hlamhi
    eps0 heps0 hthr hsmall' T hT
  have hsum := enerSum_le_of_globalData G hT hb.2.1 ht
  rwa [hfc] at hsum

end

end Limit

end LandauDamping
