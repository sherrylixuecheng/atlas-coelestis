import LandauDamping.Gevrey.GlobalClosure.Main
import LandauDamping.Limit.GlobalData.Assembly
import LandauDamping.Limit.GlobalData.PtwiseInstance

/-!
# R10 carrier (b) — the pointwise density and field bounds at an **ε-free** constant

`Limit.ptwise_density_and_field_bound_of_classes` (`PtwiseHeadline.lean`) proves BMM's `lem:Ptwise`
and `cleanLD.tex`'s field display at a constructed, pinned solution — but at a **fixed** `ε`: its
`ε` is a hypothesis, the bundle is built at that `ε`, and `C_HL`, `K`, `K_F` are all produced
afterwards. `_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` records exactly that as
the reason the field clause of `thm:MV` does not travel to the `ε → 0` limit: not a missing
convergence — `Limit.EpsilonLimitSetup.bareFieldCoeff_tendsto_limitFieldCoeff` is landed — but a
quantifier order.

This module supplies the other order:

    ∃ C_HL K K_F, ∀ ε ∈ (0,1] below `eq:P13-eps0`, ∃ A ρ, …

The three constants are chosen **once**, before any scale, and every `ε` in the window gets the
same ones. That is carrier (b)'s Checkpoint 1.

## Where the scale went

The re-derivation is the one `Limit/RegLicence/Numerical.lean` performed on the density/energy
side, applied to the pointwise column, and it has exactly three moving parts.

1. **`C_HL` is bound before the bundle.** `LandauDamping.global_bound_uniform` already binds the
   reaction constant outside the bundle quantifier; `PtwiseHeadline.lean` was calling the
   single-bundle `LandauDamping.global_bound` instead. Swapping them makes `B_ρ = 2K_ρ` and
   `E = 2K_E·ε_*` scale-free, since every argument of `Density.KRho`, `LandauDamping.KEnerAt` and
   `Limit.epsStarAt` is built from `(d, P, C_W, γ_W, f⁰)` and `C_HL` alone.
2. **The bundle is quantified inside the pointwise constants.**
   `Limit.exists_ptwise_density_bound_of_globalData` and
   `Limit.exists_fieldPtSq_bound_of_globalData` now read `∃ K, ∀ GD` rather than `∀ GD, ∃ K`; the
   scale survives in their proofs only in `C^♭_def·ε·B_ρ` and `ε²·K^pt_def·B_ρ²`, and both are
   spent against `ε ≤ 1`.
3. **`G₀` is pinned.** Those two defect constants are read at the bundle's own Gevrey budget, so a
   scale-free name for them needs `GD.data13.G0 = EC.G0`. That equation is `rfl` at the
   construction and is now exposed by `Limit.globalData13_of_solution` and
   `Limit.exists_globalData_of_classes`.

## ⚠ What this does **not** do

It does not move the bound to the `ε → 0` limit, and it does not close
`MATH-R10-comparator-carrier-gap`. Two things stand between this statement and the limit, and both
are named in that entry's `trigger`:

* the family. This theorem *exhibits* a solution at each `ε` (through
  `Limit.exists_globalData_of_classes`, which constructs its own), whereas the limit machinery
  consumes the scale family `Limit.exists_regProfileFamily_of_classes` returns. Those two families
  are built from the same `Limit.exists_regProfileSolution_globalData13_unconditional`, but nothing
  in this tree identifies them, and the family constructor forgets eight of that theorem's twelve
  clauses — precisely the ones `Limit.globalData13_of_solution` consumes. Until
  `Limit.exists_globalData_of_classes` is restated *at a supplied solution*, the `ε`-uniform bound
  proved here and the field of `Limit.EpsilonLimitSetup.limitFieldCoeff` are still statements about
  two different objects.
* the `ε → 0` passage itself, which is then a Fatou/`le_of_tendsto` argument over the nonzero modes.

Every disclosure of `Limit.global_bound_of_classes` travels here unchanged — the remaining
analytic input `hf0meas`, the regularized-profile
departures, `Limit.GevData`'s mode-uniform datum half and `EquilibriumClass.hstar`'s weak-coupling
threshold — and so does the almost-every-`t` conclusion, whose null set is in
`GlobalData13.hvolt`, not in the estimate.

## Interval and regime

Every horizon `T > 0`; every `ε ∈ (0,1]` with `ε ≤ ε₁` of `eq:P13-eps0` at the given equilibrium;
every `ε₀ ∈ (0, ε_*]` at `Limit.epsStarAt` with `SmallData` at the datum; `(d : ℝ) < q₀`,
`0 < C_W`, `γ_W ≥ 1`, `d < 2⌊m⌋`, `P.a < P.s`, `P.a < (3P.s−1)/2`. **No hypothesis relating `λ₁`
and `λ₂`.**

## Source

BMM arXiv:1311.2870 `lem:Ptwise` (`:1802-1912`); `cleanLD.tex` `thm:MV` (`:142-153`), field
clause. Register entries `_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` and
`#MATH-R6R7-ptwise-column`.

## Main theorems

* `Limit.ptwise_density_and_field_bound_uniform_of_classes` — `lem:Ptwise` and the field display
  at a constructed, pinned solution, with `C_HL`, `K` and `K_F` all bound **before** the
  regularization scale.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- **The equilibrium's Gevrey budget is nonnegative.**

`EquilibriumClass.hG0bd` bounds a nonnegative quantity by `G₀`; reading it at `ζ = 0` gives
`0 ≤ G₀`. This is the hypothesis the two defect constants
(`Limit.cdefFlat_nonneg`, `Limit.kdefPt_nonneg`) need in order to be named before any bundle
exists. -/
theorem EquilibriumClass.G0_nonneg {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0) :
    0 ≤ EC.G0 := by
  have h0 := EC.hG0bd 0
  have hnn : (0 : ℝ)
      ≤ Real.exp (P.lam1 * jbr (0 : EuclideanSpace ℝ (Fin d)) ^ P.sstar)
        * (‖EC.f0hat 0‖ + jbr (0 : EuclideanSpace ℝ (Fin d)) * ‖EC.gradf0hat 0‖) :=
    mul_nonneg (Real.exp_pos _).le
      (add_nonneg (norm_nonneg _) (mul_nonneg (jbr_pos _).le (norm_nonneg _)))
  linarith

/-- **R10 carrier (b), Checkpoint 1 — `lem:Ptwise` and the field display at an ε-free constant.**

For every horizon `T > 0` and every `ε₀ ∈ (0, ε_*]` with `SmallData` at the given datum, and for
almost every `t ∈ (0,T]`,

    ‖A ρ̂(t)‖²_{ℓ²_k} ≤ K·⟨t⟩·ε₀²        (BMM `lem:Ptwise`)

and, for every field-mode modulus `E` dominated by `|k|·|Ŵ(k)|·‖ρ̂(t,k)‖`,

    ∑_{k≠0} e^{2λ₂⟨k,kt⟩^s}·E(k)² ≤ K_F·ε₀²    (`cleanLD` `thm:MV`, field clause)

— the second **uniform in `t`**. The family `A` and the density `ρ` are exhibited and pinned
exactly as in `Limit.global_bound_of_classes`: `A` starts at `f_in` at every order, solves
`eq:reg-profile`, and `ρ` is `A`'s own regularized density trace, so the all-zero family does not
satisfy the conclusion.

**The binder order is the theorem.** `C_HL`, `K` and `K_F` — hence the threshold `ε_*`, which is
`Limit.epsStarAt` read at `C_HL` — are chosen before `ε`, and one and the same triple serves every
scale in `(0,1]` below `eq:P13-eps0`. Forcing measurability and signed-pairing integrability are
derived inside the constructed bundle at each scale.

See the module docstring for what still stands between this and the `ε → 0` limit; this statement
alone does **not** close `MATH-R10-comparator-carrier-gap`.

Faithfulness: **weaker** — `Limit.global_bound_of_classes`'s disclosures all travel here unchanged
(three analytic licences, the regularized-profile departures, the mode-uniform `GevData` half and
`EquilibriumClass.hstar`), and the conclusion holds for almost every `t ∈ (0,T]` where the source
states every `t ∈ [0,T★]`, because the constructed solution's Volterra identity
(`GlobalData13.hvolt`) is itself only an almost-everywhere statement. -/
theorem ptwise_density_and_field_bound_uniform_of_classes (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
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
    ∃ C_HL K KF : ℝ,
      0 ≤ C_HL ∧ 0 ≤ K ∧ 0 ≤ KF
        ∧ 0 < epsStarAt d P
            (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
            (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
            (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL
        ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            ε ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
            ∃ (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (rho : ℝ → LatticeVec d → ℂ),
              (∀ α : Fin d → ℕ, A 0 α = f_in α)
                ∧ (∀ t : ℝ, 0 ≤ t → ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                    ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
                      HasDerivAt (fun s => A s α k η) (regProfileRhs ε W f0 t (A t) α k η) t)
                ∧ (∀ (t : ℝ) (k : LatticeVec d),
                    rho t k = FieldTrace.densityTrace ε (A t 0) t k)
                ∧ ∀ eps0 : ℝ, 0 < eps0 →
                    eps0 ≤ epsStarAt d P
                        (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                        (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
                        (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL →
                    SmallDataAt P lam' (fun α => mixedCoeffUncurry (f_in α)) eps0 →
                    ∀ T : ℝ, 0 < T →
                      ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
                        rhoPtSq P rho t ≤ ENNReal.ofReal (K * jbr t * eps0 ^ 2)
                          ∧ ∀ E : LatticeVec d → ℝ, (∀ k : LatticeVec d, 0 ≤ E k) →
                              (∀ k : LatticeVec d, k ≠ 0 →
                                E k ≤ latticeNorm k * ‖W k‖ * ‖rho t k‖) →
                              ∑' k : {k : LatticeVec d // k ≠ 0},
                                  ENNReal.ofReal (Real.exp (2 * P.lam2
                                      * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
                                    * E k.1 ^ 2)
                                ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
  classical
  have hg : 0 < Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0 :=
    Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hstar
  have hCR0 : 0 ≤ Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0 :=
    Volterra.Resolvent.kappa0_nonneg hCW.le EC.hC_f0 EC.hlam0
  -- step 1: the reaction constant, bound **before** the scale (`Limit/RegLicence/Numerical.lean`
  -- makes the same swap on the density/energy side)
  obtain ⟨C_HL, hC0, hmain⟩ :=
    global_bound_uniform (P := P) (C_W' := C_W) hq has hathr hg hCR0 hCW
  have heps0pos : 0 < epsStarAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
      (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
      (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL :=
    epsStarAt_pos d P hq has
      (Background.Cstar_nonneg hCW.le (bgThetaZero_nonneg P f0))
      (CsharpQ_pos P hCW) (CflatQ_pos P hCW) (CTreg_pos d (Nat.floor P.m) P hq)
      (Cb1Of_nonneg P) (Cb2Of_pos P) hCR0 hg hCW hC0
  -- the two bootstrap constants: `ε` occurs in no argument of either
  set Brho : ℝ := 2 * Density.KRho d P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
    (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) with hBrhoDef
  set Enr : ℝ := 2 * KEnerAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
      (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
    * epsStarAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
      (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
      (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL with hEnrDef
  have hKR1 : (1 : ℝ) ≤ Density.KRho d P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) :=
    Density.one_le_KRho d P _ _
  have hKE1 : (1 : ℝ) ≤ KEnerAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
      (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) :=
    one_le_KEnerAt d P _ _ (Background.Cstar_nonneg hCW.le (bgThetaZero_nonneg P f0))
      (Cb1Of_nonneg P)
  have hBrho0 : (0 : ℝ) ≤ Brho := by rw [hBrhoDef]; linarith
  have hEnr0 : (0 : ℝ) ≤ Enr := by
    rw [hEnrDef]
    have h2 : (0 : ℝ) ≤ 2 * KEnerAt d P
        (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
        (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) := by linarith
    exact mul_nonneg h2 heps0pos.le
  -- step 2: the two pointwise constants, both bound before the bundle and hence before `ε`
  obtain ⟨K, hK0, hKmain⟩ :=
    exists_ptwise_density_bound_of_globalData P
      (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
      P.hd hq has hathr hg hCW hCW.le EC.G0_nonneg hBrho0 hEnr0
  obtain ⟨KF, hKF0, hKFmain⟩ :=
    exists_fieldPtSq_bound_of_globalData P
      (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
      P.hd hq has hathr hg hCW hCW.le EC.G0_nonneg hBrho0 hEnr0
  refine ⟨C_HL, K, KF, hC0, hK0, hKF0, heps0pos, ?_⟩
  intro ε hε hε1 heps_le
  -- step 3: the bundle at this scale, with `G₀` pinned to the equilibrium's own budget
  obtain ⟨G, hEps, hWeq, hG0eq, hFin, hLam, hInit, hEqn, hRho, -⟩ :=
    exists_globalData_of_classes P hq has hathr hε hε1 hd hCW hgam W hW hWconj EC IC MD GD
      hf0conj hinconj hNin heps_le hf0meas
  have heps1G : G.data13.eps ≤ 1 := by rw [hEps]; exact hε1
  have hGlam : G.data13.lamin ≤ lam' := hLam.le
  refine ⟨G.data13.A, G.data13.rho, hInit, hEqn, hRho, ?_⟩
  intro eps0 heps0 heps hsmall T hT
  have hfincoeff : G.fincoeff = fun α => mixedCoeffUncurry (f_in α) :=
    congrArg (fun fin : (Fin d → ℕ) → MixedCoeffField d d =>
      fun α : Fin d → ℕ => mixedCoeffUncurry (fin α)) hFin
  have hsmall' : SmallDataAt P lam' G.fincoeff eps0 := by
    rw [hfincoeff]
    exact hsmall
  -- `thm:P14-main` at this bundle, at the scale-free reaction constant
  obtain ⟨hRhoB, hEnerB, _hDissB⟩ :=
    hmain G (Cb1Of_nonneg P) (Cb2Of_nonneg P) IC.hlamlo hLam.le IC.hlamhi
      eps0 heps0 heps hsmall' T hT.le
  have hRho' : Rho_eps P G.rhohat T ≤ Brho * eps0 := by
    rw [hBrhoDef]
    exact hRhoB
  have hEner' : Ener_eps P G.fcoeff T ≤ Enr := by
    refine le_trans hEnerB ?_
    rw [hEnrDef]
    have h2 : (0 : ℝ) ≤ 2 * KEnerAt d P
        (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
        (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) := by linarith
    exact mul_le_mul_of_nonneg_left heps h2
  have hWG : ∀ k : LatticeVec d, G.data13.W k = W k := fun k => congrFun hWeq k
  filter_upwards [hKmain G heps1G hG0eq lam' hGlam IC.hlamhi eps0 T heps0.le hT hsmall' hRho' hEner',
    hKFmain G heps1G hG0eq lam' hGlam IC.hlamhi eps0 T heps0.le hT hsmall' hRho' hEner'] with t hpt hfield
  refine ⟨hpt, ?_⟩
  intro E hE0 hE
  refine hfield E hE0 ?_
  intro k hk
  rw [hWG k]
  exact hE k hk

end

end Limit

end LandauDamping
