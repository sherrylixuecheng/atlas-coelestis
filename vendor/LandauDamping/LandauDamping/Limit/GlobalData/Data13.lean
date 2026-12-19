import LandauDamping.Limit.GlobalData.SourceDefect
import LandauDamping.Limit.GlobalData.Vsum
import LandauDamping.Limit.GlobalData.Resolvent
import LandauDamping.Gevrey.GlobalClosure.Data

/-!
# P23 Layer I item I8 — the `GlobalData13` term, all 52 fields

Blueprint item I8 of `_formalization/p23_globaldata_assembly.blueprint.md` §4. One idea: at a
`Limit.RegProfileSolution` carrying the pointwise envelope, an admissible equilibrium and an
admissible initial datum, **every one of the fifty-two fields of `LandauDamping.GlobalData13` is in
hand**, so the structure is inhabited by one instance expression.

## The four sources of the fields

Counting the live `Gevrey/GlobalClosure/Data.lean` (15 objects + 37 hypotheses = 52):

* **12 pinned** — `eps`, `W`, `fin`, `A`, `rho`, and the five source fields `H`, `Hin`, `THLf`,
  `Tnlf`, `Hdeff` are *given* by this theorem's own binders and by the four defining right-hand
  sides, so `hHsplit`, `hHinf`, `hTHLf_eq`, `hHdeff_eq` are `rfl` and `hTnlf_eq` is
  `Density.Tnl_eq_hsplit_rhs`, the landed transcription check. This is GATE P23-A branch (A-i)
  (`DEC-P23-source-split`).
* **12 from the two admissibility classes** — `G0`, `Mbd`, `f0hat`, `gradf0hat` and the eight
  hypotheses `hgrad`, `hG0bd`, `hf0meas`, `hf0bd` (`Limit.EquilibriumClass`) and `hvelin`,
  `hregin`, `hL2in`, `hintin`, `hbddin` (`Limit.InitialClass`).
* **4 from the resolvent** — the object `Res` and `hres`, `hRmeas`, `hid`, all three at once from
  `Limit.resolvent_fields_of_equilibriumClass`.
* **13 from Layers H and I of this packet** — `hrhomeas` (H2), `hfinRho` (H4), `hHinmeas` (I3),
  `hTHLmeas`/`hTnlmeas` (I4), `hHmeas`/`hHdefmeas` (I5), `hrhoint`/`hHint` (I6), `hV` (I7),
  `hvolt` (I2) — plus `hHsplit` and `hHinf` counted above.

That leaves **11 binders** which this item does not own and which Layer J discharges or discloses:
`heps_le` (the `eq:P13-eps0` regime, which travels with the headline's `∀ ε`), `hW` and `hW'`
(items J1(a)/J1(b), the two `ass:P00-potential` transcriptions), and the solution-side clauses
`hvel`, `hreg`, `hL2`, `hfinA`, the datum pinning at `t = 0`, the envelope package and the
window-uniform Gevrey envelope — every one of which is a conclusion of
`Limit.exists_regProfileSolution_globalData13_unconditional` or of
`Limit.gevWindow_of_solution`/`Limit.envWindow_of_solution`.

⚠ `hinit` is **not** a binder: it is `congrArg mixedCoeffUncurry` of the datum pinning `S.a 0 β =
f_in β`, so the blueprint's item J1(d) is already discharged here.

## Why the field list is checked and not asserted

A hypothesis-bundle's field list is a citation that typechecks against nothing until the
constructor is applied (`AGENTS.md`'s known-issue list; `run_acceleration.md` §8.1). This theorem
*is* that application, so every claim §2 of the blueprint makes about `Data.lean` is machine-checked
here or the file does not build.

## Interval and regime

`0 < ε ≤ 1`, `q₀ > d`, `C_W > 0`, `γ ≥ 1`, `d < 2⌊m⌋`; the forward half-line for every pointwise
field and every `0 < T` for the horizon-indexed ones, exactly as `GlobalData13` states them.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, `thm:P13-main` H1–H41 — the standing
hypotheses of the density improvement, which is what `LandauDamping.GlobalData13` transcribes.

## Main theorems

* `globalData13_of_solution` — **I8**, the `GlobalData13` term at a regularized-profile solution,
  with the six pinning equations that keep it non-degenerate.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- **P23 item I8 — `LandauDamping.GlobalData13` is inhabited at a regularized-profile solution.**

The six conclusions are the pinning equations: the bundle's regularization, potential, Gevrey
budget `G₀`, initial family and moment family are the *given* ones, and its density is the
solution's own regularized density trace. The `G₀` pinning is `rfl` at the construction and is
exposed because every ε-uniform reading of the pointwise constants needs it: `Density.CdefFlat`
and `Density.KdefPt` are read at the bundle's `G₀`, and without the equation to `EC.G0` there is
no scale-free name for them (`Limit/GlobalData/PtwiseUniform.lean`). Without them the all-zero bundle would satisfy the statement
(`run_acceleration.md` §7 records that failure twice, and `Limit.scatteringData_zero` is the live
precedent), so they are part of the theorem, not decoration.

Faithfulness: **weaker** — the bundle is inhabited at a solution of the *regularized* profile
equation, and eleven of its fifty-two fields are supplied by binders rather than proved here: the
`eq:P13-eps0` smallness regime `heps_le`, the two `ass:P00-potential` transcriptions `hW`/`hW'`,
and the eight solution-side clauses (`hvel`, `hreg`, `hL2`, `hfinA`, the datum pinning, the
pointwise envelope with its window-bounded budget, the smooth velocity fibres, the two-sided
equation and the window-uniform Gevrey envelope), each of which is a conclusion of
`Limit.exists_regProfileSolution_globalData13_unconditional` or of `Limit.gevWindow_of_solution`
and therefore inherits `Limit.barrier_regProfileHi`'s five disclosed departures. -/
theorem globalData13_of_solution (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {ε q0 C_W gamma Sf0 : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : (d : ℝ) < q0) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) {W : LatticeVec d → ℂ}
    (hWdec : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWmul : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W)
    (hWrpow : ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-2 : ℝ))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0) {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (heps_le : ε ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0)
    (S : RegProfileSolution P ε W) (hSf0 : S.f0 = f0)
    {Sb : ℝ → ℝ} (henv : ∀ t : ℝ, EnvBound q0 (Sb t) (S.a t 0))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => S.a t 0 k (xToEuclidean ζ)))
    (hf0env : EnvBound (q0 + 1) Sf0 (S.f0 0))
    (heqnR : ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => S.a s 0 k η) (regProfileRhs ε W S.f0 t (S.a t) 0 k η) t)
    (hinit0 : ∀ β : Fin d → ℕ, S.a 0 β = f_in β)
    (hvelS : ∀ t : ℝ, IsVelocityMomentFamily (S.a t))
    (hregS : ∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun ζ : X d =>
        ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * S.a tau 0 k (xToEuclidean ζ)))
    (hL2S : ∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
          (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ * ‖S.a tau α k ξ‖) ^ 2) volume)
    (hfinAS : ∀ tau ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
        (mixedCoeffUncurry (S.a tau α)) ≠ ⊤)
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α)) :
    ∃ GD : GlobalData13 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_W,
      GD.eps = ε ∧ GD.W = W ∧ GD.G0 = EC.G0 ∧ GD.fin = f_in ∧ GD.A = S.a
        ∧ GD.lamin = lam'
        ∧ ∀ (t : ℝ) (k : LatticeVec d),
            GD.rho t k = FieldTrace.densityTrace ε (S.a t 0) t k := by
  classical
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  -- the equilibrium's velocity fibre, read through the solution's own `f⁰`
  have hf0hatS : ∀ v : EuclideanSpace ℝ (Fin d), EC.f0hat v = S.f0 0 0 v := by
    intro v
    rw [hSf0]
    exact EC.hf0hat v
  have hf0contS : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => S.f0 0 0 ξ := by
    have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) => S.f0 0 0 ξ) = EC.f0hat :=
      funext fun v => (hf0hatS v).symm
    rw [hfun]
    exact EC.differentiable_f0hat.continuous
  have hf0hatc : Continuous EC.f0hat := EC.differentiable_f0hat.continuous
  -- P23 item H1: the order-`0` field is jointly continuous
  have hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => S.a p.1 0 m p.2 :=
    fun m => continuous_solution_in_time P hε hq0 hCW hgam hWdec S henv hSloc hsm hf0env heqnR m
  -- the resolvent
  obtain ⟨Res, hRmeas, hres, hid⟩ :=
    resolvent_fields_of_equilibriumClass P W hCW.le hgam hWdec EC
  -- the datum pinning, at the coefficient carrier
  have hinitfib : ∀ (k : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)),
      S.a 0 0 k ξ = f_in 0 k ξ := by
    intro k ξ
    rw [hinit0 0]
  -- the four source pieces, at the (A-i) pinning
  set Hin : ℝ → LatticeVec d → ℂ := fun t k => ∫ ξ : EuclideanSpace ℝ (Fin d),
    (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * (Pieps ε k : ℂ) * f_in 0 k ξ with hHindef
  set THLf : ℝ → LatticeVec d → ℂ := fun t k => Density.THL P ε W
    (fun tau k' => densityTrace ε (S.a tau 0) tau k') (fun tau => S.a tau 0)
    (fun k' xi => ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)) t k with hTHLdef
  set Tnlf : ℝ → LatticeVec d → ℂ := fun t k => Density.Tnl P ε W
    (fun tau k' => densityTrace ε (S.a tau 0) tau k') (fun tau => S.a tau 0)
    (fun k' xi => ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)) t k with hTnldef
  set Hdeff : ℝ → LatticeVec d → ℂ := fun t k => ∫ tau in Set.Ioc (0 : ℝ) t,
    (Density.Kflat ε W EC.f0hat (t - tau) k - Density.Kern W EC.f0hat (t - tau) k)
      * densityTrace ε (S.a tau 0) tau k with hHdefdef
  -- I2: the Volterra equation at the pinned pieces
  have hvolt := hvolt_of_solution P hε hd hCW hgam hWdec S henv hSloc hcont hf0env hf0contS
    hf0hatS hinitfib Hin THLf Tnlf Hdeff (fun t k => rfl) (fun t k => rfl) (fun t k => rfl)
    (fun t k => rfl)
  -- I3–I7 and H2/H4
  have hrhomeas := measurable_densityTrace_of_solution P hε hd hCW hgam hWdec S henv hSloc hsm
    hf0env heqnR
  have hHinmeas := measurable_Hin_of_initialClass P hε IC
  have hreact := fun k : LatticeVec d =>
    measurable_THL_Tnl_of_solution P hε hd W (b := fun t => S.a t 0) henv hSloc hcont k
  have hHdefmeas := fun k : LatticeVec d =>
    measurable_Hdef_of_solution (b := fun t => S.a t 0) hε hd W henv hSloc hcont S.hf0hom
    hf0contS hf0hatS k
  have hHmeas := fun k : LatticeVec d =>
    measurable_H_of_solution P (b := fun t => S.a t 0) hε hd W henv hSloc hcont S.hf0hom
    hf0contS hf0hatS IC k
  have hint := integrableOn_rho_H_of_solution (b := fun t => S.a t 0) hε hd W henv hSloc hcont
    hf0hatc (fun t k => Hin t k + THLf t k + Tnlf t k + Hdeff t k) hvolt
  have hV := fun k : LatticeVec d =>
    measurable_Vsum_of_solution P (b := fun t => S.a t 0) hε hd henv hSloc hcont k
  have hfinRho := hfinRho_of_solution P hq hε hε1 S hvelS hregS hL2S hfinAS hgev
  refine ⟨{ eps := ε
            G0 := EC.G0
            Mbd := EC.C_f0
            W := W
            f0hat := EC.f0hat
            gradf0hat := EC.gradf0hat
            Res := Res
            rho := fun t k => densityTrace ε (S.a t 0) t k
            H := fun t k => Hin t k + THLf t k + Tnlf t k + Hdeff t k
            Hin := Hin
            THLf := THLf
            Tnlf := Tnlf
            Hdeff := Hdeff
            fin := f_in
            A := S.a
            heps_pos := hε
            heps_le := heps_le
            hW := hWmul
            hW' := hWrpow
            hgrad := EC.hgrad
            hG0bd := EC.hG0bd
            hf0meas := EC.hf0meas
            hf0bd := EC.hf0bd
            hres := hres
            hRmeas := hRmeas
            hid := hid
            hrhomeas := hrhomeas
            hHmeas := hHmeas
            hHinmeas := hHinmeas
            hTHLmeas := fun k => (hreact k).1
            hTnlmeas := fun k => (hreact k).2
            hHdefmeas := hHdefmeas
            hrhoint := hint.1
            hHint := hint.2
            hvolt := hvolt
            hHsplit := fun t k => rfl
            hfinRho := hfinRho
            lamin := lam'
            hlaminlo := IC.hlamlo
            hlaminhi := IC.hlamhi
            hvelin := IC.hvelin
            hregin := IC.hregin
            hL2in := IC.hL2in
            hintin := fun k η => IC.hintin hε k η
            hbddin := IC.hbddin
            hHinf := fun t k => rfl
            hvel := fun tau _ => hvelS tau
            hreg := hregS
            hL2 := hL2S
            hfinA := hfinAS
            hV := hV
            hTnlf_eq := fun t' k' =>
              Density.Tnl_eq_hsplit_rhs P ε W
                (fun tau k'' => densityTrace ε (S.a tau 0) tau k'') S.a t' k'
            hHdeff_eq := fun t k => rfl
            hTHLf_eq := fun t' k' => rfl
            hinit := fun α _ => congrArg mixedCoeffUncurry (hinit0 α) },
    rfl, rfl, rfl, rfl, rfl, rfl, fun t k => rfl⟩

end

end Limit

end LandauDamping
