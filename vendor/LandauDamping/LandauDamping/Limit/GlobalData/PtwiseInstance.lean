import LandauDamping.Gevrey.GlobalClosure.Derived
import LandauDamping.Limit.GlobalData.PtwiseReaction
import LandauDamping.Limit.GlobalData.PtwiseTransport
import LandauDamping.Limit.GlobalData.PtwiseDefect
import LandauDamping.Limit.GlobalData.PtwiseField

/-!
# R6/R7 Stage A, wiring — `lem:Ptwise` **at the constructed solution**

`Limit.ptwise_density_bound` (`PtwiseDensity.lean`) assembles BMM's pointwise density estimate
from five terms, of which three — the reaction term, the transport/remainder term and the
regularization defect — enter as explicitly shaped hypotheses `hreac`, `htr`, `hdef`. Each of the
three is *proved* (`Limit.rhoPtSq_THL_le`, `Limit.rhoPtSq_Tnl_le`, `Limit.rhoPtSq_Hdef_le`, with
`Limit.hreac_of_bounds` / `htr_of_bounds` / `hdef_of_bounds` putting them in the required shape),
but until this module nothing **supplied** them: the assembled bound was a true statement that no
declaration exercised, which is the vacuity risk register entry `MATH-R6R7-ptwise-column` stayed
open on.

This module closes that residual. `Limit.exists_ptwise_density_bound_of_globalData` instantiates
`ptwise_density_bound` at `LandauDamping.GlobalData` — the *same* bundle
`LandauDamping.global_bound` (`thm:P14-main`) consumes and `Limit.exists_globalData_of_classes`
constructs — discharging all three hypotheses from the bundle's own fields, exactly as
`Limit.exists_densityImprovementAt_uniform` discharges the `L²`-in-time ones. Nothing is left
abstract: the reaction, transport and defect terms are the bundle's `THLf`, `Tnlf` and `Hdeff`,
pinned to their defining formulas by `GlobalData13.hTHLf_eq`, `hTnlf_eq` and `hHdeff_eq`.

## What the two bootstrap inputs are

Both consequences are stated *given* the two bootstrap bounds

    Rho_ε(T) ≤ B_ρ·ε₀ ,     Ener_ε(T) ≤ E ,

which is precisely the pair `LandauDamping.global_bound` produces at the bundle (with
`B_ρ = 2K_ρ` and `E = 2K_E·ε_*`, both constants of the standing data, fixed before `ε₀`). They
are hypotheses here rather than re-derived so that this module does not repeat the closure; the
point is that the caller who has `global_bound`'s conclusion has them.

## ⚠ The one place the conclusion is `a.e.` and not `∀ t`

BMM states `lem:Ptwise` at **every** `t ∈ [0,T★]`. The conclusion here holds for **almost every**
`t ∈ (0,T]`, and that is not a loss in the estimate — every one of the five terms is bounded at
every `t` — but in the Volterra equation: `GlobalData13.hvolt` (P13's H23) states the density's
own Duhamel identity only `∀ᵐ t`, and `Volterra.Resolvent.volterra_solve` therefore returns the
resolvent form `ρ̂ = H + R∗H` only `∀ᵐ t`. There is no stronger form of that identity anywhere in
this repository, at the bundle or at the solution. Since `LatticeVec d` is countable the mode-wise
null sets union to one null set (`MeasureTheory.ae_all_iff`), so the statement is a single
`∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T))`.

## Constants, and why the bundle is quantified **inside** the existential

`K` is bound **before** `ε₀`, before `T` and — since R10's field-damping carrier packet — before
the bundle itself. It depends only on `(d, P, C_R, γ, C_W, C_W')`, on the Gevrey budget `G₀` the
bundle is *pinned to* (`GD.data13.G0 = G₀`), and on the two bootstrap constants `B_ρ` and `E`.
Every one of those is a datum-side quantity: none of them moves with the regularization scale.

The bundle's own scale `ε = GD.data13.eps` appeared in the earlier form of these constants — in
`Density.CdefFlat P C_W' G₀ · ε · B_ρ` and in `ε²·Density.KdefPt P C_W' G₀ · B_ρ²` — and it is
spent here against `ε ≤ 1` rather than carried. That single change is what turns
`∀ GD, ∃ K` into `∃ K, ∀ GD`, which is what
`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` carrier (b) needs: a field bound
whose constant is chosen before the scale, hence one that survives `ε → 0`. The `ε₀²` on the right
is genuine for the same reason it always was: no constant in it grows as `ε₀ → 0`.

## Interval and regime

`0 < T`, `0 ≤ ε₀`, and `t` ranges over `(0,T]`. The bundle's regularization obeys `0 < ε` (a
field) and `ε ≤ 1` (a hypothesis, as in `Limit.global_bound_of_classes`). Standing:
`0 < d`, `d < 2⌊m⌋`, `P.a < P.s`, `P.a < (3P.s−1)/2`, `0 < γ`, `0 < C_W`, `0 ≤ C_W'`. No bound on
`C_R` is needed: the resolvent's own constant enters only through `GlobalData13.hres`, whose
`ResDecay` already carries `0 ≤ C_R` at every nonzero mode.

## Source

BMM arXiv:1311.2870 `lem:Ptwise` (`:1802-1912`), assembled in
`LandauDamping/Limit/GlobalData/PtwiseDensity.lean`; `cleanLD.tex` `thm:MV` (`:142-153`) for the
field clause. Register entries `_formalization/deferrals.yaml#MATH-R6R7-ptwise-column` and
`#MATH-MAIN-quantitative-endpoints`.

## Main theorems

* `Limit.nb_source_le_of_globalData` — `N_b[H](T) ≤ B_H·ε₀`, the Volterra source's `L²`-in-time
  mass at the bundle, from `assembly_flat`'s own four summand bounds, at a `B_H` chosen before the
  bundle.
* `Limit.exists_ptwise_density_bound_of_globalData` — `lem:Ptwise` at the constructed solution, at
  a `K` chosen before the bundle.
* `Limit.exists_fieldPtSq_bound_of_globalData` — R7's field estimate at the constructed solution,
  at a `K_F` chosen before the bundle. This is the scale-free field constant R10's carrier (b)
  needs.
-/

open MeasureTheory CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox

open scoped ENNReal

namespace LandauDamping

namespace Limit

noncomputable section

variable {d : ℕ}

/-! ## The two defect constants are nonnegative at a nonnegative Gevrey budget

Both are read at the *pinned* budget `G₀` rather than at a bundle's own `GD.data13.G0`, which is
what lets them be named before any bundle exists. -/

/-- `0 ≤ C^♭_def` at `0 ≤ C_W'` and `0 ≤ G₀` — `eq:P11-Cdefflat` is a product of nonnegative
factors, the only nonobvious one being `Λ₀ ≥ 0` (`Density.Lam0_nonneg`). -/
theorem cdefFlat_nonneg (P : LDParameters d) {C_W' G0 : ℝ} (hCW'0 : 0 ≤ C_W')
    (hG00 : 0 ≤ G0) : 0 ≤ Density.CdefFlat P C_W' G0 := by
  have hL : (0 : ℝ) ≤ Density.Lam0 P C_W' G0 := Density.Lam0_nonneg P hCW'0 hG00
  have hlam : (0 : ℝ) < P.lam1 - lam P 0 := Density.lam1_sub_lam_zero_pos P
  have hbase : (0 : ℝ) < 2 / (P.lam1 - lam P 0) := by positivity
  have hpow : (0 : ℝ) < (2 / (P.lam1 - lam P 0)) ^ (1 / P.sstar) :=
    Real.rpow_pos_of_pos hbase _
  have hsstar : (0 : ℝ) < P.sstar := Density.sstar_pos P
  have hgam : (0 : ℝ) < Real.Gamma (1 + 1 / P.sstar) := Real.Gamma_pos_of_pos (by positivity)
  rw [Density.CdefFlat]
  positivity

/-- `0 ≤ K^pt_def = Λ₀·C^♭_def` at `0 ≤ C_W'` and `0 ≤ G₀`. -/
theorem kdefPt_nonneg (P : LDParameters d) {C_W' G0 : ℝ} (hCW'0 : 0 ≤ C_W')
    (hG00 : 0 ≤ G0) : 0 ≤ Density.KdefPt P C_W' G0 := by
  rw [Density.KdefPt]
  exact mul_nonneg (Density.Lam0_nonneg P hCW'0 hG00) (cdefFlat_nonneg P hCW'0 hG00)

/-! ## The Volterra source's mass at the bundle -/

/-- **`N_b[H](T) ≤ B_H·ε₀` at the constructed solution.**

`Limit.ptwise_density_bound`'s background term is a resolvent convolution `R∗H` against the
Volterra **source** `H`, so what it consumes is `N_b[H]`, not `N_b[ρ̂]`. This is the same
four-summand estimate `Density.assembly_flat` performs internally (`Assembly.lean:393-426`),
stopped one step before the resolvent reduction and read off at the bundle:

    N_b[H] ≤ N_b[H^in] + N_b[T_HL] + N_b[T_nl] + N_b[H^def]
           ≤ C_in·ε₀ + (C⁽⁰⁾+C⁽¹⁾+C_nl)·B_ρ·E·ε₀ + C^♭_def·ε·B_ρ·ε₀ .

The witness `B_H` is bound before `ε₀`, before `T` **and before the bundle**: the scale-carrying
summand `C^♭_def·ε·B_ρ` is spent against `ε ≤ 1` and replaced by `C^♭_def·B_ρ`, so `B_H` is a
function of the datum-side scalars `(d, P, C_W, C_W', G₀, B_ρ, E)` alone. The bundle is asked only
to obey `ε ≤ 1` and to carry the pinned Gevrey budget `GD.data13.G0 = G₀`.

Interval and regime: every `T > 0`, every `ε₀ ≥ 0`, every bundle with `0 < ε ≤ 1` (the positivity
is a field of the bundle) and `G₀`-pinned; `d < 2⌊m⌋`, `P.a < P.s`, `P.a < (3P.s−1)/2`,
`0 < C_W`, `0 ≤ C_W'`, `0 ≤ G₀`. -/
theorem nb_source_le_of_globalData (P : LDParameters d) (C_R gamma : ℝ)
    {C_W C_W' G0 : ℝ}
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    (hCW0 : 0 < C_W) (hCW'0 : 0 ≤ C_W') (hG00 : 0 ≤ G0)
    {Brho Enr : ℝ} (hBrho : 0 ≤ Brho) (hEnr : 0 ≤ Enr) :
    ∃ Bh : ℝ, 0 ≤ Bh ∧
      ∀ {Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ}
        (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2),
        GD.data13.eps ≤ 1 → GD.data13.G0 = G0 → ∀ mu : ℝ,
        GD.data13.lamin ≤ mu → mu ≤ P.lam1 →
        ∀ eps0 T : ℝ, 0 ≤ eps0 → 0 < T →
          SmallDataAt P mu GD.fincoeff eps0 →
          Rho_eps P GD.rhohat T ≤ Brho * eps0 →
          Ener_eps P GD.fcoeff T ≤ Enr →
          Volterra.Resolvent.Nb P T GD.data13.H ≤ ENNReal.ofReal (Bh * eps0) := by
  classical
  obtain ⟨N0, N1, hN00, hN10, hNTHL⟩ := Density.Nb_THL_le P P.hd hq hathr C_W'
  have hCdef0 : (0 : ℝ) ≤ Density.CdefFlat P C_W' G0 := cdefFlat_nonneg P hCW'0 hG00
  have hCin0 : (0 : ℝ) ≤ Density.Cin d (Nat.floor P.m) P :=
    (Density.Cin_pos d (Nat.floor P.m) P hq).le
  have hCnl0 : (0 : ℝ) ≤ Density.Cnl d (Nat.floor P.m) P C_W :=
    (Density.Cnl_pos d (Nat.floor P.m) P hq has hCW0).le
  have hBhnn : (0 : ℝ) ≤ Density.Cin d (Nat.floor P.m) P
      + (N0 + N1 + Density.Cnl d (Nat.floor P.m) P C_W) * Brho * Enr
      + Density.CdefFlat P C_W' G0 * Brho := by
    have h1 : (0 : ℝ) ≤ (N0 + N1 + Density.Cnl d (Nat.floor P.m) P C_W) * Brho * Enr :=
      mul_nonneg (mul_nonneg (by linarith) hBrho) hEnr
    have h2 : (0 : ℝ) ≤ Density.CdefFlat P C_W' G0 * Brho := mul_nonneg hCdef0 hBrho
    linarith
  refine ⟨Density.Cin d (Nat.floor P.m) P
      + (N0 + N1 + Density.Cnl d (Nat.floor P.m) P C_W) * Brho * Enr
      + Density.CdefFlat P C_W' G0 * Brho, hBhnn, ?_⟩
  intro Cstar Csharp Cflat CT kap Cb1 Cb2 GD heps1 hG0eq mu hmu hmuhi eps0 T heps00 hT
    hsmall hRho hEner
  have hε0 : (0 : ℝ) < GD.data13.eps := GD.data13.heps_pos
  have hBeps : (0 : ℝ) ≤ Brho * eps0 := mul_nonneg hBrho heps00
  have hNbne : Volterra.Resolvent.Nb P T GD.rhohat ≠ ⊤ := GD.Nb_ne_top hT.le
  have hNbrho : Volterra.Resolvent.Nb P T GD.data13.rho ≤ ENNReal.ofReal (Brho * eps0) := by
    have h : Volterra.Resolvent.Nb P T GD.rhohat ≤ ENNReal.ofReal (Brho * eps0) := by
      rw [ENNReal.le_ofReal_iff_toReal_le hNbne hBeps, ← GD.Rho_eps_eq_Nb_toReal hT.le]
      exact hRho
    exact h
  have hEner0 : (0 : ℝ)
      ≤ Ener_eps P (fun t α => mixedCoeffUncurry (GD.data13.A t α)) T :=
    Ener_eps_nonneg P _ T
  have hEner' : Ener_eps P (fun t α => mixedCoeffUncurry (GD.data13.A t α)) T ≤ Enr := hEner
  have hbddE := GD.bddAbove_enerFun hT.le
  -- the "constant × N_b[ρ̂] × Ener" summands, collapsed once
  have key : ∀ (X : ℝ → LatticeVec d → ℂ) (c : ℝ), 0 ≤ c →
      Volterra.Resolvent.Nb P T X ≤ ENNReal.ofReal c * Volterra.Resolvent.Nb P T GD.data13.rho
          * ENNReal.ofReal (Ener_eps P (fun t α => mixedCoeffUncurry (GD.data13.A t α)) T) →
      Volterra.Resolvent.Nb P T X ≤ ENNReal.ofReal (c * Brho * Enr * eps0) := by
    intro X c hc hX
    refine le_trans hX ?_
    refine le_trans (mul_le_mul' (mul_le_mul' le_rfl hNbrho)
      (ENNReal.ofReal_le_ofReal hEner')) (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ c * (Brho * eps0))]
    congr 1
    ring
  -- the four summand bounds, exactly `Density.assembly_flat`'s
  have hHinle : Volterra.Resolvent.Nb P T GD.data13.Hin
      ≤ ENNReal.ofReal (Density.Cin d (Nat.floor P.m) P * eps0) :=
    Density.Nb_Hin_flat_le P hq hε0 heps1 T GD.data13.hlaminlo hmu hmuhi
      GD.data13.fin eps0 hsmall GD.data13.hvelin
      GD.data13.hregin GD.data13.hL2in GD.data13.hintin GD.data13.hbddin GD.data13.Hin
      GD.data13.hHinf
  have hfunTHL : GD.data13.THLf = Density.THL P GD.data13.eps GD.data13.W GD.data13.rho
      (fun tau => GD.data13.A tau 0)
      (fun k'' xi => ((Pieps GD.data13.eps k'' * sepsSymbol GD.data13.eps k'' xi : ℝ) : ℂ)) := by
    funext t' k'
    exact GD.data13.hTHLf_eq t' k'
  have hTHLraw := hNTHL GD.data13.eps hε0 heps1 GD.data13.W GD.data13.rho GD.data13.A
    (fun k'' xi => ((Pieps GD.data13.eps k'' * sepsSymbol GD.data13.eps k'' xi : ℝ) : ℂ))
    (Density.prefactorHyp_of_rpow GD.data13.hW')
    (fun k'' xi => Density.norm_flatRegularizer_le_one GD.data13.eps k'' xi)
    T hT
    (fun tau htau => GD.data13.hvel tau (Set.mem_Ici.mpr htau.1))
    (fun tau htau => GD.data13.hreg tau (Set.mem_Ici.mpr htau.1))
    (fun tau htau => GD.data13.hL2 tau (Set.mem_Ici.mpr htau.1))
    (fun tau htau => GD.data13.hfinA tau (Set.mem_Ici.mpr htau.1))
    hbddE GD.data13.hrhomeas
  have hTHLle : Volterra.Resolvent.Nb P T GD.data13.THLf
      ≤ ENNReal.ofReal ((N0 + N1) * Brho * Enr * eps0) := by
    refine key _ _ (by linarith) ?_
    rw [hfunTHL]
    refine le_trans hTHLraw (mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl)
    rw [ENNReal.ofReal_add hN00 hN10]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by nlinarith))
  have hTnlle : Volterra.Resolvent.Nb P T GD.data13.Tnlf
      ≤ ENNReal.ofReal (Density.Cnl d (Nat.floor P.m) P C_W * Brho * Enr * eps0) :=
    key _ _ hCnl0
      (Density.Nb_easy_flat_le P hq has hε0 heps1 GD.data13.W GD.data13.rho GD.data13.hW
        GD.data13.A
        (fun tau htau => GD.data13.hvel tau (Set.mem_Ici.mpr htau.1))
        (fun tau htau => GD.data13.hreg tau (Set.mem_Ici.mpr htau.1))
        (fun tau htau => GD.data13.hL2 tau (Set.mem_Ici.mpr htau.1))
        (fun tau htau => GD.data13.hfinA tau (Set.mem_Ici.mpr htau.1))
        hbddE GD.data13.hrhomeas GD.data13.hV GD.data13.Tnlf GD.data13.hTnlf_eq)
  -- the defect summand: this is the one place `ε` used to survive into the constant, and the
  -- one place `ε ≤ 1` is spent to remove it
  have hCdefGD : (0 : ℝ) ≤ Density.CdefFlat P C_W' GD.data13.G0 := by
    rw [hG0eq]; exact hCdef0
  have hHdefraw : Volterra.Resolvent.Nb P T GD.data13.Hdeff
      ≤ ENNReal.ofReal (Density.CdefFlat P C_W' GD.data13.G0 * GD.data13.eps
          * Brho * eps0) := by
    have hraw := Density.Nb_defect_le P hε0 heps1 GD.data13.W GD.data13.hW' GD.data13.hgrad
      GD.data13.hG0bd GD.data13.hrhomeas hNbne GD.data13.hHdeff_eq
    refine le_trans hraw (le_trans (mul_le_mul' le_rfl hNbrho) (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (mul_nonneg hCdefGD hε0.le)]
    congr 1
    ring
  have hHdefle : Volterra.Resolvent.Nb P T GD.data13.Hdeff
      ≤ ENNReal.ofReal (Density.CdefFlat P C_W' G0 * Brho * eps0) := by
    refine le_trans hHdefraw (ENNReal.ofReal_le_ofReal ?_)
    rw [hG0eq]
    nlinarith [mul_nonneg (mul_nonneg hCdef0 hBrho) heps00, sub_nonneg.mpr heps1, hε0.le]
  -- Minkowski across the four-way split of the source
  have hA1meas : ∀ k : LatticeVec d,
      Measurable fun t => GD.data13.Hin t k + GD.data13.THLf t k := fun k =>
    (GD.data13.hHinmeas k).add (GD.data13.hTHLmeas k)
  have hA2meas : ∀ k : LatticeVec d,
      Measurable fun t => (GD.data13.Hin t k + GD.data13.THLf t k) + GD.data13.Tnlf t k :=
    fun k => (hA1meas k).add (GD.data13.hTnlmeas k)
  have hsplitH : Volterra.Resolvent.Nb P T GD.data13.H
      ≤ Volterra.Resolvent.Nb P T GD.data13.Hin + Volterra.Resolvent.Nb P T GD.data13.THLf
        + Volterra.Resolvent.Nb P T GD.data13.Tnlf
        + Volterra.Resolvent.Nb P T GD.data13.Hdeff := by
    have h1 : Volterra.Resolvent.Nb P T (fun t k => GD.data13.Hin t k + GD.data13.THLf t k)
        ≤ Volterra.Resolvent.Nb P T GD.data13.Hin + Volterra.Resolvent.Nb P T GD.data13.THLf :=
      Density.Nb_add_le P GD.data13.hHinmeas GD.data13.hTHLmeas (fun t k => rfl)
    have h2 : Volterra.Resolvent.Nb P T
          (fun t k => (GD.data13.Hin t k + GD.data13.THLf t k) + GD.data13.Tnlf t k)
        ≤ Volterra.Resolvent.Nb P T (fun t k => GD.data13.Hin t k + GD.data13.THLf t k)
          + Volterra.Resolvent.Nb P T GD.data13.Tnlf :=
      Density.Nb_add_le P hA1meas GD.data13.hTnlmeas (fun t k => rfl)
    have h3 : Volterra.Resolvent.Nb P T GD.data13.H
        ≤ Volterra.Resolvent.Nb P T
            (fun t k => (GD.data13.Hin t k + GD.data13.THLf t k) + GD.data13.Tnlf t k)
          + Volterra.Resolvent.Nb P T GD.data13.Hdeff :=
      Density.Nb_add_le P hA2meas GD.data13.hHdefmeas (fun t k => GD.data13.hHsplit t k)
    calc Volterra.Resolvent.Nb P T GD.data13.H
        ≤ Volterra.Resolvent.Nb P T
            (fun t k => (GD.data13.Hin t k + GD.data13.THLf t k) + GD.data13.Tnlf t k)
          + Volterra.Resolvent.Nb P T GD.data13.Hdeff := h3
      _ ≤ (Volterra.Resolvent.Nb P T (fun t k => GD.data13.Hin t k + GD.data13.THLf t k)
            + Volterra.Resolvent.Nb P T GD.data13.Tnlf)
          + Volterra.Resolvent.Nb P T GD.data13.Hdeff := add_le_add h2 le_rfl
      _ ≤ ((Volterra.Resolvent.Nb P T GD.data13.Hin
              + Volterra.Resolvent.Nb P T GD.data13.THLf)
            + Volterra.Resolvent.Nb P T GD.data13.Tnlf)
          + Volterra.Resolvent.Nb P T GD.data13.Hdeff := add_le_add (add_le_add h1 le_rfl) le_rfl
  -- collect the four reals into one `ENNReal.ofReal`
  have hc1 : (0 : ℝ) ≤ Density.Cin d (Nat.floor P.m) P * eps0 := by positivity
  have hc2 : (0 : ℝ) ≤ (N0 + N1) * Brho * Enr * eps0 := by positivity
  have hc3 : (0 : ℝ) ≤ Density.Cnl d (Nat.floor P.m) P C_W * Brho * Enr * eps0 := by positivity
  have hc4 : (0 : ℝ) ≤ Density.CdefFlat P C_W' G0 * Brho * eps0 :=
    mul_nonneg (mul_nonneg hCdef0 hBrho) heps00
  calc Volterra.Resolvent.Nb P T GD.data13.H
      ≤ Volterra.Resolvent.Nb P T GD.data13.Hin + Volterra.Resolvent.Nb P T GD.data13.THLf
        + Volterra.Resolvent.Nb P T GD.data13.Tnlf
        + Volterra.Resolvent.Nb P T GD.data13.Hdeff := hsplitH
    _ ≤ ENNReal.ofReal (Density.Cin d (Nat.floor P.m) P * eps0)
        + ENNReal.ofReal ((N0 + N1) * Brho * Enr * eps0)
        + ENNReal.ofReal (Density.Cnl d (Nat.floor P.m) P C_W * Brho * Enr * eps0)
        + ENNReal.ofReal (Density.CdefFlat P C_W' G0 * Brho * eps0) :=
      add_le_add (add_le_add (add_le_add hHinle hTHLle) hTnlle) hHdefle
    _ = ENNReal.ofReal ((Density.Cin d (Nat.floor P.m) P
          + (N0 + N1 + Density.Cnl d (Nat.floor P.m) P C_W) * Brho * Enr
          + Density.CdefFlat P C_W' G0 * Brho) * eps0) := by
        rw [← ENNReal.ofReal_add hc1 hc2, ← ENNReal.ofReal_add (by linarith) hc3,
          ← ENNReal.ofReal_add (by linarith) hc4]
        congr 1
        ring

/-! ## `lem:Ptwise` at the constructed solution -/

/-- **BMM's `lem:Ptwise`, at the solution this project constructs.**

    ‖A ρ̂_ε(t)‖²_{ℓ²_k} ≤ K·⟨t⟩·ε₀²    for a.e. `t ∈ (0,T]`,

with `ρ̂_ε = GD.rhohat` the bundle's own density — the same one `Rho_ε` is formed from and the
same one `LandauDamping.global_bound` bounds. Every hypothesis of `Limit.ptwise_density_bound`
is discharged from `GlobalData13`'s fields; in particular the three that were carried abstractly,
`hreac`, `htr` and `hdef`, are supplied by `Limit.rhoPtSq_THL_le`, `Limit.rhoPtSq_Tnl_le` and
`Limit.rhoPtSq_Hdef_le` at the bundle's `THLf`, `Tnlf` and `Hdeff`.

`a.e.` and not `∀ t`: see the module docstring — the Volterra identity itself is only `∀ᵐ t`
(`GlobalData13.hvolt`), and nothing in this repository states it pointwise.

The bundle is quantified **inside** the existential: `K` is a function of
`(d, P, C_R, γ, C_W, C_W', G₀, B_ρ, E)`, and the scale enters only through the two hypotheses
`GD.data13.eps ≤ 1` and `GD.data13.G0 = G₀`. See the module docstring for why that binder order is
the whole point.

Interval and regime: every `T > 0`, every `ε₀ ≥ 0`, `t` over `(0,T]`; every bundle with
`0 < ε ≤ 1` and `G₀`-pinned; `0 < d`, `d < 2⌊m⌋`, `P.a < P.s`, `P.a < (3P.s−1)/2`, `0 < γ`,
`0 < C_W`, `0 ≤ C_W'`, `0 ≤ G₀`. -/
theorem exists_ptwise_density_bound_of_globalData (P : LDParameters d) (C_R gamma : ℝ)
    {C_W C_W' G0 : ℝ}
    (hd : 0 < d) (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2)
    (hg : 0 < gamma) (hCW0 : 0 < C_W) (hCW'0 : 0 ≤ C_W') (hG00 : 0 ≤ G0)
    {Brho Enr : ℝ} (hBrho : 0 ≤ Brho) (hEnr : 0 ≤ Enr) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ}
        (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2),
        GD.data13.eps ≤ 1 → GD.data13.G0 = G0 → ∀ mu : ℝ,
        GD.data13.lamin ≤ mu → mu ≤ P.lam1 →
        ∀ eps0 T : ℝ, 0 ≤ eps0 → 0 < T →
          SmallDataAt P mu GD.fincoeff eps0 →
          Rho_eps P GD.rhohat T ≤ Brho * eps0 →
          Ener_eps P GD.fcoeff T ≤ Enr →
          ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
            rhoPtSq P GD.rhohat t ≤ ENNReal.ofReal (K * jbr t * eps0 ^ 2) := by
  classical
  obtain ⟨R0, R1, hR00, hR10, hRmain⟩ := rhoPtSq_THL_le P hd hq hathr C_W'
  obtain ⟨Ktr0, hKtr00, hTrmain⟩ := rhoPtSq_Tnl_le P hq has (C_W := C_W) hCW0.le
  obtain ⟨Bh, hBh0, hBhmain⟩ :=
    nb_source_le_of_globalData P C_R gamma hq has hathr hCW0 hCW'0 hG00 hBrho hEnr
  have hKdefpt0 : (0 : ℝ) ≤ Density.KdefPt P C_W' G0 := kdefPt_nonneg P hCW'0 hG00
  -- the five slots of `K₄`
  have hslot1 : (0 : ℝ) ≤ CinPt d (Nat.floor P.m) P ^ 2 := sq_nonneg _
  have hslot2 : (0 : ℝ) ≤ KbgPt P C_R gamma * Bh ^ 2 :=
    mul_nonneg (KbgPt_nonneg P hg) (sq_nonneg _)
  have hslot3 : (0 : ℝ) ≤ ((R0 + R1) * Brho * Enr) ^ 2 := sq_nonneg _
  have hslot4 : (0 : ℝ) ≤ Ktr0 * Brho ^ 2 * Enr ^ 2 := by positivity
  have hslot5 : (0 : ℝ) ≤ Density.KdefPt P C_W' G0 * Brho ^ 2 :=
    mul_nonneg hKdefpt0 (sq_nonneg _)
  refine ⟨K4Pt (CinPt d (Nat.floor P.m) P ^ 2) (KbgPt P C_R gamma * Bh ^ 2)
      (((R0 + R1) * Brho * Enr) ^ 2) (Ktr0 * Brho ^ 2 * Enr ^ 2)
      (Density.KdefPt P C_W' G0 * Brho ^ 2),
    by rw [K4Pt]; linarith, ?_⟩
  intro Cstar Csharp Cflat CT kap Cb1 Cb2 GD heps1 hG0eq mu hmu hmuhi eps0 T heps00 hT
    hsmall hRho hEner
  have hε0 : (0 : ℝ) < GD.data13.eps := GD.data13.heps_pos
  have hG0GD : (0 : ℝ) ≤ GD.data13.G0 := by rw [hG0eq]; exact hG00
  have hBeps : (0 : ℝ) ≤ Brho * eps0 := mul_nonneg hBrho heps00
  have hNbne : Volterra.Resolvent.Nb P T GD.data13.rho ≠ ⊤ := GD.Nb_ne_top hT.le
  have hNbrho : Volterra.Resolvent.Nb P T GD.data13.rho ≤ ENNReal.ofReal (Brho * eps0) := by
    have h : Volterra.Resolvent.Nb P T GD.rhohat ≤ ENNReal.ofReal (Brho * eps0) := by
      rw [ENNReal.le_ofReal_iff_toReal_le (GD.Nb_ne_top hT.le) hBeps,
        ← GD.Rho_eps_eq_Nb_toReal hT.le]
      exact hRho
    exact h
  have hEner0 : (0 : ℝ)
      ≤ Ener_eps P (fun t α => mixedCoeffUncurry (GD.data13.A t α)) T :=
    Ener_eps_nonneg P _ T
  have hEner' : Ener_eps P (fun t α => mixedCoeffUncurry (GD.data13.A t α)) T ≤ Enr := hEner
  have hbddE := GD.bddAbove_enerFun hT.le
  -- the Volterra source's mass, and the finiteness the resolvent step consumes
  have hNbH : Volterra.Resolvent.Nb P T GD.data13.H ≤ ENNReal.ofReal (Bh * eps0) :=
    hBhmain GD heps1 hG0eq mu hmu hmuhi eps0 T heps00 hT hsmall hRho hEner
  have hNbHne : Volterra.Resolvent.Nb P T GD.data13.H ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNbH
  have hHfin : ∀ k : LatticeVec d, k ≠ 0 →
      Volterra.Resolvent.NbSqMode P T GD.data13.H k ≠ (⊤ : ℝ≥0∞) :=
    fun k hk => Volterra.Resolvent.NbSqMode_ne_top P hNbHne hk
  -- `prop:P10-volterra` at the bundle: the resolvent form, `∀ᵐ t`
  have hKint : ∀ k : LatticeVec d, k ≠ 0 →
      IntegrableOn (fun t => Density.Kern GD.data13.W GD.data13.f0hat t k) (Set.Ioc 0 T) :=
    fun k _ => Density.integrableOn_Kern GD.data13.W GD.data13.hf0meas GD.data13.hf0bd hT.le k
  have hae := Volterra.Resolvent.volterra_solve T hT GD.data13.hres GD.data13.hRmeas
    GD.data13.hid hKint (GD.data13.hrhoint T hT) (GD.data13.hHint T hT) (GD.data13.hvolt T hT)
  have hae' : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), ∀ k : LatticeVec d, k ≠ 0 →
      GD.data13.rho t k = GD.data13.H t k
        + Volterra.Resolvent.resConv GD.data13.Res GD.data13.H t k := by
    rw [MeasureTheory.ae_all_iff]
    intro k
    by_cases hk : k = 0
    · exact Filter.Eventually.of_forall fun _ hk' => absurd hk hk'
    · exact (hae k hk).mono fun _ ht _ => ht
  -- the reaction term's identification, `t`-independent
  have hfunTHL : GD.data13.THLf = Density.THL P GD.data13.eps GD.data13.W GD.data13.rho
      (fun tau => GD.data13.A tau 0)
      (fun k'' xi => ((Pieps GD.data13.eps k'' * sepsSymbol GD.data13.eps k'' xi : ℝ) : ℂ)) := by
    funext t' k'
    exact GD.data13.hTHLf_eq t' k'
  filter_upwards [hae', self_mem_ae_restrict measurableSet_Ioc] with t hstep htmem
  -- item 4: the reaction term at this `t`
  have hreac : rhoPtSq P GD.data13.THLf t
      ≤ ENNReal.ofReal (((R0 + R1) * Brho * Enr) ^ 2 * jbr t * eps0 ^ 2) := by
    have hraw := hRmain GD.data13.eps hε0 heps1 GD.data13.W GD.data13.rho GD.data13.A
      (fun k'' xi => ((Pieps GD.data13.eps k'' * sepsSymbol GD.data13.eps k'' xi : ℝ) : ℂ))
      (Density.prefactorHyp_of_rpow GD.data13.hW')
      (fun k'' xi => Density.norm_flatRegularizer_le_one GD.data13.eps k'' xi)
      T hT
      (fun tau htau => GD.data13.hvel tau (Set.mem_Ici.mpr htau.1))
      (fun tau htau => GD.data13.hreg tau (Set.mem_Ici.mpr htau.1))
      (fun tau htau => GD.data13.hL2 tau (Set.mem_Ici.mpr htau.1))
      (fun tau htau => GD.data13.hfinA tau (Set.mem_Ici.mpr htau.1))
      hbddE GD.data13.hrhomeas t htmem
    rw [hfunTHL]
    exact le_trans hraw
      (hreac_of_bounds hR00 hR10 heps1 hBrho hEner0 hEner' heps00 hNbrho)
  -- item 5: the transport/remainder term at this `t`
  have htr : rhoPtSq P GD.data13.Tnlf t
      ≤ ENNReal.ofReal (Ktr0 * Brho ^ 2 * Enr ^ 2 * jbr t * eps0 ^ 2) := by
    have hraw := hTrmain GD.data13.eps hε0 heps1 T GD.data13.W GD.data13.rho GD.data13.hW
      GD.data13.A
      (fun tau htau => GD.data13.hvel tau (Set.mem_Ici.mpr htau.1))
      (fun tau htau => GD.data13.hreg tau (Set.mem_Ici.mpr htau.1))
      (fun tau htau => GD.data13.hL2 tau (Set.mem_Ici.mpr htau.1))
      (fun tau htau => GD.data13.hfinA tau (Set.mem_Ici.mpr htau.1))
      hbddE GD.data13.hrhomeas GD.data13.hV
      (fun k' xi => Pieps GD.data13.eps k' * sepsSymbol GD.data13.eps k' xi)
      (fun k' xi => by
        rw [abs_of_nonneg (mul_nonneg (Pieps_nonneg GD.data13.eps k')
          (sepsSymbol_nonneg GD.data13.eps k' xi))]
        calc Pieps GD.data13.eps k' * sepsSymbol GD.data13.eps k' xi
            ≤ 1 * 1 :=
              mul_le_mul (Pieps_le_one GD.data13.eps k')
                (sepsSymbol_le_one GD.data13.eps k' xi)
                (sepsSymbol_nonneg GD.data13.eps k' xi) zero_le_one
          _ = 1 := one_mul 1)
      GD.data13.Tnlf GD.data13.hTnlf_eq t htmem
    exact le_trans hraw (htr_of_bounds hKtr00 hBrho hEner0 hEner' heps00 hNbrho)
  -- the defect term at this `t` — the second and last place `ε ≤ 1` is spent to make the
  -- constant scale-free (the first is inside `Limit.nb_source_le_of_globalData`)
  have hKdefGD : (0 : ℝ) ≤ GD.data13.eps ^ 2 * Density.KdefPt P C_W' GD.data13.G0 := by
    rw [hG0eq]
    exact mul_nonneg (sq_nonneg _) hKdefpt0
  have hdefraw : rhoPtSq P GD.data13.Hdeff t
      ≤ ENNReal.ofReal (GD.data13.eps ^ 2 * Density.KdefPt P C_W' GD.data13.G0 * Brho ^ 2
          * jbr t * eps0 ^ 2) := by
    have hraw := rhoPtSq_Hdef_le P hCW'0 hG0GD hε0 heps1 GD.data13.W GD.data13.hW'
      GD.data13.hgrad GD.data13.hG0bd GD.data13.hrhomeas hNbne GD.data13.hHdeff_eq htmem
    exact le_trans hraw (hdef_of_bounds hKdefGD hBrho heps00 hNbrho)
  have hdef : rhoPtSq P GD.data13.Hdeff t
      ≤ ENNReal.ofReal (Density.KdefPt P C_W' G0 * Brho ^ 2 * jbr t * eps0 ^ 2) := by
    refine le_trans hdefraw (ENNReal.ofReal_le_ofReal ?_)
    rw [hG0eq]
    have hbase : (0 : ℝ) ≤ Density.KdefPt P C_W' G0 * Brho ^ 2 * jbr t * eps0 ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hKdefpt0 (sq_nonneg _)) (jbr_pos t).le) (sq_nonneg _)
    have he2 : GD.data13.eps ^ 2 ≤ 1 := by nlinarith [hε0.le, heps1]
    nlinarith [hbase, he2]
  -- Checkpoint A, at the bundle
  have hmain := ptwise_density_bound P hq GD.data13.hlaminlo hmu hmuhi
    hε0 heps1 hg heps00 hBh0 (sq_nonneg _) hslot4 hslot5
    GD.data13.hres GD.data13.fin hsmall GD.data13.hvelin GD.data13.hregin GD.data13.hL2in
    GD.data13.hintin GD.data13.hbddin
    (fun k _ => Pieps GD.data13.eps k)
    (fun k _ => by
      rw [abs_of_nonneg (Pieps_nonneg GD.data13.eps k)]
      exact Pieps_le_one GD.data13.eps k)
    GD.data13.hHinf GD.data13.hHmeas hHfin hNbH hstep
    (fun k _ => GD.data13.hHsplit t k) hreac htr hdef htmem
  exact hmain

/-! ## R7's field estimate at the constructed solution -/

/-- **R7 — `cleanLD`'s characteristic-line field estimate, at the constructed solution.**

    ∑_{k≠0} e^{2λ₂⟨k,kt⟩^s}·|Ê(t,k)|² ≤ C·ε₀²    for a.e. `t ∈ (0,T]`,

for any field-mode modulus `E` dominated by `|k|·|Ŵ(k)|·‖ρ̂_ε(t,k)‖` — in particular the modulus
of `Limit.bareFieldCoeff`. The right-hand side carries **no `t`**: `lem:Ptwise`'s single `⟨t⟩` is
paid out of `rhoPtSq`'s own `⟨t⟩^{2b}` weight (`Limit.fieldPtSq_le`), and the radius comparison
uses only `λ₂ < λ_∞` (`LDParameters.hlam2inf`) — **no relation between `λ₁` and `λ₂`**.

This is `Limit.fieldPtSq_le` with its `hrho` hypothesis discharged at the constructed solution.

**`K_F` is bound before the bundle**, hence before the regularization scale: it is
`C_W'²·K` at `Limit.exists_ptwise_density_bound_of_globalData`'s own scale-free `K`. This is the
statement `_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` carrier (b) asks for at
the regularized level — the field-damping display with a constant that survives `ε → 0`.

Interval and regime: as `Limit.exists_ptwise_density_bound_of_globalData`. -/
theorem exists_fieldPtSq_bound_of_globalData (P : LDParameters d) (C_R gamma : ℝ)
    {C_W C_W' G0 : ℝ}
    (hd : 0 < d) (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2)
    (hg : 0 < gamma) (hCW0 : 0 < C_W) (hCW'0 : 0 ≤ C_W') (hG00 : 0 ≤ G0)
    {Brho Enr : ℝ} (hBrho : 0 ≤ Brho) (hEnr : 0 ≤ Enr) :
    ∃ KF : ℝ, 0 ≤ KF ∧
      ∀ {Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ}
        (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2),
        GD.data13.eps ≤ 1 → GD.data13.G0 = G0 → ∀ mu : ℝ,
        GD.data13.lamin ≤ mu → mu ≤ P.lam1 →
        ∀ eps0 T : ℝ, 0 ≤ eps0 → 0 < T →
          SmallDataAt P mu GD.fincoeff eps0 →
          Rho_eps P GD.rhohat T ≤ Brho * eps0 →
          Ener_eps P GD.fcoeff T ≤ Enr →
          ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
            ∀ E : LatticeVec d → ℝ, (∀ k : LatticeVec d, 0 ≤ E k) →
              (∀ k : LatticeVec d, k ≠ 0 →
                E k ≤ latticeNorm k * ‖GD.data13.W k‖ * ‖GD.rhohat t k‖) →
              ∑' k : {k : LatticeVec d // k ≠ 0},
                  ENNReal.ofReal (Real.exp (2 * P.lam2
                      * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s) * E k.1 ^ 2)
                ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
  obtain ⟨K, hK0, hmain⟩ :=
    exists_ptwise_density_bound_of_globalData P C_R gamma hd hq has hathr hg hCW0 hCW'0 hG00
      hBrho hEnr
  refine ⟨C_W' ^ 2 * K, mul_nonneg (sq_nonneg _) hK0, ?_⟩
  intro Cstar Csharp Cflat CT kap Cb1 Cb2 GD heps1 hG0eq mu hmu hmuhi eps0 T heps00 hT
    hsmall hRho hEner
  filter_upwards [hmain GD heps1 hG0eq mu hmu hmuhi eps0 T heps00 hT hsmall hRho hEner] with t hrho
  intro E hE0 hE
  exact fieldPtSq_le P hCW'0 GD.data13.W GD.rhohat GD.data13.hW' E hE0 hE hrho

end

end Limit

end LandauDamping
