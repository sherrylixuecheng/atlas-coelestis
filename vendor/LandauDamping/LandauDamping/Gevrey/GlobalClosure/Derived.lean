import LandauDamping.Gevrey.GlobalClosure.Data

/-!
# What `GlobalData` *derives* rather than assumes

Every fact P14's closure needs about the two bootstrap quantities, obtained from the standing
regularity of `GlobalData` and nothing else. The point of the module is negative: each item here
was a candidate hypothesis field and is a theorem instead.

* **Continuity and monotonicity** of `Ener_ε` and of `Rho_ε` on `[0,∞)`, from
  `continuousOn_Ener_eps` / `continuousOn_Rho_eps` and their monotone siblings.
* **`BddAbove (𝖤 '' [0,T])`** — `EnergyScalars`' `bddE`, which is also P13's own H37 at the pinned
  coefficient family. P09's risk R2 records why deriving rather than assuming it matters: without
  `bddE` every conclusion about `sSup` is true of the junk value `0` and worthless.
* **`N_b[ρ̂_ε](T) ≠ ⊤`** — P13's H25 — from the one finiteness field `hfinRho`, through the
  identification of `Rho_ε`'s time-density with the mode sum of `NbSqMode`. That identification
  is Tonelli (`lintegral_tsum`), and it is available in this direction only because the packet's
  repair R2 re-indexed `Rho_eps` to the punctured lattice.
* **Measurability of the `Rho_ε` time-density**, from per-mode measurability of `ρ̂_ε`: the mode
  sum is a countable `ℝ≥0∞` sum of measurable functions.
* **(Λ)**, `c_λ⟨t⟩^{-2} ≤ −λ̇(t)` with `c_λ = a·δ`, from the landed `neg_deriv_lam_ge`. Under
  P01's closed-form radius this was **false at `t = 0`** — gate G-E, register entry `DEC-10` —
  and the `DEC-10` Slice B packet is what makes it a theorem.
* **`0 ≤ λ(t)`** at every real `t`, from `lamInf_pos` and `lamInf_lt_lam`; the absorption lemma
  asks for it unrestricted.

## Interval and regime

Everything is on the forward half-line `Set.Ici 0`, or on a window `Set.Icc 0 T` / `Set.Ioc 0 T`
with `0 ≤ T`. The one statement that holds at every real argument is `lam_nonneg`, because
`λ† ≥ λ_∞ > 0` everywhere after the Slice B redefinition.
-/

namespace LandauDamping

open CylinderFourier FieldTrace MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

variable {d : ℕ}

/-! ## The Gevrey radius: the two facts the absorption consumes -/

/-- `λ(t) ≥ 0` at **every** real `t`, not only on the forward half-line: after the `DEC-10`
Slice B redefinition `λ†(t) = λ_∞ + aδ∫_{(t,∞)}⟨u⟩^{-1-a}` the radius exceeds `λ_∞ > 0`
everywhere (`lamInf_pos`, `lamInf_lt_lam`).

This is the shape `EnergyBootstrap.absorption_of_bootstrap` asks for: its `hlamnn` is
unrestricted, because it evaluates `λ` at `0` as well as on the window. -/
theorem lam_nonneg (P : LDParameters d) (t : ℝ) : 0 ≤ lam P t :=
  le_of_lt (lt_trans (lamInf_pos P) (lamInf_lt_lam P t))

/-- **(Λ), `eq:P09-Lambda`, at the landed Gevrey radius**: on any window `[0,T]`,

    (a·δ)·⟨t⟩^{-2} ≤ −λ̇(t) .

This is `neg_deriv_lam_ge` with `c_λ := a·δ`, restricted to the window. It is the field the P14
blueprint carried on `GlobalData` and gate G-E found **unsatisfiable at `t = 0`** under P01's
closed-form radius; the `DEC-10` Slice B packet replaced that radius by the tail integral, and
the bound became a theorem. Nothing in P14 assumes it.

Interval/regime: `Set.Icc 0 T` for any `T`; the `0 ≤ t` gate is `neg_deriv_lam_ge`'s own. -/
theorem neg_deriv_lam_ge_on_Icc (P : LDParameters d) (T : ℝ) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, P.a * P.delta * jbr t ^ (-2 : ℝ) ≤ -deriv (lam P) t :=
  fun _ ht => neg_deriv_lam_ge P ht.1

/-- `a·δ > 0`, the positivity of the constant `c_λ` that (Λ) holds with. -/
theorem a_mul_delta_pos (P : LDParameters d) : 0 < P.a * P.delta :=
  mul_pos P.ha_lo P.hdelta

/-! ## The `Rho_ε` time-density: measurability and the `N_b` bridge -/

/-- **The `Rho_ε` time-density is measurable** whenever `ρ̂_ε` is measurable in time at each mode.

The time weight is continuous (`continuous_jbr_rpow`), the streaming symbol is continuous in time
at each fixed mode (`continuous_streamSymbolA`), and the mode sum is over the **countable**
punctured lattice, so `Measurable.tsum` applies. This is the hypothesis
`continuousOn_Rho_eps` states abstractly, discharged here from the per-mode measurability
`GlobalData13` already carries for P13. -/
theorem measurable_rhoIntegrand (P : LDParameters d) (u : ℝ → LatticeVec d → ℂ)
    (hmeas : ∀ k : LatticeVec d, Measurable fun t => u t k) :
    Measurable (rhoIntegrand P u) := by
  refine Measurable.mul
    (ENNReal.measurable_ofReal.comp
      (Volterra.Resolvent.continuous_jbr_rpow (2 * P.b)).measurable) ?_
  refine Measurable.tsum fun k : {k : LatticeVec d // k ≠ 0} => ?_
  refine ENNReal.measurable_ofReal.comp ?_
  exact (((Volterra.Resolvent.continuous_streamSymbolA P k.1).measurable).pow_const 2).mul
    ((hmeas k.1).norm.pow_const 2)

/-- **Tonelli, once**: the lower integral of the `Rho_ε` time-density over `(0,T]` is the mode sum
of P10's per-mode functionals,

    ∫_{(0,T]} h = ∑_{k ≠ 0} N_b²[u](T;k) .

Both sides run over the **punctured** lattice — that is the packet's repair R2 — so no zero-mode
correction appears and no `hzero` hypothesis is needed. The step is `lintegral_tsum` after
pulling the time weight inside the sum.

Regime: every real `T`; at `T ≤ 0` both sides are `0`. -/
theorem lintegral_rhoIntegrand_eq_tsum_NbSqMode (P : LDParameters d)
    (u : ℝ → LatticeVec d → ℂ) (hmeas : ∀ k : LatticeVec d, Measurable fun t => u t k) (T : ℝ) :
    (∫⁻ t in Set.Ioc 0 T, rhoIntegrand P u t)
      = ∑' k : {k : LatticeVec d // k ≠ 0}, Volterra.Resolvent.NbSqMode P T u k.1 := by
  have hmeask : ∀ k : {k : LatticeVec d // k ≠ 0}, Measurable fun t : ℝ =>
      ENNReal.ofReal (jbr t ^ (2 * P.b) * streamSymbolA P t k.1 ^ 2 * ‖u t k.1‖ ^ 2) := by
    intro k
    refine ENNReal.measurable_ofReal.comp ?_
    exact (((Volterra.Resolvent.continuous_jbr_rpow (2 * P.b)).measurable).mul
      (((Volterra.Resolvent.continuous_streamSymbolA P k.1).measurable).pow_const 2)).mul
      ((hmeas k.1).norm.pow_const 2)
  have hpt : ∀ t : ℝ, rhoIntegrand P u t
      = ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (jbr t ^ (2 * P.b) * streamSymbolA P t k.1 ^ 2 * ‖u t k.1‖ ^ 2) := by
    intro t
    rw [rhoIntegrand, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (jbr_pos t).le _), mul_assoc]
  calc (∫⁻ t in Set.Ioc 0 T, rhoIntegrand P u t)
      = ∫⁻ t in Set.Ioc 0 T, ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (jbr t ^ (2 * P.b) * streamSymbolA P t k.1 ^ 2 * ‖u t k.1‖ ^ 2) :=
        lintegral_congr hpt
    _ = ∑' k : {k : LatticeVec d // k ≠ 0}, Volterra.Resolvent.NbSqMode P T u k.1 :=
        lintegral_tsum fun k => (hmeask k).aemeasurable

/-- **P13's H25 from `Rho_ε`'s finiteness.** `N_b[u](T) ≠ ⊤` whenever the `Rho_ε` time-density has
finite lower integral over `(0,T]`.

`N_b` is the `(1/2)`-power of the mode sum, and an `ℝ≥0∞` `rpow` at a positive exponent is `⊤`
only at `⊤` (`ENNReal.rpow_eq_top_iff_of_pos`); the mode sum is the lower integral by
`lintegral_rhoIntegrand_eq_tsum_NbSqMode`. This is what lets `GlobalData` carry **one** finiteness
field for three consumers. -/
theorem Nb_ne_top_of_lintegral_rhoIntegrand_ne_top (P : LDParameters d)
    (u : ℝ → LatticeVec d → ℂ) (hmeas : ∀ k : LatticeVec d, Measurable fun t => u t k) {T : ℝ}
    (hfin : (∫⁻ t in Set.Ioc 0 T, rhoIntegrand P u t) ≠ ⊤) :
    Volterra.Resolvent.Nb P T u ≠ ⊤ := by
  have hsum : (∑' k : {k : LatticeVec d // k ≠ 0}, Volterra.Resolvent.NbSqMode P T u k.1) ≠ ⊤ := by
    rw [← lintegral_rhoIntegrand_eq_tsum_NbSqMode P u hmeas T]
    exact hfin
  rw [Volterra.Resolvent.Nb]
  exact fun hcon => hsum
    (by simpa using (ENNReal.rpow_eq_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hcon)

/-! ## The derived facts on the bundle -/

variable {P : LDParameters d}
variable {C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ}
variable (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)

/-- **`cor:P14-g-cont` on the bundle**: `t ↦ 𝖤(t)` is continuous on `[0,∞)`. -/
theorem GlobalData.continuousOn_enerFun :
    ContinuousOn (EnergyBootstrap.enerFun P GD.fcoeff) (Set.Ici 0) :=
  _root_.LandauDamping.continuousOn_enerFun P GD.fcoeff GD.dataE.hmod GD.dataE.hmeas GD.dataE.hfin

/-- **`EnergyScalars.bddE`, and P13's own H37, derived.** The energy functional is bounded above
on every window `[0,T]` with `0 ≤ T`, because it is continuous there and `[0,T]` is compact.

`rem:P09-closure`(i) says `M < ∞` is where the energy bootstrap ceiling is spent, and Lean loses
that for free at the type `ℝ`; this is what puts it back without assuming it. -/
theorem GlobalData.bddAbove_enerFun {T : ℝ} (hT : 0 ≤ T) :
    BddAbove (EnergyBootstrap.enerFun P GD.fcoeff '' Set.Icc 0 T) :=
  RunningSup.bddAbove_image_Icc GD.continuousOn_enerFun hT

/-- **`cor:P14-Ener-cont` on the bundle**: `T ↦ Ener_ε(T)` is continuous on `[0,∞)`. -/
theorem GlobalData.continuousOn_Ener_eps :
    ContinuousOn (Ener_eps P GD.fcoeff) (Set.Ici 0) :=
  _root_.LandauDamping.continuousOn_Ener_eps P GD.fcoeff GD.dataE.hmod GD.dataE.hmeas GD.dataE.hfin

/-- **`def:P14-quantities`, energy side**: `T ↦ Ener_ε(T)` is nondecreasing on `[0,∞)`. -/
theorem GlobalData.monotoneOn_Ener_eps :
    MonotoneOn (Ener_eps P GD.fcoeff) (Set.Ici 0) :=
  _root_.LandauDamping.monotoneOn_Ener_eps P GD.fcoeff GD.dataE.hmod GD.dataE.hmeas GD.dataE.hfin

/-- Measurability of the bundle's `Rho_ε` time-density, from P13's per-mode measurability. -/
theorem GlobalData.measurable_rhoIntegrand : Measurable (rhoIntegrand P GD.rhohat) :=
  _root_.LandauDamping.measurable_rhoIntegrand P GD.rhohat GD.data13.hrhomeas

/-- **`cor:P14-Rho-cont` on the bundle**: `T ↦ Rho_ε(T)` is continuous on `[0,∞)`.

No `X_*` bridge enters here — that is the packet's finding (III), that the density side's
continuity is free once measurability and finiteness are in hand. -/
theorem GlobalData.continuousOn_Rho_eps :
    ContinuousOn (Rho_eps P GD.rhohat) (Set.Ici 0) :=
  _root_.LandauDamping.continuousOn_Rho_eps P GD.rhohat GD.measurable_rhoIntegrand GD.data13.hfinRho

/-- **`def:P14-quantities`, density side**: `T ↦ Rho_ε(T)` is nondecreasing on `[0,∞)`. -/
theorem GlobalData.monotoneOn_Rho_eps :
    MonotoneOn (Rho_eps P GD.rhohat) (Set.Ici 0) :=
  _root_.LandauDamping.monotoneOn_Rho_eps P GD.rhohat GD.data13.hfinRho

/-- **P13's H25 on the bundle**: `N_b[ρ̂_ε](T) ≠ ⊤` at every nonnegative horizon. -/
theorem GlobalData.Nb_ne_top {T : ℝ} (hT : 0 ≤ T) :
    Volterra.Resolvent.Nb P T GD.rhohat ≠ ⊤ :=
  _root_.LandauDamping.Nb_ne_top_of_lintegral_rhoIntegrand_ne_top P GD.rhohat GD.data13.hrhomeas
    (GD.data13.hfinRho T hT)

/-- **`eq:P10-Nb-P01` on the bundle**: `Rho_ε(T) = (N_b[ρ̂_ε](T)).toReal`, the bridge that turns
P13's `ℝ≥0∞`-valued conclusion into the real-valued bound the closure consumes.

After the packet's repair R2 both sides are indexed by the punctured lattice, so this carries no
`hzero` caveat. -/
theorem GlobalData.Rho_eps_eq_Nb_toReal {T : ℝ} (hT : 0 ≤ T) :
    Rho_eps P GD.rhohat T = (Volterra.Resolvent.Nb P T GD.rhohat).toReal :=
  Volterra.Resolvent.Nb_eq_Rho_eps P GD.rhohat GD.data13.hrhomeas (GD.Nb_ne_top hT)

end LandauDamping
