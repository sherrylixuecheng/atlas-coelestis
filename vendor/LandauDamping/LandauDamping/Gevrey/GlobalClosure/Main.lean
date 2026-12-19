import LandauDamping.Gevrey.GlobalClosure.Improvement
import AnalysisBase.Continuation.BootstrapClosureTwo

/-!
# `thm:P14-closure`, `thm:P14-main`, `cor:P14-verbatim` — the packet's headline

The point of P14. The abstract two-constant bootstrap closure is run at the two bootstrap
quantities, with **both** improvement steps supplied as theorems rather than hypotheses, and the
result is read off in the three forms the source states: per horizon, at the infinite horizon,
and in the single-constant "verbatim" shape of `cor:P14-verbatim`.

## The chain, and what is assumed at each link

    GlobalData                                     assumed (sec:P14-conv)
      ⇒ hH2 = energy_improvement_of_globalData     proved  (P09)
      ⇒ hH3 = density_improvement_of_globalData    proved  (P13)
      ⇒ global_closure                             proved  (Continuation.bootstrap_closure_two)
      ⇒ diss_bound                                 proved  (EnergyScalars.dissipation_le)
      ⇒ global_bound / …_horizonSup / …_verbatim   proved

Nothing on that chain is a free assumption: the only inputs are `GlobalData`'s standing
regularity and the parameter hypotheses of P13 (`hq`, `has`, `hathr`, `hg`, `hCR0`, `hCW0`).

## Quantifier order

`rem:P14-quantifiers`' dependency ledger is visible in the type of `global_bound`:

    fixed data ⇝ C_HL ⇝ K_ρ ⇝ K_E ⇝ ε_* ⇝ ε₀ ⇝ T .

`C_HL` is produced by the `∃` at the head, before any `ε₀` is named — which is exactly what the
packet's repair R1 bought. `K_ρ = KRho d P C_R gamma` is a closed `def` of `(d, P, C_R, gamma)`
alone; `K_E = KEner … K_ρ` binds after it; `ε_*` after both; `T` last.

## Interval and regime

Every bound is stated on the forward half-line: per-horizon results for all `0 ≤ T`, and the
infinite-horizon results at `Continuation.horizonSup`, the supremum over `[0,∞)`. The source
leaves `Diss_ε(∞)` undefined (correction C5); taking it to be that same supremum is this
packet's own extension and is recorded as such.
-/

namespace LandauDamping

open CylinderFourier FieldTrace MeasureTheory MultiIndex PeriodicBox

variable {d : ℕ} {P : LDParameters d}
variable {C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ}

/-! ## The headline constants at the packet's own arguments -/

/-- **`K_E` at P13's own `K_ρ`** — `KEner` with `N_m` the multi-index cardinality and
`K_ρ = KRho d P C_R gamma`. An abbreviation, not a new constant: the whole content is
`eq:P09-KE` with `K_ρ` instantiated at the value P13 produces, which is the instantiation
`rem:P14-quantifiers`' ledger prescribes. -/
noncomputable def KEnerAt (d : ℕ) (P : LDParameters d) (Cstar Cb1 C_R gamma : ℝ) : ℝ :=
  KEner (Nonlinear.Nm d (Nat.floor P.m) : ℝ) Cstar Cb1 (Density.KRho d P C_R gamma)

/-- `1 ≤ K_E` at the packet's arguments — `one_le_KEner` with `1 ≤ N_m` from `one_le_Nm_cast`
and `1 ≤ K_ρ` from `one_le_KRho`. -/
theorem one_le_KEnerAt (d : ℕ) (P : LDParameters d) {Cstar Cb1 : ℝ} (C_R gamma : ℝ)
    (hCstar : 0 ≤ Cstar) (hCb1 : 0 ≤ Cb1) : 1 ≤ KEnerAt d P Cstar Cb1 C_R gamma :=
  one_le_KEner (EnergyBootstrap.one_le_Nm_cast d (Nat.floor P.m)) hCstar hCb1
    (Density.one_le_KRho d P C_R gamma)

/-- **`ε_*` at the packet's own arguments** — `epsStar` with `N_m` the multi-index cardinality,
`K_ρ = KRho …`, `c_λ = a·δ` (the constant the landed `neg_deriv_lam_ge` provides),
`K_E = KEnerAt …`, `C_res` and `C_nl` the landed constants, and `C_HL` free. An abbreviation:
every argument is pinned at the value the corresponding landed theorem asks for. -/
noncomputable def epsStarAt (d : ℕ) (P : LDParameters d)
    (Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W CHL : ℝ) : ℝ :=
  epsStar P (Nonlinear.Nm d (Nat.floor P.m) : ℝ) Csharp Cb2 (Density.KRho d P C_R gamma)
    (P.a * P.delta) Cflat CT (KEnerAt d P Cstar Cb1 C_R gamma)
    (Volterra.Resolvent.Cres P C_R gamma) (Density.Cnl d (Nat.floor P.m) P C_W) CHL

/-- `0 < ε_*` at the packet's arguments. Each denominator's positivity is supplied from a landed
lemma rather than hypothesised: `N_m ≥ 1`, `K_ρ > 0`, `K_E ≥ 1`, `c_λ = a·δ > 0`, `C_res ≥ 0`,
`C_nl > 0` and `C_HL ≥ 0`. What remains hypothesised is exactly the four constants
`LDParameters` does not carry and no landed lemma bounds below: `C_♯`, `C_{b,2}`, `C_♭`, `C_T`. -/
theorem epsStarAt_pos (d : ℕ) (P : LDParameters d)
    {Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W CHL : ℝ}
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hCstar : 0 ≤ Cstar) (hCsharp : 0 < Csharp) (hCflat : 0 < Cflat) (hCT : 0 < CT)
    (hCb1 : 0 ≤ Cb1) (hCb2 : 0 < Cb2) (hCR0 : 0 ≤ C_R) (hg : 0 < gamma) (hCW0 : 0 < C_W)
    (hCHL : 0 ≤ CHL) :
    0 < epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W CHL := by
  have hNm : (0 : ℝ) < (Nonlinear.Nm d (Nat.floor P.m) : ℝ) :=
    lt_of_lt_of_le zero_lt_one (EnergyBootstrap.one_le_Nm_cast d (Nat.floor P.m))
  have hKR : (0 : ℝ) < Density.KRho d P C_R gamma := Density.KRho_pos d P C_R gamma
  have hKE : (0 : ℝ) < KEnerAt d P Cstar Cb1 C_R gamma :=
    lt_of_lt_of_le zero_lt_one (one_le_KEnerAt d P C_R gamma hCstar hCb1)
  have hCnl : (0 : ℝ) < Density.Cnl d (Nat.floor P.m) P C_W := Density.Cnl_pos d _ P hq has hCW0
  exact epsStar_pos P hNm hCsharp hCb2 hKR (a_mul_delta_pos P) hCflat hCT hKE
    (Volterra.Resolvent.Cres_nonneg P hCR0 hg) (by linarith)

/-! ## `thm:P14-closure` -/

/-- **`thm:P14-closure` — the global closure.**

    Rho_ε(T) ≤ 2K_ρε₀  and  Ener_ε(T) ≤ 2K_Eε₀   for every T ≥ 0,

from `GlobalData` and the four smallness/choice hypotheses, with **no improvement hypothesis**:
`hH2` is `energy_improvement_of_globalData` and `hH3` is `density_improvement_of_globalData`,
both theorems. That is the whole content of gate G-A branch (b).

The abstract engine is `Continuation.bootstrap_closure_two`, the landed clopen argument
(`rem:P14-clopen-equiv` explicitly authorizes it in place of the source's sup-and-contradiction
proof, so the trichotomy of `lem:P14-interval` is never needed). Its four data hypotheses are all
derived: continuity of both quantities from `GlobalData.continuousOn_Rho_eps` /
`…_Ener_eps`, `Rho_ε(0) = 0` from `Rho_eps_zero`, and `Ener_ε(0) ≤ ε₀` from `Ener_eps_zero_le`.

`K_ρ` is **pinned** at `Density.KRho d P C_R gamma`: it is the constant P13 produces, and the
density improvement is stated at it, so a free `K_ρ` would need a comparison hypothesis and buy
nothing. `K_E` stays free, subject only to `eq:P09-KE`'s choice inequality.

Interval/regime: the forward half-line `Set.Ici 0`. -/
theorem global_closure
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    {C_HL KE eps0 mu : ℝ} (hCHL : DensityImprovementAt GD C_HL)
    (hKE : 1 ≤ KE) (heps0 : 0 < eps0) (hCb1 : 0 ≤ Cb1) (hCb2 : 0 ≤ Cb2)
    (hmu : lam P 0 ≤ mu) (hGDmu : GD.data13.lamin ≤ mu) (hmuhi : mu ≤ P.lam1)
    (hsmall : SmallDataAt P mu GD.fincoeff eps0)
    (hKEchoice : KEnerAt d P Cstar Cb1 C_R gamma ≤ KE)
    (heps1 : eps0 ≤ P.a * P.delta / (8 * Cflat * lam P 0 * CT * KE))
    (heps2 : eps0 ≤ 1 / (16 * (Nonlinear.Nm d (Nat.floor P.m) : ℝ) * Csharp * Cb2
      * Density.KRho d P C_R gamma))
    (heps13 : eps0 ≤ 1 / (16 * KE * (1 + Volterra.Resolvent.Cres P C_R gamma)
      * (Density.Cnl d (Nat.floor P.m) P C_W + C_HL))) :
    ∀ T, 0 ≤ T →
      Rho_eps P GD.rhohat T ≤ 2 * Density.KRho d P C_R gamma * eps0
        ∧ Ener_eps P GD.fcoeff T ≤ 2 * KE * eps0 :=
  Continuation.bootstrap_closure_two (Density.one_le_KRho d P C_R gamma) hKE heps0
    GD.continuousOn_Rho_eps GD.continuousOn_Ener_eps (Rho_eps_zero P GD.rhohat)
    (Ener_eps_zero_le_at P GD.fincoeff GD.fcoeff hmu eps0 hsmall GD.data13.hinit)
    (fun _T hT hb => energy_improvement_of_globalData GD hT
      (Density.one_le_KRho d P C_R gamma) hKE heps0 hmu hCb1 hCb2 hsmall hKEchoice heps1 heps2 hb)
    (fun _T hT hb => density_improvement_of_globalData GD hCHL hT hKE heps0.le
      hGDmu hmuhi heps13 hsmall hb)

/-- **`thm:P14-closure`, `∞`-horizon half.** The same hypotheses, read at
`Continuation.horizonSup` — the supremum over `[0,∞)`, which for these monotone quantities is
the `T → ∞` value (`GlobalData.monotoneOn_Rho_eps`, `…_Ener_eps` supply the monotonicity the
reading rests on; the bound itself needs only the per-`T` closure). -/
theorem global_closure_horizonSup
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    {C_HL KE eps0 mu : ℝ} (hCHL : DensityImprovementAt GD C_HL)
    (hKE : 1 ≤ KE) (heps0 : 0 < eps0) (hCb1 : 0 ≤ Cb1) (hCb2 : 0 ≤ Cb2)
    (hmu : lam P 0 ≤ mu) (hGDmu : GD.data13.lamin ≤ mu) (hmuhi : mu ≤ P.lam1)
    (hsmall : SmallDataAt P mu GD.fincoeff eps0)
    (hKEchoice : KEnerAt d P Cstar Cb1 C_R gamma ≤ KE)
    (heps1 : eps0 ≤ P.a * P.delta / (8 * Cflat * lam P 0 * CT * KE))
    (heps2 : eps0 ≤ 1 / (16 * (Nonlinear.Nm d (Nat.floor P.m) : ℝ) * Csharp * Cb2
      * Density.KRho d P C_R gamma))
    (heps13 : eps0 ≤ 1 / (16 * KE * (1 + Volterra.Resolvent.Cres P C_R gamma)
      * (Density.Cnl d (Nat.floor P.m) P C_W + C_HL))) :
    Continuation.horizonSup (Rho_eps P GD.rhohat)
        ≤ 2 * Density.KRho d P C_R gamma * eps0
      ∧ Continuation.horizonSup (Ener_eps P GD.fcoeff) ≤ 2 * KE * eps0
      ∧ Continuation.horizonSup (Rho_eps P GD.rhohat)
          + Continuation.horizonSup (Ener_eps P GD.fcoeff)
        ≤ 2 * Density.KRho d P C_R gamma * eps0 + 2 * KE * eps0 :=
  Continuation.bootstrap_closure_two_horizonSup (Density.one_le_KRho d P C_R gamma) hKE heps0
    GD.continuousOn_Rho_eps GD.continuousOn_Ener_eps (Rho_eps_zero P GD.rhohat)
    (Ener_eps_zero_le_at P GD.fincoeff GD.fcoeff hmu eps0 hsmall GD.data13.hinit)
    (fun _T hT hb => energy_improvement_of_globalData GD hT
      (Density.one_le_KRho d P C_R gamma) hKE heps0 hmu hCb1 hCb2 hsmall hKEchoice heps1 heps2 hb)
    (fun _T hT hb => density_improvement_of_globalData GD hCHL hT hKE heps0.le
      hGDmu hmuhi heps13 hsmall hb)

/-! ## The dissipation clause -/

/-- **`cor:P09-diss` at `Diss_ε`, i.e. the dissipation clause of `thm:P14-main`.**

    Diss_ε(T) ≤ C_diss·ε₀ ,
    C_diss = √(1 + 32C_⋆C_{b,1}K_ρK_E + 128C_♯C_{b,2}K_ρK_E²ε_A) .

Three steps. `diss_eps_sq_eq_setIntegral` turns `Diss_ε(T)²` into the scalar Bochner integral
`∫_{(0,T]}(−λ̇)𝖣` that `EnergyBootstrap.dissipation_bound` bounds — a *theorem*, because
`GlobalData` pins `dotlam` and `D`, and its hypothesis is the bundle's own `intD`. The closure
output supplies the two ceilings that bound spends (`ρ_ε(T) ≤ 4K_ρε₀` and `Ener_ε(T) ≤ 4K_Eε₀`,
both weakenings of the improved `2K` bounds). Monotonicity in `ε₀ ≤ ε_A` enlarges the last term
to `C_diss`'s, and the square root is undone by `Real.sqrt_sq` on two nonnegative quantities.

**No `hDiss` hypothesis.** An earlier revision of the packet's blueprint carried one; with
`dotlam`/`D` pinned the identification is a theorem, so the dissipation clause assumes nothing
beyond `GlobalData` — like every other clause.

Interval/regime: one fixed horizon `0 ≤ T`, with `ε₀ ≤ ε_A` the only relation between the two
smallness parameters. -/
theorem diss_bound
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    {T KE eps0 epsA mu : ℝ} (hT : 0 ≤ T) (hKE : 1 ≤ KE) (heps0 : 0 < eps0)
    (hCb1 : 0 ≤ Cb1) (hCb2 : 0 ≤ Cb2)
    (hmu : lam P 0 ≤ mu) (hsmall : SmallDataAt P mu GD.fincoeff eps0)
    (heps1 : eps0 ≤ P.a * P.delta / (8 * Cflat * lam P 0 * CT * KE))
    (hepsA : eps0 ≤ epsA)
    (hclose : Rho_eps P GD.rhohat T ≤ 2 * Density.KRho d P C_R gamma * eps0
      ∧ Ener_eps P GD.fcoeff T ≤ 2 * KE * eps0) :
    Diss_eps P GD.fcoeff T
      ≤ Cdiss Cstar Csharp Cb1 Cb2 (Density.KRho d P C_R gamma) KE epsA * eps0 := by
  have hKR1 : (1 : ℝ) ≤ Density.KRho d P C_R gamma := Density.one_le_KRho d P C_R gamma
  have hKR0 : (0 : ℝ) ≤ Density.KRho d P C_R gamma := le_trans zero_le_one hKR1
  have hKE0 : (0 : ℝ) ≤ KE := le_trans zero_le_one hKE
  have hCstar0 : (0 : ℝ) ≤ Cstar := GD.data09.hCstar
  have hCsharp0 : (0 : ℝ) ≤ Csharp := GD.data09.hCsharp
  have hepsA0 : (0 : ℝ) ≤ epsA := le_trans heps0.le hepsA
  -- the two ceilings the dissipation bound spends
  have hEner4 : Ener_eps P GD.fcoeff T ≤ 4 * KE * eps0 := by nlinarith [hclose.2]
  have hboot : Rho_eps P GD.rhohat T ≤ 4 * (Density.KRho d P C_R gamma) * eps0 := by
    nlinarith [hclose.1]
  have hS := energyScalars_of_globalData GD hT hKE heps0 heps1 hEner4
  have hbd := EnergyBootstrap.dissipation_bound hS (enerFun_zero_le GD hmu hsmall) heps0 hKR1 hKE
    hCb1 hCb2 (Rho_eps_nonneg P GD.rhohat T) (GD.data09.hI1 T hT) (GD.data09.hI2 T hT) hboot
    hEner4
  -- `Diss_ε(T)²` is that same integral
  have hsq : Diss_eps P GD.data13.fcoeff T ^ 2
      ≤ (1 + 32 * Cstar * Cb1 * Density.KRho d P C_R gamma * KE
          + 128 * Csharp * Cb2 * Density.KRho d P C_R gamma * KE ^ 2 * eps0) * eps0 ^ 2 := by
    rw [diss_eps_sq_eq_setIntegral P GD.data13.fcoeff hT (GD.data09.intD T hT)]
    exact hbd
  -- enlarge `ε₀` to `ε_A` in the last coefficient
  have hgrow : (0 : ℝ) ≤ 128 * Csharp * Cb2 * Density.KRho d P C_R gamma * KE ^ 2 := by positivity
  have hCd : Cdiss Cstar Csharp Cb1 Cb2 (Density.KRho d P C_R gamma) KE epsA ^ 2
      = 1 + 32 * Cstar * Cb1 * Density.KRho d P C_R gamma * KE
        + 128 * Csharp * Cb2 * Density.KRho d P C_R gamma * KE ^ 2 * epsA := by
    have harg : (0 : ℝ) ≤ 1 + 32 * Cstar * Cb1 * Density.KRho d P C_R gamma * KE
        + 128 * Csharp * Cb2 * Density.KRho d P C_R gamma * KE ^ 2 * epsA := by positivity
    exact Real.sq_sqrt harg
  have hcoef : 128 * Csharp * Cb2 * Density.KRho d P C_R gamma * KE ^ 2 * eps0
      ≤ 128 * Csharp * Cb2 * Density.KRho d P C_R gamma * KE ^ 2 * epsA :=
    mul_le_mul_of_nonneg_left hepsA hgrow
  have hgrown : (1 + 32 * Cstar * Cb1 * Density.KRho d P C_R gamma * KE
        + 128 * Csharp * Cb2 * Density.KRho d P C_R gamma * KE ^ 2 * eps0) * eps0 ^ 2
      ≤ (1 + 32 * Cstar * Cb1 * Density.KRho d P C_R gamma * KE
        + 128 * Csharp * Cb2 * Density.KRho d P C_R gamma * KE ^ 2 * epsA) * eps0 ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg eps0)
  have hfinal : Diss_eps P GD.fcoeff T ^ 2
      ≤ (Cdiss Cstar Csharp Cb1 Cb2 (Density.KRho d P C_R gamma) KE epsA * eps0) ^ 2 := by
    rw [mul_pow, hCd]
    simp only [GlobalData.fcoeff_eq]
    linarith [hsq, hgrown]
  have hstep := Real.sqrt_le_sqrt hfinal
  rwa [Real.sqrt_sq (Diss_eps_nonneg P GD.fcoeff T),
    Real.sqrt_sq (mul_nonneg (Cdiss_nonneg _ _ _ _ _ _ _) heps0.le)] at hstep

/-! ## `thm:P14-main` -/

/-- **`thm:P14-main` — the global bootstrap closure, in the source's own three clauses.**

There exists a reaction constant `C_HL ≥ 0` such that for every small `ε₀` and every horizon
`T ≥ 0`,

    ρ_ε(T) ≤ 2K_ρε₀ ,   Ener_ε(T) ≤ 2K_Eε₀ ,   Diss_ε(T) ≤ C_diss·ε₀ ,

with `K_ρ = KRho d P C_R gamma`, `K_E = KEner …` and `ε_* = epsStar …`, each transcribed from
the landed signature of the theorem that imposes it.

**Every hypothesis is either `GlobalData`'s standing regularity or one of P13's six parameter
conditions.** No improvement, no absorption and no dissipation identification is assumed.

The `∃ C_HL` at the head is `rem:P14-quantifiers`' ledger in the type: `C_HL` is chosen before
`ε₀`, which the packet's repair R1 made expressible; `ε_*` mentions `C_HL` and so must come
after it, and `T` comes last.

**Binder order (P15 gate G-1, branch (a)).** `∃ C_HL` here precedes the *bundle* as well, so a
single reaction constant — and hence a single threshold `ε_*` and a single triple of headline
constants — serves every `GlobalData` over the same `(P, C_R, γ_W, C_W, C_W')`. That is the
hypothesis `eq:P15-uniform` needs; `global_bound_family` reads it off for a family indexed by
the regularization parameter. `global_bound` below is this theorem at a single bundle,
unchanged in statement. -/
theorem global_bound_uniform
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    (hg : 0 < gamma) (hCR0 : 0 ≤ C_R) (hCW0 : 0 < C_W) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ {Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ}
        (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2),
        0 ≤ Cb1 → 0 ≤ Cb2 →
        ∀ {mu : ℝ}, lam P 0 ≤ mu → GD.data13.lamin ≤ mu → mu ≤ P.lam1 →
        ∀ eps0 : ℝ, 0 < eps0 →
        eps0 ≤ epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W C_HL →
        SmallDataAt P mu GD.fincoeff eps0 →
        ∀ T : ℝ, 0 ≤ T →
          Rho_eps P GD.rhohat T ≤ 2 * Density.KRho d P C_R gamma * eps0
            ∧ Ener_eps P GD.fcoeff T ≤ 2 * KEnerAt d P Cstar Cb1 C_R gamma * eps0
            ∧ Diss_eps P GD.fcoeff T
                ≤ Cdiss Cstar Csharp Cb1 Cb2 (Density.KRho d P C_R gamma)
                    (KEnerAt d P Cstar Cb1 C_R gamma)
                    (epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W C_HL) * eps0 := by
  obtain ⟨C_HL, hC0, hCHLfam⟩ :=
    exists_densityImprovementAt_uniform (P := P) (C_W' := C_W') hq has hathr hg hCR0 hCW0
  refine ⟨C_HL, hC0, ?_⟩
  intro Cstar Csharp Cflat CT kap Cb1 Cb2 GD hCb1 hCb2 mu hmu hGDmu hmuhi
    eps0 heps0 heps hsmall T hT
  have hCHL : DensityImprovementAt GD C_HL := hCHLfam GD
  have hKE1 : 1 ≤ KEnerAt d P Cstar Cb1 C_R gamma :=
    one_le_KEnerAt d P C_R gamma GD.data09.hCstar hCb1
  -- the three smallness thresholds, unpacked from `ε_*`
  have hmin : epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W C_HL
      = min (min (1 / (16 * (Nonlinear.Nm d (Nat.floor P.m) : ℝ) * Csharp * Cb2
            * Density.KRho d P C_R gamma))
          (P.a * P.delta / (8 * Cflat * lam P 0 * CT * KEnerAt d P Cstar Cb1 C_R gamma)))
        (1 / (16 * KEnerAt d P Cstar Cb1 C_R gamma
          * (1 + Volterra.Resolvent.Cres P C_R gamma)
          * (Density.Cnl d (Nat.floor P.m) P C_W + C_HL))) := rfl
  rw [hmin] at heps
  have heps2 := le_trans heps (le_trans (min_le_left _ _) (min_le_left _ _))
  have heps1 := le_trans heps (le_trans (min_le_left _ _) (min_le_right _ _))
  have heps13 := le_trans heps (min_le_right _ _)
  have hcl := global_closure GD hCHL hKE1 heps0 hCb1 hCb2 hmu hGDmu hmuhi hsmall
    le_rfl heps1 heps2 heps13 T hT
  refine ⟨hcl.1, hcl.2, ?_⟩
  refine diss_bound GD hT hKE1 heps0 hCb1 hCb2 hmu hsmall heps1 ?_ hcl
  rw [hmin]
  exact heps

/-- **`thm:P14-main` — the global bootstrap closure, at a single bundle.**

Statement unchanged from the P14 landing; the proof is `global_bound_uniform` applied at `GD`. -/
theorem global_bound
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    (hg : 0 < gamma) (hCR0 : 0 ≤ C_R) (hCW0 : 0 < C_W)
    (hCb1 : 0 ≤ Cb1) (hCb2 : 0 ≤ Cb2) {mu : ℝ}
    (hmu : lam P 0 ≤ mu) (hGDmu : GD.data13.lamin ≤ mu) (hmuhi : mu ≤ P.lam1) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ eps0 : ℝ, 0 < eps0 →
        eps0 ≤ epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W C_HL →
        SmallDataAt P mu GD.fincoeff eps0 →
        ∀ T : ℝ, 0 ≤ T →
          Rho_eps P GD.rhohat T ≤ 2 * Density.KRho d P C_R gamma * eps0
            ∧ Ener_eps P GD.fcoeff T ≤ 2 * KEnerAt d P Cstar Cb1 C_R gamma * eps0
            ∧ Diss_eps P GD.fcoeff T
                ≤ Cdiss Cstar Csharp Cb1 Cb2 (Density.KRho d P C_R gamma)
                    (KEnerAt d P Cstar Cb1 C_R gamma)
                    (epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W C_HL) * eps0 := by
  obtain ⟨C_HL, hC0, hmain⟩ :=
    global_bound_uniform (P := P) (C_W' := C_W') hq has hathr hg hCR0 hCW0
  exact ⟨C_HL, hC0, hmain GD hCb1 hCb2 hmu hGDmu hmuhi⟩

/-! ## `eq:P15-uniform` — the three bounds along a family of regularization parameters -/

/-- **`eq:P15-uniform`** — the P14 closure, ε-uniformly.

For a family `ε ↦ GDfam ε` of `GlobalData` bundles sharing the bracketed constants and indexed so
that `(GDfam ε).data13.eps = ε`, there is **one** reaction constant `C_HL`, hence **one**
threshold `ε_*` and **one** triple `(2K_ρ, 2K_E, C_diss)`, valid at every `ε ∈ (0, ε₁]`:

    ρ_ε(T) ≤ 2K_ρε₀ ,   Ener_ε(T) ≤ 2K_Eε₀ ,   Diss_ε(T) ≤ C_diss·ε₀     for all T ≥ 0 .

This is the first statement in the project quantified over the regularization parameter, and it
is the sole input P15 takes from P14. It is a corollary of `global_bound_uniform` and nothing
else: the three constants and `ε_*` are closed expressions in `(d, P, C_R, γ_W, C_W, C_*, C_♯,
C_♭, C_T, C_{b,1}, C_{b,2}, C_HL)` and mention no bundle, so instantiating at `GDfam ε` for each
`ε` changes none of them.

## Interval and regime

`ε` ranges over the half-open interval `(0, ε₁]` — the regime in which the regularized problem is
posed — and `T` over the whole forward half-line `[0,∞)`. Neither bound degrades as `ε ↓ 0`. -/
theorem global_bound_family
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    (hg : 0 < gamma) (hCR0 : 0 ≤ C_R) (hCW0 : 0 < C_W)
    (hCb1 : 0 ≤ Cb1) (hCb2 : 0 ≤ Cb2) {mu : ℝ}
    (hmu : lam P 0 ≤ mu) (hmuhi : mu ≤ P.lam1)
    (eps1 : ℝ)
    (GDfam : ℝ → GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    (hfam : ∀ ε ∈ Set.Ioc (0 : ℝ) eps1, (GDfam ε).data13.eps = ε)
    (hGDmu : ∀ ε ∈ Set.Ioc (0 : ℝ) eps1, (GDfam ε).data13.lamin ≤ mu) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ eps0 : ℝ, 0 < eps0 →
        eps0 ≤ epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W C_HL →
        (∀ ε ∈ Set.Ioc (0 : ℝ) eps1,
          SmallDataAt P mu (GDfam ε).fincoeff eps0) →
        ∀ ε ∈ Set.Ioc (0 : ℝ) eps1, (GDfam ε).data13.eps = ε ∧
          ∀ T : ℝ, 0 ≤ T →
            Rho_eps P (GDfam ε).rhohat T ≤ 2 * Density.KRho d P C_R gamma * eps0
              ∧ Ener_eps P (GDfam ε).fcoeff T ≤ 2 * KEnerAt d P Cstar Cb1 C_R gamma * eps0
              ∧ Diss_eps P (GDfam ε).fcoeff T
                  ≤ Cdiss Cstar Csharp Cb1 Cb2 (Density.KRho d P C_R gamma)
                      (KEnerAt d P Cstar Cb1 C_R gamma)
                      (epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W C_HL) * eps0 := by
  obtain ⟨C_HL, hC0, hmain⟩ :=
    global_bound_uniform (P := P) (C_W' := C_W') hq has hathr hg hCR0 hCW0
  refine ⟨C_HL, hC0, ?_⟩
  intro eps0 heps0 heps hsmall ε hε
  exact ⟨hfam ε hε,
    hmain (GDfam ε) hCb1 hCb2 hmu (hGDmu ε hε) hmuhi
      eps0 heps0 heps (hsmall ε hε)⟩

/-- **`thm:P14-main`, `∞`-horizon form.** The three horizon suprema, summed.

`Diss_ε(∞)` is taken to be `Continuation.horizonSup (Diss_ε …)`, the supremum over `[0,∞)`.
P01 leaves that value undefined (correction C5), so this is the packet's own extension of its
convention rather than a transcription. The density and energy halves are
`global_closure_horizonSup`; the dissipation half is `csSup_le` against the per-horizon bound,
with the witness at `T = 0`. -/
theorem global_bound_horizonSup
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    (hg : 0 < gamma) (hCR0 : 0 ≤ C_R) (hCW0 : 0 < C_W)
    (hCb1 : 0 ≤ Cb1) (hCb2 : 0 ≤ Cb2) {mu : ℝ}
    (hmu : lam P 0 ≤ mu) (hGDmu : GD.data13.lamin ≤ mu) (hmuhi : mu ≤ P.lam1) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ eps0 : ℝ, 0 < eps0 →
        eps0 ≤ epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W C_HL →
        SmallDataAt P mu GD.fincoeff eps0 →
          Continuation.horizonSup (Rho_eps P GD.rhohat)
              + Continuation.horizonSup (Ener_eps P GD.fcoeff)
              + Continuation.horizonSup (Diss_eps P GD.fcoeff)
            ≤ (2 * Density.KRho d P C_R gamma + 2 * KEnerAt d P Cstar Cb1 C_R gamma
                + Cdiss Cstar Csharp Cb1 Cb2 (Density.KRho d P C_R gamma)
                    (KEnerAt d P Cstar Cb1 C_R gamma)
                    (epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W C_HL)) * eps0 := by
  obtain ⟨C_HL, hC0, hmain⟩ :=
    global_bound GD hq has hathr hg hCR0 hCW0 hCb1 hCb2 hmu hGDmu hmuhi
  refine ⟨C_HL, hC0, ?_⟩
  intro eps0 heps0 heps hsmall
  have hpt := hmain eps0 heps0 heps hsmall
  have hsup : ∀ (f : ℝ → ℝ) (c : ℝ), (∀ T, 0 ≤ T → f T ≤ c) →
      Continuation.horizonSup f ≤ c := by
    intro f c hf
    refine csSup_le ⟨f 0, 0, Set.self_mem_Ici, rfl⟩ ?_
    rintro y ⟨S, hS, rfl⟩
    exact hf S (Set.mem_Ici.mp hS)
  have hR := hsup _ _ fun T hT => (hpt T hT).1
  have hE := hsup _ _ fun T hT => (hpt T hT).2.1
  have hD := hsup _ _ fun T hT => (hpt T hT).2.2
  linarith

/-- **`cor:P14-verbatim` / `thm:P14-verbatim` — the single-constant form.**

There are a bootstrap constant `K ≥ 1` and a threshold `ε_A > 0` such that for every admissible
`ε₀ ≤ ε_A`,

    ρ_ε(∞) + Ener_ε(∞) + Diss_ε(∞) ≤ 5Kε₀ .

`K := max(max(K_ρ, K_E), C_diss)` and `ε_A := ε_*`, so `2K_ρ + 2K_E + C_diss ≤ 5K` and the bound
is `global_bound_horizonSup` composed with that inequality. The source writes `≤ C K ε₀` with
`C := 5` a separate symbol; the `5` is inlined here.

The four positivity hypotheses `0 < C_♯`, `0 < C_♭`, `0 < C_T`, `0 < C_{b,2}` appear only to make
`ε_A > 0`: `LDParameters` carries none of those constants and no landed lemma bounds them below,
which is exactly what `epsStar_pos` records. -/
theorem global_bound_verbatim
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    (hg : 0 < gamma) (hCR0 : 0 ≤ C_R) (hCW0 : 0 < C_W)
    (hCb1 : 0 ≤ Cb1) (hCb2 : 0 < Cb2) (hCsharp : 0 < Csharp) (hCflat : 0 < Cflat)
    (hCT : 0 < CT) {mu : ℝ} (hmu : lam P 0 ≤ mu) (hGDmu : GD.data13.lamin ≤ mu)
    (hmuhi : mu ≤ P.lam1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ epsA : ℝ, 0 < epsA ∧
      ∀ eps0 : ℝ, 0 < eps0 → eps0 ≤ epsA →
        SmallDataAt P mu GD.fincoeff eps0 →
        Continuation.horizonSup (Rho_eps P GD.rhohat)
            + Continuation.horizonSup (Ener_eps P GD.fcoeff)
            + Continuation.horizonSup (Diss_eps P GD.fcoeff)
          ≤ 5 * K * eps0 := by
  obtain ⟨C_HL, hC0, hmain⟩ :=
    global_bound_horizonSup GD hq has hathr hg hCR0 hCW0 hCb1 hCb2.le hmu hGDmu hmuhi
  set KR : ℝ := Density.KRho d P C_R gamma with hKRdef
  set KE : ℝ := KEnerAt d P Cstar Cb1 C_R gamma with hKEdef
  set epsA : ℝ := epsStarAt d P Cstar Csharp Cflat CT Cb1 Cb2 C_R gamma C_W C_HL with hepsAdef
  set CD : ℝ := Cdiss Cstar Csharp Cb1 Cb2 KR KE epsA with hCDdef
  have hKR1 : (1 : ℝ) ≤ KR := Density.one_le_KRho d P C_R gamma
  have hKE1 : (1 : ℝ) ≤ KE := one_le_KEnerAt d P C_R gamma GD.data09.hCstar hCb1
  have hepsA0 : 0 < epsA :=
    epsStarAt_pos d P hq has GD.data09.hCstar hCsharp hCflat hCT hCb1 hCb2 hCR0 hg hCW0 hC0
  have hCD0 : (0 : ℝ) ≤ CD := Cdiss_nonneg _ _ _ _ _ _ _
  refine ⟨max (max KR KE) CD, ?_, epsA, hepsA0, ?_⟩
  · exact le_trans hKR1 (le_trans (le_max_left KR KE) (le_max_left _ CD))
  · intro eps0 heps0 heps hsmall
    have hbd := hmain eps0 heps0 heps hsmall
    have hKRle : KR ≤ max (max KR KE) CD := le_trans (le_max_left KR KE) (le_max_left _ CD)
    have hKEle : KE ≤ max (max KR KE) CD := le_trans (le_max_right KR KE) (le_max_left _ CD)
    have hCDle : CD ≤ max (max KR KE) CD := le_max_right _ CD
    have hcoeff : 2 * KR + 2 * KE + CD ≤ 5 * max (max KR KE) CD := by linarith
    exact le_trans hbd (mul_le_mul_of_nonneg_right hcoeff heps0.le)

end LandauDamping
