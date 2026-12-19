import LandauDamping.Gevrey.GlobalClosure.Derived

/-!
# The two improvement steps, **derived** from `GlobalData`

The content of the packet's gate G-A, ruled to branch (b): the two hypotheses `hH2` and `hH3`
that the abstract bootstrap closure consumes are not assumed by P14. They are proved here, by
calling P09's landed `EnergyBootstrap.energy_improvement` and P13's landed
`Density.density_improvement_toReal` on the standing regularity of `GlobalData` and nothing else.

## The three declarations

* `forcing_of_absorption` — **`eq:P09-pointwise-abs`**, i.e. `EnergyScalars.forcing`, obtained by
  applying P08's absorption (D) to the pre-absorption forcing bound. The absorption is
  `EnergyBootstrap.absorption_of_bootstrap`, which until the `DEC-10` Slice B packet landed had
  no Lean consumer at all — the packet's gate G-E is exactly the discovery that its hypothesis
  (Λ) was unsatisfiable at the origin under P01's closed-form Gevrey radius. Here (Λ) is the
  landed `neg_deriv_lam_ge` with `c_λ = a·δ`.
* `energy_improvement_of_globalData` — **`cor:P09-improve`**, this is `hH2`.
* `density_improvement_of_globalData` — **`thm:P13-main`**, this is `hH3`.

## Where `ε_*`'s middle term earns its place

`forcing_of_absorption`'s `heps1` is P09's `eq:P09-eps1`, the middle term of `epsStar`. Without
it P08's absorption (D) would be a free assumption, which the source explicitly forbids. It is
the one smallness threshold that is spent *inside* the energy improvement rather than at its
boundary.

## `C_HL` before `ε₀`

`DensityImprovementAt` is the specialization of `density_improvement_toReal` to a `GlobalData`
bundle: a predicate on the reaction constant `C_HL` alone, with `ε₀` and `K_Ener` quantified
**inside** it. That ordering is only expressible because of the packet's repair R1, which moved
`ε₀` inside the `∃ C_HL` of `assembly_flat_of_P12` and its three descendants (register entry
`HYG-P12-eps0-before-CHL`). It is the dependency ledger of `rem:P14-quantifiers`, in the type.

## Interval and regime

`forcing_of_absorption` and `energy_improvement_of_globalData` are stated at a fixed horizon
`0 ≤ T`; `density_improvement_of_globalData` at `0 ≤ T` as well, splitting on `T = 0` (where
`Rho_ε(0) = 0` settles it) and `T > 0` (which is P13's own regime). Every constant is bound
outside the horizon.
-/

namespace LandauDamping

open CylinderFourier FieldTrace MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

variable {d : ℕ} {P : LDParameters d}
variable {C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ}

/-! ## `eq:P09-pointwise-abs`: the forcing bound, with the absorption discharged -/

/-- **`EnergyScalars.forcing` on the bundle** — P08's absorption (D), applied.

`GlobalData09.forcingPre` is P07's background estimate plus P08's nonlinear estimate, with P08's
dissipation term `C_♭λ(t)⟨t⟩^{2−κ}𝖱(t)𝖣(t)` still on the right. `absorption_of_bootstrap` bounds
that factor by `½(−λ̇(t))` on `[0,T]`, so doubling it and substituting gives exactly the field
`EnergyScalars.forcing`.

Of the absorption's thirteen arguments **eight are derived here**: `hlamnn` from `lam_nonneg`,
`hlamono` from `lam_le_lam_zero`, `hbddE` from `GlobalData.bddAbove_enerFun`, (Λ) from
`neg_deriv_lam_ge`, and `hRnn`/`hTr`/`hCflat`/`hCT` are `GlobalData09` fields. Only `hkap`,
`hKE`, `heps0`, `heps1` and the energy ceiling `hEner` are supplied by the caller, and the last
is admissibility.

**`c_λ` is pinned at `a·δ`.** The blueprint left it free and carried (Λ) as a `GlobalData` field;
gate G-E found that field false at `t = 0`, and the `DEC-10` Slice B redefinition of the Gevrey
radius makes (Λ) a theorem at exactly this constant.

Interval/regime: the closed window `Set.Icc 0 T` with `0 ≤ T`, matching `EnergyScalars`' own
fields. -/
theorem forcing_of_absorption
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    {T : ℝ} (hT : 0 ≤ T) {KE eps0 : ℝ} (hKE : 1 ≤ KE) (heps0 : 0 < eps0)
    (heps1 : eps0 ≤ P.a * P.delta / (8 * Cflat * lam P 0 * CT * KE))
    (hEner : Ener_eps P GD.fcoeff T ≤ 4 * KE * eps0) :
    ∀ t ∈ Set.Icc 0 T,
      2 * GD.data09.G t
        ≤ 2 * Cstar * jbr t * GD.data09.R t * EnergyBootstrap.enerFun P GD.fcoeff t
          + 2 * Csharp * jbr t ^ (2 : ℝ) * GD.data09.R t
              * EnergyBootstrap.enerSqFun P GD.fcoeff t
          + (-deriv (lam P) t) * dissD P GD.fcoeff t := by
  have habs := EnergyBootstrap.absorption_of_bootstrap
    (lamv := lam P) (R := GD.data09.R) (E := EnergyBootstrap.enerFun P GD.fcoeff)
    (dotlam := fun t => -deriv (lam P) t) (clam := P.a * P.delta)
    GD.data09.hkap GD.data09.hCflat GD.data09.hCT hKE heps0
    (lam_nonneg P) (fun t ht => lam_le_lam_zero P ht.1)
    (fun t ht => GD.data09.Rnn t (Set.mem_Ici.mpr ht.1))
    (neg_deriv_lam_ge_on_Icc P T)
    (fun t ht => GD.data09.hTr t (Set.mem_Ici.mpr ht.1))
    (GD.bddAbove_enerFun hT) heps1 hEner
  intro t ht
  have hpre := GD.data09.forcingPre t (Set.mem_Ici.mpr ht.1)
  -- the type ascription beta-reduces `dotlam t`, and `fcoeff_eq` puts both sides in the
  -- `data13.fcoeff` spelling, before `linarith` normalizes the monomials
  have hhalf : Cflat * lam P t * jbr t ^ (2 - kap) * GD.data09.R t
      ≤ (1 / 2) * (-deriv (lam P) t) := habs t ht
  have hmul : Cflat * lam P t * jbr t ^ (2 - kap) * GD.data09.R t * dissD P GD.data13.fcoeff t
      ≤ (1 / 2) * (-deriv (lam P) t) * dissD P GD.data13.fcoeff t :=
    mul_le_mul_of_nonneg_right hhalf (dissD_nonneg P GD.data13.fcoeff t)
  simp only [GlobalData.fcoeff_eq]
  linarith

/-! ## `hH2`: the energy improvement -/

/-- **`EnergyScalars` at the bundle's pinned quantities.**

`EnergyScalars_of_bootstrapQuantities` discharges five of the twenty fields itself (`hNm`, `Enn`,
`Qnn`, `QE`, `EQ`). Of the remaining fifteen, `GlobalData09` supplies nine (`hCstar`, `hCsharp`,
`Rnn` and the six integrability conditions) and `energy`; `forcing` is `forcing_of_absorption`;
and **four are derived**: `hT` from the horizon hypothesis, `Dnn` from `dissD_nonneg`, `dlnn`
from `deriv_lam_nonpos`, and `bddE` from `GlobalData.bddAbove_enerFun`.

Interval/regime: one fixed horizon `0 ≤ T`. -/
theorem energyScalars_of_globalData
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    {T : ℝ} (hT : 0 ≤ T) {KE eps0 : ℝ} (hKE : 1 ≤ KE) (heps0 : 0 < eps0)
    (heps1 : eps0 ≤ P.a * P.delta / (8 * Cflat * lam P 0 * CT * KE))
    (hEner : Ener_eps P GD.fcoeff T ≤ 4 * KE * eps0) :
    EnergyBootstrap.EnergyScalars T (Nonlinear.Nm d (Nat.floor P.m) : ℝ) Cstar Csharp
      (EnergyBootstrap.enerFun P GD.fcoeff) (EnergyBootstrap.enerSqFun P GD.fcoeff)
      (dissD P GD.fcoeff) GD.data09.R GD.data09.G (fun t => -deriv (lam P) t) :=
  EnergyBootstrap.EnergyScalars_of_bootstrapQuantities P GD.fcoeff hT
    GD.data09.hCstar GD.data09.hCsharp
    (fun t _ => dissD_nonneg P GD.fcoeff t)
    (fun t ht => GD.data09.Rnn t (Set.mem_Ici.mpr ht.1))
    (fun t ht => by have h := deriv_lam_nonpos P ht.1; linarith)
    (GD.data09.intI1 T hT) (GD.data09.intI2 T hT) (GD.data09.intD T hT)
    (GD.data09.intER T hT) (GD.data09.intQR T hT) (GD.data09.intG T hT)
    (GD.bddAbove_enerFun hT)
    (fun t ht => GD.data09.energy t (Set.mem_Ici.mpr ht.1))
    (forcing_of_absorption GD hT hKE heps0 heps1 hEner)

/-- **`𝖤(0) ≤ ε₀`** — `lem:P01-initial`'s energy half, read at `enerFun` rather than at `Ener_ε`.

`Ener_eps_zero_eq` says the two agree at `T = 0`, so this is `Ener_eps_zero_le`. The
identification `f_ε(0) = f_{ε,in}` enters only through `GlobalData13.hinit` (register entry
`D-4`), exactly as in the landed `initial_bounds`. -/
theorem enerFun_zero_le
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    {mu eps0 : ℝ} (hmu : lam P 0 ≤ mu) (hsmall : SmallDataAt P mu GD.fincoeff eps0) :
    EnergyBootstrap.enerFun P GD.fcoeff 0 ≤ eps0 := by
  have h := Ener_eps_zero_le_at P GD.fincoeff GD.fcoeff hmu eps0 hsmall GD.data13.hinit
  rwa [Ener_eps_zero_eq] at h

/-- **`hH2`, derived — `cor:P09-improve` on the bundle.**

    Ener_ε(T) ≤ 2 K_E ε₀ ,

from admissibility at `T`, the choice `eq:P09-KE` of `K_E`, and the two smallness thresholds
`eq:P09-eps1` (spent inside the absorption) and `eq:P09-eps2`.

Two of `energy_improvement`'s arguments are derived rather than assumed: `hE0` is
`enerFun_zero_le` and `_hRho` is `Rho_eps_nonneg`. The density input `hboot` is the density half
of admissibility, and `hI1`/`hI2` are `GlobalData09` fields — so the density quantity enters only
through `Rho_ε(T) ≤ 4K_ρε₀`, which is the source's own coupling.

Interval/regime: one fixed horizon `0 ≤ T`; `Nm` is the multi-index cardinality
`Nonlinear.Nm d ⌊P.m⌋₊` and nothing more. -/
theorem energy_improvement_of_globalData
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    {T KR KE eps0 mu : ℝ} (hT : 0 ≤ T) (hKR : 1 ≤ KR) (hKE : 1 ≤ KE)
    (heps0 : 0 < eps0) (hmu : lam P 0 ≤ mu)
    (hCb1 : 0 ≤ Cb1) (hCb2 : 0 ≤ Cb2)
    (hsmall : SmallDataAt P mu GD.fincoeff eps0)
    (hKEchoice : KEner (Nonlinear.Nm d (Nat.floor P.m) : ℝ) Cstar Cb1 KR ≤ KE)
    (heps1 : eps0 ≤ P.a * P.delta / (8 * Cflat * lam P 0 * CT * KE))
    (heps2 : eps0 ≤ 1 / (16 * (Nonlinear.Nm d (Nat.floor P.m) : ℝ) * Csharp * Cb2 * KR))
    (hadm : Admissible P GD.rhohat GD.fcoeff KR KE eps0 T) :
    Ener_eps P GD.fcoeff T ≤ 2 * KE * eps0 :=
  (EnergyBootstrap.energy_improvement
    (energyScalars_of_globalData GD hT hKE heps0 heps1 hadm.2)
    (enerFun_zero_le GD hmu hsmall) heps0 hKR hKE hCb1 hCb2
    (Rho_eps_nonneg P GD.rhohat T)
    (GD.data09.hI1 T hT) (GD.data09.hI2 T hT) hadm.1 hKEchoice heps2).2

/-! ## `hH3`: the density improvement -/

/-- **`thm:P13-main`, specialized to a `GlobalData` bundle and to its own reaction constant.**

A predicate on `C_HL` alone: `ε₀` and `K_Ener` are quantified *inside*, which is the dependency
ledger of `rem:P14-quantifiers` and is expressible only after the packet's repair R1 moved `ε₀`
inside `assembly_flat_of_P12`'s `∃ C_HL`.

The conclusion is at `Volterra.Resolvent.Nb`, P13's own extended-nonnegative quantity;
`density_improvement_of_globalData` transports it to `Rho_ε` through `Nb_eq_Rho_eps`. -/
def DensityImprovementAt
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    (C_HL : ℝ) : Prop :=
  ∀ mu : ℝ, GD.data13.lamin ≤ mu → mu ≤ P.lam1 →
    ∀ K_Ener eps0 : ℝ, 0 ≤ eps0 → 1 ≤ K_Ener →
    eps0 ≤ 1 / (16 * K_Ener * (1 + Volterra.Resolvent.Cres P C_R gamma)
      * (Density.Cnl d (Nat.floor P.m) P C_W + C_HL)) →
    SmallDataAt P mu GD.fincoeff eps0 →
    ∀ T : ℝ, 0 < T → Ener_eps P GD.fcoeff T ≤ 4 * K_Ener * eps0 →
      (Volterra.Resolvent.Nb P T GD.rhohat).toReal
        ≤ 2 * Density.KRho d P C_R gamma * eps0

/-- **P13's reaction constant exists, uniformly in the bundle's data.**

This is where `GlobalData13`'s forty-odd fields are spent: each one is exactly one hypothesis of
`Density.density_improvement_toReal`, in the order that theorem states them. Two of its
hypotheses are **not** fields and are derived here — P13's `hfin` (H25) is
`GlobalData.Nb_ne_top`, and P13's `hbddE` (H37) is `GlobalData.bddAbove_enerFun`, which is also
`EnergyScalars`' `bddE`: one hypothesis, two packets, zero fields.

`C_HL` is produced **before** any `ε₀` is named, so `epsStar` may legitimately take it as an
argument.

**Binder order (P15 gate G-1, branch (a)).** `∃ C_HL` also precedes the *bundle*: the witness is
`Density.density_improvement_toReal P hq has hathr C_R gamma C_W C_W' hg hCR0 hCW0`, an argument
list that mentions no `GlobalData`, so one reaction constant serves an entire family of bundles
sharing `(P, C_R, γ_W, C_W, C_W')` — in particular a family indexed by the regularization
parameter `ε = GD.data13.eps`. That is what `eq:P15-uniform` needs and what the previously landed
binder order (`GD` first) could not express. `exists_densityImprovementAt` below is this theorem
at a single bundle, unchanged in statement. -/
theorem exists_densityImprovementAt_uniform
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    (hg : 0 < gamma) (hCR0 : 0 ≤ C_R) (hCW0 : 0 < C_W) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ {Cstar Csharp Cflat CT kap Cb1 Cb2 : ℝ}
        (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2),
        DensityImprovementAt GD C_HL := by
  obtain ⟨C_HL, hC0, hmain⟩ :=
    Density.density_improvement_toReal P hq has hathr C_R gamma C_W C_W' hg hCR0 hCW0
  refine ⟨C_HL, hC0, ?_⟩
  intro Cstar Csharp Cflat CT kap Cb1 Cb2 GD mu hGDmu hmuhi
    K_Ener eps0 heps00 hKE heps13
    hsmall T hT hEnerBoot
  exact hmain eps0 heps00 GD.data13.eps GD.data13.G0 GD.data13.Mbd K_Ener
    GD.data13.heps_pos GD.data13.heps_le hKE heps13 T hT
    GD.data13.W GD.data13.f0hat GD.data13.gradf0hat
    GD.data13.hW GD.data13.hW' GD.data13.hgrad GD.data13.hG0bd GD.data13.hf0meas GD.data13.hf0bd
    GD.data13.Res GD.data13.hres GD.data13.hRmeas GD.data13.hid
    GD.data13.rho GD.data13.H GD.data13.Hin GD.data13.THLf GD.data13.Tnlf GD.data13.Hdeff
    GD.data13.hrhomeas GD.data13.hHmeas GD.data13.hHinmeas GD.data13.hTHLmeas
    GD.data13.hTnlmeas GD.data13.hHdefmeas
    (GD.data13.hrhoint T hT) (GD.data13.hHint T hT) (GD.data13.hvolt T hT) GD.data13.hHsplit
    (GD.Nb_ne_top hT.le)
    GD.data13.lamin mu GD.data13.hlaminlo hGDmu hmuhi
    GD.data13.fin hsmall GD.data13.hvelin GD.data13.hregin GD.data13.hL2in GD.data13.hintin
    GD.data13.hbddin GD.data13.hHinf
    GD.data13.A
    (fun tau htau => GD.data13.hvel tau (Set.mem_Ici.mpr htau.1))
    (fun tau htau => GD.data13.hreg tau (Set.mem_Ici.mpr htau.1))
    (fun tau htau => GD.data13.hL2 tau (Set.mem_Ici.mpr htau.1))
    (fun tau htau => GD.data13.hfinA tau (Set.mem_Ici.mpr htau.1))
    (GD.bddAbove_enerFun hT.le)
    GD.data13.hV GD.data13.hTnlf_eq GD.data13.hHdeff_eq GD.data13.hTHLf_eq hEnerBoot

/-- **P13's reaction constant exists, uniformly in the bundle's data** — the single-bundle form.

Statement unchanged from the P14 landing; the proof is now
`exists_densityImprovementAt_uniform` applied at `GD`. -/
theorem exists_densityImprovementAt
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    (hg : 0 < gamma) (hCR0 : 0 ≤ C_R) (hCW0 : 0 < C_W) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧ DensityImprovementAt GD C_HL := by
  obtain ⟨C_HL, hC0, hmain⟩ :=
    exists_densityImprovementAt_uniform (P := P) (C_W' := C_W') hq has hathr hg hCR0 hCW0
  exact ⟨C_HL, hC0, hmain GD⟩

/-- **`hH3`, derived — `thm:P13-main` at `Rho_ε`.**

    Rho_ε(T) ≤ 2 K_ρ ε₀ ,   K_ρ = KRho d P C_R gamma ,

for every `0 ≤ T`, from admissibility at `T` and P13's smallness `eq:P13-eps0`.

The horizon splits. At `T = 0` the conclusion is `0 ≤ 2K_ρε₀`, from `Rho_eps_zero` and
`1 ≤ K_ρ`. At `T > 0` it is P13's own bound at `N_b`, transported to `Rho_ε` by
`GlobalData.Rho_eps_eq_Nb_toReal` — a transport that carries no zero-mode caveat only because
the packet's repair R2 re-indexed `Rho_eps` to the punctured lattice.

Interval/regime: `0 ≤ T`. `K_ρ` depends on `(d, P, C_R, gamma)` alone and is fixed before `K_E`
and `ε₀`, which is `rem:P13-quantifiers`' ledger. -/
theorem density_improvement_of_globalData
    (GD : GlobalData P C_R gamma C_W C_W' Cstar Csharp Cflat CT kap Cb1 Cb2)
    {C_HL : ℝ} (hCHL : DensityImprovementAt GD C_HL)
    {T KR KE eps0 mu : ℝ} (hT : 0 ≤ T) (hKE : 1 ≤ KE) (heps00 : 0 ≤ eps0)
    (hGDmu : GD.data13.lamin ≤ mu) (hmuhi : mu ≤ P.lam1)
    (heps13 : eps0 ≤ 1 / (16 * KE * (1 + Volterra.Resolvent.Cres P C_R gamma)
      * (Density.Cnl d (Nat.floor P.m) P C_W + C_HL)))
    (hsmall : SmallDataAt P mu GD.fincoeff eps0)
    (hadm : Admissible P GD.rhohat GD.fcoeff KR KE eps0 T) :
    Rho_eps P GD.rhohat T ≤ 2 * Density.KRho d P C_R gamma * eps0 := by
  rcases eq_or_lt_of_le hT with hT0 | hTpos
  · have hKR1 : (1 : ℝ) ≤ Density.KRho d P C_R gamma := Density.one_le_KRho d P C_R gamma
    rw [← hT0, Rho_eps_zero]
    nlinarith
  · rw [GD.Rho_eps_eq_Nb_toReal hT]
    exact hCHL mu hGDmu hmuhi KE eps0 heps00 hKE heps13 hsmall T hTpos hadm.2

end LandauDamping
