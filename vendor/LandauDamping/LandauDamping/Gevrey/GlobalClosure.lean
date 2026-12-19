import LandauDamping.Gevrey.InitialBoundsAt

/-!
# Admissibility and the headline constants of `thm:P14-main`

The two-constant bootstrap set of `def:P14-admissible`, its downward-closure and nonemptiness
(`lem:P14-interval`, `lem:P14-nonempty`), and the four closed-form constants the headline theorem
quantifies over: `KEner` (P09's `eq:P09-KE`), `epsStar` (the three smallness thresholds of
`eq:P09-eps1`, `eq:P09-eps2` and `eq:P13-eps0`), and `Cdiss`.

**Two constants, not one.** `Admissible` is *not* P01's `def:P01-bootstrap-interval`, which shares
a single `K` between the density and energy clauses. P09's `prop:P09-singleK` proves that a single
`K` cannot be handed both to the energy hypothesis and to the density conclusion once P09 is in the
loop, so `def:P14-admissible` restates admissibility with a separate `K_ρ` and `K_E`. This module
restates it *locally* rather than editing P01's own predicate (register entry `DEC-P09-twoK` is
therefore **not** fired by this packet).

**Restated over `fcoeff`/`rhohat` rather than over a data bundle.** The blueprint states these
three declarations against the `GlobalData` structure of its item 33. When they landed, that
structure was blocked on the `DEC-10` Slice B prerequisite packet (gate G-E: at the then-landed
Gevrey radius one of its fields is false at `t = 0`). Slice B has since landed and `GlobalData`
exists, in `GlobalClosure/Data.lean`, but the shape here is kept: taking the two coefficient
families directly is strictly more general — every field of `GlobalData` that these three would
have read is either `fcoeff`, `rhohat`, or one of the monotonicity/initial-data facts carried
explicitly — and `GlobalClosure/Main.lean`'s `global_closure` instantiates them, which is the
check that the generality costs nothing.

**The constants are transcribed from the landed signatures, not from the tex.** `KEner` matches
`EnergyBootstrap.energy_improvement`'s `hKEchoice` shape; the three terms of `epsStar` are, in
order, the `heps2` of `energy_improvement`, the `heps1` of `absorption_of_bootstrap`, and the
smallness hypothesis of `Density.density_improvement_toReal`. `Cdiss`'s `32`/`128` are the
ceiling-substituted constants: the source's own proof paragraph substitutes the improved `2K`
bounds, which would give `16`/`32`, while its displayed formula uses the `4K` ceiling. A larger
constant is still an upper bound, and the displayed form is what is transcribed here.

**The `CHL` argument of `epsStar` is legitimate only because of this packet's repair R1.** After
that repair `Density.assembly_flat_of_P12` produces `C_HL` *before* any `ε₀` is named, so `epsStar`
may precede `eps0` in the quantifier ledger of `rem:P14-quantifiers`.
-/

namespace LandauDamping

open CylinderFourier MultiIndex PeriodicBox

variable {d : ℕ}

/-! ## `def:P14-admissible` -/

/-- **`def:P14-admissible`**: the time `T` is *admissible* when both bootstrap quantities sit
inside their `4K` budgets, with **separate** constants `K_ρ` and `K_E`.

Regime: every real `KR`, `KE`, `eps0` and `T`; the predicate carries no positivity of its own, so
the constants' hypotheses live at the use sites. -/
def Admissible (P : LDParameters d)
    (rhohat : ℝ → LatticeVec d → ℂ)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (KR KE eps0 T : ℝ) : Prop :=
  Rho_eps P rhohat T ≤ 4 * KR * eps0 ∧ Ener_eps P fcoeff T ≤ 4 * KE * eps0

/-- **`lem:P14-interval`, downward closure**: admissibility at `T` gives admissibility at every
`T' ∈ [0,T]`.

The whole content is that both bootstrap quantities are nondecreasing on `[0,∞)`, which is why
the two `MonotoneOn` facts are the hypotheses rather than the data that produces them: they are
supplied by `monotoneOn_Rho_eps` and `monotoneOn_Ener_eps`.

Regime: `0 ≤ T' ≤ T`. The source's trichotomy `I = [0,∞) | [0,T*) | [0,T*]` is **not** stated —
the closure this packet uses is the landed clopen argument, which never needs it
(`rem:P14-clopen-equiv`). -/
theorem admissible_downward (P : LDParameters d)
    (rhohat : ℝ → LatticeVec d → ℂ)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hRmono : MonotoneOn (Rho_eps P rhohat) (Set.Ici 0))
    (hEmono : MonotoneOn (Ener_eps P fcoeff) (Set.Ici 0))
    {KR KE eps0 T T' : ℝ} (h : Admissible P rhohat fcoeff KR KE eps0 T)
    (hT' : 0 ≤ T') (hle : T' ≤ T) :
    Admissible P rhohat fcoeff KR KE eps0 T' := by
  have hT : (0 : ℝ) ≤ T := le_trans hT' hle
  have hR : Rho_eps P rhohat T' ≤ Rho_eps P rhohat T :=
    hRmono (Set.mem_Ici.mpr hT') (Set.mem_Ici.mpr hT) hle
  have hE : Ener_eps P fcoeff T' ≤ Ener_eps P fcoeff T :=
    hEmono (Set.mem_Ici.mpr hT') (Set.mem_Ici.mpr hT) hle
  exact ⟨le_trans hR h.1, le_trans hE h.2⟩

/-- **`lem:P14-nonempty`**: the initial time is admissible.

`initial_bounds` (`lem:P01-initial`) gives `Rho_ε 0 = 0` and `Ener_ε 0 ≤ ε₀`; the budgets `4K_ρε₀`
and `4K_Eε₀` are then reached with room to spare because `K_ρ, K_E ≥ 1` and `ε₀ > 0`.

Regime: `0 < eps0`, `1 ≤ KR`, `1 ≤ KE`. The identification `f_ε(0) = f_{ε,in}` enters only through
`hinit`, exactly as in `initial_bounds` — this adds no assumption of its own (register entry
`D-4`). -/
theorem zero_admissible (P : LDParameters d)
    (fin : (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (rhohat : ℝ → LatticeVec d → ℂ)
    {KR KE eps0 mu : ℝ} (hKR : 1 ≤ KR) (hKE : 1 ≤ KE) (heps0 : 0 < eps0)
    (hmu : lam P 0 ≤ mu) (hsmall : SmallDataAt P mu fin eps0)
    (hinit : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), fcoeff 0 α = fin α) :
    Admissible P rhohat fcoeff KR KE eps0 0 := by
  obtain ⟨hR, hE⟩ := initial_bounds_at P fin fcoeff rhohat hmu eps0 hsmall hinit
  constructor
  · rw [hR]; nlinarith
  · nlinarith

/-! ## The headline constants -/

/-- **`eq:P09-KE`**, with equality: the energy bootstrap constant
`K_E = √N_m + 8 N_m C_* C_{b,1} K_ρ`.

The shape matches `EnergyBootstrap.energy_improvement`'s `hKEchoice` hypothesis exactly, so the
headline theorem may instantiate it by `le_rfl`. -/
noncomputable def KEner (Nm Cstar Cb1 KR : ℝ) : ℝ :=
  Real.sqrt Nm + 8 * Nm * Cstar * Cb1 * KR

/-- `1 ≤ K_E`, the normalization the closure needs. The first term is `≥ 1` because `N_m ≥ 1`,
and the second is nonnegative. -/
theorem one_le_KEner {Nm Cstar Cb1 KR : ℝ} (hNm : 1 ≤ Nm) (hCstar : 0 ≤ Cstar)
    (hCb1 : 0 ≤ Cb1) (hKR : 1 ≤ KR) : 1 ≤ KEner Nm Cstar Cb1 KR := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt Nm := by
    have h := Real.sqrt_le_sqrt hNm
    rwa [Real.sqrt_one] at h
  have hNm0 : (0 : ℝ) ≤ Nm := le_trans zero_le_one hNm
  have hKR0 : (0 : ℝ) ≤ KR := le_trans zero_le_one hKR
  have hsecond : (0 : ℝ) ≤ 8 * Nm * Cstar * Cb1 * KR := by positivity
  rw [KEner]
  linarith

/-- **`ε_*` of `thm:P14-main`**: the smallness threshold, the minimum of the three thresholds the
landed improvement theorems impose.

The three terms, in the order they appear:

* `1/(16 N_m C_♯ C_{b,2} K_ρ)` — P09's `eq:P09-eps2`, the `heps2` of `energy_improvement`;
* `c_λ/(8 C_flat λ(0) C_T K_E)` — P09's `eq:P09-eps1`, the `heps1` of `absorption_of_bootstrap`;
* `1/(16 K_E (1+C_res)(C_nl + C_HL))` — P13's `eq:P13-eps0`, the smallness of
  `density_improvement_toReal`.

Each is transcribed from the **landed signature**, not from the tex display. -/
noncomputable def epsStar (P : LDParameters d)
    (Nm Csharp Cb2 KR clam Cflat CT KE Cres Cnl CHL : ℝ) : ℝ :=
  min (min (1 / (16 * Nm * Csharp * Cb2 * KR)) (clam / (8 * Cflat * lam P 0 * CT * KE)))
    (1 / (16 * KE * (1 + Cres) * (Cnl + CHL)))

/-- `0 < ε_*`.

The source asserts this from "ratios of positive fixed-data quantities"; in Lean each denominator's
strict positivity is an explicit hypothesis, because `LDParameters` carries none of
`N_m, C_*, C_♯, C_flat, C_{b,1}, C_{b,2}, c_λ, C_T, C_res, C_nl, C_HL` and several are known only
nonnegative at their landed sites. The one factor that is *not* hypothesised is `λ(0) > 0`, which
comes from `lamInf_pos` and `lamInf_lt_lam`. -/
theorem epsStar_pos (P : LDParameters d)
    {Nm Csharp Cb2 KR clam Cflat CT KE Cres Cnl CHL : ℝ}
    (hNm : 0 < Nm) (hCsharp : 0 < Csharp) (hCb2 : 0 < Cb2) (hKR : 0 < KR)
    (hclam : 0 < clam) (hCflat : 0 < Cflat) (hCT : 0 < CT) (hKE : 0 < KE)
    (hCres : 0 ≤ Cres) (hCnlHL : 0 < Cnl + CHL) :
    0 < epsStar P Nm Csharp Cb2 KR clam Cflat CT KE Cres Cnl CHL := by
  have hlam0 : (0 : ℝ) < lam P 0 := lt_trans (lamInf_pos P) (lamInf_lt_lam P 0)
  have hres : (0 : ℝ) < 1 + Cres := by linarith
  rw [epsStar]
  refine lt_min (lt_min ?_ ?_) ?_
  · positivity
  · positivity
  · positivity

/-- **`C_diss` of `thm:P14-main`**: the dissipation constant
`√(1 + 32 C_* C_{b,1} K_ρ K_E + 128 C_♯ C_{b,2} K_ρ K_E² ε_A)`.

The tex's displayed closed form verbatim. Its `32`/`128` are the ceiling-substituted constants —
see the module docstring. -/
noncomputable def Cdiss (Cstar Csharp Cb1 Cb2 KR KE epsA : ℝ) : ℝ :=
  Real.sqrt (1 + 32 * Cstar * Cb1 * KR * KE + 128 * Csharp * Cb2 * KR * KE ^ 2 * epsA)

/-- `C_diss ≥ 0`, unconditionally — it is a `Real.sqrt`. -/
theorem Cdiss_nonneg (Cstar Csharp Cb1 Cb2 KR KE epsA : ℝ) :
    0 ≤ Cdiss Cstar Csharp Cb1 Cb2 KR KE epsA :=
  Real.sqrt_nonneg _

/-- `1 ≤ C_diss` whenever the two correction terms are nonnegative, which is the regime the
headline theorem uses (all of `C_*, C_♯, C_{b,1}, C_{b,2}, K_ρ, K_E, ε_A ≥ 0`). -/
theorem one_le_Cdiss {Cstar Csharp Cb1 Cb2 KR KE epsA : ℝ}
    (hCstar : 0 ≤ Cstar) (hCsharp : 0 ≤ Csharp) (hCb1 : 0 ≤ Cb1) (hCb2 : 0 ≤ Cb2)
    (hKR : 0 ≤ KR) (hKE : 0 ≤ KE) (hepsA : 0 ≤ epsA) :
    1 ≤ Cdiss Cstar Csharp Cb1 Cb2 KR KE epsA := by
  have h1 : (0 : ℝ) ≤ 32 * Cstar * Cb1 * KR * KE := by positivity
  have h2 : (0 : ℝ) ≤ 128 * Csharp * Cb2 * KR * KE ^ 2 * epsA := by positivity
  have hge : (1 : ℝ)
      ≤ 1 + 32 * Cstar * Cb1 * KR * KE + 128 * Csharp * Cb2 * KR * KE ^ 2 * epsA := by
    linarith
  have h := Real.sqrt_le_sqrt hge
  rwa [Real.sqrt_one] at h

end LandauDamping
