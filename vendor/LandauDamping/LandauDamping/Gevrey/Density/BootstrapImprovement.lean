/-
# The density bootstrap improvement — P13 items 9–12 (`thm:P13-main`, `cor:P13-verbatim`)

Packet P13 (`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`), `sec:P13-statement`.
This is the `(H3)` arithmetic that `Density.assembly_flat_of_P12`'s own docstring names as
missing: *"The final `(H3)` arithmetic `Rho_ε ≤ 2Kε₀` of `eq:P12-assembly`'s second half is not
proved here: it belongs to P13's admissibility surface and to the open register entry
`DEC-P09-twoK`."*

* `density_improvement` (`thm:P13-main`, `eq:P13-master`) — the deliverable, in the
  `(K_Rho, K_Ener)`-**separated** form `DEC-P09-twoK` asks for: the only bootstrap hypothesis is
  on `Ener_ε`, and `K_Rho` is a closed `def` fixed before `K_Ener` is quantified.
* `density_improvement_toReal` — the same bound with the left side in `ℝ`, which is the shape
  P09's `cor:P09-improve` consumes.
* `density_improvement_singleK` (`cor:P13-verbatim`) — the first-pass statement, proved. **Not**
  the artifact P14 consumes; see the closing section.

## What this packet does NOT do

`lem:P13-split` (`BootstrapImprovement/Split.lean`) supplies the `T_HL` identification, and this
module supplies the arithmetic.  Neither touches the three hypotheses of
`Density.assembly_flat` that P12's docstring flags as not P12's to remove: `hfin`
(`Rho_ε(T) < ∞`, P00's qualitative input, `rem:P11-finiteness-flat`), `hres`/`hid` (P10's
resolvent, `MATH-P10-penrose`), and `hsplitHL` itself, which remains a hypothesis of
`assembly_flat_of_P12`'s signature — this packet makes it discharge-able by instantiation and
does not delete it (source flag F2; `MATH-P11-THL` narrows and does not close).

## The conclusion is at `Volterra.Resolvent.Nb`, and it now agrees with `LandauDamping.Rho_eps`

The source's `Rho_ε(T)` is P10's `N_b[ρ̂_ε](T)` (`def:P10-Nb`, quoted by `sec:P13-conv`), which
is the landed `Volterra.Resolvent.Nb` — a sum over `ℤ^d_*`. **Historical note (superseded 2026-08-15
by P14's repair R2, register `LBL-P07-F4`):** this section used to warn that `LandauDamping.Rho_eps`
was a *different, larger* object summing over all of `ℤ^d`, with `Nb_le_NbAll` running the wrong
way to transfer a bound. That is no longer true: `Rho_eps` (`Gevrey/BootstrapQuantities.lean`) is
now defined over the punctured lattice `{k // k ≠ 0}`, matching `Nb` exactly, and
`Nb_eq_Rho_eps` (`Volterra/Resolvent/Reduction.lean`) concludes `Rho_eps P u T = (Nb P T u).toReal`
directly — the theorem of this module *can* be, and elsewhere in this repo is
(`density_improvement_of_globalData`), restated at `Rho_eps`. `LBL-P07-F4` is **narrowed, not
closed**, by that re-indexing: the Lean-side decision is executed, but P01's tex still writes
`ℓ²_k` without naming a lattice, so the tex-side half of that entry remains open. Nothing here
still needs the old caution about `Nb_le_NbAll` running the wrong way.

## Regime

`ε ∈ (0, ε₁]` with `ε₁` of `eq:P11-eps1` — **not** all `ε > 0` (correction C1, inherited
unchanged from P11/P12); `T ∈ (0,∞)`; `K_Ener ≥ 1` (resp. `K ≥ K_Rho ≥ 1`); `ε₀ ≥ 0` and small in
the sense of `eq:P13-eps0` (resp. `eq:P13-eps0-single`).  `ε` and `ε₀` are **unrelated scalars**:
`ε` is the regularization, `ε₀` the bootstrap smallness.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Reaction.Main
import LandauDamping.Gevrey.Density.BootstrapImprovement.Arithmetic
import LandauDamping.Gevrey.Density.BootstrapImprovement.Split

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Item 9 — `thm:P13-main`, the packet's deliverable -/

/-- **`thm:P13-main` (`eq:P13-master`) — the density improvement, `(K_Rho, K_Ener)`-separated.**

Under the hypotheses of `Density.assembly_flat_of_P12` (`cor:P12-P11-closed`), for every
`K_Ener ≥ 1`, the single bootstrap hypothesis

`Ener_ε(T) ≤ 4·K_Ener·ε₀`   (`eq:P13-Enerboot`)

together with the smallness

`ε₀ ≤ [16·K_Ener·(1+C_res)·(C_nl+C_HL)]⁻¹`   (`eq:P13-eps0`)

gives

`N_b[ρ̂_ε](T) ≤ 2·K_Rho·ε₀`   (`eq:P13-master`),

with `K_Rho` of `def:P13-KRho`.

**No hypothesis on `N_b[ρ̂_ε](T)` itself is used beyond `hfin : N_b ≠ ⊤`** (the source's
`Rho_ε(T) < ∞`), and **`K_Rho` does not depend on `K_Ener`** — it is a closed `def` of
`(d, P, C_R, gamma)` alone, and `K_Ener` is quantified after it.  That is the whole content of
`rem:P13-quantifiers`' dependency ledger and of the repair `DEC-P09-twoK` asks P13 for; it is
what lets P09 choose `K_Ener` after `K_Rho` without P13 being re-run.  The route is absorption
(`improvement_arith`), never substitution of an a priori bound for the quantity being improved
(`rem:P13-no-rho-hyp`).

`C_HL` is existential and bound **outside the data**, inherited unchanged from
`assembly_flat_of_P12` — and, since P14 item 2, that now includes `ε₀`: the statement is
`∃ C_HL, 0 ≤ C_HL ∧ ∀ ε₀, 0 ≤ ε₀ → ∀ ε G0 M K_Ener …, …`, so the type itself says `C_HL` is
chosen before `ε₀`.  The hypothesis block from `∀ T` onward is `assembly_flat_of_P12`'s own,
verbatim and in the same order, with `1 ≤ K_Ener`, `eq:P13-eps0` and `eq:P13-Enerboot` the only
additions.  `heps00 : 0 ≤ ε₀` is not in `assembly_flat_of_P12`'s signature and is needed to know
`4·K_Ener·ε₀ ≥ 0`; it travels with `ε₀`'s binder, immediately inside the `∃ C_HL`.

**Landed-statement edit (P14 item 2, register entry `HYG-P12-eps0-before-CHL`).**  Until P14 this
theorem read `… (C_R gamma C_W C_W' eps0 : ℝ) (hg) (hCR0) (hCW0) (heps00 : 0 ≤ eps0) : ∃ C_HL : ℝ,
0 ≤ C_HL ∧ ∀ (ε G0 M K_Ener : ℝ), …`, i.e. `ε₀` and `heps00` were *leading parameters*, bound
**before** the `∃ C_HL`, which is exactly the shape `rem:P13-quantifiers`' dependency ledger says
is wrong.  The content is unchanged — `C_HL` is `assembly_flat_of_P12`'s witness and never
depended on `ε₀` — and the proof gained only `intro eps0 heps00` plus one extra argument to
`hmain`.

The conclusion is at `Volterra.Resolvent.Nb`, not at this repo's `LandauDamping.Rho_eps`; see the
module docstring and `LBL-P07-F4`. -/
theorem density_improvement (P : LDParameters d) (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2) (C_R gamma C_W C_W' : ℝ)
    (hg : 0 < gamma) (hCR0 : 0 ≤ C_R) (hCW0 : 0 < C_W) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ eps0 : ℝ, 0 ≤ eps0 →
      ∀ (ε G0 M K_Ener : ℝ), 0 < ε → ε ≤ eps1 P C_R gamma C_W' G0 →
      1 ≤ K_Ener →
      eps0 ≤ 1 / (16 * K_Ener * (1 + Volterra.Resolvent.Cres P C_R gamma)
        * (Cnl d (Nat.floor P.m) P C_W + C_HL)) →
      ∀ T : ℝ, 0 < T →
      ∀ (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
        (gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ),
        (∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W) →
        (∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W' * latticeNorm l ^ (-2 : ℝ)) →
        (∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ) →
        (∀ ζ : EuclideanSpace ℝ (Fin d),
          Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0) →
        Measurable f0hat →
        (∀ ζ : EuclideanSpace ℝ (Fin d), ‖f0hat ζ‖ ≤ M) →
      ∀ Res : ℝ → LatticeVec d → ℂ,
        Volterra.Resolvent.ResDecay Res C_R gamma →
        (∀ k : LatticeVec d, Measurable fun t => Res t k) →
        Volterra.Resolvent.ResIdent (Kern W f0hat) Res →
      ∀ rho H Hin THL Tnl Hdef : ℝ → LatticeVec d → ℂ,
        (∀ k : LatticeVec d, Measurable fun t => rho t k) →
        (∀ k : LatticeVec d, Measurable fun t => H t k) →
        (∀ k : LatticeVec d, Measurable fun t => Hin t k) →
        (∀ k : LatticeVec d, Measurable fun t => THL t k) →
        (∀ k : LatticeVec d, Measurable fun t => Tnl t k) →
        (∀ k : LatticeVec d, Measurable fun t => Hdef t k) →
        (∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => rho t k) (Set.Ioc 0 T)) →
        (∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => H t k) (Set.Ioc 0 T)) →
        (∀ k : LatticeVec d, k ≠ 0 → ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
          rho t k = H t k + ∫ tau in Set.Ioc (0 : ℝ) t, Kern W f0hat (t - tau) k * rho tau k) →
        (∀ (t : ℝ) (k : LatticeVec d), H t k = Hin t k + THL t k + Tnl t k + Hdef t k) →
        Volterra.Resolvent.Nb P T rho ≠ ⊤ →
      ∀ lam' mu : ℝ, lam P 0 ≤ lam' → lam' ≤ mu → mu ≤ P.lam1 →
      ∀ fin : (Fin d → ℕ) → MixedCoeffField d d,
        SmallDataAt P mu (fun α => mixedCoeffUncurry (fin α)) eps0 →
        IsVelocityMomentFamily fin →
        (∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
          ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k (xToEuclidean ζ) : ℝ) : ℂ)
            * fin 0 k (xToEuclidean ζ))) →
        (∀ (k : LatticeVec d), ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m), Integrable
          (fun ξ : EuclideanSpace ℝ (Fin d) =>
            (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin α k ξ‖) ^ 2)) →
        (∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
          Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε (η - ξ) * ‖fin 0 k ξ‖)
            volume) →
        (∀ k : LatticeVec d, BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
          sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin 0 k ξ‖))) →
        (∀ (t : ℝ) (k : LatticeVec d), Hin t k
          = ∫ ξ : EuclideanSpace ℝ (Fin d),
              (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
                * (Pieps ε k : ℂ) * fin 0 k ξ) →
      ∀ A : ℝ → (Fin d → ℕ) → MixedCoeffField d d,
        (∀ tau ∈ Set.Icc (0 : ℝ) T, IsVelocityMomentFamily (A tau)) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ k : LatticeVec d,
          S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
            ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
              * A tau 0 k (xToEuclidean ζ))) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ (k : LatticeVec d),
          ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m), Integrable
            (fun ξ : EuclideanSpace ℝ (Fin d) =>
              (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ * ‖A tau α k ξ‖) ^ 2)) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
          weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
            (mixedCoeffUncurry (A tau α)) ≠ ⊤) →
        BddAbove ((fun t => ∑ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t (mixedCoeffUncurry (A t α))) '' Set.Icc 0 T) →
        (∀ k : LatticeVec d, Measurable fun tau : ℝ => Vsum P (fun t => A t 0) rho tau k) →
        (∀ (t' : ℝ) (k' : LatticeVec d), Tnl t' k'
          = -∫ tau in Set.Ioc (0 : ℝ) t', ∫ xi : EuclideanSpace ℝ (Fin d),
              (thetaepsHeat ε (t' • latticeToEuclidean k' - xi) : ℂ)
                * ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)
                * ∑' l : {l : LatticeVec d // l ≠ 0},
                    Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k' l.1 tau p}
                        (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                      * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k'))
                          (fieldSymbol W (rho tau) l.1)
                      * ((sepsSymbol ε (k' - l.1)
                          (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                      * (fun t => A t 0) tau (k' - l.1) (xi - tau • latticeToEuclidean l.1)) →
        (∀ (t : ℝ) (k : LatticeVec d), Hdef t k
          = ∫ tau in Set.Ioc (0 : ℝ) t,
              (Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k) * rho tau k) →
        (∀ (t' : ℝ) (k' : LatticeVec d), THL t' k'
          = Density.THL P ε W rho (fun tau => A tau 0)
              (fun k'' xi => ((Pieps ε k'' * sepsSymbol ε k'' xi : ℝ) : ℂ)) t' k') →
        Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T ≤ 4 * K_Ener * eps0 →
        Volterra.Resolvent.Nb P T rho
          ≤ ENNReal.ofReal (2 * KRho d P C_R gamma * eps0) := by
  obtain ⟨C_HL, hC0, hmain⟩ :=
    assembly_flat_of_P12 P hq has hathr C_R gamma C_W C_W' hg hCR0 hCW0
  refine ⟨C_HL, hC0, ?_⟩
  intro eps0 heps00 ε G0 M K_Ener hε0 hε1 hKE heps0 T hT W f0hat gradf0hat hW hW' hgrad hG0 hf0meas
    hf0bd Res hres hRmeas hid rho H Hin THLf Tnlf Hdef hrhomeas hHmeas hHinmeas hTHLmeas
    hTnlmeas hHdefmeas hrhoint hHint hvolt hHsplit hfin lam' mu hlamlo hlamhi hmuhi fin hsmall hvelin
    hregin hL2in hintin hbddin hHin A hvel hreg hL2 hfinA hbddE hV hsplit hHdef hsplitHL
    hEnerBoot
  have hass := hmain
    eps0 ε G0 M hε0 hε1 T hT W f0hat gradf0hat hW hW' hgrad hG0 hf0meas hf0bd Res hres hRmeas
    hid rho H Hin THLf Tnlf Hdef hrhomeas hHmeas hHinmeas hTHLmeas hTnlmeas hHdefmeas hrhoint
    hHint hvolt hHsplit hfin lam' mu hlamlo hlamhi hmuhi fin hsmall hvelin hregin hL2in hintin hbddin
    hHin A hvel hreg hL2 hfinA hbddE hV hsplit hHdef hsplitHL
  have hcore := improvement_arith (cres := Volterra.Resolvent.Cres P C_R gamma)
    (cin := Cin d (Nat.floor P.m) P) (cnl := Cnl d (Nat.floor P.m) P C_W) (chl := C_HL)
    (K_Ener := K_Ener) (eps0 := eps0)
    (Ener := Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T)
    (N := Volterra.Resolvent.Nb P T rho)
    (Volterra.Resolvent.Cres_nonneg P hCR0 hg) (Cin_pos d (Nat.floor P.m) P hq).le
    (Cnl_pos d (Nat.floor P.m) P hq has hCW0) hC0 hKE heps00
    (Ener_eps_nonneg P (fun t α => mixedCoeffUncurry (A t α)) T) hEnerBoot heps0 hfin hass
  refine hcore.trans (ENNReal.ofReal_le_ofReal ?_)
  have hKR := two_mul_one_add_Cres_mul_Cin_le_KRho d P C_R gamma
  linarith [mul_le_mul_of_nonneg_right hKR heps00]

/-! ## Item 10 — the real-valued interface P09 consumes -/

/-- **`thm:P13-main` with the left-hand side in `ℝ`.**

`(N_b[ρ̂_ε](T)).toReal ≤ 2·K_Rho·ε₀`, under exactly the hypotheses of `density_improvement`.

This is the shape P09's `cor:P09-improve` consumes — its own bootstrap input is a real-valued
bound — and it is `density_improvement` composed with `ENNReal.toReal_le_of_le_ofReal`.  The
finiteness that makes `toReal` faithful rather than the junk value is `hfin`, already a
hypothesis of the block below.  The real-valued closure lemma the source labels `lem:P13-closure`
is `AnalysisBase.LinearClosure.linear_closure`; its `ℝ≥0∞` sibling
`Density.le_two_mul_of_le_add_half` is the one `improvement_arith` actually spends, because
`Volterra.Resolvent.Nb` is extended-nonnegative-valued and the absorption happens there.

**Landed-statement edit (P14 item 3, register entry `HYG-P12-eps0-before-CHL`).**  Until P14 this
theorem read `… (C_R gamma C_W C_W' eps0 : ℝ) (hg) (hCR0) (hCW0) (heps00 : 0 ≤ eps0) : ∃ C_HL : ℝ,
0 ≤ C_HL ∧ ∀ (ε G0 M K_Ener : ℝ), …` — `ε₀` bound **before** the `∃ C_HL`.  It now reads
`∃ C_HL : ℝ, 0 ≤ C_HL ∧ ∀ eps0 : ℝ, 0 ≤ eps0 → ∀ (ε G0 M K_Ener : ℝ), …`, matching
`density_improvement`.  Pure quantifier reordering; the proof gained `intro eps0 heps00`. -/
theorem density_improvement_toReal (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2) (C_R gamma C_W C_W' : ℝ)
    (hg : 0 < gamma) (hCR0 : 0 ≤ C_R) (hCW0 : 0 < C_W) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ eps0 : ℝ, 0 ≤ eps0 →
      ∀ (ε G0 M K_Ener : ℝ), 0 < ε → ε ≤ eps1 P C_R gamma C_W' G0 →
      1 ≤ K_Ener →
      eps0 ≤ 1 / (16 * K_Ener * (1 + Volterra.Resolvent.Cres P C_R gamma)
        * (Cnl d (Nat.floor P.m) P C_W + C_HL)) →
      ∀ T : ℝ, 0 < T →
      ∀ (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
        (gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ),
        (∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W) →
        (∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W' * latticeNorm l ^ (-2 : ℝ)) →
        (∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ) →
        (∀ ζ : EuclideanSpace ℝ (Fin d),
          Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0) →
        Measurable f0hat →
        (∀ ζ : EuclideanSpace ℝ (Fin d), ‖f0hat ζ‖ ≤ M) →
      ∀ Res : ℝ → LatticeVec d → ℂ,
        Volterra.Resolvent.ResDecay Res C_R gamma →
        (∀ k : LatticeVec d, Measurable fun t => Res t k) →
        Volterra.Resolvent.ResIdent (Kern W f0hat) Res →
      ∀ rho H Hin THL Tnl Hdef : ℝ → LatticeVec d → ℂ,
        (∀ k : LatticeVec d, Measurable fun t => rho t k) →
        (∀ k : LatticeVec d, Measurable fun t => H t k) →
        (∀ k : LatticeVec d, Measurable fun t => Hin t k) →
        (∀ k : LatticeVec d, Measurable fun t => THL t k) →
        (∀ k : LatticeVec d, Measurable fun t => Tnl t k) →
        (∀ k : LatticeVec d, Measurable fun t => Hdef t k) →
        (∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => rho t k) (Set.Ioc 0 T)) →
        (∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => H t k) (Set.Ioc 0 T)) →
        (∀ k : LatticeVec d, k ≠ 0 → ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
          rho t k = H t k + ∫ tau in Set.Ioc (0 : ℝ) t, Kern W f0hat (t - tau) k * rho tau k) →
        (∀ (t : ℝ) (k : LatticeVec d), H t k = Hin t k + THL t k + Tnl t k + Hdef t k) →
        Volterra.Resolvent.Nb P T rho ≠ ⊤ →
      ∀ lam' mu : ℝ, lam P 0 ≤ lam' → lam' ≤ mu → mu ≤ P.lam1 →
      ∀ fin : (Fin d → ℕ) → MixedCoeffField d d,
        SmallDataAt P mu (fun α => mixedCoeffUncurry (fin α)) eps0 →
        IsVelocityMomentFamily fin →
        (∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
          ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k (xToEuclidean ζ) : ℝ) : ℂ)
            * fin 0 k (xToEuclidean ζ))) →
        (∀ (k : LatticeVec d), ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m), Integrable
          (fun ξ : EuclideanSpace ℝ (Fin d) =>
            (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin α k ξ‖) ^ 2)) →
        (∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
          Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε (η - ξ) * ‖fin 0 k ξ‖)
            volume) →
        (∀ k : LatticeVec d, BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
          sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin 0 k ξ‖))) →
        (∀ (t : ℝ) (k : LatticeVec d), Hin t k
          = ∫ ξ : EuclideanSpace ℝ (Fin d),
              (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
                * (Pieps ε k : ℂ) * fin 0 k ξ) →
      ∀ A : ℝ → (Fin d → ℕ) → MixedCoeffField d d,
        (∀ tau ∈ Set.Icc (0 : ℝ) T, IsVelocityMomentFamily (A tau)) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ k : LatticeVec d,
          S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
            ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
              * A tau 0 k (xToEuclidean ζ))) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ (k : LatticeVec d),
          ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m), Integrable
            (fun ξ : EuclideanSpace ℝ (Fin d) =>
              (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ * ‖A tau α k ξ‖) ^ 2)) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
          weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
            (mixedCoeffUncurry (A tau α)) ≠ ⊤) →
        BddAbove ((fun t => ∑ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t (mixedCoeffUncurry (A t α))) '' Set.Icc 0 T) →
        (∀ k : LatticeVec d, Measurable fun tau : ℝ => Vsum P (fun t => A t 0) rho tau k) →
        (∀ (t' : ℝ) (k' : LatticeVec d), Tnl t' k'
          = -∫ tau in Set.Ioc (0 : ℝ) t', ∫ xi : EuclideanSpace ℝ (Fin d),
              (thetaepsHeat ε (t' • latticeToEuclidean k' - xi) : ℂ)
                * ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)
                * ∑' l : {l : LatticeVec d // l ≠ 0},
                    Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k' l.1 tau p}
                        (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                      * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k'))
                          (fieldSymbol W (rho tau) l.1)
                      * ((sepsSymbol ε (k' - l.1)
                          (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                      * (fun t => A t 0) tau (k' - l.1) (xi - tau • latticeToEuclidean l.1)) →
        (∀ (t : ℝ) (k : LatticeVec d), Hdef t k
          = ∫ tau in Set.Ioc (0 : ℝ) t,
              (Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k) * rho tau k) →
        (∀ (t' : ℝ) (k' : LatticeVec d), THL t' k'
          = Density.THL P ε W rho (fun tau => A tau 0)
              (fun k'' xi => ((Pieps ε k'' * sepsSymbol ε k'' xi : ℝ) : ℂ)) t' k') →
        Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T ≤ 4 * K_Ener * eps0 →
        (Volterra.Resolvent.Nb P T rho).toReal ≤ 2 * KRho d P C_R gamma * eps0 := by
  obtain ⟨C_HL, hC0, hmain⟩ :=
    density_improvement P hq has hathr C_R gamma C_W C_W' hg hCR0 hCW0
  refine ⟨C_HL, hC0, ?_⟩
  intro eps0 heps00 ε G0 M K_Ener hε0 hε1 hKE heps0 T hT W f0hat gradf0hat hW hW' hgrad hG0 hf0meas
    hf0bd Res hres hRmeas hid rho H Hin THLf Tnlf Hdef hrhomeas hHmeas hHinmeas hTHLmeas
    hTnlmeas hHdefmeas hrhoint hHint hvolt hHsplit hfin lam' mu hlamlo hlamhi hmuhi fin hsmall hvelin
    hregin hL2in hintin hbddin hHin A hvel hreg hL2 hfinA hbddE hV hsplit hHdef hsplitHL
    hEnerBoot
  have hbd := hmain
    eps0 heps00 ε G0 M K_Ener hε0 hε1 hKE heps0 T hT W f0hat gradf0hat hW hW' hgrad hG0 hf0meas
    hf0bd Res hres hRmeas hid rho H Hin THLf Tnlf Hdef hrhomeas hHmeas hHinmeas hTHLmeas hTnlmeas
    hHdefmeas hrhoint hHint hvolt hHsplit hfin lam' mu hlamlo hlamhi hmuhi fin hsmall hvelin hregin
    hL2in hintin hbddin hHin A hvel hreg hL2 hfinA hbddE hV hsplit hHdef hsplitHL hEnerBoot
  refine ENNReal.toReal_le_of_le_ofReal ?_ hbd
  have hK := KRho_pos d P C_R gamma
  nlinarith [heps00, hK]

/-! ## Item 11 — `cor:P13-verbatim`, the first-pass statement -/

/-- **`cor:P13-verbatim` (`eq:P13-improved-single`) — the first-pass statement, proved.**

Under the hypotheses of `Density.assembly_flat_of_P12`, for `K ≥ K_Rho`, the two bootstrap bounds

`N_b[ρ̂_ε](T) ≤ 4Kε₀` and `Ener_ε(T) ≤ 4Kε₀`   (`eq:P13-boot-single`)

together with `ε₀ ≤ [32K(1+C_res)(C_nl+C_HL)]⁻¹` (`eq:P13-eps0-single`) give
`N_b[ρ̂_ε](T) ≤ 2Kε₀`.  This is also literally what `prop:P13-improve-verbatim` asserts.

**No closure lemma is used** — that is `rem:P13-no-rho-hyp`'s point, and it must stay visible:
the proof substitutes *both* bootstrap bounds into the nonnegative product `N_b·Ener_ε` and adds
two elementary bounds, with no absorption step anywhere.  The arithmetic core this delegates to,
`improvement_arith_singleK`, correspondingly needs **no finiteness hypothesis at all**.

**The theorem below does nevertheless carry `hfin : N_b[ρ̂_ε](T) ≠ ⊤`.**  Its hypothesis block is
`Density.assembly_flat_of_P12`'s, verbatim and in the same order, and that theorem requires
finiteness for its own absorption step; this corollary inherits the hypothesis and simply never
spends it.  Only the closure-lemma-avoidance is distinctive here.

⚠ **`it:P13-items`: items 4 and 5 of the source's list are easy to conflate.**  This corollary
must not be cited anywhere P14 consumes; `density_improvement` / `density_improvement_toReal` is
the artifact `DEC-P09-twoK` and P09's `cor:P09-improve` actually need, because this statement
requires a bootstrap hypothesis on `N_b` itself with the *same* `K` as the one on `Ener_ε`, and
P09's own obstruction forces P01's admissible set to carry two different constants.

**Landed-statement edit (P14 item 4, register entry `HYG-P12-eps0-before-CHL`).**  Until P14 this
theorem read `… (C_R gamma C_W C_W' eps0 : ℝ) (hg) (hCR0) (hCW0) (heps00 : 0 ≤ eps0) : ∃ C_HL : ℝ,
0 ≤ C_HL ∧ ∀ (ε G0 M K : ℝ), …` — `ε₀` bound **before** the `∃ C_HL`.  It now reads
`∃ C_HL : ℝ, 0 ≤ C_HL ∧ ∀ eps0 : ℝ, 0 ≤ eps0 → ∀ (ε G0 M K : ℝ), …`, following
`assembly_flat_of_P12`, which it calls directly.  Pure quantifier reordering. -/
theorem density_improvement_singleK (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2) (C_R gamma C_W C_W' : ℝ)
    (hg : 0 < gamma) (hCR0 : 0 ≤ C_R) (hCW0 : 0 < C_W) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ eps0 : ℝ, 0 ≤ eps0 →
      ∀ (ε G0 M K : ℝ), 0 < ε → ε ≤ eps1 P C_R gamma C_W' G0 →
      KRho d P C_R gamma ≤ K →
      eps0 ≤ 1 / (32 * K * (1 + Volterra.Resolvent.Cres P C_R gamma)
        * (Cnl d (Nat.floor P.m) P C_W + C_HL)) →
      ∀ T : ℝ, 0 < T →
      ∀ (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
        (gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ),
        (∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W) →
        (∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W' * latticeNorm l ^ (-2 : ℝ)) →
        (∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ) →
        (∀ ζ : EuclideanSpace ℝ (Fin d),
          Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0) →
        Measurable f0hat →
        (∀ ζ : EuclideanSpace ℝ (Fin d), ‖f0hat ζ‖ ≤ M) →
      ∀ Res : ℝ → LatticeVec d → ℂ,
        Volterra.Resolvent.ResDecay Res C_R gamma →
        (∀ k : LatticeVec d, Measurable fun t => Res t k) →
        Volterra.Resolvent.ResIdent (Kern W f0hat) Res →
      ∀ rho H Hin THL Tnl Hdef : ℝ → LatticeVec d → ℂ,
        (∀ k : LatticeVec d, Measurable fun t => rho t k) →
        (∀ k : LatticeVec d, Measurable fun t => H t k) →
        (∀ k : LatticeVec d, Measurable fun t => Hin t k) →
        (∀ k : LatticeVec d, Measurable fun t => THL t k) →
        (∀ k : LatticeVec d, Measurable fun t => Tnl t k) →
        (∀ k : LatticeVec d, Measurable fun t => Hdef t k) →
        (∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => rho t k) (Set.Ioc 0 T)) →
        (∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => H t k) (Set.Ioc 0 T)) →
        (∀ k : LatticeVec d, k ≠ 0 → ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
          rho t k = H t k + ∫ tau in Set.Ioc (0 : ℝ) t, Kern W f0hat (t - tau) k * rho tau k) →
        (∀ (t : ℝ) (k : LatticeVec d), H t k = Hin t k + THL t k + Tnl t k + Hdef t k) →
        Volterra.Resolvent.Nb P T rho ≠ ⊤ →
      ∀ lam' mu : ℝ, lam P 0 ≤ lam' → lam' ≤ mu → mu ≤ P.lam1 →
      ∀ fin : (Fin d → ℕ) → MixedCoeffField d d,
        SmallDataAt P mu (fun α => mixedCoeffUncurry (fin α)) eps0 →
        IsVelocityMomentFamily fin →
        (∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
          ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k (xToEuclidean ζ) : ℝ) : ℂ)
            * fin 0 k (xToEuclidean ζ))) →
        (∀ (k : LatticeVec d), ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m), Integrable
          (fun ξ : EuclideanSpace ℝ (Fin d) =>
            (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin α k ξ‖) ^ 2)) →
        (∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
          Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε (η - ξ) * ‖fin 0 k ξ‖)
            volume) →
        (∀ k : LatticeVec d, BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
          sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin 0 k ξ‖))) →
        (∀ (t : ℝ) (k : LatticeVec d), Hin t k
          = ∫ ξ : EuclideanSpace ℝ (Fin d),
              (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
                * (Pieps ε k : ℂ) * fin 0 k ξ) →
      ∀ A : ℝ → (Fin d → ℕ) → MixedCoeffField d d,
        (∀ tau ∈ Set.Icc (0 : ℝ) T, IsVelocityMomentFamily (A tau)) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ k : LatticeVec d,
          S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
            ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
              * A tau 0 k (xToEuclidean ζ))) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ (k : LatticeVec d),
          ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m), Integrable
            (fun ξ : EuclideanSpace ℝ (Fin d) =>
              (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ * ‖A tau α k ξ‖) ^ 2)) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
          weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
            (mixedCoeffUncurry (A tau α)) ≠ ⊤) →
        BddAbove ((fun t => ∑ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t (mixedCoeffUncurry (A t α))) '' Set.Icc 0 T) →
        (∀ k : LatticeVec d, Measurable fun tau : ℝ => Vsum P (fun t => A t 0) rho tau k) →
        (∀ (t' : ℝ) (k' : LatticeVec d), Tnl t' k'
          = -∫ tau in Set.Ioc (0 : ℝ) t', ∫ xi : EuclideanSpace ℝ (Fin d),
              (thetaepsHeat ε (t' • latticeToEuclidean k' - xi) : ℂ)
                * ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)
                * ∑' l : {l : LatticeVec d // l ≠ 0},
                    Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k' l.1 tau p}
                        (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                      * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k'))
                          (fieldSymbol W (rho tau) l.1)
                      * ((sepsSymbol ε (k' - l.1)
                          (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                      * (fun t => A t 0) tau (k' - l.1) (xi - tau • latticeToEuclidean l.1)) →
        (∀ (t : ℝ) (k : LatticeVec d), Hdef t k
          = ∫ tau in Set.Ioc (0 : ℝ) t,
              (Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k) * rho tau k) →
        (∀ (t' : ℝ) (k' : LatticeVec d), THL t' k'
          = Density.THL P ε W rho (fun tau => A tau 0)
              (fun k'' xi => ((Pieps ε k'' * sepsSymbol ε k'' xi : ℝ) : ℂ)) t' k') →
        Volterra.Resolvent.Nb P T rho ≤ ENNReal.ofReal (4 * K * eps0) →
        Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T ≤ 4 * K * eps0 →
        Volterra.Resolvent.Nb P T rho ≤ ENNReal.ofReal (2 * K * eps0) := by
  obtain ⟨C_HL, hC0, hmain⟩ :=
    assembly_flat_of_P12 P hq has hathr C_R gamma C_W C_W' hg hCR0 hCW0
  refine ⟨C_HL, hC0, ?_⟩
  intro eps0 heps00 ε G0 M K hε0 hε1 hK heps0 T hT W f0hat gradf0hat hW hW' hgrad hG0 hf0meas
    hf0bd Res hres hRmeas hid rho H Hin THLf Tnlf Hdef hrhomeas hHmeas hHinmeas hTHLmeas
    hTnlmeas hHdefmeas hrhoint hHint hvolt hHsplit hfin lam' mu hlamlo hlamhi hmuhi fin hsmall hvelin
    hregin hL2in hintin hbddin hHin A hvel hreg hL2 hfinA hbddE hV hsplit hHdef hsplitHL
    hRhoBoot hEnerBoot
  have hass := hmain
    eps0 ε G0 M hε0 hε1 T hT W f0hat gradf0hat hW hW' hgrad hG0 hf0meas hf0bd Res hres hRmeas
    hid rho H Hin THLf Tnlf Hdef hrhomeas hHmeas hHinmeas hTHLmeas hTnlmeas hHdefmeas hrhoint
    hHint hvolt hHsplit hfin lam' mu hlamlo hlamhi hmuhi fin hsmall hvelin hregin hL2in hintin hbddin
    hHin A hvel hreg hL2 hfinA hbddE hV hsplit hHdef hsplitHL
  have hK1 : (1 : ℝ) ≤ K := le_trans (one_le_KRho d P C_R gamma) hK
  have hKR : 2 * (1 + Volterra.Resolvent.Cres P C_R gamma) * Cin d (Nat.floor P.m) P ≤ K :=
    le_trans (two_mul_one_add_Cres_mul_Cin_le_KRho d P C_R gamma) hK
  exact improvement_arith_singleK (Volterra.Resolvent.Cres_nonneg P hCR0 hg)
    (Cin_pos d (Nat.floor P.m) P hq).le (Cnl_pos d (Nat.floor P.m) P hq has hCW0) hC0 hK1
    heps00 (Ener_eps_nonneg P (fun t α => mixedCoeffUncurry (A t α)) T) hKR hRhoBoot hEnerBoot
    heps0 hass

/-! ## Item 12 — why the single-`K` form closes here and is still not what P14 consumes

`prop:P13-singleK`.  This is deliberately module prose and not a Lean declaration: its content is
a *comparison between two Lean theorems*, and it has no formalizable content of its own.  The
source itself says so ("prose-level, may be a docstring rather than a Lean declaration").

**The density side is not obstructed at single `K`.**  `density_improvement_singleK` above closes
for every admissible fixed datum, with no extra normalization: `K ≥ K_Rho` and `ε₀` small enough
(depending on `K`) always suffice.  The reason is structural.  The nonlinear term of
`eq:P12-assembly` is the **product** `N_b[ρ̂_ε](T)·Ener_ε(T)`, of homogeneity `(1,1)`, so
substituting both bootstrap bounds produces a term of size `K²ε₀²` against a target of size
`Kε₀` — one power of `ε₀` to spare, absorbed by shrinking `ε₀` for *any* fixed `K`.  That surplus
power is visible in `improvement_arith_singleK`'s `hreal`, whose second summand is quadratic in
`ε₀` and whose smallness hypothesis is spent by multiplying `eq:P13-eps0-single` by the
nonnegative quantity `32K²(1+C_res)(C_nl+C_HL)ε₀`.

**P09's energy improvement is obstructed, and dually.**  There the background forcing is
*linear* in `f_ε` (`rem:P09-structural`), producing a term of size `Kε₀` against the same target
`Kε₀` — no power of `ε₀` to spare, so only the constants can decide it, and P01's admissibility
predicate does not constrain them enough.  That is the register entry `DEC-P09-twoK`.

**This is not a license to publish the single-`K` form.**  `density_improvement_singleK` needs
*both* `N_b[ρ̂_ε](T) ≤ 4Kε₀` and `Ener_ε(T) ≤ 4Kε₀` as hypotheses with the **same** `K`, and P09's
obstruction forces P01's admissible set to carry two *different* constants `K_Rho ≠ K_Ener`.  At
that point "`K`" in the corollary has no single value to be, and only `density_improvement` —
which never asks for a bootstrap hypothesis on `N_b` at all — composes correctly with P09's
`cor:P09-improve`.  Both land; neither substitutes for the other.
-/

end LandauDamping.Density
