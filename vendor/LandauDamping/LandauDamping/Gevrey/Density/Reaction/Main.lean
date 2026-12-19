/-
# Layer E — the reaction source estimate (`thm:P12-main`) and P11's assembly (`cor:P12-P11-closed`)

Packet P12 (`IntakeTex/P12_density_reaction_kernel_pedantic.tex`), `sec:P12-assembly` and
`sec:P12-delivers`; items 26 and 27, the packet's deliverables.

`Nb_THL_le` is `eq:P12-main` in its **two-constant** form

    N_b[T_HL](T) ≤ (C⁽⁰⁾ + ε·C⁽¹⁾)·N_b[ρ̂](T)·Ener_ε(T),

and `assembly_flat_of_P12` feeds it to P11's `Density.assembly_flat` as that theorem's `hHL`.

## The `w`-integral factors; there is no Minkowski step

The source's proof of `thm:P12-main` runs Minkowski's integral inequality in `w` (its Step 2) to
move the mixed `ℓ²_kL²_t` norm inside the `dw` integral.  **That step is not needed here.**  The
landed `Density.THL_majorant_le` puts the two Schur operators at `(t, ⟨k,hk⟩)` — neither factor
depends on `w` — so the whole `w`-dependence of the majorant is the affine scalar

    Φ(w)·(S + ‖w‖·R),   Φ(w) = Θ_ε(w)e^{μ_*⟨w⟩^s}⟨w⟩^σ,

whose `dw` integral is `(∫Φ)·S + (∫Φ‖w‖)·R` by `lintegral_wfactor` below — three lines of
`[0,∞]` algebra and no interchange of a mixed norm with an integral.  The affineness in `‖w‖` is
`rem:P12-majorant-structure`(a), and it is the same structural fact that already let
`Density.lintegral_wsep_comm` do the `dτ dw` interchange of item 20 without Tonelli.

What *is* needed is the ordinary triangle inequality in `ℓ²_kL²_t` (the source's Step 3), i.e.
Minkowski for the two summands `Γ_*·S` and `εΓ_*⁽¹⁾·R` — that is `rpow_lintegral_nu_sq_add_le`,
`ENNReal.lintegral_Lp_add_le` at `p = 2` on the Schur carrier measure `ν`.

## Where the `ε` comes from

`FieldTrace.integral_thetaepsHeat_mul_pow_gevrey_le` at `j = 1` is the only source of
`ε`-smallness in the packet: `∫Θ_ε(w)‖w‖e^{μ⟨w⟩^p}⟨w⟩^r dw ≤ ε·Γ_*⁽¹⁾`.  Keeping it visible is
exactly why item 26 is stated with two constants rather than one — `rem:P12-eps0`'s `ε → 0` sanity
check is a statement about the landed theorem, not only about its proof.

## What item 27 does **not** do

The source titles `cor:P12-P11-closed` *"P11's assembly loses its last hypothesis"* and calls the
conclusion unconditional in `T`.  It loses `hHL`; it does **not** become unconditional.  Three
hypotheses of `Density.assembly_flat` survive `assembly_flat_of_P12` and are not P12's to remove:

* `hfin : N_b[ρ̂](T) ≠ ⊤` — `rem:P11-finiteness-flat`, an `ε`-dependent qualitative input from P00;
* `hres`/`hid` — P10's resolvent (register entry `MATH-P10-penrose`);
* `hsplitHL` — the identification of P11's abstract `THL` with `Density.THL`, which needs P10's
  `prop:P10-volterra-exact` and is explicitly a P13 seam.

The `(H3)` arithmetic `Rho_ε ≤ 2Kε₀` of `eq:P12-assembly`'s second half is **not** proved here: it
belongs to P13's admissibility surface and to the open register entry `DEC-P09-twoK`.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Assembly
import LandauDamping.Gevrey.Density.Reaction.Majorant
import LandauDamping.Gevrey.Density.Reaction.Remainder

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## The two `w`-integrals of Step 4, in `[0,∞]` -/

/-- **`lem:P12-heat` in `ℝ≥0∞`, at a general Gevrey radius.**  `Density.lintegral_gevreyHeat_le`
is the same statement frozen at `μ = λ(0)`; `eq:P12-main` needs it at `μ_* = (1+c_*+θ₀)λ̄`, so the
radius is a parameter here.

The Bochner integral is genuinely finite (`integrable_thetaepsHeat_mul_gevrey`), so
`ofReal_integral_eq_lintegral_ofReal` loses nothing. -/
theorem lintegral_thetaepsHeat_gevrey_le {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p) (hp2 : p < 2) :
    (∫⁻ w : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (thetaepsHeat eps w * Real.exp (mu * jbr w ^ p) * jbr w ^ r))
      ≤ ENNReal.ofReal (GammaStar d r mu p) := by
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      thetaepsHeat eps w * Real.exp (mu * jbr w ^ p) * jbr w ^ r) volume :=
    integrable_thetaepsHeat_mul_gevrey heps0 heps1 hr hmu hp0 hp2
  have hnn : ∀ w : EuclideanSpace ℝ (Fin d),
      0 ≤ thetaepsHeat eps w * Real.exp (mu * jbr w ^ p) * jbr w ^ r := fun w =>
    mul_nonneg (mul_nonneg (thetaepsHeat_nonneg heps0 w) (Real.exp_pos _).le)
      (Real.rpow_nonneg (jbr_pos w).le _)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall hnn)]
  exact ENNReal.ofReal_le_ofReal
    (integral_thetaepsHeat_mul_gevrey_le heps0 heps1 hr hmu hp0 hp2)

/-- **`lem:P12-heat-moment` at `j = 1` in `ℝ≥0∞` — the packet's only `ε`.**

`∫⁻ Θ_ε(w)e^{μ⟨w⟩^p}⟨w⟩^r·‖w‖ dw ≤ ε·Γ_*⁽¹⁾(r,μ,p)`.

Integrability of the first-moment integrand is `‖w‖ ≤ ⟨w⟩` against
`integrable_thetaepsHeat_mul_gevrey` at Sobolev order `r+1`, the same domination
`Density.integrable_thetaepsHeat_first_moment` uses. -/
theorem lintegral_thetaepsHeat_moment_le {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p) (hp2 : p < 2) :
    (∫⁻ w : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (thetaepsHeat eps w * Real.exp (mu * jbr w ^ p) * jbr w ^ r)
          * ENNReal.ofReal ‖w‖)
      ≤ ENNReal.ofReal (eps * GammaStarMoment d 1 r mu p) := by
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun w =>
    thetaepsHeat eps w * ‖w‖ ^ (1 : ℕ) * Real.exp (mu * jbr w ^ p) * jbr w ^ r with hF
  have hnn : ∀ w : EuclideanSpace ℝ (Fin d), 0 ≤ F w := by
    intro w
    refine mul_nonneg (mul_nonneg (mul_nonneg (thetaepsHeat_nonneg heps0 w) ?_)
      (Real.exp_pos _).le) (Real.rpow_nonneg (jbr_pos w).le _)
    exact pow_nonneg (norm_nonneg w) 1
  have hcont : Continuous F := by
    have h1 : Continuous fun w : EuclideanSpace ℝ (Fin d) => thetaepsHeat eps w :=
      continuous_thetaepsHeat eps
    exact (((h1.mul (continuous_norm.pow 1)).mul
      (Real.continuous_exp.comp ((continuous_jbr_rpow p).const_mul mu)))).mul
      (continuous_jbr_rpow r)
  have hint : Integrable F volume := by
    have hmaj : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
        thetaepsHeat eps w * Real.exp (mu * jbr w ^ p) * jbr w ^ (r + 1)) volume :=
      integrable_thetaepsHeat_mul_gevrey heps0 heps1 (by linarith) hmu hp0 hp2
    refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn w)]
    have hw : ‖w‖ ^ (1 : ℕ) ≤ jbr w := by rw [pow_one]; exact norm_le_jbr w
    have hth : (0 : ℝ) ≤ thetaepsHeat eps w := thetaepsHeat_nonneg heps0 w
    have hex : (0 : ℝ) < Real.exp (mu * jbr w ^ p) := Real.exp_pos _
    have hjr : (0 : ℝ) ≤ jbr w ^ r := Real.rpow_nonneg (jbr_pos w).le _
    have hsplit : jbr w ^ (r + 1) = jbr w ^ r * jbr w := by
      rw [Real.rpow_add (jbr_pos w), Real.rpow_one]
    rw [hF, hsplit]
    calc thetaepsHeat eps w * ‖w‖ ^ (1 : ℕ) * Real.exp (mu * jbr w ^ p) * jbr w ^ r
        ≤ thetaepsHeat eps w * jbr w * Real.exp (mu * jbr w ^ p) * jbr w ^ r := by
          have := mul_le_mul_of_nonneg_left hw hth
          have h2 := mul_le_mul_of_nonneg_right this hex.le
          exact mul_le_mul_of_nonneg_right h2 hjr
      _ = thetaepsHeat eps w * Real.exp (mu * jbr w ^ p) * (jbr w ^ r * jbr w) := by ring
  have hrw : ∀ w : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (thetaepsHeat eps w * Real.exp (mu * jbr w ^ p) * jbr w ^ r)
          * ENNReal.ofReal ‖w‖
        = ENNReal.ofReal (F w) := by
    intro w
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (thetaepsHeat_nonneg heps0 w)
      (Real.exp_pos _).le) (Real.rpow_nonneg (jbr_pos w).le _))]
    congr 1
    simp only [hF, pow_one]
    ring
  rw [lintegral_congr hrw,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := integral_thetaepsHeat_mul_pow_gevrey_le (n := d) heps0 heps1 1 hr hmu hp0 hp2
  rw [pow_one] at h
  exact h

/-! ## The `w`-integral of an affine-in-`‖w‖` majorant -/

/-- **The factorization that replaces the source's Step 2.**  Both Schur factors of
`eq:P12-majorant` are independent of `w`, so the `dw` integral of the majorant is an affine
combination of the two scalar `w`-integrals:

`∫⁻ Φ(w)·(S + ‖w‖·R) dw = (∫⁻ Φ)·S + (∫⁻ Φ·‖w‖)·R`.

No Minkowski inequality and no mixed-norm interchange — this is `lintegral_wsep_comm`'s inner
computation with the `τ`-integrals replaced by constants. -/
theorem lintegral_wfactor (Phi : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hPhi : Measurable Phi)
    (S R : ℝ≥0∞) :
    (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w * (S + ENNReal.ofReal ‖w‖ * R))
      = (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w) * S
        + (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w * ENNReal.ofReal ‖w‖) * R := by
  have hjwmeas : Measurable (fun w : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal ‖w‖) :=
    ENNReal.measurable_ofReal.comp measurable_norm
  have hpt : ∀ w : EuclideanSpace ℝ (Fin d),
      Phi w * (S + ENNReal.ofReal ‖w‖ * R)
        = Phi w * S + (Phi w * ENNReal.ofReal ‖w‖) * R := fun w => by ring
  have hPhiS : Measurable (fun w => Phi w * S) := hPhi.mul measurable_const
  have hPhiNorm : Measurable (fun w => Phi w * ENNReal.ofReal ‖w‖) := hPhi.mul hjwmeas
  rw [lintegral_congr hpt, lintegral_add_left hPhiS _,
    lintegral_mul_const _ hPhi, lintegral_mul_const _ hPhiNorm]

/-! ## `L²(ν)` algebra on the Schur carrier -/

/-- Minkowski at `p = 2` on the Schur carrier measure `ν` — the source's Step 3 triangle
inequality in `ℓ²_kL²_t`.  `ENNReal.lintegral_Lp_add_le`, exactly as `rpow_tsum_sq_add_le` uses it
on counting measure. -/
theorem rpow_lintegral_nu_sq_add_le {a b : SchurTest.X d → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable b) :
    (∫⁻ q, (a q + b q) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      ≤ (∫⁻ q, a q ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
        + (∫⁻ q, b q ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) := by
  have hmink := ENNReal.lintegral_Lp_add_le (μ := SchurTest.ν d) (p := 2)
    ha.aemeasurable hb.aemeasurable one_le_two
  simp only [Pi.add_apply, FieldTrace.enn_rpow_two] at hmink
  simpa using hmink

/-- A constant comes out of the `L²(ν)` norm. -/
theorem rpow_lintegral_nu_sq_const_mul (c : ℝ≥0∞) {F : SchurTest.X d → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ q, (c * F q) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      = c * (∫⁻ q, F q ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) := by
  have hpt : ∀ q : SchurTest.X d, (c * F q) ^ 2 = c ^ 2 * F q ^ 2 := fun q => mul_pow _ _ _
  rw [lintegral_congr hpt, lintegral_const_mul _ (hF.pow_const 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)]
  congr 1
  rw [← FieldTrace.enn_rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- **The carrier bridge for `N_b`.**  A pointwise majorant of the weighted density coefficient by
a measurable function on the Schur carrier bounds `N_b` by that function's `L²(ν)` norm.

This is the source's *"extend `Ψ` by `0` to `t ≥ T`"* (Step 1) read as a statement about `ν`: the
`ν`-integral runs over `[0,∞)` and the hypothesis is only assumed on `(0,T]`, which is legitimate
because `N_b` integrates over `(0,T]` alone.  Unlike `lintegral_varrhoT_sq` this is an inequality,
so **no measurability of `u` is needed** — which is what lets item 26 avoid assuming anything
about `t ↦ T_HL(t,k)`. -/
theorem Nb_le_lintegral_nu_sq (P : LDParameters d) {T : ℝ} (u : ℝ → LatticeVec d → ℂ)
    {F : SchurTest.X d → ℝ≥0∞} (hF : Measurable F)
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ k : SchurTest.Lat d,
      ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k.1) * ‖u t k.1‖ₑ ≤ F (t, k)) :
    Volterra.Resolvent.Nb P T u ≤ (∫⁻ q, F q ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) := by
  have hkey : ∀ k : SchurTest.Lat d,
      Volterra.Resolvent.NbSqMode P T u k.1 ≤ ∫⁻ t in Set.Ici (0 : ℝ), F (t, k) ^ 2 := by
    intro k
    have hv : ∀ t : ℝ, varrho P u t k.1
        = ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k.1) * ‖u t k.1‖ₑ := by
      intro t
      rw [varrho, ← ofReal_norm_eq_enorm,
        ← ENNReal.ofReal_mul (Volterra.Resolvent.jbr_rpow_mul_streamSymbolA_pos P t k.1).le]
    calc Volterra.Resolvent.NbSqMode P T u k.1
        = ∫⁻ t in Set.Ioc (0 : ℝ) T, varrho P u t k.1 ^ 2 := (lintegral_varrho_sq P u T k.1).symm
      _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) T, F (t, k) ^ 2 := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          rw [hv t]
          exact pow_le_pow_left' (h t ht k) 2
      _ ≤ ∫⁻ t in Set.Ici (0 : ℝ), F (t, k) ^ 2 :=
          lintegral_mono_set fun x hx => Set.mem_Ici.mpr hx.1.le
  rw [Volterra.Resolvent.Nb]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc ∑' k : {k : LatticeVec d // k ≠ 0}, Volterra.Resolvent.NbSqMode P T u k.1
      ≤ ∑' k : SchurTest.Lat d, ∫⁻ t in Set.Ici (0 : ℝ), F (t, k) ^ 2 :=
        ENNReal.tsum_le_tsum hkey
    _ = ∫⁻ t in Set.Ici (0 : ℝ), ∑' k : SchurTest.Lat d, F (t, k) ^ 2 :=
        (lintegral_tsum fun k => ((hF.comp (by fun_prop :
          Measurable fun t : ℝ => ((t, k) : SchurTest.X d))).pow_const 2).aemeasurable).symm
    _ = ∫⁻ q, F q ^ 2 ∂(SchurTest.ν d) := (SchurTest.lintegral_nu_eq (hF.pow_const 2)).symm

/-! ## Item 26 — `thm:P12-main` -/

set_option linter.unusedVariables false in
/-- **`thm:P12-main` (`eq:P12-main`, `eq:P12-CHL`) — P12 item 26, the packet's headline.**

`N_b[T_HL](T) ≤ (C⁽⁰⁾ + ε·C⁽¹⁾)·N_b[ρ̂](T)·Ener_ε(T)`,

**The quantifier order is the content.**  Both constants are bound **outside** every piece of
data: the statement is `∃ C⁽⁰⁾ C⁽¹⁾, … ∧ ∀ ε T Ŵ ρ̂ A r, …`, so `C⁽⁰⁾` and `C⁽¹⁾` are functions of
`(d, P, C_W')` alone — the source's `(d,m,s,σ,b,a,δ,λ̄,C_W')` — and are independent of `ε ∈ (0,1]`,
of `T`, of the density `ρ̂`, of the coefficient family `A` (hence of `f_ε`), of `Ŵ` beyond its
decay constant `C_W'`, and of the choice of the outer regularizer `r`.  That is the uniformity the
bootstrap consumes (`rem:P12-ledger`; no `T < ∞` occurs anywhere in either constant), and it is
visible in the witnesses: each is a product of `|2^{σ/2}(3/2)^σ C_W'|`, `Csup`, a `Γ_*` and a Schur
operator norm, none of which sees `ε`, `T`, `ρ̂`, `A`, `Ŵ` or `r`.

**The two-constant form is deliberate.**  Collapsing to a single `ε`-free constant by `ε ≤ 1` is
strictly weaker: `rem:P12-eps0`'s `ε → 0` sanity check — that P12's whole `ε`-dependence is the
single summand `εC⁽¹⁾` and that it vanishes with `ε` — is readable off this statement and is not
readable off the collapsed one.  The collapse is performed once, inside `assembly_flat_of_P12`,
where `assembly_flat`'s `hHL` asks for it.

**Proof, the source's five steps, with Step 2 vacated.**  Step 1 is `THL_majorant_le`, transported
to the carrier by `Nb_le_lintegral_nu_sq` (the extension by `0` to `t ≥ T`).  Step 2 — Minkowski in
`w` — is **not needed**: both Schur factors are `w`-free, so `lintegral_wfactor` evaluates the `dw`
integral as `(∫Φ)·S + (∫Φ‖w‖)·R` (module header).  Step 3 is `rpow_lintegral_nu_sq_add_le`
(triangle in `ℓ²_kL²_t`) followed by `Echo.exists_schurOperator_norm_SchC` and
`exists_schurOperator_norm_RemK` at the common density `G = ϱ_T`, whose `L²(ν)` norm is *exactly*
`N_b[ρ̂](T)` by `lintegral_varrhoT_sq` — an identity, which is what lets the right-hand side be
*named* rather than merely dominated.  Step 4 is the two heat integrals
`lintegral_thetaepsHeat_gevrey_le` and `lintegral_thetaepsHeat_moment_le`, the second of which
carries the `ε`.  Step 5 collects, using `Phiinfty_le_Ener`.

**Fidelity.**  Existential constants only: the source's closed forms of `eq:P12-CHL` are not
reproduced (the repo-wide convention, `AGENTS` "constants uniform-by-type").  The label correction
of blueprint risk R9(a) applies to the Schur test used inside items 11 and 24: it is
`SchurTest.lintegral_TKbarE_sq_le`, not P10's unformalized `lem:P10-schur`. -/
theorem Nb_THL_le (P : LDParameters d) (hd : 0 < d) (hq : d < 2 * Nat.floor P.m)
    (hathr : P.a < (3 * P.s - 1) / 2) (C_W' : ℝ) :
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      ∀ (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
        (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
        (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ),
        (∀ l : LatticeVec d, l ≠ 0 → latticeNorm l ^ 2 * ‖W l‖ ≤ C_W') →
        (∀ (k' : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)), ‖r k' xi‖ ≤ 1) →
      ∀ T : ℝ, 0 < T →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, IsVelocityMomentFamily (A tau)) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ k' : LatticeVec d,
          S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
            ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k' (xToEuclidean ζ) : ℝ) : ℂ)
              * A tau 0 k' (xToEuclidean ζ))) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ (k' : LatticeVec d),
          ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m), Integrable
            (fun ξ : EuclideanSpace ℝ (Fin d) =>
              (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k' ξ * ‖A tau α k' ξ‖) ^ 2)) →
        (∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
          weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
            (mixedCoeffUncurry (A tau α)) ≠ ⊤) →
        BddAbove ((fun t' => ∑ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t' (mixedCoeffUncurry (A t' α))) '' Set.Icc 0 T) →
        (∀ l : LatticeVec d, Measurable fun tau : ℝ => rho tau l) →
        Volterra.Resolvent.Nb P T (THL P eps W rho (fun tau => A tau 0) r)
          ≤ (ENNReal.ofReal C0 + ENNReal.ofReal (eps * C1))
              * Volterra.Resolvent.Nb P T rho
              * ENNReal.ofReal (Ener_eps P (fun t' α => mixedCoeffUncurry (A t' α)) T) := by
  classical
  -- parameter facts (`rem:P12-ledger`)
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hs1lt : P.s < 1 := s_lt_one P
  have hsle1 : P.s ≤ 1 := s_le_one P
  have hs2 : P.s < 2 := s_lt_two P
  have has : P.a < P.s := by linarith
  have hs13 : (1 : ℝ) / 3 < P.s := by linarith [P.ha_lo]
  have hth0 : (0 : ℝ) < thetazero P.s := thetazero_pos P.s
  have hth1 : thetazero P.s ≤ 1 := thetazero_le_one hs0.le
  have hcs0 : (0 : ℝ) < cstar P.s := cstar_pos hs0 hs1lt
  have hlam00 : (0 : ℝ) ≤ lam P 0 := lam_zero_nonneg P
  have hmus0 : (0 : ℝ) ≤ (1 + cstar P.s + thetazero P.s) * lam P 0 :=
    mul_nonneg (by linarith) hlam00
  have hsig0 : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  -- Step 3's two operator constants
  obtain ⟨CP06, hCP060, hCP06⟩ := Echo.exists_schurOperator_norm_SchC
    (P.scaleRadius (thetazero_pos P.s) (thetazero_le_one (s_pos P).le)) hd
    (div_pos hcs0 hth0) hs13 hsle1 (by rw [scaleRadius_a]; exact hathr)
  obtain ⟨Crem, hCrem0, hCrem⟩ := exists_schurOperator_norm_RemK P hd has
  -- the four named constants.  Each depends only on `d`, `P` and `C_W'`; none of them can see
  -- `eps`, `T`, `W`, `rho`, `A` or `r`, which is why they are chosen before those are introduced.
  set Cabs : ℝ := |2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * C_W'| with hCabs
  have hCabs0 : (0 : ℝ) ≤ Cabs := abs_nonneg _
  set Csupv : ℝ := Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1) with hCsupv
  have hCsupv0 : (0 : ℝ) ≤ Csupv := (Csup_pos d (Nat.floor P.m) hq _ _ _).le
  set Gam : ℝ := GammaStar d P.sigma ((1 + cstar P.s + thetazero P.s) * lam P 0) P.s with hGamd
  have hGam0 : (0 : ℝ) ≤ Gam := (GammaStar_pos hsig0 hmus0 hs0 hs2).le
  set Gam1 : ℝ :=
    GammaStarMoment d 1 P.sigma ((1 + cstar P.s + thetazero P.s) * lam P 0) P.s with hGam1d
  have hGam10 : (0 : ℝ) ≤ Gam1 := by
    rw [hGam1d, GammaStarMoment]
    exact integral_nonneg fun y => gaussMomentIntegrand_nonneg 1 _ _ _ y
  refine ⟨Cabs * Csupv * Gam * CP06, Cabs * Csupv * Gam1 * Crem,
    mul_nonneg (mul_nonneg (mul_nonneg hCabs0 hCsupv0) hGam0) hCP060,
    mul_nonneg (mul_nonneg (mul_nonneg hCabs0 hCsupv0) hGam10) hCrem0, ?_⟩
  -- only now does the data enter
  intro eps heps0 heps1 W rho A r hW hr T hT hvel hreg hL2 hfin hbddE hrho
  have hPhi : Phiinfty P A T
      ≤ ENNReal.ofReal (Csupv * Ener_eps P (fun t' α => mixedCoeffUncurry (A t' α)) T) := by
    rw [hCsupv]
    exact Phiinfty_le_Ener P hq A hvel hreg hL2 hfin hbddE
  set Ener : ℝ := Ener_eps P (fun t' α => mixedCoeffUncurry (A t' α)) T with hEnerd
  have hEner0 : (0 : ℝ) ≤ Ener := Ener_eps_nonneg P _ T
  -- the two kernels, the density, and the two Schur images
  set KS : ℝ → ℝ → SchurTest.Lat d → SchurTest.Lat d → ℝ :=
    Echo.SchC (P.scaleRadius (thetazero_pos P.s) (thetazero_le_one (s_pos P).le)) P.s
      (cstar P.s / thetazero P.s) with hKS
  set KR : ℝ → ℝ → SchurTest.Lat d → SchurTest.Lat d → ℝ :=
    RemK P P.s (cstar P.s) (thetazero P.s) with hKR
  set G : SchurTest.X d → ℝ≥0∞ := varrhoT P rho T with hG
  have hGmeas : Measurable G := by rw [hG]; exact measurable_varrhoT P hrho
  set SS : SchurTest.X d → ℝ≥0∞ := SchurTest.TKbarE KS G with hSS
  set RR : SchurTest.X d → ℝ≥0∞ := SchurTest.TKbarE KR G with hRR
  have hSSmeas : Measurable SS := by
    rw [hSS, hKS]
    exact SchurTest.measurable_TKbarE (Echo.measurable_SchC _ _ _) hGmeas
  have hRRmeas : Measurable RR := by
    rw [hRR, hKR]
    exact SchurTest.measurable_TKbarE (measurable_RemK _ _ _ _) hGmeas
  -- the `w`-weight of `eq:P12-majorant`
  set Wb : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (thetaepsHeat eps w
      * Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0 * jbr w ^ P.s)
      * jbr w ^ P.sigma) with hWb
  have hWbmeas : Measurable Wb := by rw [hWb]; exact measurable_wblockHL P eps
  -- Step 1: the pointwise majorant, on the whole carrier window
  have hmaj : ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ kk : SchurTest.Lat d,
      ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t kk.1)
          * ‖THL P eps W rho (fun tau => A tau 0) r t kk.1‖ₑ
        ≤ ENNReal.ofReal (2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * C_W')
            * Phiinfty P A T
            * ∫⁻ w : EuclideanSpace ℝ (Fin d),
                Wb w * (SS (t, kk) + ENNReal.ofReal ‖w‖ * RR (t, kk)) := by
    intro t ht kk
    simp only [hWb, hSS, hRR, hKS, hKR, hG]
    exact THL_majorant_le P hd hq hathr heps0 heps1 W rho A r hW hr hvel hreg hL2 hfin hbddE
      hrho ht kk.2
  -- Step 2 is vacated: both Schur factors are `w`-free, so the `w`-integral factors
  have hfac : ∀ S0 R0 : ℝ≥0∞,
      (∫⁻ w : EuclideanSpace ℝ (Fin d), Wb w * (S0 + ENNReal.ofReal ‖w‖ * R0))
        = (∫⁻ w : EuclideanSpace ℝ (Fin d), Wb w) * S0
          + (∫⁻ w : EuclideanSpace ℝ (Fin d), Wb w * ENNReal.ofReal ‖w‖) * R0 :=
    fun S0 R0 => lintegral_wfactor Wb hWbmeas S0 R0
  -- Step 4: the two `w`-integrals; the second is the packet's only `ε`
  have hI0 : (∫⁻ w : EuclideanSpace ℝ (Fin d), Wb w) ≤ ENNReal.ofReal Gam := by
    rw [hGamd]
    simp only [hWb]
    exact lintegral_thetaepsHeat_gevrey_le heps0 heps1 hsig0 hmus0 hs0 hs2
  have hI1 : (∫⁻ w : EuclideanSpace ℝ (Fin d), Wb w * ENNReal.ofReal ‖w‖)
      ≤ ENNReal.ofReal (eps * Gam1) := by
    rw [hGam1d]
    simp only [hWb]
    exact lintegral_thetaepsHeat_moment_le heps0 heps1 hsig0 hmus0 hs0 hs2
  -- the carrier majorant
  set F : SchurTest.X d → ℝ≥0∞ := fun q =>
    ENNReal.ofReal Cabs * ENNReal.ofReal (Csupv * Ener)
      * (ENNReal.ofReal Gam * SS q + ENNReal.ofReal (eps * Gam1) * RR q) with hF
  have hXmeas : Measurable fun q : SchurTest.X d =>
      ENNReal.ofReal Gam * SS q + ENNReal.ofReal (eps * Gam1) * RR q :=
    (measurable_const.mul hSSmeas).add (measurable_const.mul hRRmeas)
  have hFmeas : Measurable F := by
    simp only [hF]
    exact measurable_const.mul hXmeas
  have hptw : ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ kk : SchurTest.Lat d,
      ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t kk.1)
          * ‖THL P eps W rho (fun tau => A tau 0) r t kk.1‖ₑ ≤ F (t, kk) := by
    intro t ht kk
    refine le_trans (hmaj t ht kk) ?_
    rw [hfac (SS (t, kk)) (RR (t, kk))]
    simp only [hF]
    gcongr
    · rw [hCabs]
      exact le_abs_self _
  refine le_trans (Nb_le_lintegral_nu_sq P _ hFmeas hptw) ?_
  -- Step 3: the `ℓ²_kL²_t` triangle inequality, then the two operator bounds at `G = ϱ_T`
  have hGnorm : (∫⁻ q, G q ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      = Volterra.Resolvent.Nb P T rho := by
    rw [hG]; exact lintegral_varrhoT_sq P rho hrho
  have hSop : (∫⁻ q, SS q ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal CP06 * Volterra.Resolvent.Nb P T rho := by
    rw [← hGnorm, hSS]
    exact hCP06 G hGmeas
  have hRop : (∫⁻ q, RR q ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal Crem * Volterra.Resolvent.Nb P T rho := by
    rw [← hGnorm, hRR]
    exact hCrem G hGmeas
  have hFsplit : (∫⁻ q, F q ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      = ENNReal.ofReal Cabs * ENNReal.ofReal (Csupv * Ener)
        * (∫⁻ q, (ENNReal.ofReal Gam * SS q + ENNReal.ofReal (eps * Gam1) * RR q) ^ 2
            ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) := by
    simp only [hF]
    exact rpow_lintegral_nu_sq_const_mul _ hXmeas
  rw [hFsplit]
  -- the constant regrouping of Step 5
  have e0 : ENNReal.ofReal (Cabs * Csupv * Gam * CP06)
      = ENNReal.ofReal Cabs * ENNReal.ofReal Csupv * ENNReal.ofReal Gam
          * ENNReal.ofReal CP06 := by
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCabs0 hCsupv0) hGam0),
      ENNReal.ofReal_mul (mul_nonneg hCabs0 hCsupv0), ENNReal.ofReal_mul hCabs0]
  have e1 : ENNReal.ofReal (eps * (Cabs * Csupv * Gam1 * Crem))
      = ENNReal.ofReal eps * (ENNReal.ofReal Cabs * ENNReal.ofReal Csupv
          * ENNReal.ofReal Gam1 * ENNReal.ofReal Crem) := by
    rw [ENNReal.ofReal_mul heps0.le,
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCabs0 hCsupv0) hGam10),
      ENNReal.ofReal_mul (mul_nonneg hCabs0 hCsupv0), ENNReal.ofReal_mul hCabs0]
  have e2 : ENNReal.ofReal (Csupv * Ener)
      = ENNReal.ofReal Csupv * ENNReal.ofReal Ener := ENNReal.ofReal_mul hCsupv0
  have e3 : ENNReal.ofReal (eps * Gam1)
      = ENNReal.ofReal eps * ENNReal.ofReal Gam1 := ENNReal.ofReal_mul heps0.le
  calc ENNReal.ofReal Cabs * ENNReal.ofReal (Csupv * Ener)
          * (∫⁻ q, (ENNReal.ofReal Gam * SS q + ENNReal.ofReal (eps * Gam1) * RR q) ^ 2
              ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal Cabs * ENNReal.ofReal (Csupv * Ener)
          * ((∫⁻ q, (ENNReal.ofReal Gam * SS q) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
              + (∫⁻ q, (ENNReal.ofReal (eps * Gam1) * RR q) ^ 2 ∂(SchurTest.ν d))
                  ^ ((1 : ℝ) / 2)) := by
        gcongr
        exact rpow_lintegral_nu_sq_add_le (measurable_const.mul hSSmeas)
          (measurable_const.mul hRRmeas)
    _ = ENNReal.ofReal Cabs * ENNReal.ofReal (Csupv * Ener)
          * (ENNReal.ofReal Gam * (∫⁻ q, SS q ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
              + ENNReal.ofReal (eps * Gam1)
                  * (∫⁻ q, RR q ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)) := by
        rw [rpow_lintegral_nu_sq_const_mul _ hSSmeas, rpow_lintegral_nu_sq_const_mul _ hRRmeas]
    _ ≤ ENNReal.ofReal Cabs * ENNReal.ofReal (Csupv * Ener)
          * (ENNReal.ofReal Gam * (ENNReal.ofReal CP06 * Volterra.Resolvent.Nb P T rho)
              + ENNReal.ofReal (eps * Gam1)
                  * (ENNReal.ofReal Crem * Volterra.Resolvent.Nb P T rho)) := by
        gcongr
    _ = (ENNReal.ofReal (Cabs * Csupv * Gam * CP06)
          + ENNReal.ofReal (eps * (Cabs * Csupv * Gam1 * Crem)))
        * Volterra.Resolvent.Nb P T rho * ENNReal.ofReal Ener := by
        rw [e0, e1, e2, e3]
        ring

/-! ## Item 27 — `cor:P12-P11-closed` -/

/-- The two spellings of correction C6's decay hypothesis on `Ŵ` agree off the origin.

`Density.prefactor_le` — and hence item 26 — carries `|ℓ|²·‖Ŵ(ℓ)‖ ≤ C_W'`, while
`Density.assembly_flat` carries `‖Ŵ(ℓ)‖ ≤ C_W'·|ℓ|^{-2}`.  They are equivalent for `ℓ ≠ 0`
(`|ℓ| ≥ 1 > 0`) but are not syntactically the same; this is the conversion item 27 owes. -/
theorem prefactorHyp_of_rpow {C_W' : ℝ} {W : LatticeVec d → ℂ}
    (hW' : ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W' * latticeNorm l ^ (-2 : ℝ)) :
    ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l ^ 2 * ‖W l‖ ≤ C_W' := by
  intro l hl
  have hl1 : (1 : ℝ) ≤ latticeNorm l := one_le_latticeNorm hl
  have hlpos : (0 : ℝ) < latticeNorm l := lt_of_lt_of_le one_pos hl1
  have hcancel : latticeNorm l ^ 2 * latticeNorm l ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_natCast (latticeNorm l) 2, ← Real.rpow_add hlpos]
    norm_num
  calc latticeNorm l ^ 2 * ‖W l‖
      ≤ latticeNorm l ^ 2 * (C_W' * latticeNorm l ^ (-2 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (hW' l hl) (by positivity)
    _ = C_W' * (latticeNorm l ^ 2 * latticeNorm l ^ (-2 : ℝ)) := by ring
    _ = C_W' := by rw [hcancel, mul_one]

/-- The concrete outer regularizer of `eq:P11-Hnl-flat` is a contraction, which is the only
property `Density.THL` uses of it (correction C2).  `Pieps_le_one` and `sepsSymbol_le_one`. -/
theorem norm_flatRegularizer_le_one (eps : ℝ) (k : LatticeVec d)
    (xi : EuclideanSpace ℝ (Fin d)) :
    ‖((Pieps eps k * sepsSymbol eps k xi : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Pieps_nonneg eps k) (sepsSymbol_nonneg eps k xi))]
  calc Pieps eps k * sepsSymbol eps k xi
      ≤ 1 * 1 :=
        mul_le_mul (Pieps_le_one eps k) (sepsSymbol_le_one eps k xi)
          (sepsSymbol_nonneg eps k xi) zero_le_one
    _ = 1 := one_mul 1

/-- **`cor:P12-P11-closed` (`eq:P12-assembly`) — P12 item 27.**

`Density.assembly_flat` with its `hHL` **discharged** by `Nb_THL_le`: P12 supplies the reaction
bound, so the caller no longer has to.

**What survives, and this is the whole fidelity statement.**  The source titles this corollary
*"P11's assembly loses its last hypothesis"* and calls the conclusion unconditional in `T`.  It
loses `hHL`.  It does **not** become unconditional.  Three hypotheses of `assembly_flat` remain and
are not P12's to remove:

* `hfin : N_b[ρ̂_ε](T) ≠ ⊤`, an `ε`-dependent qualitative input from P00
  (`rem:P11-finiteness-flat`) that must not be proved `ε`-uniformly;
* `hres`/`hid`, P10's resolvent (register entry `MATH-P10-penrose`);
* `hsplitHL`, the identification of P11's abstract `THL` with `Density.THL` at the flat
  regularizer, which needs P10's exact-source identity `prop:P10-volterra-exact` and is a P13
  seam.

The final `(H3)` arithmetic `Rho_ε ≤ 2Kε₀` of `eq:P12-assembly`'s second half is **not** proved
here: it belongs to P13's admissibility surface and to the open register entry `DEC-P09-twoK`.

`C_HL` is existential, and it is bound **outside the data**: the statement is
`∃ C_HL, 0 ≤ C_HL ∧ ∀ ε₀ ε T Ŵ f₀ ρ̂ A …, …`, so `C_HL` depends only on `(d, P, C_W')` — it is the
`C⁽⁰⁾ + C⁽¹⁾` of `Nb_THL_le`, whose two constants are themselves chosen before any data.  The
collapse `C⁽⁰⁾ + εC⁽¹⁾ ≤ C⁽⁰⁾ + C⁽¹⁾` by `ε ≤ 1` is performed here, once, because
`assembly_flat`'s `hHL` is stated with a single constant; that collapse is also what makes `C_HL`
`ε`-free.  The reals `C_R`, `gamma`, `C_W` and `C_W'` stay in front of the `∃` because the
conclusion's own constants `Cres`, `Cin` and `Cnl` are built from them; everything genuinely
data-like — `ε₀`, `ε`, `T`, `Ŵ`, `f₀`, the resolvent, the six density components, the initial datum
and the coefficient family — is quantified after it.  `hW` in `assembly_flat`'s product spelling is
`prefactorHyp_of_rpow` applied to `hW'`.

**Landed-statement edit (P14 item 1, register entry `HYG-P12-eps0-before-CHL`).**  Until P14 this
theorem read `… (C_R gamma C_W C_W' eps0 : ℝ) (hg) (hCR0) (hCW0) : ∃ C_HL : ℝ, 0 ≤ C_HL ∧ ∀ (ε G0
M : ℝ), …`, i.e. `eps0` was a *leading parameter*, bound **before** the `∃ C_HL`, so the type left
open the possibility that `C_HL` depended on `ε₀`.  It never did: the witness is `C0 + C1` from
`Nb_THL_le P P.hd hq hathr C_W'`, whose argument list contains no `eps0`.  P14 moved the binder
inside the existential (`∀ eps0 : ℝ,` at the head of the body); the proof gained one `intro` and
nothing else, so the mathematical content is unchanged and the independence is now visible in the
type. -/
theorem assembly_flat_of_P12 (P : LDParameters d) (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2) (C_R gamma C_W C_W' : ℝ)
    (hg : 0 < gamma) (hCR0 : 0 ≤ C_R) (hCW0 : 0 < C_W) :
    ∃ C_HL : ℝ, 0 ≤ C_HL ∧
      ∀ eps0 : ℝ,
      ∀ (ε G0 M : ℝ), 0 < ε → ε ≤ eps1 P C_R gamma C_W' G0 →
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
        Volterra.Resolvent.Nb P T rho
          ≤ ENNReal.ofReal (2 * (1 + Volterra.Resolvent.Cres P C_R gamma))
              * (ENNReal.ofReal (Cin d (Nat.floor P.m) P * eps0)
                  + ENNReal.ofReal (Cnl d (Nat.floor P.m) P C_W + C_HL)
                      * Volterra.Resolvent.Nb P T rho
                      * ENNReal.ofReal
                          (Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T)) := by
  obtain ⟨C0, C1, hC00, hC10, hbdU⟩ := Nb_THL_le P P.hd hq hathr C_W'
  refine ⟨C0 + C1, by linarith, ?_⟩
  intro eps0 ε G0 M hε0 hε1 T hT W f0hat gradf0hat hW hW' hgrad hG0 hf0meas hf0bd Res hres hRmeas
    hid rho H Hin THL Tnl Hdef hrhomeas hHmeas hHinmeas hTHLmeas hTnlmeas hHdefmeas hrhoint hHint
    hvolt hHsplit hfin lam' mu hlamlo hlamhi hmuhi fin hsmall hvelin hregin hL2in hintin hbddin hHin
    A hvel hreg hL2 hfinA hbddE hV hsplit hHdef hsplitHL
  have hεle1 : ε ≤ 1 := le_trans hε1 (min_le_left _ _)
  have hbd := hbdU ε hε0 hεle1 W rho A
    (fun k'' xi => ((Pieps ε k'' * sepsSymbol ε k'' xi : ℝ) : ℂ))
    (prefactorHyp_of_rpow hW') (fun k'' xi => norm_flatRegularizer_le_one ε k'' xi)
    T hT hvel hreg hL2 hfinA hbddE hrhomeas
  -- `eq:P12-main`'s second inequality: `ε ≤ 1` collapses the two constants, once, here
  have hcoll : ENNReal.ofReal C0 + ENNReal.ofReal (ε * C1) ≤ ENNReal.ofReal (C0 + C1) := by
    rw [ENNReal.ofReal_add hC00 hC10]
    gcongr
    nlinarith
  have hfun : THL = Density.THL P ε W rho (fun tau => A tau 0)
      (fun k'' xi => ((Pieps ε k'' * sepsSymbol ε k'' xi : ℝ) : ℂ)) := by
    funext t' k'
    exact hsplitHL t' k'
  have hHL : Volterra.Resolvent.Nb P T THL
      ≤ ENNReal.ofReal (C0 + C1) * Volterra.Resolvent.Nb P T rho
          * ENNReal.ofReal (Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T) := by
    rw [hfun]
    refine le_trans hbd ?_
    gcongr
  exact assembly_flat P hq has hlamlo hlamhi hmuhi hε0 hε1 hT hg hCR0 hCW0 (by linarith) W hW hW'
    hgrad hG0 hf0meas hf0bd Res hres hRmeas hid rho H Hin THL Tnl Hdef hrhomeas hHmeas hHinmeas
    hTHLmeas hTnlmeas hHdefmeas hrhoint hHint hvolt hHsplit hfin fin hsmall hvelin hregin hL2in
    hintin hbddin hHin A hvel hreg hL2 hfinA hbddE hV hsplit hHdef hHL

end LandauDamping.Density
