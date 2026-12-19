import LandauDamping.Gevrey.Density.RepairDefect
import LandauDamping.Limit.GlobalData.PtwiseDensity

/-!
# The regularization-defect term, **pointwise in time**

`Density.Nb_defect_le` (`thm:P11-defect-repaired`) is the `L²`-in-time defect estimate
`N_b[H^def](T) ≤ C^♭_def·ε·N_b[ρ̂_ε](T)`.  `Limit.ptwise_density_bound`'s `hdef` needs the same
term at **one fixed time**.  This module proves it:

    ‖A·Ĥ^def(t)‖²_{ℓ²_k} ≤ ε²·K^pt_def·N_b[ρ̂_ε](T)² ,   t ∈ (0,T] ,

`Limit.rhoPtSq_Hdef_le`, with `K^pt_def = Λ₀·C^♭_def`.  There is **no `⟨t⟩` loss at all** here:
the defect kernel is a genuine causal convolution against a function of the time separation alone,
so the fixed-time estimate is a plain Cauchy-Schwarz in `τ`, exactly as for the linear/background
term (`Limit.rhoPtSq_resConv_le`), and the polynomial factor that costs BMM a `⟨t⟩` in the
reaction term has no counterpart.

## The route, and the one new integral

The `L²`-in-time proof runs `Density.wAbsTrunc_Hdef_le` (the causal domination) into
`Volterra.volterra_absorption_Lp` at `p = 2`, which consumes the kernel's **`L¹`** mass. The
fixed-time proof runs the same domination into `Limit.ofReal_wAbs_sq_le_of_causal_major`, which
consumes its **`L²`** mass instead — the only genuinely new quantity here. It is bounded without a
new computation, by interpolating against the landed `L¹` mass:

    ∫₀^∞ m_k(u)² du ≤ (sup_u m_k(u))·∫₀^∞ m_k(u) du ≤ (ε·Λ₀)·(ε·C^♭_def) ,

where the first factor is `Density.defKernelMaj_le_defAmp` sharpened to `defAmp ≤ ε·Λ₀`
(`Density.defAmp_le_eps_mul_Lam0`, whose two branches are the `rem:P11-two-branches` asymmetry
again: below the cutoff the branch factor *is* `ε`, above it `|k|⁻¹ < ε` by the cutoff itself), and
the second is `Density.integral_defKernelMaj_le`.

## Interval and regime

`t ∈ (0,T]`, `0 < ε ≤ 1`, `k ≠ 0`. Hypotheses are `Density.Nb_defect_le`'s, verbatim: `hW'` is
correction C6, `hgrad`/`hG0` the initial datum's Gevrey control, `hfin` the source's
`Rho_ε(T) < ∞`, and `hHdef` the naming hypothesis for `eq:P11-Hdef-flat`.

## Source

BMM arXiv:1311.2870 `lem:Ptwise`; the defect term is this repository's own fifth slot and has no
BMM counterpart (BMM regularizes differently). Register entry
`_formalization/deferrals.yaml#MATH-R6R7-ptwise-column`, which flags exactly this term as the
cheap one.

## Main definitions

* `Density.KdefPt` — `Λ₀·C^♭_def`, the constant of the kernel's `L²` mass.

## Main theorems

* `Density.defAmp_le_eps_mul_Lam0` — the kernel's sup is at most `ε·Λ₀`, both branches.
* `Density.integrableOn_defKernelMaj_sq`, `Density.integral_defKernelMaj_sq_le` — the kernel's
  `L²(0,∞)` mass, `≤ ε²·K^pt_def`.
* `Limit.lintegral_ofReal_defKernelMaj_sq_le` — the same mass on the causal window, in `ℝ≥0∞`.
* `Limit.rhoPtSq_Hdef_le` — `thm:P11-defect-repaired` at a fixed time.
* `Limit.hdef_of_bounds` — its conclusion in `ptwise_density_bound`'s own `hdef` shape.
-/

open MeasureTheory
open CylinderFourier
open FieldTrace
open PeriodicBox
open scoped ENNReal

namespace LandauDamping

namespace Density

variable {d : ℕ}

/-- **`K^pt_def = Λ₀·C^♭_def`** — the constant of the defect kernel's `L²(0,∞)` mass, the
pointwise counterpart of `C^♭_def`, which is its `L¹` mass. Independent of `T`, of `ε` and of the
mode `k`, exactly as `C^♭_def` is. -/
noncomputable def KdefPt (P : LDParameters d) (C_W' G0 : ℝ) : ℝ :=
  Lam0 P C_W' G0 * CdefFlat P C_W' G0

/-- **The defect kernel's sup, in one line: `defAmp ≤ ε·Λ₀`.**  This is `rem:P11-two-branches`
once more. Below the cutoff `|k| ≤ 1/ε` the branch factor *is* `ε` and `|k|⁻¹ ≤ 1`; above it the
branch factor is `1` but the cutoff itself gives `|k|⁻¹ < ε`. Either way the `ε` is there. -/
theorem defAmp_le_eps_mul_Lam0 (P : LDParameters d) {C_W' G0 ε : ℝ} (hCW : 0 ≤ C_W')
    (hG : 0 ≤ G0) (hε0 : 0 < ε) {k : LatticeVec d} (hk : k ≠ 0) :
    defAmp P C_W' G0 ε k ≤ ε * Lam0 P C_W' G0 := by
  have hL : (0 : ℝ) ≤ Lam0 P C_W' G0 := Lam0_nonneg P hCW hG
  have hk1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one hk1
  have hinv0 : (0 : ℝ) < (latticeNorm k)⁻¹ := inv_pos.mpr hkpos
  have hinvid : latticeNorm k * (latticeNorm k)⁻¹ = 1 := mul_inv_cancel₀ hkpos.ne'
  rw [defAmp]
  split_ifs with hcut
  · -- below the cutoff: the branch factor is `ε`
    have hinv1 : (latticeNorm k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
    nlinarith [mul_nonneg (mul_nonneg hε0.le hL) (sub_nonneg.mpr hinv1)]
  · -- above the cutoff: `ε⁻¹ < |k|`, hence `|k|⁻¹ < ε`
    have hgt : ε⁻¹ < latticeNorm k := not_le.mp hcut
    have hεid : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε0.ne'
    have hinvlt : (latticeNorm k)⁻¹ ≤ ε := by
      nlinarith [hgt, hε0, hinv0, hεid, hinvid]
    nlinarith [mul_nonneg hL (sub_nonneg.mpr hinvlt)]

/-- The squared defect kernel is integrable on `(0,∞)`: it is dominated by `defAmp·m_k`, and `m_k`
is integrable (`integrableOn_defKernelMaj`). -/
theorem integrableOn_defKernelMaj_sq (P : LDParameters d) {C_W' G0 ε : ℝ} (hCW : 0 ≤ C_W')
    (hG : 0 ≤ G0) (hε0 : 0 < ε) {k : LatticeVec d} (hk : k ≠ 0) :
    IntegrableOn (fun u : ℝ => defKernelMaj P C_W' G0 ε k u ^ 2) (Set.Ioi 0) := by
  have hint : IntegrableOn (defKernelMaj P C_W' G0 ε k) (Set.Ioi 0) :=
    integrableOn_defKernelMaj P hk
  have hmeas : AEStronglyMeasurable (fun u : ℝ => defKernelMaj P C_W' G0 ε k u ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (((continuous_defKernelMaj P C_W' G0 ε k).pow 2).measurable).aestronglyMeasurable
  refine MeasureTheory.Integrable.mono' (hint.const_mul (defAmp P C_W' G0 ε k)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
  have h0 : (0 : ℝ) ≤ defKernelMaj P C_W' G0 ε k u := defKernelMaj_nonneg P hCW hG hε0 k u
  have hle : defKernelMaj P C_W' G0 ε k u ≤ defAmp P C_W' G0 ε k :=
    defKernelMaj_le_defAmp P hCW hG hε0 k hu0
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [h0, hle]

/-- **The defect kernel's `L²(0,∞)` mass**: `∫₀^∞ m_k(u)² du ≤ ε²·K^pt_def`.

Interpolation against the landed `L¹` mass, with no new computation:
`m_k² ≤ (sup m_k)·m_k ≤ (ε·Λ₀)·m_k`, then `integral_defKernelMaj_le`. The `ε²` is the two
`ε`-gains of `rem:P11-two-branches` collected once each. -/
theorem integral_defKernelMaj_sq_le (P : LDParameters d) {C_W' G0 ε : ℝ} (hCW : 0 ≤ C_W')
    (hG : 0 ≤ G0) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {k : LatticeVec d} (hk : k ≠ 0) :
    (∫ u in Set.Ioi (0 : ℝ), defKernelMaj P C_W' G0 ε k u ^ 2) ≤ ε ^ 2 * KdefPt P C_W' G0 := by
  have hL : (0 : ℝ) ≤ Lam0 P C_W' G0 := Lam0_nonneg P hCW hG
  have hint : IntegrableOn (defKernelMaj P C_W' G0 ε k) (Set.Ioi 0) :=
    integrableOn_defKernelMaj P hk
  have hsq : IntegrableOn (fun u : ℝ => defKernelMaj P C_W' G0 ε k u ^ 2) (Set.Ioi 0) :=
    integrableOn_defKernelMaj_sq P hCW hG hε0 hk
  have hA0 : (0 : ℝ) ≤ defAmp P C_W' G0 ε k := defAmp_nonneg P hCW hG hε0 k
  have hAle : defAmp P C_W' G0 ε k ≤ ε * Lam0 P C_W' G0 :=
    defAmp_le_eps_mul_Lam0 P hCW hG hε0 hk
  have hL1 : (∫ u in Set.Ioi (0 : ℝ), defKernelMaj P C_W' G0 ε k u) ≤ ε * CdefFlat P C_W' G0 :=
    integral_defKernelMaj_le P hCW hG hε0 hε1 hk
  have hL1nn : (0 : ℝ) ≤ ∫ u in Set.Ioi (0 : ℝ), defKernelMaj P C_W' G0 ε k u :=
    integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun u _ => defKernelMaj_nonneg P hCW hG hε0 k u))
  -- `int m^2 <= defAmp * int m`
  have hstep : (∫ u in Set.Ioi (0 : ℝ), defKernelMaj P C_W' G0 ε k u ^ 2)
      ≤ defAmp P C_W' G0 ε k * ∫ u in Set.Ioi (0 : ℝ), defKernelMaj P C_W' G0 ε k u := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono_ae hsq (hint.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h0 : (0 : ℝ) ≤ defKernelMaj P C_W' G0 ε k u := defKernelMaj_nonneg P hCW hG hε0 k u
    have hle : defKernelMaj P C_W' G0 ε k u ≤ defAmp P C_W' G0 ε k :=
      defKernelMaj_le_defAmp P hCW hG hε0 k (le_of_lt hu)
    nlinarith [h0, hle]
  refine le_trans hstep ?_
  have hεL0 : (0 : ℝ) ≤ ε * Lam0 P C_W' G0 := mul_nonneg hε0.le hL
  have hprod : defAmp P C_W' G0 ε k * ∫ u in Set.Ioi (0 : ℝ), defKernelMaj P C_W' G0 ε k u
      ≤ (ε * Lam0 P C_W' G0) * (ε * CdefFlat P C_W' G0) :=
    mul_le_mul hAle hL1 hL1nn hεL0
  refine le_trans hprod (le_of_eq ?_)
  rw [KdefPt]
  ring

end Density

namespace Limit

variable {d : ℕ}

/-- The defect kernel's `L²` mass on the causal window `(0,t]`, in the `ℝ≥0∞` shape
`ofReal_wAbs_sq_le_of_causal_major` consumes.  Route: `ofReal(x)² = ofReal(x²)` on a nonnegative
kernel; the shift `τ ↦ t − τ` is `intervalIntegral.integral_comp_sub_left` (a reflection of
Lebesgue measure, unit Jacobian); then enlarge `(0,t]` to `(0,∞)` and apply
`Density.integral_defKernelMaj_sq_le`. -/
theorem lintegral_ofReal_defKernelMaj_sq_le (P : LDParameters d) {C_W' G0 ε : ℝ} (hCW : 0 ≤ C_W')
    (hG : 0 ≤ G0) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {k : LatticeVec d} (hk : k ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫⁻ τ in Set.Ioc (0 : ℝ) t,
        ENNReal.ofReal (Density.defKernelMaj P C_W' G0 ε k (t - τ)) ^ 2)
      ≤ ENNReal.ofReal (ε ^ 2 * Density.KdefPt P C_W' G0) := by
  classical
  have hf0 : ∀ u : ℝ, 0 ≤ Density.defKernelMaj P C_W' G0 ε k u := fun u =>
    Density.defKernelMaj_nonneg P hCW hG hε0 k u
  have hcont : Continuous (Density.defKernelMaj P C_W' G0 ε k) :=
    Density.continuous_defKernelMaj P C_W' G0 ε k
  have hcontsh : Continuous
      (fun τ : ℝ => Density.defKernelMaj P C_W' G0 ε k (t - τ) ^ 2) :=
    ((hcont.comp (continuous_const.sub continuous_id)).pow 2)
  have hIntOn : IntegrableOn
      (fun τ : ℝ => Density.defKernelMaj P C_W' G0 ε k (t - τ) ^ 2) (Set.Ioc 0 t) :=
    (hcontsh.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  -- the change of variables `u = t - tau`
  have hcov : (∫ τ in Set.Ioc (0 : ℝ) t, Density.defKernelMaj P C_W' G0 ε k (t - τ) ^ 2)
      = ∫ u in Set.Ioc (0 : ℝ) t, Density.defKernelMaj P C_W' G0 ε k u ^ 2 := by
    rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht]
    have h := intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := t) (f := fun u : ℝ => Density.defKernelMaj P C_W' G0 ε k u ^ 2) t
    rw [h]
    simp
  have hIoi : IntegrableOn
      (fun u : ℝ => Density.defKernelMaj P C_W' G0 ε k u ^ 2) (Set.Ioi 0) :=
    Density.integrableOn_defKernelMaj_sq P hCW hG hε0 hk
  have hmono : (∫ u in Set.Ioc (0 : ℝ) t, Density.defKernelMaj P C_W' G0 ε k u ^ 2)
      ≤ ∫ u in Set.Ioi (0 : ℝ), Density.defKernelMaj P C_W' G0 ε k u ^ 2 := by
    refine setIntegral_mono_set hIoi ?_ (Set.Ioc_subset_Ioi_self.eventuallySubset)
    exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun u _ => sq_nonneg _)
  have hfinal : (∫ τ in Set.Ioc (0 : ℝ) t, Density.defKernelMaj P C_W' G0 ε k (t - τ) ^ 2)
      ≤ ε ^ 2 * Density.KdefPt P C_W' G0 := by
    rw [hcov]
    exact le_trans hmono (Density.integral_defKernelMaj_sq_le P hCW hG hε0 hε1 hk)
  calc (∫⁻ τ in Set.Ioc (0 : ℝ) t,
        ENNReal.ofReal (Density.defKernelMaj P C_W' G0 ε k (t - τ)) ^ 2)
      = ∫⁻ τ in Set.Ioc (0 : ℝ) t,
          ENNReal.ofReal (Density.defKernelMaj P C_W' G0 ε k (t - τ) ^ 2) := by
        refine lintegral_congr fun τ => ?_
        rw [ENNReal.ofReal_pow (hf0 _)]
    _ = ENNReal.ofReal (∫ τ in Set.Ioc (0 : ℝ) t,
          Density.defKernelMaj P C_W' G0 ε k (t - τ) ^ 2) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntOn
          (Filter.Eventually.of_forall fun τ => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (ε ^ 2 * Density.KdefPt P C_W' G0) := ENNReal.ofReal_le_ofReal hfinal

/-- **`thm:P11-defect-repaired` at a fixed time.**

    ‖A·Ĥ^def(t)‖²_{ℓ²_k} ≤ ε²·K^pt_def·N_b[ρ̂_ε](T)² ,   for every `t ∈ (0,T]`.

The squared, fixed-time counterpart of `Density.Nb_defect_le`, with the same `ε²` gain
(`rem:P11-two-branches`, collected once in the kernel's sup and once in its `L¹` mass) and — unlike
the reaction term — **no `⟨t⟩` loss**: the defect kernel is a genuine causal convolution against a
function of the time separation alone, so this is a plain Cauchy-Schwarz in `τ`.

Route: `Density.wAbsTrunc_Hdef_le` (the causal domination, extracted from `Nb_defect_le`'s own
proof) into `ofReal_wAbs_sq_le_of_causal_major`, whose `L²` kernel mass is
`lintegral_ofReal_defKernelMaj_sq_le`; then sum over the modes with `Nb_sq_eq_tsum`. -/
theorem rhoPtSq_Hdef_le (P : LDParameters d) {ε C_W' G0 : ℝ} (hCW : 0 ≤ C_W') (hG : 0 ≤ G0)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {T : ℝ} (W : LatticeVec d → ℂ)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hW' : ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W' * latticeNorm l ^ (-2 : ℝ))
    (hgrad : ∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ)
    (hG0 : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0)
    {rho Hdef : ℝ → LatticeVec d → ℂ}
    (hrhomeas : ∀ k : LatticeVec d, Measurable fun t => rho t k)
    (hfin : Volterra.Resolvent.Nb P T rho ≠ ⊤)
    (hHdef : ∀ (t : ℝ) (k : LatticeVec d), Hdef t k
      = ∫ tau in Set.Ioc (0 : ℝ) t,
          (Density.Kflat ε W f0hat (t - tau) k - Density.Kern W f0hat (t - tau) k)
            * rho tau k)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) :
    rhoPtSq P Hdef t
      ≤ ENNReal.ofReal (ε ^ 2 * Density.KdefPt P C_W' G0)
          * Volterra.Resolvent.Nb P T rho ^ 2 := by
  classical
  have hmode : ∀ k : {k : LatticeVec d // k ≠ 0},
      ENNReal.ofReal (Volterra.Resolvent.wAbs P Hdef k.1 t ^ 2)
        ≤ ENNReal.ofReal (ε ^ 2 * Density.KdefPt P C_W' G0)
            * Volterra.Resolvent.NbSqMode P T rho k.1 := by
    intro k
    have hmmeas : Measurable fun τ : ℝ => Density.defKernelMaj P C_W' G0 ε k.1 (t - τ) :=
      ((Density.continuous_defKernelMaj P C_W' G0 ε k.1).comp
        (continuous_const.sub continuous_id)).measurable
    have hdom := Density.wAbsTrunc_Hdef_le P hε0 hε1 W hW' hgrad hG0 hrhomeas hfin hHdef k.2 t
    have hmaj : Volterra.Resolvent.wAbs P Hdef k.1 t
        ≤ ∫ τ in Set.Ioc (0 : ℝ) t,
            Density.defKernelMaj P C_W' G0 ε k.1 (t - τ)
              * Volterra.Resolvent.wAbsTrunc P T rho k.1 τ := by
      rwa [Real.norm_of_nonneg (Volterra.Resolvent.wAbsTrunc_nonneg P T Hdef k.1 t),
        Volterra.Resolvent.wAbsTrunc_apply ht] at hdom
    have hstep := ofReal_wAbs_sq_le_of_causal_major P ht (u := Hdef) (v := rho) (k := k.1)
      (m := fun τ => Density.defKernelMaj P C_W' G0 ε k.1 (t - τ))
      (M₂ := ε ^ 2 * Density.KdefPt P C_W' G0)
      hmmeas (fun τ => Density.defKernelMaj_nonneg P hCW hG hε0 k.1 _) (hrhomeas k.1) hmaj
      (lintegral_ofReal_defKernelMaj_sq_le P hCW hG hε0 hε1 k.2 ht.1.le)
    rwa [ENNReal.ofReal_pow (Volterra.Resolvent.wAbs_nonneg _ _ _ _)]
  calc rhoPtSq P Hdef t
      ≤ ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (ε ^ 2 * Density.KdefPt P C_W' G0)
            * Volterra.Resolvent.NbSqMode P T rho k.1 := ENNReal.tsum_le_tsum hmode
    _ = ENNReal.ofReal (ε ^ 2 * Density.KdefPt P C_W' G0)
          * ∑' k : {k : LatticeVec d // k ≠ 0},
              Volterra.Resolvent.NbSqMode P T rho k.1 := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (ε ^ 2 * Density.KdefPt P C_W' G0)
          * Volterra.Resolvent.Nb P T rho ^ 2 := by rw [Nb_sq_eq_tsum]

/-- **`rhoPtSq_Hdef_le`'s conclusion, in `ptwise_density_bound`'s `hdef` shape.**  Given the
bootstrap density bound `N_b[ρ̂_ε](T) ≤ B·ε₀`, the defect term satisfies
`rhoPtSq P H^def t ≤ K_def·⟨t⟩·ε₀²` with `K_def = ε²·K^pt_def·B²`.  The `⟨t⟩` is free — it is only
there because `hdef`'s shape carries one — and `⟨t⟩ ≥ 1` is all that is used. -/
theorem hdef_of_bounds {Kpt Brho eps0 t : ℝ} (hKpt : 0 ≤ Kpt) (hBrho : 0 ≤ Brho)
    (heps00 : 0 ≤ eps0) {NB : ℝ≥0∞} (hNB : NB ≤ ENNReal.ofReal (Brho * eps0)) :
    ENNReal.ofReal Kpt * NB ^ 2
      ≤ ENNReal.ofReal (Kpt * Brho ^ 2 * jbr t * eps0 ^ 2) := by
  have hjt1 : (1 : ℝ) ≤ jbr t := one_le_jbr t
  have hsq : NB ^ 2 ≤ ENNReal.ofReal ((Brho * eps0) ^ 2) := by
    have h := pow_le_pow_left' hNB 2
    rwa [← ENNReal.ofReal_pow (mul_nonneg hBrho heps00)] at h
  calc ENNReal.ofReal Kpt * NB ^ 2
      ≤ ENNReal.ofReal Kpt * ENNReal.ofReal ((Brho * eps0) ^ 2) := mul_le_mul' le_rfl hsq
    _ = ENNReal.ofReal (Kpt * (Brho * eps0) ^ 2) := (ENNReal.ofReal_mul hKpt).symm
    _ ≤ ENNReal.ofReal (Kpt * Brho ^ 2 * jbr t * eps0 ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_nonneg (mul_nonneg hKpt (sq_nonneg Brho)) (sq_nonneg eps0),
          sub_nonneg.mpr hjt1]

end Limit

end LandauDamping
