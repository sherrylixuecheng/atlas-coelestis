import LandauDamping.Limit.GlobalData.PtwiseSplit

/-!
# R6/R7 Stage A, item 3 — the causal-convolution machinery and the linear/background term

Layer 3 of the split of `Limit/GlobalData/PtwiseDensity.lean` (BMM `lem:Ptwise`): the generic
per-mode Cauchy-Schwarz step for a causal convolution
(`Limit.ofReal_wAbs_sq_le_of_causal_major`), the constant `Limit.KbgPt = 4C₀²/γ` with the closed
form of the resolvent kernel's `L²(0,∞)` mass, and the resulting bound
`Limit.rhoPtSq_resConv_le` on the resolvent term `R∗H`.

`Limit.Nb_sq_eq_tsum` — `def:P10-Nb`'s square root undone — sits here because it is what turns
the per-mode Cauchy-Schwarz into a statement about the whole `ℓ²_k` mass.

`ofReal_wAbs_sq_le_of_causal_major` is stated for an arbitrary causal majorant `m` precisely so
that the defect term can reuse it: `Limit.rhoPtSq_Hdef_le` (`PtwiseDefect.lean`) is a second
instance of the same pattern, with `Density.defKernelMaj` in place of
`Volterra.Resolvent.resKernelMaj`.

## Interval and regime

`t ∈ (0,T]` throughout. `lintegral_ofReal_resKernelMaj_sq_le` needs `0 ≤ C_R`, `0 < γ` and a
nonzero mode (the exact mass carries a `|k|^{-3}`, spent on `|k| ≥ 1`);
`rhoPtSq_resConv_le` needs in addition a resolvent obeying `ass:P10-resolvent`
(`Volterra.Resolvent.ResDecay`). **No `⟨t⟩` loss anywhere in this file.**

## Source

BMM, *Landau damping: paraproducts and Gevrey regularity* (arXiv:1311.2870),
`ineq:rhoPtBackground` (`:1822-1831`) and the Cauchy-Schwarz step at `:1826-1829`; this project's
`lem:P10-kernel-major` supplies the causal majorant. The full source correspondence is recorded on
`Docs/formalization_map/modules/landaudamping_limit_globaldata_ptwisedensity.md`.

## Main definitions

* `Limit.KbgPt` — `4C₀²/γ`, the resolvent kernel's uniform `L²(0,∞)` mass.

## Main theorems

* `Limit.Nb_sq_eq_tsum` — `def:P10-Nb`'s square root undone.
* `Limit.ofReal_wAbs_sq_le_of_causal_major` — the per-mode Cauchy-Schwarz for a causal kernel.
* `Limit.KbgPt_nonneg` — the constant's positivity lemma.
* `Limit.lintegral_ofReal_resKernelMaj_sq_le` — the resolvent kernel's `L²(0,∞)` mass.
* `Limit.rhoPtSq_resConv_le` — the linear/background term, pointwise (item 3).
-/

open MeasureTheory CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox

open scoped ENNReal ContDiff

namespace LandauDamping

namespace Limit

noncomputable section

variable {d : ℕ}

/-! ## Item 3 — the linear/background term -/

/-- `N_b[u](T)² = ∑_{k≠0} N_b²-per-mode` — `def:P10-Nb`'s square root undone, which is what
turns a per-mode Cauchy-Schwarz into a statement about the whole `ℓ²_k` mass. -/
theorem Nb_sq_eq_tsum (P : LDParameters d) (T : ℝ) (u : ℝ → LatticeVec d → ℂ) :
    Volterra.Resolvent.Nb P T u ^ 2
      = ∑' k : {k : LatticeVec d // k ≠ 0}, Volterra.Resolvent.NbSqMode P T u k.1 := by
  rw [Volterra.Resolvent.Nb, ← FieldTrace.enn_rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- **The per-mode Cauchy-Schwarz step for a causal convolution.** If the weighted modulus of `u`
at time `t` is dominated by `∫_{(0,t]} m(τ)·(⟨τ⟩^b𝒜‖v(τ,k)‖) dτ` and `m` has `L²(0,t]` mass at
most `M₂`, then

    (⟨t⟩^b𝒜(t;k,kt)‖u(t,k)‖)² ≤ M₂·∫_{(0,T]}⟨τ⟩^{2b}𝒜²‖v(τ,k)‖² dτ = M₂·N_b²[v](T)|_k .

This is BMM's lines 1826-1829 (Cauchy-Schwarz in `τ` against the `L²`-in-time bound), isolated
from the particular kernel. -/
theorem ofReal_wAbs_sq_le_of_causal_major (P : LDParameters d) {T t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) T)
    {u v : ℝ → LatticeVec d → ℂ} {k : LatticeVec d} {m : ℝ → ℝ} {M₂ : ℝ}
    (hmmeas : Measurable m) (hmnn : ∀ τ : ℝ, 0 ≤ m τ)
    (hvmeas : Measurable fun τ : ℝ => v τ k)
    (hmaj : Volterra.Resolvent.wAbs P u k t
      ≤ ∫ τ in Set.Ioc (0 : ℝ) t, m τ * Volterra.Resolvent.wAbsTrunc P T v k τ)
    (hm2 : ∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (m τ) ^ 2 ≤ ENNReal.ofReal M₂) :
    ENNReal.ofReal (Volterra.Resolvent.wAbs P u k t) ^ 2
      ≤ ENNReal.ofReal M₂ * Volterra.Resolvent.NbSqMode P T v k := by
  classical
  have hGnn : ∀ τ : ℝ, 0 ≤ Volterra.Resolvent.wAbsTrunc P T v k τ := fun τ =>
    Volterra.Resolvent.wAbsTrunc_nonneg P T v k τ
  have hGmeas : Measurable (Volterra.Resolvent.wAbsTrunc P T v k) :=
    Volterra.Resolvent.measurable_wAbsTrunc P T hvmeas
  -- Step 1: pass from the Bochner majorant to the lower integral
  have hstep1 : ENNReal.ofReal (Volterra.Resolvent.wAbs P u k t)
      ≤ ∫⁻ τ in Set.Ioc (0 : ℝ) t,
          ENNReal.ofReal (m τ) * ENNReal.ofReal (Volterra.Resolvent.wAbsTrunc P T v k τ) := by
    refine le_trans (ENNReal.ofReal_le_ofReal hmaj) ?_
    by_cases hint : IntegrableOn
        (fun τ => m τ * Volterra.Resolvent.wAbsTrunc P T v k τ) (Set.Ioc (0 : ℝ) t) volume
    · rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun τ => mul_nonneg (hmnn τ) (hGnn τ))]
      exact le_of_eq (lintegral_congr fun τ => ENNReal.ofReal_mul (hmnn τ))
    · rw [integral_undef hint]
      simp
  -- Step 2: Cauchy-Schwarz
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq
    (volume.restrict (Set.Ioc (0 : ℝ) t)) hconj
    (f := fun τ => ENNReal.ofReal (m τ))
    (g := fun τ => ENNReal.ofReal (Volterra.Resolvent.wAbsTrunc P T v k τ))
    hmmeas.ennreal_ofReal.aemeasurable hGmeas.ennreal_ofReal.aemeasurable
  simp only [Pi.mul_apply] at hholder
  -- Step 3: the two factors
  have hsqm : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 := FieldTrace.enn_rpow_two
  have hXY : ∀ X : ℝ≥0∞, (X ^ (1 / (2 : ℝ))) ^ 2 = X := by
    intro X
    rw [← hsqm, ← ENNReal.rpow_mul]
    norm_num
  have hGle : ∀ τ : ℝ, Volterra.Resolvent.wAbsTrunc P T v k τ ≤ Volterra.Resolvent.wAbs P v k τ :=
    Set.indicator_le_self' (fun a _ => Volterra.Resolvent.wAbs_nonneg P v k a)
  have hYle : (∫⁻ τ in Set.Ioc (0 : ℝ) t,
        ENNReal.ofReal (Volterra.Resolvent.wAbsTrunc P T v k τ) ^ (2 : ℝ))
      ≤ Volterra.Resolvent.NbSqMode P T v k := by
    rw [Volterra.Resolvent.NbSqMode_eq_lintegral_sq]
    calc (∫⁻ τ in Set.Ioc (0 : ℝ) t,
            ENNReal.ofReal (Volterra.Resolvent.wAbsTrunc P T v k τ) ^ (2 : ℝ))
        ≤ ∫⁻ τ in Set.Ioc (0 : ℝ) t,
            ENNReal.ofReal (Volterra.Resolvent.wAbs P v k τ ^ 2) := by
          refine lintegral_mono fun τ => ?_
          rw [hsqm, ← ENNReal.ofReal_pow (hGnn τ)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hGnn τ) (hGle τ) 2)
      _ ≤ ∫⁻ τ in Set.Ioc (0 : ℝ) T,
            ENNReal.ofReal (Volterra.Resolvent.wAbs P v k τ ^ 2) :=
          lintegral_mono_set (Set.Ioc_subset_Ioc_right ht.2)
  have hXle : (∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (m τ) ^ (2 : ℝ))
      ≤ ENNReal.ofReal M₂ := by
    simpa only [hsqm] using hm2
  -- Step 4: square the Cauchy-Schwarz inequality
  calc ENNReal.ofReal (Volterra.Resolvent.wAbs P u k t) ^ 2
      ≤ ((∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (m τ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          * (∫⁻ τ in Set.Ioc (0 : ℝ) t,
              ENNReal.ofReal (Volterra.Resolvent.wAbsTrunc P T v k τ) ^ (2 : ℝ))
            ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left' (le_trans hstep1 hholder) 2
    _ = (∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (m τ) ^ (2 : ℝ))
          * ∫⁻ τ in Set.Ioc (0 : ℝ) t,
              ENNReal.ofReal (Volterra.Resolvent.wAbsTrunc P T v k τ) ^ (2 : ℝ) := by
        rw [mul_pow, hXY, hXY]
    _ ≤ ENNReal.ofReal M₂ * Volterra.Resolvent.NbSqMode P T v k := mul_le_mul' hXle hYle

/-- **`eq:P10-C0`'s kernel, in `L²`.** `K^pt_bg = 4C₀²/γ` bounds `‖m_k‖²_{L²(0,∞)}` for every
nonzero mode, the `|k|^{-3}` the exact mass carries being spent on `|k| ≥ 1`. This is the
pointwise counterpart of `Volterra.Resolvent.Cres = 8C₀/γ`, which is the same kernel's `L¹`
mass. -/
def KbgPt (P : LDParameters d) (C_R gamma : ℝ) : ℝ :=
  4 * Volterra.Resolvent.C0 P C_R gamma ^ 2 / gamma

theorem KbgPt_nonneg (P : LDParameters d) {C_R gamma : ℝ} (hg : 0 < gamma) :
    0 ≤ KbgPt P C_R gamma := by
  rw [KbgPt]
  exact div_nonneg (by positivity) hg.le

/-- The majorizing kernel's `L²` mass on the causal window, uniformly in the nonzero mode:

    ∫_{(0,t]} m_k(t−τ)² dτ ≤ 4C₀²/(γ|k|³) ≤ K^pt_bg .

Closed form: `m_k(u)² = (C₀/|k|)²e^{-(γ/4)|k|u}`, whose primitive is elementary. -/
theorem lintegral_ofReal_resKernelMaj_sq_le (P : LDParameters d) {C_R gamma : ℝ}
    (hCR : 0 ≤ C_R) (hg : 0 < gamma) {k : LatticeVec d} (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ τ in Set.Ioc (0 : ℝ) t,
        ENNReal.ofReal (Volterra.Resolvent.resKernelMaj P C_R gamma k (t - τ)) ^ 2)
      ≤ ENNReal.ofReal (KbgPt P C_R gamma) := by
  classical
  have hk1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hkpos : (0 : ℝ) < latticeNorm k := by linarith
  have hC00 : (0 : ℝ) ≤ Volterra.Resolvent.C0 P C_R gamma := Volterra.Resolvent.C0_nonneg P hCR
  set c : ℝ := Volterra.Resolvent.C0 P C_R gamma * (latticeNorm k)⁻¹ with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set a : ℝ := gamma / 4 * latticeNorm k with ha
  have hapos : (0 : ℝ) < a := by rw [ha]; positivity
  -- the squared kernel, in closed form
  have hsq : ∀ τ : ℝ,
      Volterra.Resolvent.resKernelMaj P C_R gamma k (t - τ) ^ 2
        = c ^ 2 * Real.exp (-(a * (t - τ))) := by
    intro τ
    have hexp : Real.exp (-(gamma / 8 * latticeNorm k * (t - τ))) ^ 2
        = Real.exp (-(a * (t - τ))) := by
      rw [sq, ← Real.exp_add]
      congr 1
      rw [ha]; ring
    rw [Volterra.Resolvent.resKernelMaj_def, ← hc, mul_pow, hexp]
  -- the elementary integral
  have hcont : Continuous fun τ : ℝ => c ^ 2 * Real.exp (-(a * (t - τ))) := by fun_prop
  have hInt : IntegrableOn (fun τ : ℝ => c ^ 2 * Real.exp (-(a * (t - τ))))
      (Set.Ioc (0 : ℝ) t) volume := hcont.integrableOn_Ioc
  have hval : (∫ τ in Set.Ioc (0 : ℝ) t, c ^ 2 * Real.exp (-(a * (t - τ))))
      = c ^ 2 / a * (1 - Real.exp (-(a * t))) := by
    rw [← intervalIntegral.integral_of_le ht]
    have hder : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ => c ^ 2 / a * Real.exp (-(a * (t - x))))
          (c ^ 2 * Real.exp (-(a * (t - s)))) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ => t - x) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
      have h2 : HasDerivAt (fun x : ℝ => -(a * (t - x))) a s := by
        simpa using (h1.const_mul a).fun_neg
      have h3 : HasDerivAt (fun x : ℝ => Real.exp (-(a * (t - x))))
          (Real.exp (-(a * (t - s))) * a) s := h2.exp
      have h4 := h3.const_mul (c ^ 2 / a)
      have hrw : c ^ 2 / a * (Real.exp (-(a * (t - s))) * a)
          = c ^ 2 * Real.exp (-(a * (t - s))) := by
        field_simp
      rwa [hrw] at h4
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont.intervalIntegrable _ _)]
    have h0 : -(a * (t - t)) = 0 := by ring
    rw [h0, Real.exp_zero]
    have h1 : -(a * (t - 0)) = -(a * t) := by ring
    rw [h1]
    ring
  -- the bound on the value
  have hiv0 : (0 : ℝ) ≤ (latticeNorm k)⁻¹ := by positivity
  have hiv1 : (latticeNorm k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hle : c ^ 2 / a ≤ KbgPt P C_R gamma := by
    have hiv2 : (latticeNorm k)⁻¹ ^ 2 ≤ 1 := by nlinarith [hiv0, hiv1]
    have hC2 : (0 : ℝ) ≤ Volterra.Resolvent.C0 P C_R gamma ^ 2 := sq_nonneg _
    rw [KbgPt, hc, ha, div_le_div_iff₀ (by positivity) hg]
    nlinarith [mul_nonneg (mul_nonneg hC2 hg.le)
      (by linarith : (0 : ℝ) ≤ latticeNorm k - (latticeNorm k)⁻¹ ^ 2)]
  have hexp1 : Real.exp (-(a * t)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    nlinarith [hapos.le, ht]
  have hexp0 : (0 : ℝ) < Real.exp (-(a * t)) := Real.exp_pos _
  have hca : (0 : ℝ) ≤ c ^ 2 / a := by positivity
  have hfinal : c ^ 2 / a * (1 - Real.exp (-(a * t))) ≤ KbgPt P C_R gamma := by
    nlinarith [hca, hle, hexp1, hexp0]
  calc (∫⁻ τ in Set.Ioc (0 : ℝ) t,
        ENNReal.ofReal (Volterra.Resolvent.resKernelMaj P C_R gamma k (t - τ)) ^ 2)
      = ∫⁻ τ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (c ^ 2 * Real.exp (-(a * (t - τ)))) := by
        refine lintegral_congr fun τ => ?_
        rw [← ENNReal.ofReal_pow (Volterra.Resolvent.resKernelMaj_nonneg P hCR k _), hsq τ]
    _ = ENNReal.ofReal (∫ τ in Set.Ioc (0 : ℝ) t, c ^ 2 * Real.exp (-(a * (t - τ)))) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt
          (Filter.Eventually.of_forall fun τ => by positivity)).symm
    _ = ENNReal.ofReal (c ^ 2 / a * (1 - Real.exp (-(a * t)))) := by rw [hval]
    _ ≤ ENNReal.ofReal (KbgPt P C_R gamma) := ENNReal.ofReal_le_ofReal hfinal

/-- **Item 3 — the linear/background term, pointwise in time** (BMM `ineq:rhoPtBackground`,
lines 1822-1831).

    ∑_{k≠0}(⟨t⟩^b𝒜(t;k,kt)‖(R∗H)(t,k)‖)² ≤ K^pt_bg·N_b[H](T)² ,   `t ∈ (0,T]`.

`R∗H` is the resolvent form of BMM's homogeneous-background Duhamel term
`∫₀ᵗ ρ̂_k(τ)|k|²Ŵ(k)(t−τ)f̂⁰(k(t−τ))dτ` (`Volterra.Resolvent.volterra_solve` performs the
conversion), and the proof is BMM's own: `lem:P10-kernel-major` turns the weighted operator into
a causal convolution against a kernel of `t−τ` alone
(`Volterra.Resolvent.wAbsTrunc_resConv_le`), then Cauchy-Schwarz in `τ` against the `L²`-in-time
bound. **No `⟨t⟩` loss** — this is the term BMM controls by `K₃ε²` flat. -/
theorem rhoPtSq_resConv_le (P : LDParameters d) {C_R gamma : ℝ} (hg : 0 < gamma)
    {Res : ℝ → LatticeVec d → ℂ} (hRd : Volterra.Resolvent.ResDecay Res C_R gamma)
    {T : ℝ} {H : ℝ → LatticeVec d → ℂ}
    (hHmeas : ∀ k : LatticeVec d, Measurable fun s => H s k)
    (hHfin : ∀ k : LatticeVec d, k ≠ 0 → Volterra.Resolvent.NbSqMode P T H k ≠ (⊤ : ℝ≥0∞))
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) :
    rhoPtSq P (Volterra.Resolvent.resConv Res H) t
      ≤ ENNReal.ofReal (KbgPt P C_R gamma) * Volterra.Resolvent.Nb P T H ^ 2 := by
  classical
  have hmode : ∀ k : {k : LatticeVec d // k ≠ 0},
      ENNReal.ofReal (Volterra.Resolvent.wAbs P (Volterra.Resolvent.resConv Res H) k.1 t ^ 2)
        ≤ ENNReal.ofReal (KbgPt P C_R gamma) * Volterra.Resolvent.NbSqMode P T H k.1 := by
    intro k
    have hCR : (0 : ℝ) ≤ C_R := hRd.const_nonneg k.2
    -- `lem:P10-kernel-major`: the weighted resolvent output is a causal convolution
    have hmaj : Volterra.Resolvent.wAbs P (Volterra.Resolvent.resConv Res H) k.1 t
        ≤ ∫ τ in Set.Ioc (0 : ℝ) t,
            Volterra.Resolvent.resKernelMaj P C_R gamma k.1 (t - τ)
              * Volterra.Resolvent.wAbsTrunc P T H k.1 τ := by
      have h := Volterra.Resolvent.wAbsTrunc_resConv_le P hg hRd k.2 (hHmeas k.1)
        (hHfin k.1 k.2) t
      rw [Volterra.Resolvent.wAbsTrunc_apply ht, Volterra.Resolvent.resMaj_def] at h
      exact h
    have hmmeas : Measurable fun τ : ℝ =>
        Volterra.Resolvent.resKernelMaj P C_R gamma k.1 (t - τ) :=
      ((Volterra.Resolvent.continuous_resKernelMaj P C_R gamma k.1).comp
        (continuous_const.sub continuous_id)).measurable
    have hstep := ofReal_wAbs_sq_le_of_causal_major P ht
      (u := Volterra.Resolvent.resConv Res H) (v := H) (k := k.1)
      (m := fun τ => Volterra.Resolvent.resKernelMaj P C_R gamma k.1 (t - τ))
      hmmeas (fun τ => Volterra.Resolvent.resKernelMaj_nonneg P hCR k.1 _) (hHmeas k.1) hmaj
      (lintegral_ofReal_resKernelMaj_sq_le P hCR hg k.2 ht.1.le)
    rwa [ENNReal.ofReal_pow (Volterra.Resolvent.wAbs_nonneg _ _ _ _)]
  calc rhoPtSq P (Volterra.Resolvent.resConv Res H) t
      ≤ ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (KbgPt P C_R gamma) * Volterra.Resolvent.NbSqMode P T H k.1 :=
        ENNReal.tsum_le_tsum hmode
    _ = ENNReal.ofReal (KbgPt P C_R gamma)
          * ∑' k : {k : LatticeVec d // k ≠ 0}, Volterra.Resolvent.NbSqMode P T H k.1 :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (KbgPt P C_R gamma) * Volterra.Resolvent.Nb P T H ^ 2 := by
        rw [Nb_sq_eq_tsum]

end

end Limit

end LandauDamping
