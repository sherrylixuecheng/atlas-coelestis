import LandauDamping.Volterra.Resolvent.CausalAlgebra
import LandauDamping.Volterra.Resolvent.Functional
import LandauDamping.Volterra.Resolvent.Transfer

/-!
# The weighted resolvent bound `thm:P10-resolvent-bound` (P10 Layer C.1)

`eq:P10-Cres`, `thm:P10-resolvent-bound`(i) and (ii).

* `resConv Res H t k = ∫_0^t R(t−τ,k)·H(τ,k) dτ` — the per-mode resolvent operator;
* `resKernelMaj P C_R γ k u = C₀·|k|^{-1}·e^{-(γ/8)|k|u}` — the **pure convolution kernel** of
  `eq:P10-major`, a function of the time separation alone, which is what `lem:P10-kernel-major`
  buys;
* `Cres P C_R γ = 8·C₀/γ` (`eq:P10-Cres`) — an upper bound for the kernel's `L¹(0,∞)` mass
  `8C₀/(γ|k|²)`, uniformly in `k ≠ 0` because `|k| ≥ 1`;
* `Nb_resConv_le` — (ii): `N_b[R∗H] ≤ C_res·N_b[H]`;
* `integrableOn_resolvent_mul` — (i): the inner integral converges absolutely.

## Route: Young, not Schur (`rem:P10-young` / `it:schur-vs-young`, blueprint finding F-Schur)

The transported kernel is majorized by a genuine convolution kernel, so the estimate is
**`Volterra.volterra_absorption_Lp` at `p = 2`** — the base's Young layer, already load-bearing
(`_formalization/deferrals.yaml#PROM-young`) — applied per mode, and not a Schur test. Two
consequences worth recording:

* no new abstract lemma is introduced, and no joint `(t,τ,k,ℓ)` measurability hypothesis is
  needed (a two-variable Schur kernel would need one);
* the `k`-sum is *not* an `ℓ²` Minkowski step but `Nb_le_of_mode_le`, because `C_res` is `k`-free.

The repository does carry a Schur test (`LandauDamping/Base/SchurTest.lean`, `schur_test_l2`), but
it is stated for a **two-mode** kernel `K(t,τ,k,ℓ)` on `Ici 0` against the product measure
`mu_t ⊗ count`; instantiating it here would require encoding the diagonal `δ_{kℓ}` and its joint
measurability, which is strictly more work than the Young route for the same constant.

## Where the hypotheses are spent, and where they are not

`Nb_resConv_le` needs **no measurability of `Res`** and **no positivity of `T`**: the majorization
is pointwise, `eLpNorm` is monotone in a pointwise dominating function without any measurability,
and `∫⁻` of a non-measurable integrand is a supremum over measurable minorants, hence still
dominated. Both hypotheses are retained from the source's statement and marked unused, as
`Solve.lean` does for its `_hT`.

It also needs **no integrability hypothesis on `H`** — finiteness of `N_b[H]` is what makes the
inner integral converge, and that implication is `integrableOn_resolvent_mul`, stated separately
(`it:ennreal`, `run_acceleration.md` §3.4).
-/

open MeasureTheory CylinderFourier PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra.Resolvent

open LandauDamping GevreyScalarInequalities

variable {d : ℕ}

/-! ## The resolvent operator and its majorizing convolution kernel -/

/-- **The per-mode resolvent operator** `(R∗H)(t,k) = ∫_0^t R(t−τ,k)·H(τ,k) dτ` of
`eq:P10-C-solve`. Regime: every real `t` (for `t ≤ 0` the domain is empty and the value is `0`). -/
noncomputable def resConv (Res H : ℝ → LatticeVec d → ℂ) : ℝ → LatticeVec d → ℂ :=
  fun t k => ∫ τ in Set.Ioc (0 : ℝ) t, Res (t - τ) k * H τ k

theorem resConv_def (Res H : ℝ → LatticeVec d → ℂ) (t : ℝ) (k : LatticeVec d) :
    resConv Res H t k = ∫ τ in Set.Ioc (0 : ℝ) t, Res (t - τ) k * H τ k := rfl

/-- The per-mode resolvent operator is the scalar causal convolution of `CausalAlgebra.lean`
applied to the two mode slices. This is the bridge `prop:P10-volterra` crosses to reach
`lem:P10-resolvent-solve`. -/
theorem resConv_eq_causalConv (Res H : ℝ → LatticeVec d → ℂ) (t : ℝ) (k : LatticeVec d) :
    resConv Res H t k = causalConv (fun s => Res s k) (fun s => H s k) t := rfl

/-- **The majorizing kernel of `eq:P10-major`**, `m_k(u) = C₀·|k|^{-1}·e^{-(γ/8)|k|u}`: a
function of the time separation `u = t − τ` alone, which is exactly what makes the weighted
resolvent operator an unweighted causal convolution. -/
noncomputable def resKernelMaj (P : LDParameters d) (C_R gamma : ℝ) (k : LatticeVec d)
    (u : ℝ) : ℝ :=
  C0 P C_R gamma * (latticeNorm k)⁻¹ * Real.exp (-(gamma / 8 * latticeNorm k * u))

theorem resKernelMaj_def (P : LDParameters d) (C_R gamma : ℝ) (k : LatticeVec d) (u : ℝ) :
    resKernelMaj P C_R gamma k u
      = C0 P C_R gamma * (latticeNorm k)⁻¹
        * Real.exp (-(gamma / 8 * latticeNorm k * u)) := rfl

theorem resKernelMaj_nonneg (P : LDParameters d) {C_R gamma : ℝ} (hCR : 0 ≤ C_R)
    (k : LatticeVec d) (u : ℝ) : 0 ≤ resKernelMaj P C_R gamma k u :=
  mul_nonneg (mul_nonneg (C0_nonneg P hCR) (inv_nonneg.mpr (latticeNorm_nonneg k)))
    (Real.exp_pos _).le

theorem continuous_resKernelMaj (P : LDParameters d) (C_R gamma : ℝ) (k : LatticeVec d) :
    Continuous (resKernelMaj P C_R gamma k) := by
  unfold resKernelMaj
  fun_prop

/-- **`eq:P10-Cres`.** `C_res = 8·C₀/γ`, an upper bound for the `L¹(0,∞)` mass of `m_k`,
uniformly in `k ≠ 0`. Depends only on `(C_R, γ, s, σ, b, λ(0))` — in particular **not on `T`**,
which is what `rem:P10-Tfree` requires of it (a `T`-dependent constant is worthless to P01's
continuity argument in `T`). -/
noncomputable def Cres (P : LDParameters d) (C_R gamma : ℝ) : ℝ :=
  8 * C0 P C_R gamma / gamma

theorem Cres_def (P : LDParameters d) (C_R gamma : ℝ) :
    Cres P C_R gamma = 8 * C0 P C_R gamma / gamma := rfl

theorem Cres_nonneg (P : LDParameters d) {C_R gamma : ℝ} (hCR : 0 ≤ C_R) (hg : 0 < gamma) :
    0 ≤ Cres P C_R gamma := by
  have hC0 : (0 : ℝ) ≤ C0 P C_R gamma := C0_nonneg P hCR
  rw [Cres_def]
  positivity

/-! ## The `L¹` mass of the majorizing kernel -/

theorem integrableOn_resKernelMaj (P : LDParameters d) {C_R gamma : ℝ} (hg : 0 < gamma)
    {k : LatticeVec d} (hk : k ≠ 0) :
    IntegrableOn (resKernelMaj P C_R gamma k) (Set.Ioi 0) := by
  have hκ1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hκpos : (0 : ℝ) < latticeNorm k := by linarith
  have hr : (0 : ℝ) < gamma / 8 * latticeNorm k := mul_pos (by linarith) hκpos
  have hbase : IntegrableOn (fun u : ℝ => Real.exp (-(gamma / 8 * latticeNorm k * u)))
      (Set.Ioi 0) := by
    have h := exp_neg_integrableOn_Ioi (0 : ℝ) hr
    simpa [neg_mul] using h
  exact hbase.const_mul (C0 P C_R gamma * (latticeNorm k)⁻¹)

/-- **The closed-form kernel mass** `‖m_k‖_{L¹(0,∞)} = 8C₀/(γ|k|²)` (sympy-checked; the packet's
probe Y2). The `|k|^{-2}` is what makes the `k`-uniform constant `C_res = 8C₀/γ` legitimate on the
punctured lattice, and it is **false** on `ℝ^d` (`rem:P10-Rd`). -/
theorem integral_resKernelMaj (P : LDParameters d) {C_R gamma : ℝ} (hg : 0 < gamma)
    {k : LatticeVec d} (hk : k ≠ 0) :
    (∫ u in Set.Ioi (0 : ℝ), resKernelMaj P C_R gamma k u)
      = 8 * C0 P C_R gamma / (gamma * latticeNorm k ^ 2) := by
  have hκ1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hκpos : (0 : ℝ) < latticeNorm k := by linarith
  have hr : (0 : ℝ) < gamma / 8 * latticeNorm k := mul_pos (by linarith) hκpos
  have hexp : (∫ u in Set.Ioi (0 : ℝ),
      Real.exp (-(gamma / 8 * latticeNorm k * u))) = (gamma / 8 * latticeNorm k)⁻¹ := by
    have h := integral_comp_mul_left_Ioi (fun y : ℝ => Real.exp (-y)) 0 hr
    rw [mul_zero] at h
    rw [h, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one]
  calc (∫ u in Set.Ioi (0 : ℝ), resKernelMaj P C_R gamma k u)
      = C0 P C_R gamma * (latticeNorm k)⁻¹
          * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(gamma / 8 * latticeNorm k * u)) :=
        integral_const_mul _ _
    _ = C0 P C_R gamma * (latticeNorm k)⁻¹ * (gamma / 8 * latticeNorm k)⁻¹ := by rw [hexp]
    _ = 8 * C0 P C_R gamma / (gamma * latticeNorm k ^ 2) := by
        field_simp

/-- The kernel mass is at most `C_res`, **uniformly in the nonzero mode**: `|k| ≥ 1`
(`lem:P10-lattice`) turns `8C₀/(γ|k|²)` into `8C₀/γ`. -/
theorem eLpNorm_resKernelMaj_le (P : LDParameters d) {C_R gamma : ℝ} (hCR : 0 ≤ C_R)
    (hg : 0 < gamma) {k : LatticeVec d} (hk : k ≠ 0) :
    eLpNorm (resKernelMaj P C_R gamma k) 1 (volume.restrict (Set.Ioi 0))
      ≤ ENNReal.ofReal (Cres P C_R gamma) := by
  have hκ1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hC0 : (0 : ℝ) ≤ C0 P C_R gamma := C0_nonneg P hCR
  have hint := integrableOn_resKernelMaj P (C_R := C_R) hg hk
  have hnorm : eLpNorm (resKernelMaj P C_R gamma k) 1 (volume.restrict (Set.Ioi 0))
      = ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), resKernelMaj P C_R gamma k u) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact Real.norm_of_nonneg (resKernelMaj_nonneg P hCR k u)
  rw [hnorm, integral_resKernelMaj P hg hk]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Cres_def]
  refine div_le_div_of_nonneg_left (by linarith) hg ?_
  have hsq : (1 : ℝ) ≤ latticeNorm k ^ 2 := by nlinarith
  nlinarith [hsq, hg.le]

/-- **The majorizing causal convolution** `(m_k ∗ G)(t) = ∫_0^t m_k(t−τ)·G(τ) dτ`. It is written
out as a named function because `cor:P10-reduction` needs an `AEStronglyMeasurable` majorant for
`R∗H` — measurability of `R∗H` itself is never established and is never needed. -/
noncomputable def resMaj (P : LDParameters d) (C_R gamma : ℝ) (k : LatticeVec d) (G : ℝ → ℝ) :
    ℝ → ℝ :=
  fun t => ∫ τ in Set.Ioc (0 : ℝ) t, resKernelMaj P C_R gamma k (t - τ) * G τ

theorem resMaj_def (P : LDParameters d) (C_R gamma : ℝ) (k : LatticeVec d) (G : ℝ → ℝ) (t : ℝ) :
    resMaj P C_R gamma k G t
      = ∫ τ in Set.Ioc (0 : ℝ) t, resKernelMaj P C_R gamma k (t - τ) * G τ := rfl

theorem resMaj_nonneg (P : LDParameters d) {C_R gamma : ℝ} (hCR : 0 ≤ C_R) (k : LatticeVec d)
    {G : ℝ → ℝ} (hG : ∀ x, 0 ≤ G x) (t : ℝ) : 0 ≤ resMaj P C_R gamma k G t :=
  integral_nonneg_of_ae (Filter.Eventually.of_forall fun τ =>
    mul_nonneg (resKernelMaj_nonneg P hCR k _) (hG τ))

/-- The majorant lies in `L²((0,∞))` whenever the datum does — `Volterra.volterra_absorption_Lp`
at `p = 2`, membership half. -/
theorem memLp_resMaj (P : LDParameters d) {C_R gamma : ℝ} (hg : 0 < gamma) {k : LatticeVec d}
    (hk : k ≠ 0) {G : ℝ → ℝ} (hG : MemLp G 2 (volume.restrict (Set.Ioi 0))) :
    MemLp (resMaj P C_R gamma k G) 2 (volume.restrict (Set.Ioi 0)) :=
  (Volterra.volterra_absorption_Lp (p := 2) (by norm_num)
    (memLp_one_iff_integrable.mpr (integrableOn_resKernelMaj P hg hk)) hG).1

/-- **Young absorption at the majorizing kernel** — `‖m_k ∗ G‖_{L²(0,∞)} ≤ C_res·‖G‖_{L²(0,∞)}`,
the bound half of `Volterra.volterra_absorption_Lp` at `p = 2` composed with the uniform kernel
mass. -/
theorem eLpNorm_resMaj_le (P : LDParameters d) {C_R gamma : ℝ} (hCR : 0 ≤ C_R) (hg : 0 < gamma)
    {k : LatticeVec d} (hk : k ≠ 0) {G : ℝ → ℝ}
    (hG : MemLp G 2 (volume.restrict (Set.Ioi 0))) :
    eLpNorm (resMaj P C_R gamma k G) 2 (volume.restrict (Set.Ioi 0))
      ≤ ENNReal.ofReal (Cres P C_R gamma) * eLpNorm G 2 (volume.restrict (Set.Ioi 0)) :=
  le_trans
    (Volterra.volterra_absorption_Lp (p := 2) (by norm_num)
      (memLp_one_iff_integrable.mpr (integrableOn_resKernelMaj P hg hk)) hG).2
    (mul_le_mul' (eLpNorm_resKernelMaj_le P hCR hg hk) le_rfl)

/-! ## A uniform bound on the resolvent over a bounded time interval -/

/-- `ass:P10-resolvent`(i) gives a **`T`-uniform sup bound** on each mode slice of the resolvent
over `[0,T]`, with no sign hypothesis on `γ`: the exponential is bounded by `e^{|γ||k|T}` there.
This is what makes `R(·,k) ∈ L^∞(0,T) ⊆ L¹(0,T)`, the only property of `R` that
`prop:P10-volterra` uses. -/
theorem norm_resolvent_le {Res : ℝ → LatticeVec d → ℂ} {C_R gamma : ℝ}
    (hRd : ResDecay Res C_R gamma) {k : LatticeVec d} (hk : k ≠ 0) {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖Res t k‖ ≤ C_R * (latticeNorm k)⁻¹ * Real.exp (|gamma| * latticeNorm k * T) := by
  have hCR : (0 : ℝ) ≤ C_R := hRd.const_nonneg hk
  have hκ1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hκpos : (0 : ℝ) < latticeNorm k := by linarith
  have hexp : Real.exp (-(gamma * latticeNorm k * t))
      ≤ Real.exp (|gamma| * latticeNorm k * T) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : -gamma ≤ |gamma| := neg_le_abs gamma
    have h2 : (0 : ℝ) ≤ |gamma| := abs_nonneg gamma
    have hx : (0 : ℝ) ≤ latticeNorm k * t := mul_nonneg hκpos.le ht0
    have hxT : latticeNorm k * t ≤ latticeNorm k * T := mul_le_mul_of_nonneg_left htT hκpos.le
    have step1 : -(gamma * latticeNorm k * t) ≤ |gamma| * (latticeNorm k * t) := by
      nlinarith [h1, hx]
    have step2 : |gamma| * (latticeNorm k * t) ≤ |gamma| * (latticeNorm k * T) :=
      mul_le_mul_of_nonneg_left hxT h2
    have hassoc : |gamma| * (latticeNorm k * T) = |gamma| * latticeNorm k * T := by ring
    linarith [step1, step2, hassoc]
  exact le_trans (hRd k hk t ht0)
    (mul_le_mul_of_nonneg_left hexp (mul_nonneg hCR (inv_nonneg.mpr hκpos.le)))

/-! ## The pointwise majorization -/

/-- **The pointwise heart of `thm:P10-resolvent-bound`(ii).** For every real `t`, the truncated
weighted modulus of the resolvent output is dominated by the causal convolution of the pure
kernel `m_k` against the truncated weighted modulus of the datum:

`⟨t⟩^b𝒜(t)·|(R∗H)(t,k)| ≤ ∫_0^t m_k(t−τ)·(⟨τ⟩^b𝒜(τ)|H(τ,k)|) dτ`  on `(0,T]`, and `0 ≤ RHS`
off it.

Three steps: `‖∫‖ ≤ ∫‖·‖`, the weight is pulled inside as the ratio
`𝓜(t,τ,k) = transportedKernel`, and `lem:P10-kernel-major` replaces `𝓜` by `m_k(t−τ)`. The
monotonicity step is `integral_mono_of_nonneg`, which needs the **majorant** integrable — supplied
by `L²(0,T) ⊆ L¹(0,t)` for the datum against a bounded kernel. -/
theorem wAbsTrunc_resConv_le (P : LDParameters d) {T : ℝ} {Res : ℝ → LatticeVec d → ℂ}
    {C_R gamma : ℝ} (hg : 0 < gamma) (hRd : ResDecay Res C_R gamma)
    {H : ℝ → LatticeVec d → ℂ} {k : LatticeVec d} (hk : k ≠ 0)
    (hHmeas : Measurable fun t => H t k) (hfin : NbSqMode P T H k ≠ ∞) (t : ℝ) :
    wAbsTrunc P T (resConv Res H) k t ≤ resMaj P C_R gamma k (wAbsTrunc P T H k) t := by
  rw [resMaj_def]
  have hCR : (0 : ℝ) ≤ C_R := hRd.const_nonneg hk
  have hnn : ∀ τ : ℝ, 0 ≤ resKernelMaj P C_R gamma k (t - τ) * wAbsTrunc P T H k τ := fun τ =>
    mul_nonneg (resKernelMaj_nonneg P hCR k _) (wAbsTrunc_nonneg P T H k τ)
  have hRHS0 : (0 : ℝ) ≤ ∫ τ in Set.Ioc (0 : ℝ) t,
      resKernelMaj P C_R gamma k (t - τ) * wAbsTrunc P T H k τ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall hnn)
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) T
  swap
  · rw [wAbsTrunc, Set.indicator_of_notMem ht]
    exact hRHS0
  rw [wAbsTrunc_apply ht]
  obtain ⟨ht0, htT⟩ := ht
  -- the majorant is integrable on `(0,t]`: `L²(0,T) ⊆ L¹(0,t]` times a bounded kernel
  haveI hfinm : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hW1 : IntegrableOn (wAbsTrunc P T H k) (Set.Ioc 0 t) := by
    have h2 : MemLp (wAbsTrunc P T H k) 2 (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
      have h := (memLp_wAbsTrunc P hHmeas hfin).restrict (Set.Ioc (0 : ℝ) t)
      rwa [Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self] at h
    exact h2.integrable (by norm_num)
  have hbdd : ∀ τ ∈ Set.Ioc (0 : ℝ) t,
      ‖resKernelMaj P C_R gamma k (t - τ)‖ ≤ C0 P C_R gamma * (latticeNorm k)⁻¹ := by
    intro τ hτ
    have hu0 : (0 : ℝ) ≤ t - τ := by linarith [hτ.2]
    have hexp : Real.exp (-(gamma / 8 * latticeNorm k * (t - τ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ gamma / 8 * latticeNorm k * (t - τ) := by
        have := latticeNorm_nonneg k
        positivity
      linarith
    rw [Real.norm_of_nonneg (resKernelMaj_nonneg P hCR k _), resKernelMaj_def]
    have hpre : (0 : ℝ) ≤ C0 P C_R gamma * (latticeNorm k)⁻¹ :=
      mul_nonneg (C0_nonneg P hCR) (inv_nonneg.mpr (latticeNorm_nonneg k))
    nlinarith [hpre, hexp]
  have hint : IntegrableOn
      (fun τ => resKernelMaj P C_R gamma k (t - τ) * wAbsTrunc P T H k τ) (Set.Ioc 0 t) := by
    refine hW1.bdd_mul (c := C0 P C_R gamma * (latticeNorm k)⁻¹)
      (((continuous_resKernelMaj P C_R gamma k).comp
        (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ using hbdd τ hτ
  -- the three steps
  have hW : (0 : ℝ) ≤ jbr t ^ P.b * streamSymbolA P t k :=
    (jbr_rpow_mul_streamSymbolA_pos P t k).le
  calc wAbs P (resConv Res H) k t
      = jbr t ^ P.b * streamSymbolA P t k
          * ‖∫ τ in Set.Ioc (0 : ℝ) t, Res (t - τ) k * H τ k‖ := rfl
    _ ≤ jbr t ^ P.b * streamSymbolA P t k
          * ∫ τ in Set.Ioc (0 : ℝ) t, ‖Res (t - τ) k * H τ k‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hW
    _ = ∫ τ in Set.Ioc (0 : ℝ) t,
          jbr t ^ P.b * streamSymbolA P t k * ‖Res (t - τ) k * H τ k‖ :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ τ in Set.Ioc (0 : ℝ) t,
          resKernelMaj P C_R gamma k (t - τ) * wAbsTrunc P T H k τ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun τ => ?_) hint ?_
        · exact mul_nonneg hW (norm_nonneg _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        obtain ⟨hτ0, hτt⟩ := hτ
        have hjne : (jbr τ ^ P.b) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (jbr_pos τ) _)
        have hAne : streamSymbolA P τ k ≠ 0 := ne_of_gt (streamSymbolA_pos P τ k)
        have hsub : wAbsTrunc P T H k τ = wAbs P H k τ :=
          wAbsTrunc_apply (Set.mem_Ioc.mpr ⟨hτ0, by linarith⟩) H k
        have hid : jbr t ^ P.b * streamSymbolA P t k * ‖Res (t - τ) k * H τ k‖
            = transportedKernel P Res t τ k * wAbs P H k τ := by
          rw [transportedKernel_def, wAbs_def, norm_mul]
          field_simp
        rw [hid, hsub]
        exact mul_le_mul_of_nonneg_right
          (transportedKernel_le P hg hRd hk hτ0.le hτt) (wAbs_nonneg P H k τ)

/-! ## `thm:P10-resolvent-bound`(ii) -/

/-- **`thm:P10-resolvent-bound`(ii), per mode.** `‖⟨·⟩^b𝒜(R∗H)(·,k)‖_{L²(0,T)} ≤ C_res·
‖⟨·⟩^b𝒜H(·,k)‖_{L²(0,T)}`, with `C_res` free of `k`, `T` and `H`. -/
theorem NbSqMode_resConv_le (P : LDParameters d) {T : ℝ} {Res : ℝ → LatticeVec d → ℂ}
    {C_R gamma : ℝ} (hg : 0 < gamma) (hRd : ResDecay Res C_R gamma)
    {H : ℝ → LatticeVec d → ℂ} {k : LatticeVec d} (hk : k ≠ 0)
    (hHmeas : Measurable fun t => H t k) (hfin : NbSqMode P T H k ≠ ∞) :
    NbSqMode P T (resConv Res H) k ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (Cres P C_R gamma) * NbSqMode P T H k ^ (1 / 2 : ℝ) := by
  have hCR : (0 : ℝ) ≤ C_R := hRd.const_nonneg hk
  have hmemG : MemLp (wAbsTrunc P T H k) 2 (volume.restrict (Set.Ioi 0)) :=
    memLp_wAbsTrunc P hHmeas hfin
  rw [← eLpNorm_wAbsTrunc P T H k hmemG.aestronglyMeasurable]
  have hmemM := memLp_resMaj (C_R := C_R) P hg hk hmemG
  calc NbSqMode P T (resConv Res H) k ^ (1 / 2 : ℝ)
      ≤ eLpNorm (resMaj P C_R gamma k (wAbsTrunc P T H k)) 2 (volume.restrict (Set.Ioi 0)) := by
        refine NbSqMode_rpow_le_of_ae_norm_le P T (resConv Res H) k
          hmemM.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg (wAbsTrunc_nonneg P T (resConv Res H) k t)]
        exact wAbsTrunc_resConv_le P hg hRd hk hHmeas hfin t
    _ ≤ ENNReal.ofReal (Cres P C_R gamma)
          * eLpNorm (wAbsTrunc P T H k) 2 (volume.restrict (Set.Ioi 0)) :=
        eLpNorm_resMaj_le P hCR hg hk hmemG

/-- **`thm:P10-resolvent-bound`(ii) / `eq:P10-thm-bound`.** `N_b[R∗H](T) ≤ C_res·N_b[H](T)` with
`C_res = 8C₀/γ` of `eq:P10-Cres`, **uniformly in `T`**.

Regime: `γ > 0`, `ass:P10-resolvent`(i) for `R`, `H` measurable in time at each mode, and
`N_b[H](T) < ∞`. No integrability hypothesis, no smallness, no continuity.

`_hT` and `_hRmeas` are **unused** and retained to document the source's hypotheses: the
majorization is pointwise and `∫⁻`/`eLpNorm` are monotone in a dominating function without any
measurability, so neither `T > 0` nor measurability of the resolvent is consumed. (Measurability
of `H` *is*, through `Volterra.volterra_absorption_Lp`'s `MemLp` hypothesis.) -/
theorem Nb_resConv_le (P : LDParameters d) {T : ℝ} (_hT : 0 < T) {Res : ℝ → LatticeVec d → ℂ}
    {C_R gamma : ℝ} (hg : 0 < gamma) (hRd : ResDecay Res C_R gamma)
    (_hRmeas : ∀ k : LatticeVec d, Measurable fun t => Res t k)
    {H : ℝ → LatticeVec d → ℂ} (hHmeas : ∀ k : LatticeVec d, Measurable fun t => H t k)
    (hH : Nb P T H ≠ ∞) :
    Nb P T (resConv Res H) ≤ ENNReal.ofReal (Cres P C_R gamma) * Nb P T H :=
  Nb_le_of_mode_le P fun k hk =>
    NbSqMode_resConv_le P hg hRd hk (hHmeas k) (NbSqMode_ne_top P hH hk)

/-! ## `thm:P10-resolvent-bound`(i) -/

/-- The datum is `L¹` on every causal slice: `‖H(τ,k)‖ ≤ ⟨τ⟩^b𝒜‖H(τ,k)‖` (`eq:P10-dominated`)
and the right side is `L²(0,T) ⊆ L¹(0,t]`. -/
theorem integrableOn_slice (P : LDParameters d) {T : ℝ} {H : ℝ → LatticeVec d → ℂ}
    {k : LatticeVec d} (hHmeas : Measurable fun t => H t k) (hfin : NbSqMode P T H k ≠ ∞)
    {t : ℝ} (htT : t ≤ T) : IntegrableOn (fun τ => H τ k) (Set.Ioc 0 t) := by
  haveI hfinm : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hW1 : IntegrableOn (wAbsTrunc P T H k) (Set.Ioc 0 t) := by
    have h2 : MemLp (wAbsTrunc P T H k) 2 (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
      have h := (memLp_wAbsTrunc P hHmeas hfin).restrict (Set.Ioc (0 : ℝ) t)
      rwa [Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self] at h
    exact h2.integrable (by norm_num)
  refine hW1.mono' hHmeas.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  rw [wAbsTrunc_apply (Set.mem_Ioc.mpr ⟨hτ.1, le_trans hτ.2 htT⟩)]
  exact norm_le_wAbs P H k τ

/-- **`thm:P10-resolvent-bound`(i) / `it:thm-int`.** Under the hypotheses of (ii) the inner
integral of `eq:P10-C-solve` converges **absolutely** for a.e. `t ∈ (0,T]`, at every nonzero
mode.

This is the `[0,∞) → L¹` seam (`it:ennreal`): no integrability hypothesis is carried by (ii),
because finiteness of `N_b[H]` *implies* this. `R(·,k)` is bounded on `[0,T]` by
`ass:P10-resolvent`(i) and `H(·,k) ∈ L²(0,T) ⊆ L¹(0,t]` by `eq:P10-dominated`, so the product is
`L¹`. It in fact holds at **every** `t ∈ (0,T]`, not merely a.e.; the source's a.e. form is kept.

Note the bound on `R` needs no sign hypothesis on `γ`: on the bounded interval
`e^{-γ|k|(t−τ)} ≤ e^{|γ||k|T}`. -/
theorem integrableOn_resolvent_mul (P : LDParameters d) {T : ℝ} (_hT : 0 < T)
    {Res : ℝ → LatticeVec d → ℂ} {C_R gamma : ℝ} (hRd : ResDecay Res C_R gamma)
    (hRmeas : ∀ k : LatticeVec d, Measurable fun t => Res t k)
    {H : ℝ → LatticeVec d → ℂ} (hHmeas : ∀ k : LatticeVec d, Measurable fun t => H t k)
    (hH : Nb P T H ≠ ∞) {k : LatticeVec d} (hk : k ≠ 0) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      IntegrableOn (fun τ => Res (t - τ) k * H τ k) (Set.Ioc 0 t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨ht0, htT⟩ := ht
  have hHint : IntegrableOn (fun τ => H τ k) (Set.Ioc 0 t) :=
    integrableOn_slice P (hHmeas k) (NbSqMode_ne_top P hH hk) htT
  refine hHint.bdd_mul
    (c := C_R * (latticeNorm k)⁻¹ * Real.exp (|gamma| * latticeNorm k * T))
    (((hRmeas k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  obtain ⟨hτ0, hτt⟩ := hτ
  exact norm_resolvent_le hRd hk (by linarith) (by linarith)

end Volterra.Resolvent
