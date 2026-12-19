/-
# `lem:P11-Kflat-diff` — the repaired kernel is `O(ε)` away from the exact one (P11 item 27)

The one estimate that makes the repair work:

    |K^♭_ε(u,k) − K(u,k)| ≤ (ε·C_W'·G₀·Γ_*^{(1)}  or  C_W'·G₀·⟨x⟩)·|k|^{-1}·e^{−λ₁⟨x⟩^{s_*}},

`x = |k|u`, the first branch on `|k| ≤ 1/ε` and the second on `|k| > 1/ε`.

**Two branches, one asymmetry** (`rem:P11-two-branches`). Above the cutoff `Π_ε(k) = 0` kills
`K^♭_ε` outright and the defect is exactly `−K`, which is *already* small at high `|k|`; below the
cutoff both kernels are integrals against the same probability measure `Θ_ε dw` and the defect is
an increment of `G_k(ζ) = (k·ζ)f̂⁰(ζ)` over a displacement of size `|w|`, which the heat kernel's
first moment turns into an `ε`. **This is the only place in the packet where an `ε` appears**, and
it enters through `integral_thetaepsHeat_mul_pow_gevrey_le` at `j = 1`.

The mean-value step is taken over `Metric.closedBall (ku) ‖w‖` rather than over the segment: the
ball is convex, contains both endpoints, and — this is the point — the Gevrey factor
`e^{−λ₁⟨y⟩^{s_*}}` is bounded on it *uniformly*, by `e^{λ₁⟨w⟩^{s_*}}e^{−λ₁⟨ku⟩^{s_*}}`, which is
what `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le` needs and what the segment
parametrization would only reproduce after an extra change of variables.

`(H_{f⁰})` (`eq:P11-HW2`) is carried as the two explicit hypotheses `hW'` and `hG0`; the `∇f̂⁰`
half of `G₀` is used only here. `ass:P00-potential` is `not-formalized` in this repository, so
carrying it as a hypothesis is the established convention (P10's item 15 row), not a weakening.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Repair
import LandauDamping.Gevrey.Density.InitialNb

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Bracket facts used only here -/

/-- `⟨X+Y⟩^p ≤ ⟨X⟩^p + ⟨Y⟩^p` for `0 ≤ p ≤ 1` — `lem:P11-bracket`(iii) at the plain bracket
(the landed `mixedBracket_rpow_add_le` is the mixed-bracket form; this is the same two lines at
`jbr`). -/
theorem jbr_rpow_add_le_add_rpow {E : Type*} [SeminormedAddCommGroup E] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (X Y : E) : jbr (X + Y) ^ p ≤ jbr X ^ p + jbr Y ^ p := by
  have h1 : jbr (X + Y) ≤ jbr X + jbr Y := by
    have h := jbr_add_le X Y
    have h2 := norm_le_jbr Y
    linarith
  calc jbr (X + Y) ^ p ≤ (jbr X + jbr Y) ^ p :=
        Real.rpow_le_rpow (jbr_pos _).le h1 hp0
    _ ≤ jbr X ^ p + jbr Y ^ p :=
        Real.rpow_add_le_add_rpow (jbr_pos X).le (jbr_pos Y).le hp0 hp1

/-- The bracket is monotone in the norm. -/
theorem jbr_le_jbr_of_norm_le {E : Type*} [SeminormedAddCommGroup E] {X Y : E}
    (h : ‖X‖ ≤ ‖Y‖) : jbr X ≤ jbr Y := by
  change Real.sqrt (1 + ‖X‖ ^ 2) ≤ Real.sqrt (1 + ‖Y‖ ^ 2)
  exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg X, norm_nonneg Y])

/-- `⟨ζ⟩ = ⟨|k|u⟩` at the moving trace `ζ = ku`, for `u ≥ 0`: the bracket sees only the norm. -/
theorem jbr_smul_latticeToEuclidean {u : ℝ} (hu : 0 ≤ u) (k : LatticeVec d) :
    jbr (u • latticeToEuclidean k) = jbr (latticeNorm k * u) := by
  have hn : ‖u • latticeToEuclidean k‖ = u * latticeNorm k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
    rfl
  have hr : ‖(latticeNorm k * u : ℝ)‖ = latticeNorm k * u := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (latticeNorm_nonneg k) hu)]
  change Real.sqrt (1 + ‖u • latticeToEuclidean k‖ ^ 2)
    = Real.sqrt (1 + ‖(latticeNorm k * u : ℝ)‖ ^ 2)
  rw [hn, hr]
  ring_nf

/-! ## `eq:P11-Gk` — the paired profile and its gradient -/

/-- **`eq:P11-Gk`.** `G_k(ζ) = (k·ζ)·f̂⁰(ζ)`, the object whose increment is the whole defect. -/
noncomputable def Gk (k : LatticeVec d) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    (zeta : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((inner ℝ (latticeToEuclidean k) zeta : ℝ) : ℂ) * f0hat zeta

/-- The `ℝ`-linear map `ζ ↦ (k·ζ)`, viewed into `ℂ`. It is its own Fréchet derivative, which is
what makes `Gk`'s derivative a two-line product rule. -/
noncomputable def pairCLM (k : LatticeVec d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ (latticeToEuclidean k))

theorem pairCLM_apply (k : LatticeVec d) (v : EuclideanSpace ℝ (Fin d)) :
    pairCLM k v = ((inner ℝ (latticeToEuclidean k) v : ℝ) : ℂ) := rfl

/-- `|k·v| ≤ |k|·‖v‖` — Cauchy–Schwarz, with `latticeNorm k = ‖latticeToEuclidean k‖`. -/
theorem norm_pairCLM_apply_le (k : LatticeVec d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖pairCLM k v‖ ≤ latticeNorm k * ‖v‖ := by
  rw [pairCLM_apply, Complex.norm_real, Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

theorem norm_pairCLM_le (k : LatticeVec d) : ‖pairCLM k‖ ≤ latticeNorm k :=
  ContinuousLinearMap.opNorm_le_bound _ (latticeNorm_nonneg k) (norm_pairCLM_apply_le k)

/-- The Leibniz derivative of `G_k`. -/
noncomputable def GkDeriv (k : LatticeVec d) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    (gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)
    (zeta : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  pairCLM k zeta • gradf0hat zeta + f0hat zeta • pairCLM k

theorem hasFDerivAt_Gk {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hgrad : ∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ) (k : LatticeVec d)
    (zeta : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (Gk k f0hat) (GkDeriv k f0hat gradf0hat zeta) zeta :=
  (pairCLM k).hasFDerivAt.mul (hgrad zeta)

/-- **`eq:P11-gradG`.** `|∇G_k(ζ)| ≤ |k|(|f̂⁰(ζ)| + ⟨ζ⟩|∇f̂⁰(ζ)|)`.

`|k·ζ| ≤ |k|‖ζ‖ ≤ |k|⟨ζ⟩` on the first summand and `‖pairCLM k‖ ≤ |k|` on the second. -/
theorem norm_GkDeriv_le (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    (gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)
    (k : LatticeVec d) (zeta : EuclideanSpace ℝ (Fin d)) :
    ‖GkDeriv k f0hat gradf0hat zeta‖
      ≤ latticeNorm k * (‖f0hat zeta‖ + jbr zeta * ‖gradf0hat zeta‖) := by
  have hk0 : (0 : ℝ) ≤ latticeNorm k := latticeNorm_nonneg k
  have h1 : ‖pairCLM k zeta • gradf0hat zeta‖
      ≤ latticeNorm k * jbr zeta * ‖gradf0hat zeta‖ := by
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact le_trans (norm_pairCLM_apply_le k zeta)
      (mul_le_mul_of_nonneg_left (norm_le_jbr zeta) hk0)
  have h2 : ‖f0hat zeta • pairCLM k‖ ≤ ‖f0hat zeta‖ * latticeNorm k := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_pairCLM_le k) (norm_nonneg _)
  calc ‖GkDeriv k f0hat gradf0hat zeta‖
      ≤ ‖pairCLM k zeta • gradf0hat zeta‖ + ‖f0hat zeta • pairCLM k‖ := norm_add_le _ _
    _ ≤ latticeNorm k * jbr zeta * ‖gradf0hat zeta‖ + ‖f0hat zeta‖ * latticeNorm k :=
        add_le_add h1 h2
    _ = latticeNorm k * (‖f0hat zeta‖ + jbr zeta * ‖gradf0hat zeta‖) := by ring

/-! ## `eq:P11-HW2` in its two used forms -/

/-- The `f̂⁰` half of `(H_{f⁰})`: `|f̂⁰(ζ)| ≤ G₀e^{−λ₁⟨ζ⟩^{s_*}}`, by discarding the (nonnegative)
gradient summand of `G₀`. -/
theorem norm_f0hat_le_of_hG0 (P : LDParameters d) {G0 : ℝ}
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hG0 : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0)
    (zeta : EuclideanSpace ℝ (Fin d)) :
    ‖f0hat zeta‖ ≤ G0 * Real.exp (-(P.lam1 * jbr zeta ^ P.sstar)) := by
  have hgn : (0 : ℝ) ≤ jbr zeta * ‖gradf0hat zeta‖ :=
    mul_nonneg (jbr_pos zeta).le (norm_nonneg _)
  have hexp : (0 : ℝ) < Real.exp (P.lam1 * jbr zeta ^ P.sstar) := Real.exp_pos _
  have h1 : Real.exp (P.lam1 * jbr zeta ^ P.sstar) * ‖f0hat zeta‖ ≤ G0 := by
    refine le_trans ?_ (hG0 zeta)
    exact mul_le_mul_of_nonneg_left (by linarith) hexp.le
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp]
  linarith [h1]

/-- The gradient half, in the uniform form the mean-value step consumes:
`|∇G_k(ζ)| ≤ |k|G₀e^{−λ₁⟨ζ⟩^{s_*}}`. -/
theorem norm_GkDeriv_le_gevrey (P : LDParameters d) {G0 : ℝ}
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hG0 : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0)
    (k : LatticeVec d) (zeta : EuclideanSpace ℝ (Fin d)) :
    ‖GkDeriv k f0hat gradf0hat zeta‖
      ≤ latticeNorm k * G0 * Real.exp (-(P.lam1 * jbr zeta ^ P.sstar)) := by
  have hexp : (0 : ℝ) < Real.exp (P.lam1 * jbr zeta ^ P.sstar) := Real.exp_pos _
  have hstep : ‖f0hat zeta‖ + jbr zeta * ‖gradf0hat zeta‖
      ≤ G0 * Real.exp (-(P.lam1 * jbr zeta ^ P.sstar)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp]
    have := hG0 zeta
    nlinarith [this]
  calc ‖GkDeriv k f0hat gradf0hat zeta‖
      ≤ latticeNorm k * (‖f0hat zeta‖ + jbr zeta * ‖gradf0hat zeta‖) :=
        norm_GkDeriv_le f0hat gradf0hat k zeta
    _ ≤ latticeNorm k * (G0 * Real.exp (-(P.lam1 * jbr zeta ^ P.sstar))) :=
        mul_le_mul_of_nonneg_left hstep (latticeNorm_nonneg k)
    _ = latticeNorm k * G0 * Real.exp (-(P.lam1 * jbr zeta ^ P.sstar)) := by ring

/-! ## `eq:P11-increment` — the mean-value step -/

/-- **`eq:P11-increment`.** `|G_k(ζ−w) − G_k(ζ)| ≤ |w|·|k|·G₀·e^{λ₁⟨w⟩^{s_*}}e^{−λ₁⟨ζ⟩^{s_*}}`.

The uniform bound over `closedBall ζ ‖w‖` is `eq:P11-gradG` composed with the bracket step
`⟨ζ⟩^{s_*} ≤ ⟨y⟩^{s_*} + ⟨ζ−y⟩^{s_*} ≤ ⟨y⟩^{s_*} + ⟨w⟩^{s_*}` (subadditivity, then monotonicity of
the bracket in the norm) — which is exactly where `s_* ≤ 1` is spent. -/
theorem norm_Gk_sub_Gk_le (P : LDParameters d) {G0 : ℝ}
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hgrad : ∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ)
    (hG0 : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0)
    (k : LatticeVec d) (zeta w : EuclideanSpace ℝ (Fin d)) :
    ‖Gk k f0hat (zeta - w) - Gk k f0hat zeta‖
      ≤ latticeNorm k * G0 * Real.exp (P.lam1 * jbr w ^ P.sstar)
          * Real.exp (-(P.lam1 * jbr zeta ^ P.sstar)) * ‖w‖ := by
  have hlam : (0 : ℝ) ≤ P.lam1 := (lam1_pos P).le
  have hp0 : (0 : ℝ) ≤ P.sstar := (sstar_pos P).le
  have hp1 : P.sstar ≤ 1 := P.hsstar
  set C : ℝ := latticeNorm k * G0 * Real.exp (P.lam1 * jbr w ^ P.sstar)
    * Real.exp (-(P.lam1 * jbr zeta ^ P.sstar)) with hC
  have hbound : ∀ y ∈ Metric.closedBall zeta ‖w‖,
      ‖GkDeriv k f0hat gradf0hat y‖ ≤ C := by
    intro y hy
    have hdist : ‖zeta - y‖ ≤ ‖w‖ := by
      rw [← dist_eq_norm]
      exact (Metric.mem_closedBall.mp (Metric.mem_closedBall'.mpr
        (Metric.mem_closedBall.mp hy)))
    have hbr : jbr (zeta - y) ^ P.sstar ≤ jbr w ^ P.sstar :=
      Real.rpow_le_rpow (jbr_pos _).le (jbr_le_jbr_of_norm_le hdist) hp0
    have hsplit : jbr zeta ^ P.sstar ≤ jbr y ^ P.sstar + jbr (zeta - y) ^ P.sstar := by
      have hid : zeta = y + (zeta - y) := by abel
      calc jbr zeta ^ P.sstar = jbr (y + (zeta - y)) ^ P.sstar := by rw [← hid]
        _ ≤ jbr y ^ P.sstar + jbr (zeta - y) ^ P.sstar := jbr_rpow_add_le_add_rpow hp0 hp1 _ _
    have hexpo : -(P.lam1 * jbr y ^ P.sstar)
        ≤ P.lam1 * jbr w ^ P.sstar + -(P.lam1 * jbr zeta ^ P.sstar) := by
      nlinarith [hsplit, hbr, hlam]
    have hstep : Real.exp (-(P.lam1 * jbr y ^ P.sstar))
        ≤ Real.exp (P.lam1 * jbr w ^ P.sstar) * Real.exp (-(P.lam1 * jbr zeta ^ P.sstar)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hexpo
    have hG : (0 : ℝ) ≤ G0 := by
      have h0 := hG0 0
      have hnn : (0 : ℝ) ≤ Real.exp (P.lam1 * jbr (0 : EuclideanSpace ℝ (Fin d)) ^ P.sstar)
          * (‖f0hat 0‖ + jbr (0 : EuclideanSpace ℝ (Fin d)) * ‖gradf0hat 0‖) := by
        refine mul_nonneg (Real.exp_pos _).le ?_
        exact add_nonneg (norm_nonneg _) (mul_nonneg (jbr_pos _).le (norm_nonneg _))
      linarith
    calc ‖GkDeriv k f0hat gradf0hat y‖
        ≤ latticeNorm k * G0 * Real.exp (-(P.lam1 * jbr y ^ P.sstar)) :=
          norm_GkDeriv_le_gevrey P hG0 k y
      _ ≤ latticeNorm k * G0
            * (Real.exp (P.lam1 * jbr w ^ P.sstar)
                * Real.exp (-(P.lam1 * jbr zeta ^ P.sstar))) := by
          refine mul_le_mul_of_nonneg_left hstep ?_
          exact mul_nonneg (latticeNorm_nonneg k) hG
      _ = C := by rw [hC]; ring
  have hmem1 : zeta - w ∈ Metric.closedBall zeta ‖w‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp
  have hmem2 : zeta ∈ Metric.closedBall zeta ‖w‖ := by
    rw [Metric.mem_closedBall, dist_self]
    exact norm_nonneg w
  have hmain := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := Gk k f0hat) (f' := GkDeriv k f0hat gradf0hat) (C := C)
    (s := Metric.closedBall zeta ‖w‖)
    (fun y _ => (hasFDerivAt_Gk hgrad k y).hasFDerivWithinAt) hbound
    (convex_closedBall zeta ‖w‖) hmem2 hmem1
  have hnw : ‖zeta - w - zeta‖ = ‖w‖ := by simp
  rw [hnw] at hmain
  exact hmain

/-! ## The heat kernel's first moment — where the `ε` comes from -/

/-- The first moment of the heat kernel against the Gevrey weight is integrable. Dominated by
`Θ_ε·e^{λ₁⟨w⟩^{s_*}}⟨w⟩`, i.e. `‖w‖ ≤ ⟨w⟩`. -/
theorem integrable_thetaepsHeat_first_moment (P : LDParameters d) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      thetaepsHeat ε w * ‖w‖ * Real.exp (P.lam1 * jbr w ^ P.sstar)) volume := by
  have hmaj := integrable_thetaepsHeat_mul_gevrey (n := d) (r := 1) (mu := P.lam1)
    (p := P.sstar) hε0 hε1 zero_le_one (lam1_pos P).le (sstar_pos P) (sstar_lt_two P)
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin d) =>
      thetaepsHeat ε w * ‖w‖ * Real.exp (P.lam1 * jbr w ^ P.sstar) := by
    have h1 : Continuous fun w : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε w := by
      unfold thetaepsHeat
      exact continuous_const.mul
        (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const (4 * ε ^ 2)))
    exact (h1.mul continuous_norm).mul
      (Real.continuous_exp.comp ((continuous_jbr_rpow P.sstar).const_mul P.lam1))
  refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  have hth : (0 : ℝ) ≤ thetaepsHeat ε w := thetaepsHeat_nonneg hε0 w
  have hexp : (0 : ℝ) < Real.exp (P.lam1 * jbr w ^ P.sstar) := Real.exp_pos _
  have hnw : ‖w‖ ≤ jbr w ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact norm_le_jbr w
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc thetaepsHeat ε w * ‖w‖ * Real.exp (P.lam1 * jbr w ^ P.sstar)
      ≤ thetaepsHeat ε w * jbr w ^ (1 : ℝ) * Real.exp (P.lam1 * jbr w ^ P.sstar) := by
        have := mul_le_mul_of_nonneg_left hnw hth
        exact mul_le_mul_of_nonneg_right this hexp.le
    _ = thetaepsHeat ε w * Real.exp (P.lam1 * jbr w ^ P.sstar) * jbr w ^ (1 : ℝ) := by ring

/-- **`lem:P11-heat-moment` at `j = 1`, in the form item 27 spends it.**

`∫ Θ_ε(w)|w|e^{λ₁⟨w⟩^{s_*}} dw ≤ ε·Γ_*^{(1)}(0,λ₁,s_*)`.

**This is the only source of `ε`-smallness in the packet.** -/
theorem integral_thetaepsHeat_first_moment_le (P : LDParameters d) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    (∫ w : EuclideanSpace ℝ (Fin d),
        thetaepsHeat ε w * ‖w‖ * Real.exp (P.lam1 * jbr w ^ P.sstar))
      ≤ ε * GammaStarMoment d 1 0 P.lam1 P.sstar := by
  have h := integral_thetaepsHeat_mul_pow_gevrey_le (n := d) hε0 hε1 1 (r := 0) (mu := P.lam1)
    (p := P.sstar) le_rfl (lam1_pos P).le (sstar_pos P) (sstar_lt_two P)
  have hcongr : (∫ w : EuclideanSpace ℝ (Fin d),
        thetaepsHeat ε w * ‖w‖ ^ 1 * Real.exp (P.lam1 * jbr w ^ P.sstar) * jbr w ^ (0 : ℝ))
      = ∫ w : EuclideanSpace ℝ (Fin d),
          thetaepsHeat ε w * ‖w‖ * Real.exp (P.lam1 * jbr w ^ P.sstar) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [Real.rpow_zero, mul_one, pow_one]
  rw [hcongr] at h
  rwa [pow_one] at h

/-! ## The two kernels against the same probability measure -/

/-- `K(u,k) = −Ŵ(k)·G_k(ku)`: the exact kernel *is* `G_k` at the trace, because
`k·(ku) = u|k|²`. -/
theorem Kern_eq_neg_mul_Gk (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    (u : ℝ) (k : LatticeVec d) :
    Kern W f0hat u k = -(W k * Gk k f0hat (u • latticeToEuclidean k)) := by
  have hinner : (inner ℝ (latticeToEuclidean k) (u • latticeToEuclidean k) : ℝ)
      = u * latticeNorm k ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rfl
  rw [Kern_def, Gk, hinner]
  push_cast
  ring

/-- Below the cutoff `Π_ε(k) = 1`, so `K^♭_ε(u,k) = −Ŵ(k)∫Θ_ε(w)G_k(ku−w) dw`. -/
theorem Kflat_eq_neg_mul_integral_Gk {ε : ℝ} (W : LatticeVec d → ℂ)
    (f0hat : EuclideanSpace ℝ (Fin d) → ℂ) (u : ℝ) {k : LatticeVec d}
    (hcut : latticeNorm k ≤ ε⁻¹) :
    Kflat ε W f0hat u k
      = -(W k * ∫ w : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε w : ℂ) * Gk k f0hat (u • latticeToEuclidean k - w)) := by
  rw [Kflat_def, Pieps_eq_one_of_le hcut]
  have hcongr : (∫ w : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε w : ℂ)
          * ((inner ℝ (latticeToEuclidean k) (u • latticeToEuclidean k - w) : ℝ) : ℂ)
          * f0hat (u • latticeToEuclidean k - w))
      = ∫ w : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε w : ℂ) * Gk k f0hat (u • latticeToEuclidean k - w) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [Gk]
    ring
  rw [hcongr]
  push_cast
  ring

theorem continuous_Gk {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Continuous f0hat)
    (k : LatticeVec d) : Continuous (Gk k f0hat) :=
  (pairCLM k).continuous.mul hf

/-! ## `eq:P11-Kflat-diff-lo` — the low branch -/

/-- **`eq:P11-Kflat-diff-lo`.** Below the cutoff,

`|K^♭_ε(u,k) − K(u,k)| ≤ ε·C_W'·G₀·Γ_*^{(1)}(0,λ₁,s_*)·|k|^{-1}·e^{−λ₁⟨x⟩^{s_*}}`.

Both kernels are integrals against the *same* probability measure `Θ_ε dw` (`∫Θ_ε = 1`), so the
defect is the smeared increment `∫Θ_ε(w)[G_k(ku−w) − G_k(ku)] dw`; `eq:P11-increment` bounds the
bracket by `|w|·|k|G₀e^{λ₁⟨w⟩^{s_*}}e^{−λ₁⟨x⟩^{s_*}}` and the heat kernel's first moment turns the
`|w|` into an `ε`. -/
theorem norm_Kflat_sub_Kern_le_of_le (P : LDParameters d) {ε C_W' G0 : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (W : LatticeVec d → ℂ) {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hgrad : ∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ)
    (hG0 : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0)
    (hG : 0 ≤ G0) {k : LatticeVec d} (hk : k ≠ 0)
    (hWk : ‖W k‖ ≤ C_W' * latticeNorm k ^ (-2 : ℝ)) (hCW : 0 ≤ C_W')
    (hcut : latticeNorm k ≤ ε⁻¹) {u : ℝ} (hu : 0 ≤ u) :
    ‖Kflat ε W f0hat u k - Kern W f0hat u k‖
      ≤ ε * C_W' * G0 * GammaStarMoment d 1 0 P.lam1 P.sstar * (latticeNorm k)⁻¹
          * Real.exp (-(P.lam1 * jbr (latticeNorm k * u) ^ P.sstar)) := by
  classical
  set zeta : EuclideanSpace ℝ (Fin d) := u • latticeToEuclidean k with hzeta
  set E0 : ℝ := Real.exp (-(P.lam1 * jbr zeta ^ P.sstar)) with hE0
  have hkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one (one_le_latticeNorm hk)
  have hlam : (0 : ℝ) ≤ P.lam1 := (lam1_pos P).le
  have hE0pos : (0 : ℝ) < E0 := Real.exp_pos _
  have hE0le : E0 ≤ 1 := by
    rw [hE0]
    refine Real.exp_le_one_iff.mpr ?_
    have : (0 : ℝ) ≤ jbr zeta ^ P.sstar := Real.rpow_nonneg (jbr_pos zeta).le _
    nlinarith
  have hcontf : Continuous f0hat := by
    rw [continuous_iff_continuousAt]
    exact fun ζ => (hgrad ζ).continuousAt
  have hcontTh : Continuous fun w : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε w := by
    unfold thetaepsHeat
    exact continuous_const.mul
      (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const (4 * ε ^ 2)))
  have hincr : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖Gk k f0hat (zeta - w) - Gk k f0hat zeta‖
        ≤ latticeNorm k * G0 * Real.exp (P.lam1 * jbr w ^ P.sstar) * E0 * ‖w‖ :=
    fun w => norm_Gk_sub_Gk_le P hgrad hG0 k zeta w
  -- integrability of the two smeared pieces
  have hint2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε w : ℂ) * Gk k f0hat zeta) volume :=
    ((FieldTrace.integrable_thetaepsHeat (n := d) hε0).ofReal).mul_const _
  have hint1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε w : ℂ) * Gk k f0hat (zeta - w)) volume := by
    have hmaj : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
        (latticeNorm k * G0) * (thetaepsHeat ε w * ‖w‖ * Real.exp (P.lam1 * jbr w ^ P.sstar))
          + ‖Gk k f0hat zeta‖ * thetaepsHeat ε w) volume :=
      ((integrable_thetaepsHeat_first_moment P hε0 hε1).const_mul _).add
        ((FieldTrace.integrable_thetaepsHeat (n := d) hε0).const_mul _)
    have hmeas : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε w : ℂ) * Gk k f0hat (zeta - w)) volume := by
      refine (Continuous.aestronglyMeasurable ?_)
      exact (Complex.continuous_ofReal.comp hcontTh).mul
        ((continuous_Gk hcontf k).comp (continuous_const.sub continuous_id))
    refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun w => ?_)
    have hth : (0 : ℝ) ≤ thetaepsHeat ε w := thetaepsHeat_nonneg hε0 w
    have hnorm : ‖(thetaepsHeat ε w : ℂ) * Gk k f0hat (zeta - w)‖
        = thetaepsHeat ε w * ‖Gk k f0hat (zeta - w)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hth]
    have hsplit : ‖Gk k f0hat (zeta - w)‖
        ≤ latticeNorm k * G0 * Real.exp (P.lam1 * jbr w ^ P.sstar) * E0 * ‖w‖
          + ‖Gk k f0hat zeta‖ := by
      have h1 := hincr w
      have h3 := norm_le_norm_add_norm_sub' (Gk k f0hat (zeta - w)) (Gk k f0hat zeta)
      linarith
    have hkey : thetaepsHeat ε w * ‖Gk k f0hat (zeta - w)‖
        ≤ (latticeNorm k * G0)
            * (thetaepsHeat ε w * ‖w‖ * Real.exp (P.lam1 * jbr w ^ P.sstar))
          + ‖Gk k f0hat zeta‖ * thetaepsHeat ε w := by
      have hmul := mul_le_mul_of_nonneg_left hsplit hth
      have hE : latticeNorm k * G0 * Real.exp (P.lam1 * jbr w ^ P.sstar) * E0 * ‖w‖
          ≤ latticeNorm k * G0 * Real.exp (P.lam1 * jbr w ^ P.sstar) * ‖w‖ := by
        have hc : (0 : ℝ) ≤ latticeNorm k * G0 * Real.exp (P.lam1 * jbr w ^ P.sstar) * ‖w‖ := by
          have := Real.exp_pos (P.lam1 * jbr w ^ P.sstar)
          have := latticeNorm_nonneg k
          have := norm_nonneg w
          positivity
        nlinarith [hE0le, hE0pos]
      nlinarith [hmul, mul_le_mul_of_nonneg_left hE hth, hth]
    rw [hnorm]
    exact hkey
  -- the defect as one smeared increment
  have hunit : (∫ w : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε w : ℂ) * Gk k f0hat zeta)
      = Gk k f0hat zeta := by
    have hmc : (∫ w : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε w : ℂ) * Gk k f0hat zeta)
        = (∫ w : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε w : ℂ)) * Gk k f0hat zeta :=
      MeasureTheory.integral_mul_const _ _
    rw [hmc, integral_complex_ofReal, integral_thetaepsHeat hε0,
      Complex.ofReal_one, one_mul]
  have hid : Kflat ε W f0hat u k - Kern W f0hat u k
      = -(W k * ∫ w : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε w : ℂ) * (Gk k f0hat (zeta - w) - Gk k f0hat zeta)) := by
    have hsub : (∫ w : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε w : ℂ) * (Gk k f0hat (zeta - w) - Gk k f0hat zeta))
        = (∫ w : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε w : ℂ) * Gk k f0hat (zeta - w))
          - Gk k f0hat zeta := by
      have hcongr : (∫ w : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε w : ℂ) * (Gk k f0hat (zeta - w) - Gk k f0hat zeta))
          = ∫ w : EuclideanSpace ℝ (Fin d),
              ((thetaepsHeat ε w : ℂ) * Gk k f0hat (zeta - w)
                - (thetaepsHeat ε w : ℂ) * Gk k f0hat zeta) :=
        integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
      rw [hcongr, MeasureTheory.integral_sub hint1 hint2, hunit]
    rw [Kflat_eq_neg_mul_integral_Gk W f0hat u hcut, Kern_eq_neg_mul_Gk W f0hat u k, hsub, ← hzeta]
    ring
  -- the size of the smeared increment
  have hbd : ‖∫ w : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε w : ℂ) * (Gk k f0hat (zeta - w) - Gk k f0hat zeta)‖
      ≤ latticeNorm k * G0 * E0 * (ε * GammaStarMoment d 1 0 P.lam1 P.sstar) := by
    have hgint : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
        (latticeNorm k * G0 * E0)
          * (thetaepsHeat ε w * ‖w‖ * Real.exp (P.lam1 * jbr w ^ P.sstar))) volume :=
      (integrable_thetaepsHeat_first_moment P hε0 hε1).const_mul _
    have hptw : ∀ w : EuclideanSpace ℝ (Fin d),
        ‖(thetaepsHeat ε w : ℂ) * (Gk k f0hat (zeta - w) - Gk k f0hat zeta)‖
          ≤ (latticeNorm k * G0 * E0)
              * (thetaepsHeat ε w * ‖w‖ * Real.exp (P.lam1 * jbr w ^ P.sstar)) := by
      intro w
      have hth : (0 : ℝ) ≤ thetaepsHeat ε w := thetaepsHeat_nonneg hε0 w
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hth]
      have := mul_le_mul_of_nonneg_left (hincr w) hth
      nlinarith [this]
    have hstep := MeasureTheory.norm_integral_le_of_norm_le hgint
      (Filter.Eventually.of_forall hptw)
    have hcalc : (∫ w : EuclideanSpace ℝ (Fin d),
          (latticeNorm k * G0 * E0)
            * (thetaepsHeat ε w * ‖w‖ * Real.exp (P.lam1 * jbr w ^ P.sstar)))
        = (latticeNorm k * G0 * E0)
            * ∫ w : EuclideanSpace ℝ (Fin d),
                (thetaepsHeat ε w * ‖w‖ * Real.exp (P.lam1 * jbr w ^ P.sstar)) :=
      MeasureTheory.integral_const_mul _ _
    rw [hcalc] at hstep
    refine le_trans hstep (mul_le_mul_of_nonneg_left
      (integral_thetaepsHeat_first_moment_le P hε0 hε1) ?_)
    have := latticeNorm_nonneg k
    positivity
  -- assemble
  have hjbr : jbr zeta = jbr (latticeNorm k * u) := by
    rw [hzeta]; exact jbr_smul_latticeToEuclidean hu k
  have hne : latticeNorm k ≠ 0 := ne_of_gt hkpos
  have hrpow : latticeNorm k ^ (-2 : ℝ) * latticeNorm k = (latticeNorm k)⁻¹ := by
    rw [Real.rpow_neg hkpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hfinal : ‖Kflat ε W f0hat u k - Kern W f0hat u k‖
      ≤ (C_W' * latticeNorm k ^ (-2 : ℝ))
          * (latticeNorm k * G0 * E0 * (ε * GammaStarMoment d 1 0 P.lam1 P.sstar)) := by
    rw [hid, norm_neg, norm_mul]
    refine mul_le_mul hWk hbd (norm_nonneg _) ?_
    positivity
  refine le_trans hfinal (le_of_eq ?_)
  rw [← hjbr, ← hE0]
  rw [show (C_W' * latticeNorm k ^ (-2 : ℝ))
        * (latticeNorm k * G0 * E0 * (ε * GammaStarMoment d 1 0 P.lam1 P.sstar))
      = ε * C_W' * G0 * GammaStarMoment d 1 0 P.lam1 P.sstar
          * (latticeNorm k ^ (-2 : ℝ) * latticeNorm k) * E0 by ring, hrpow]

/-! ## `eq:P11-Kflat-diff-hi` / `eq:P11-Kflat-diff-vanish` — the high branch -/

/-- **`eq:P11-Kflat-diff-hi` and `eq:P11-Kflat-diff-vanish`.** Above the cutoff `K^♭_ε` vanishes,
so the defect is exactly `−K`, and

`|K(u,k)| ≤ C_W'·G₀·⟨x⟩·|k|^{-1}·e^{−λ₁⟨x⟩^{s_*}}`,

which uses only the `f̂⁰` half of `G₀` and `x ≤ ⟨x⟩`. **No `ε` appears**: the `ε` of
`thm:P11-defect-repaired` is recovered on this branch from the *support* condition `|k| > 1/ε`,
not from the kernel bound (`rem:P11-two-branches`). -/
theorem norm_Kflat_sub_Kern_le_of_lt (P : LDParameters d) {ε C_W' G0 : ℝ}
    (W : LatticeVec d → ℂ) {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hG0 : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0)
    (hG : 0 ≤ G0) {k : LatticeVec d} (hk : k ≠ 0)
    (hWk : ‖W k‖ ≤ C_W' * latticeNorm k ^ (-2 : ℝ)) (hCW : 0 ≤ C_W')
    (hcut : ε⁻¹ < latticeNorm k) {u : ℝ} (hu : 0 ≤ u) :
    ‖Kflat ε W f0hat u k - Kern W f0hat u k‖
      ≤ C_W' * G0 * jbr (latticeNorm k * u) * (latticeNorm k)⁻¹
          * Real.exp (-(P.lam1 * jbr (latticeNorm k * u) ^ P.sstar)) := by
  have hkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one (one_le_latticeNorm hk)
  have hne : latticeNorm k ≠ 0 := ne_of_gt hkpos
  set zeta : EuclideanSpace ℝ (Fin d) := u • latticeToEuclidean k with hzeta
  have hjbr : jbr zeta = jbr (latticeNorm k * u) := by
    rw [hzeta]; exact jbr_smul_latticeToEuclidean hu k
  set E0 : ℝ := Real.exp (-(P.lam1 * jbr (latticeNorm k * u) ^ P.sstar)) with hE0
  have hE0pos : (0 : ℝ) < E0 := Real.exp_pos _
  have hcancel : latticeNorm k ^ 2 * latticeNorm k ^ (-2 : ℝ) = 1 := by
    rw [Real.rpow_neg hkpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hnorm : ‖Kern W f0hat u k‖
      = u * latticeNorm k ^ 2 * ‖W k‖ * ‖f0hat zeta‖ := by
    rw [Kern_def, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ latticeNorm k ^ 2), ← hzeta]
  have hf0 : ‖f0hat zeta‖ ≤ G0 * E0 := by
    have := norm_f0hat_le_of_hG0 P hG0 zeta
    rwa [hjbr, ← hE0] at this
  have hxle : latticeNorm k * u ≤ jbr (latticeNorm k * u) := by
    have h := norm_le_jbr (latticeNorm k * u : ℝ)
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hkpos.le hu)] at h
  have hzero : Kflat ε W f0hat u k = 0 := Kflat_eq_zero_of_lt W f0hat u hcut
  rw [hzero, zero_sub, norm_neg, hnorm]
  have hstep1 : u * latticeNorm k ^ 2 * ‖W k‖ * ‖f0hat zeta‖
      ≤ u * latticeNorm k ^ 2 * (C_W' * latticeNorm k ^ (-2 : ℝ)) * (G0 * E0) := by
    have hA : (0 : ℝ) ≤ u * latticeNorm k ^ 2 := by positivity
    have hW0 : (0 : ℝ) ≤ ‖W k‖ := norm_nonneg _
    have h1 : u * latticeNorm k ^ 2 * ‖W k‖
        ≤ u * latticeNorm k ^ 2 * (C_W' * latticeNorm k ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hWk hA
    have h2 : (0 : ℝ) ≤ u * latticeNorm k ^ 2 * (C_W' * latticeNorm k ^ (-2 : ℝ)) :=
      le_trans (by positivity) h1
    nlinarith [hf0, norm_nonneg (f0hat zeta), h1, h2]
  refine le_trans hstep1 ?_
  have hinv : latticeNorm k * (latticeNorm k)⁻¹ = 1 := mul_inv_cancel₀ hne
  have hsimp : u * latticeNorm k ^ 2 * (C_W' * latticeNorm k ^ (-2 : ℝ)) * (G0 * E0)
      = C_W' * G0 * (latticeNorm k * u) * (latticeNorm k)⁻¹ * E0 := by
    calc u * latticeNorm k ^ 2 * (C_W' * latticeNorm k ^ (-2 : ℝ)) * (G0 * E0)
        = (latticeNorm k ^ 2 * latticeNorm k ^ (-2 : ℝ)) * (C_W' * G0 * u * E0) := by ring
      _ = C_W' * G0 * u * E0 := by rw [hcancel]; ring
      _ = (latticeNorm k * (latticeNorm k)⁻¹) * (C_W' * G0 * u * E0) := by rw [hinv]; ring
      _ = C_W' * G0 * (latticeNorm k * u) * (latticeNorm k)⁻¹ * E0 := by ring
  rw [hsimp]
  have hfac : (0 : ℝ) ≤ C_W' * G0 * (latticeNorm k)⁻¹ * E0 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hxle hfac]
/-! ## `lem:P11-Kflat-diff` — the two branches together -/

/-- **`lem:P11-Kflat-diff` (`eq:P11-Kflat-diff-hi/lo/vanish`, `eq:P11-gradG`,
`eq:P11-increment`) — P11 item 27.**

`|K^♭_ε(u,k) − K(u,k)| ≤ (ε·C_W'·G₀·Γ_*^{(1)}(0,λ₁,s_*) if |k| ≤ 1/ε, else C_W'·G₀·⟨x⟩)
                          · |k|^{-1} · e^{−λ₁⟨x⟩^{s_*}}`,  `x = |k|u`.

The `if` is the source's own case split and is carried on the statement rather than split into two
theorems, because `thm:P11-defect-repaired` consumes both branches against the *same* Schur bound
and needs them in one place.

**Fidelity: exact**, with `(H_{f⁰})` (`eq:P11-HW2`) carried as the two explicit hypotheses `hW'`
and `hG0`. `ass:P00-potential` is `not-formalized` in this repository (P10's item 15 row), so
carrying the decay of `Ŵ` and the Gevrey decay of `(f̂⁰, ∇f̂⁰)` as hypotheses is the established
convention here, not a weakening. `hgrad` names the derivative of `f̂⁰`; it is what makes
`eq:P11-increment` a mean-value estimate rather than an assumption. -/
theorem norm_Kflat_sub_Kern_le (P : LDParameters d) {ε C_W' G0 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (W : LatticeVec d → ℂ) {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hW' : ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W' * latticeNorm l ^ (-2 : ℝ))
    (hgrad : ∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ)
    (hG0 : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0)
    {k : LatticeVec d} (hk : k ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    ‖Kflat ε W f0hat u k - Kern W f0hat u k‖
      ≤ (if latticeNorm k ≤ ε⁻¹ then ε * C_W' * G0 * GammaStarMoment d 1 0 P.lam1 P.sstar
          else C_W' * G0 * jbr (latticeNorm k * u))
        * (latticeNorm k)⁻¹ * Real.exp (-(P.lam1 * jbr (latticeNorm k * u) ^ P.sstar)) := by
  classical
  have hkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one (one_le_latticeNorm hk)
  have hWk : ‖W k‖ ≤ C_W' * latticeNorm k ^ (-2 : ℝ) := hW' k hk
  have hG : (0 : ℝ) ≤ G0 := by
    have h0 := hG0 0
    have hnn : (0 : ℝ) ≤ Real.exp (P.lam1 * jbr (0 : EuclideanSpace ℝ (Fin d)) ^ P.sstar)
        * (‖f0hat 0‖ + jbr (0 : EuclideanSpace ℝ (Fin d)) * ‖gradf0hat 0‖) := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      exact add_nonneg (norm_nonneg _) (mul_nonneg (jbr_pos _).le (norm_nonneg _))
    linarith
  have hCW : (0 : ℝ) ≤ C_W' := by
    by_contra hcon
    have hneg : C_W' < 0 := not_le.mp hcon
    have hpow : (0 : ℝ) < latticeNorm k ^ (-2 : ℝ) := Real.rpow_pos_of_pos hkpos _
    nlinarith [norm_nonneg (W k), hWk, hpow, hneg]
  by_cases hcut : latticeNorm k ≤ ε⁻¹
  · rw [if_pos hcut]
    exact norm_Kflat_sub_Kern_le_of_le P hε0 hε1 W hgrad hG0 hG hk hWk hCW hcut hu
  · rw [if_neg hcut]
    exact norm_Kflat_sub_Kern_le_of_lt P W hG0 hG hk hWk hCW (not_le.mp hcut) hu

end LandauDamping.Density

