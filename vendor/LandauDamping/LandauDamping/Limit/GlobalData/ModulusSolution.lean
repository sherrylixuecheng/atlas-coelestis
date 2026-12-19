import LandauDamping.Limit.GlobalData.ModulusSameExponentClass
import LandauDamping.Gevrey.GlobalClosure.EnerModulus

/-!
# P22 Layer C item C2 — `GlobalDataEner.hmod` at the constructed solution

`Limit/GlobalData/Modulus.lean` holds Layer C's envelope workhorse and its finiteness corollary;
this file holds the one theorem that spends them at a `Limit.RegProfileSolution`, by dominated
convergence in the coefficient variable.

It is a separate module for an import reason that is also a mathematical one. The estimate C2 now
runs on is `Limit.exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class`
(`Limit/GlobalData/ModulusSameExponentClass.lean`), **not** the pinned
`Limit.exists_sq_sobolevGevreyWeight_gevBound_exp_le` next door, which is false once the envelope's
exponent and the weight's agree (`MATH-MAIN-same-exponent`). The same-exponent file sits downstream
of `Modulus.lean`, so C2 has to sit downstream of it too.

## The one substantive change the same exponent forces: the dominating radius

The fixed dominating weight radius used to be `P.lam1`, admissible because the exponent gap made
*every* weight radius admissible against an envelope at any positive radius. At a single exponent
the weight radius must sit **strictly below** the envelope's, and the solution carrier's envelope
lives strictly below `P.lam1` — so `P.lam1` is exactly the one radius that is *not* available.

`lam P 0` is, and it dominates `lam P t` on the whole forward half-line
(`LandauDamping.lam_le_lam_zero`), which is all the modulus route needs:
`LandauDamping.enerModulus_of_gevrey_continuity_at` is
`LandauDamping.enerModulus_of_gevrey_continuity` with the dominating radius freed from `P.lam1` for
exactly this reason. `hgev`'s radius gap `lam P 0 < lam'` is what
`Limit.gevWindow_of_solution` supplies, at `Limit.gevWindowRadius P = (lam P 0 + P.lam1)/2`.

## Interval and regime

`Set.Ici (0 : ℝ)` for the base point and for `hgev`'s windows; the truncated multi-index range
`MultiIndex.multiIndexLeDeg d ⌊P.m⌋`. Every `d`, every `ε`, every `W`.

## Source

`IntakeTex/P14_global_bootstrap_closure_pedantic.tex`, `lem:P14-pointwise-cont`.

## Main theorem

* `enerModulus_of_solution` -- item C2, i.e. `GlobalDataEner.hmod`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Item C2 — `GlobalDataEner.hmod` at the solution -/

/-- **P22 item C2 — the modulus of continuity of `EnergyBootstrap.enerFun` at a
`Limit.RegProfileSolution`.** This is `LandauDamping.GlobalDataEner.hmod`, i.e. the source's term
`I(t) → 0` of `lem:P14-pointwise-cont`, proved from the solution rather than assumed:

    ∀ t₀ ≥ 0, ∀ |α| ≤ ⌊m⌋,  ‖a(t,α) − a(t₀,α)‖_{𝖡(t)} → 0   as  t → t₀  within  [0, ∞) .

`DEC-P19-ener-modulus` records that this repository proved two *sufficient conditions* for
`LandauDamping.EnerModulus` and no instance of it; this is the first instance, and its only
hypothesis about the solution is a Gevrey envelope.

## `hgev`, and how it consumes Layer A's `tau`-graded constant

`DEC-P22-layerA-gevrey-constant-graded`. The blueprint printed this hypothesis at a single real `G`,
uniform in the time. Layer A's `Limit.exists_regProfileSolution_globalData13_unconditional` delivers
its Gevrey conjunct at the explicit `Limit.gevFamilyConst … tau …`, read at the covering horizon's
slice of `Limit.barrierHi` — a function of `tau` through five slots — and a `tau`-uniform Gevrey
constant is not attainable from the landed machinery at all (`MATH-P20-gevrey-upgrade`). So `hgev`
is taken **window-uniform** instead: one radius and one constant per compact forward window
`[0, T]`, with both bound *outside* the time quantifier. That is strictly weaker than the printed
uniform form, hence this theorem is strictly stronger, and it is exactly what the proof needs — the
two consumers are `hfin1` (which reads the window `[0, max t u]`) and the dominated convergence
(which reads `[0, t₀ + 1]`, a neighbourhood of `t₀` within `Set.Ici 0`).

**What this costs, and who pays it.** Nothing in this proof inspects the constant's shape, so the
grading causes no friction here. It leaves an obligation for whoever instantiates C2 at Layer A's
solution: exhibit, per horizon `T`, a positive lower bound for `Limit.gevUpgradeRadius P tau` and a
finite upper bound for `Limit.gevFamilyConst … tau …` on `[0, T]`. Both are monotonicity facts about
landed definitions — `Limit.glueIndex` is a step function of `|tau|` and `Limit.lam` is antitone on
the half-line — and neither is proved in this module.

## The rest of the hypothesis list

Everything else comes from the structure: `hmeas` is `RegProfileSolution.hmeas`, and the pointwise
limit is `RegProfileSolution.heqn`'s `HasDerivAt.continuousAt`. `hfin1` is the same-exponent finiteness lemma applied to the
increment, at the **fixed** radius `lam P 0` rather than at the moving `lam P t`; that is
legitimate because `lam P t ≤ lam P 0` on the forward half-line and the envelope's radius `lam'`
strictly exceeds `lam P 0`.

Interval and regime: `Set.Ici (0 : ℝ)` for the base point and for `hgev`'s windows; the truncated
multi-index range `MultiIndex.multiIndexLeDeg d ⌊P.m⌋`, which is
`Limit.RegProfileSolution.heqn`'s own (`GATE P20-B` branch (B-γ)) and not a narrowing introduced
here. Every `d`, every `ε`, every `W`.

Faithfulness: weaker: the Lean predicate `LandauDamping.EnerModulus` is the `I(t) → 0` term of
`lem:P14-pointwise-cont` only — the `II(t)` term and the assembled continuity of `g_α` are
`LandauDamping.continuousOn_gevreyNormB_fixed` / `..._curve` — it is asserted on the truncated range
`|α| ≤ ⌊m⌋` where the source fixes any `|α| ≤ m`, and the source's route through
`f_ε ∈ C¹([0,∞); X_*)` is replaced by the window-uniform Gevrey envelope `hgev`, which is an added
hypothesis about the solution. -/
theorem enerModulus_of_solution (P : LDParameters d) {ε : ℝ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P ε W)
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α)) :
    EnerModulus P (fun t α => mixedCoeffUncurry (S.a t α)) (Nat.floor P.m) := by
  have hs0 : (0 : ℝ) < P.s := s_pos P
  set Psi : MixedWeight d d := sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s with hPsidef
  have hPsinn : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), 0 ≤ Psi k η :=
    fun k η => (sobolevGevreyWeight_pos _ _ _ k η).le
  have hPsimeas : ∀ k : LatticeVec d, Measurable (Psi k) :=
    fun k => measurable_sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s k
  have hPsiU : Measurable fun p : CoeffIndex d d => Psi p.1 p.2 :=
    measurable_weight_uncurry hPsimeas
  -- the integrand's a.e.-measurability, at any coefficient field the solution supplies
  have hint : ∀ b : MixedCoeffField d d,
      AEStronglyMeasurable (mixedCoeffUncurry b) (coeffMeasure d d) →
      AEMeasurable (fun p : CoeffIndex d d =>
        ENNReal.ofReal (Psi p.1 p.2 ^ 2 * ‖mixedCoeffUncurry b p‖ ^ 2)) (coeffMeasure d d) := by
    intro b hb
    exact (((hPsiU.pow_const 2).aemeasurable).mul
      ((hb.norm.aemeasurable).pow_const 2)).ennreal_ofReal
  -- the functional as one lower Lebesgue integral against `coeffMeasure`
  have hWeq : ∀ b : MixedCoeffField d d,
      AEStronglyMeasurable (mixedCoeffUncurry b) (coeffMeasure d d) →
      weightedCoeffSq Psi (mixedCoeffUncurry b)
        = ∫⁻ p, ENNReal.ofReal (Psi p.1 p.2 ^ 2 * ‖mixedCoeffUncurry b p‖ ^ 2)
            ∂(coeffMeasure d d) := by
    intro b hb
    rw [weightedCoeffSq_eq_tsum_lintegral_ofReal hPsinn,
      lintegral_coeffMeasure_eq_tsum_lintegral (hint b hb)]
  -- `hfin1`: the increment's Gevrey functional at the fixed radius `λ₁` is finite
  have hfin1 : ∀ t ∈ Set.Ici (0 : ℝ), ∀ u ∈ Set.Ici (0 : ℝ),
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s)
        (mixedCoeffUncurry (S.a t α) - mixedCoeffUncurry (S.a u α)) ≠ ⊤ := by
    intro t ht u hu α hα
    obtain ⟨lam', G, hlam', hGb⟩ := hgev (max t u)
    have hsub : GevBound lam' P.s (G + G) (S.a t α - S.a u α) :=
      (hGb t ⟨ht, le_max_left t u⟩ α hα).sub (hGb u ⟨hu, le_max_right t u⟩ α hα)
    have heq : mixedCoeffUncurry (S.a t α) - mixedCoeffUncurry (S.a u α)
        = mixedCoeffUncurry (S.a t α - S.a u α) := rfl
    rw [heq]
    exact weightedCoeffSq_ne_top_of_gevBound_sameExponent P hlam' hsub
  refine enerModulus_of_gevrey_continuity_at P (mu := lam P 0)
    (fun _ ht => lam_le_lam_zero P ht) _ hfin1 ?_
  intro t₀ ht₀ α hα
  -- the window `[0, t₀ + 1]`, on which one radius and one constant serve
  obtain ⟨lam', G, hlam', hGb⟩ := hgev (t₀ + 1)
  have ht₀' : t₀ ∈ Set.Icc (0 : ℝ) (t₀ + 1) := ⟨ht₀, by linarith⟩
  have hwnd : Set.Icc (0 : ℝ) (t₀ + 1) ∈ nhdsWithin t₀ (Set.Ici (0 : ℝ)) := by
    have h1 : Set.Iic (t₀ + 1) ∈ nhds t₀ := Iic_mem_nhds (by linarith)
    have h2 : Set.Ici (0 : ℝ) ∩ Set.Iic (t₀ + 1) ∈ nhdsWithin t₀ (Set.Ici (0 : ℝ)) :=
      Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds h1)
    rwa [Set.Ici_inter_Iic] at h2
  obtain ⟨K, hK0, hK⟩ :=
    exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class P
      (r := P.sigma + 1) (mu := lam P 0) hlam' (G + G)
  -- the dominating function, and its finite integral
  have hbndcont : ∀ k : LatticeVec d, Measurable fun η : EuclideanSpace ℝ (Fin d) =>
      K * Real.exp (-((lam' - lam P 0) / 2 * mixedBracket k η ^ P.s)) := by
    intro k
    exact (Measurable.exp
      (((continuous_mixedBracket_rpow P.s k).measurable.const_mul
        ((lam' - lam P 0) / 2)).neg)).const_mul K
  have hbndmeas : AEMeasurable (fun p : CoeffIndex d d =>
      ENNReal.ofReal (K * Real.exp (-((lam' - lam P 0) / 2 * mixedBracket p.1 p.2 ^ P.s))))
      (coeffMeasure d d) :=
    (measurable_weight_uncurry hbndcont).ennreal_ofReal.aemeasurable
  have hbndfin : ∫⁻ p : CoeffIndex d d,
      ENNReal.ofReal (K * Real.exp (-((lam' - lam P 0) / 2 * mixedBracket p.1 p.2 ^ P.s)))
      ∂(coeffMeasure d d) ≠ ⊤ := by
    rw [lintegral_coeffMeasure_eq_tsum_lintegral hbndmeas]
    exact tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) hK0 (by linarith) hs0
  -- the whole content: the functional of the increment tends to `0`
  have hmain : Filter.Tendsto
      (fun t => weightedCoeffSq Psi
        (mixedCoeffUncurry (S.a t α) - mixedCoeffUncurry (S.a t₀ α)))
      (nhdsWithin t₀ (Set.Ici (0 : ℝ))) (nhds 0) := by
    rw [Filter.tendsto_iff_seq_tendsto]
    intro x hx
    have hxw : ∀ᶠ n in Filter.atTop, x n ∈ Set.Icc (0 : ℝ) (t₀ + 1) := hx hwnd
    -- clamp the sequence into the window, which costs nothing in the limit
    set y : ℕ → ℝ := fun n => if x n ∈ Set.Icc (0 : ℝ) (t₀ + 1) then x n else t₀ with hydef
    have hy : ∀ n, y n ∈ Set.Icc (0 : ℝ) (t₀ + 1) := by
      intro n
      rw [hydef]
      dsimp only
      split_ifs with h
      · exact h
      · exact ht₀'
    have hyx : ∀ᶠ n in Filter.atTop, y n = x n := by
      filter_upwards [hxw] with n hn
      rw [hydef]
      dsimp only
      rw [if_pos hn]
    have hy0 : Filter.Tendsto y Filter.atTop (nhds t₀) :=
      (hx.mono_right nhdsWithin_le_nhds).congr' (hyx.mono fun n hn => hn.symm)
    have hmeasb : ∀ n : ℕ, AEStronglyMeasurable
        (mixedCoeffUncurry (S.a (y n) α - S.a t₀ α)) (coeffMeasure d d) :=
      fun n => (S.hmeas (y n) α).sub (S.hmeas t₀ α)
    have hgevb : ∀ n : ℕ, GevBound lam' P.s (G + G) (S.a (y n) α - S.a t₀ α) :=
      fun n => (hGb (y n) (hy n) α hα).sub (hGb t₀ ht₀' α hα)
    have hDCT := MeasureTheory.tendsto_lintegral_of_dominated_convergence'
      (μ := coeffMeasure d d)
      (F := fun n p => ENNReal.ofReal (Psi p.1 p.2 ^ 2
        * ‖mixedCoeffUncurry (S.a (y n) α - S.a t₀ α) p‖ ^ 2))
      (f := fun _ => (0 : ℝ≥0∞))
      (fun p => ENNReal.ofReal (K * Real.exp (-((lam' - lam P 0) / 2 * mixedBracket p.1 p.2 ^ P.s))))
      (fun n => hint _ (hmeasb n))
      (fun n => Filter.Eventually.of_forall fun p =>
        ENNReal.ofReal_le_ofReal (hK _ (hgevb n) p.1 p.2))
      hbndfin ?_
    · have hgoal_y : Filter.Tendsto (fun n => weightedCoeffSq Psi
          (mixedCoeffUncurry (S.a (y n) α) - mixedCoeffUncurry (S.a t₀ α)))
          Filter.atTop (nhds 0) := by
        simp only [lintegral_zero] at hDCT
        exact hDCT.congr fun n => (hWeq _ (hmeasb n)).symm
      refine hgoal_y.congr' ?_
      filter_upwards [hyx] with n hn
      simp only [Function.comp_apply, hn]
    · refine Filter.Eventually.of_forall fun p => ?_
      have hcts : ContinuousAt (fun s => S.a s α p.1 p.2) t₀ :=
        (S.heqn t₀ ht₀ α hα p.1 p.2).continuousAt
      have hconv : Filter.Tendsto (fun n => S.a (y n) α p.1 p.2) Filter.atTop
          (nhds (S.a t₀ α p.1 p.2)) := hcts.tendsto.comp hy0
      have h1 : Filter.Tendsto (fun n => S.a (y n) α p.1 p.2 - S.a t₀ α p.1 p.2)
          Filter.atTop (nhds 0) := by
        simpa using hconv.sub (tendsto_const_nhds (x := S.a t₀ α p.1 p.2))
      have h2 : Filter.Tendsto (fun n => Psi p.1 p.2 ^ 2
          * ‖S.a (y n) α p.1 p.2 - S.a t₀ α p.1 p.2‖ ^ 2) Filter.atTop (nhds 0) := by
        simpa using ((h1.norm).pow 2).const_mul (Psi p.1 p.2 ^ 2)
      simpa only [mixedCoeffUncurry, Pi.sub_apply, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal h2
  -- and back through `toReal` and `Real.sqrt`
  have htoReal : Filter.Tendsto
      (fun t => (weightedCoeffSq Psi
        (mixedCoeffUncurry (S.a t α) - mixedCoeffUncurry (S.a t₀ α))).toReal)
      (nhdsWithin t₀ (Set.Ici (0 : ℝ))) (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (a := (0 : ℝ≥0∞)) (by simp)).comp hmain
  simpa only [gevreyNormBAt_def, hPsidef, Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp htoReal

end

end Limit

end LandauDamping
