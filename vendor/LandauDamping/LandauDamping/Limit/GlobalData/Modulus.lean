import AnalysisBase.FunctionSpaces.GevreyGaussianScalar
import LandauDamping.Gevrey.GlobalClosure.EnerModulus
import LandauDamping.Limit.Existence.Gevrey.Fields
import LandauDamping.Limit.Profile.Solution

/-!
# P22 Layer C — `GlobalDataEner.hmod` at a constructed `Limit.RegProfileSolution`

`LandauDamping.GlobalDataEner`'s continuity field is `LandauDamping.EnerModulus`, the source's own
term `I(t) → 0` of `lem:P14-pointwise-cont`. `Gevrey/GlobalClosure/EnerModulus.lean` landed two
*sufficient conditions* for it and no proof of it: `DEC-P19-ener-modulus` records that what is owed
is a proof **from a solution**, not from a function space. This module discharges that at the
solution P22 Layer A constructs (`Limit/GlobalData/Solution.lean`).

## The two items

* **C1** `weightedCoeffSq_ne_top_of_gevBound` — a Gevrey envelope at **any** positive radius
  `λ'` makes the Sobolev–Gevrey coefficient square finite at **every** nonnegative weight radius
  `μ`. The radius `μ` is genuinely arbitrary, and that is not an accident of bookkeeping: the
  weight's Gevrey exponent is `P.s` and the envelope's is `P.sstar`, and `LDParameters.hs` makes
  the first strictly smaller. So `e^{μ⟨k,η⟩^{P.s} − λ'⟨k,η⟩^{P.sstar}}` decays like a stretched
  exponential for every `μ`, however large. This is what lets Layer A's envelope — delivered at the
  strictly smaller `Limit.gevUpgradeRadius P τ` — feed a finiteness statement at the fixed `P.lam1`,
  which is what `LandauDamping.enerModulus_of_gevrey_continuity`'s `hfin1` asks for.
* **C2** `enerModulus_of_solution` — the modulus of continuity itself (moved to
  `Limit/GlobalData/ModulusSolution.lean`, which needs the same-exponent estimate), at a
  `Limit.RegProfileSolution`.

## How C2 consumes Layer A's `tau`-GRADED Gevrey constant

`DEC-P22-layerA-gevrey-constant-graded`. The blueprint printed C2's Gevrey hypothesis at a single
real `G`, uniform in the time. **Layer A does not deliver that and cannot**: the eighth conjunct of
`Limit.exists_regProfileSolution_globalData13_unconditional` is stated at the explicit
`Limit.gevFamilyConst d hε P (gevUpgradeRadius P tau) (glueIndex tau) C_W (barrierHi … 0) Gf0 Gin
tau (barrierHi …)`, a function of `tau` through five separate slots (the radius, the covering
horizon, the barrier's order-`0` slice, the elapsed time, and the barrier itself).

`hgev` is therefore taken in the **window-uniform** shape

    ∀ T, ∃ λ' G, 0 < λ' ∧ ∀ t ∈ [0, T], ∀ |α| ≤ ⌊m⌋, GevBound λ' P.sstar G (S.a t α) ,

i.e. one radius and one constant per compact forward window, with the constants bound *outside* the
time quantifier. This is what the proof actually needs and it is strictly weaker than the printed
uniform `G` (take `λ' G` independent of `T`), so C2 is strictly stronger than the blueprint's
version. Two places consume it, and each needs only a window:

* `hfin1` is asked at an arbitrary pair `t, u ≥ 0`; the window `[0, max t u]` covers both, and
  `Limit.GevBound.sub` turns the two envelopes into one at `G + G` for the increment;
* `hcont` is a dominated-convergence argument at a base point `t₀ ≥ 0`; the window `[0, t₀ + 1]` is
  a neighbourhood of `t₀` **within** `Set.Ici 0`, so a single majorant serves there.

The graded constant therefore causes **no** friction in this layer: nothing here inspects the
constant's shape, only that one exists per window. What it does is move an obligation — a caller
instantiating C2 at Layer A's solution must exhibit, per horizon, a lower bound for
`Limit.gevUpgradeRadius P tau` and an upper bound for `Limit.gevFamilyConst … tau …` on `[0, T]`.
Both are monotonicity facts about landed definitions, not analysis, and neither is proved here.

## The proof of `hcont`, and why it is not the source's

The source proves `I(t) → 0` from `f_ε ∈ C¹([0,∞); X_*)`. This module has no `X_*` curve — the
constructed solution is a coefficient family — so the route is the source's **own** `II(t)`
technique applied to `I`: dominated convergence in `(k, η)` against the counting-times-Lebesgue
measure `CylinderFourier.coeffMeasure d d`, with

* the pointwise limit from `RegProfileSolution.heqn`, whose `HasDerivAt` at `t₀ ≥ 0` gives
  `ContinuousAt` of `s ↦ S.a s α k η` — a two-sided statement, so no one-sided care is needed;
* the majorant `K·e^{−λ'⟨k,η⟩^{P.sstar}}` from the window-uniform envelope through C1's own
  pointwise workhorse, finite by the same lattice-sum-times-fibre-integral split C1 runs on.

The `∀ᶠ`-shaped hypotheses of Mathlib's filter-indexed dominated convergence want a *measurable*
integrand, while `RegProfileSolution.hmeas` supplies only `AEStronglyMeasurable`; the a.e. version
is `ℕ`-indexed. The reduction is `Filter.tendsto_iff_seq_tendsto` (the neighbourhood filter is
countably generated) followed by clamping the test sequence into the window,
`y n = if x n ∈ [0, t₀+1] then x n else t₀`, which is eventually equal to `x` and so changes no
limit. That keeps the domination hypothesis in the `∀ n` shape the a.e. version needs.

## Interval and regime

The forward half-line `Set.Ici (0 : ℝ)` throughout, at the truncated multi-index range
`MultiIndex.multiIndexLeDeg d ⌊P.m⌋` — the range `Limit.RegProfileSolution.heqn` itself is asserted
on (`GATE P20-B` branch (B-γ)). C1 is at every `d`, every `μ ≥ 0`, every `λ' > 0` and every
coefficient field; it is *not* restricted to a moment family or to a solution.

## Source

`IntakeTex/P14_global_bootstrap_closure_pedantic.tex`, `lem:P14-pointwise-cont`, term `I(t)`;
`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile`, for the solution
concept the modulus is proved at.

## Main declarations

* `tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top` -- the stretched-exponential majorant is
  summable-integrable on the lattice-times-fibre index.
* `exists_sobolevGevreyWeight_gevBound_exp_le`, `exists_sq_sobolevGevreyWeight_gevBound_exp_le` --
  the pointwise workhorse, at an arbitrary weight radius.
* `weightedCoeffSq_ne_top_of_gevBound` -- item C1.
* item C2's `enerModulus_of_solution` now lives in `Limit/GlobalData/ModulusSolution.lean`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The majorant, and its finite mass -/

/-- **The stretched-exponential majorant has finite lattice-sum-times-fibre-integral mass.**

    ∑_k ∫ C·e^{−gap·⟨k,η⟩^{s}} dη < ∞   for  C ≥ 0, gap > 0, s > 0 .

The bracket split `Limit.half_add_le_mixedBracket_rpow` turns `gap⟨k,η⟩^{s}` into
`(gap/2)(|k|^{s} + ⟨η⟩^{s})`, after which `Limit.summable_exp_neg_latticeNorm_rpow` sums the lattice
and `Limit.integrable_exp_neg_jbr_rpow` integrates the fibre. This is
`Limit.weightedCoeffSq_gevrey_of_gevBound_ne_top`'s tail, extracted at a free constant and a free
rate so that both item C1 and item C2's dominating function read it once.

Interval and regime: every `d`, every `C ≥ 0`, every `gap > 0` and every `s > 0`; no relation to
`LDParameters` is used, and in particular the rate is **not** tied to `Limit.gevUpgradeGap`.

Faithfulness: exact (helper; no source label). -/
theorem tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top {C gap s : ℝ}
    (hC : 0 ≤ C) (hgap : 0 < gap) (hs : 0 < s) :
    (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (C * Real.exp (-(gap * mixedBracket k η ^ s)))) ≠ ⊤ := by
  have hhalf : (0 : ℝ) < gap / 2 := by linarith
  -- the fibre integral
  set I : ℝ≥0∞ := ∫⁻ η : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (Real.exp (-(gap / 2 * jbr η ^ s))) with hIdef
  have hIfin : I ≠ ⊤ := by
    rw [hIdef, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_jbr_rpow (d := d) hhalf hs)
      (Filter.Eventually.of_forall fun η => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  -- the lattice sum
  have hlat : Summable (fun k : LatticeVec d =>
      C * Real.exp (-(gap / 2 * latticeNorm k ^ s))) :=
    (summable_exp_neg_latticeNorm_rpow (d := d) hhalf hs).mul_left C
  -- the pointwise split
  have hptw : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      C * Real.exp (-(gap * mixedBracket k η ^ s))
        ≤ C * Real.exp (-(gap / 2 * latticeNorm k ^ s))
            * Real.exp (-(gap / 2 * jbr η ^ s)) := by
    intro k η
    have hsplit := half_add_le_mixedBracket_rpow (d := d) hs.le k η
    have hexp : Real.exp (-(gap * mixedBracket k η ^ s))
        ≤ Real.exp (-(gap / 2 * latticeNorm k ^ s)) * Real.exp (-(gap / 2 * jbr η ^ s)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hsplit, hgap]
    calc C * Real.exp (-(gap * mixedBracket k η ^ s))
        ≤ C * (Real.exp (-(gap / 2 * latticeNorm k ^ s))
            * Real.exp (-(gap / 2 * jbr η ^ s))) := mul_le_mul_of_nonneg_left hexp hC
      _ = C * Real.exp (-(gap / 2 * latticeNorm k ^ s))
            * Real.exp (-(gap / 2 * jbr η ^ s)) := by ring
  have hmain : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (C * Real.exp (-(gap * mixedBracket k η ^ s))))
      ≤ (∑' k : LatticeVec d,
          ENNReal.ofReal (C * Real.exp (-(gap / 2 * latticeNorm k ^ s)))) * I := by
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun k => ?_
    calc ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (C * Real.exp (-(gap * mixedBracket k η ^ s)))
        ≤ ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (C * Real.exp (-(gap / 2 * latticeNorm k ^ s))
              * Real.exp (-(gap / 2 * jbr η ^ s))) :=
          lintegral_mono fun η => ENNReal.ofReal_le_ofReal (hptw k η)
      _ = ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (C * Real.exp (-(gap / 2 * latticeNorm k ^ s)))
              * ENNReal.ofReal (Real.exp (-(gap / 2 * jbr η ^ s))) := by
          refine lintegral_congr fun η => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (C * Real.exp (-(gap / 2 * latticeNorm k ^ s))) * I :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top ?_ hmain
  refine ENNReal.mul_ne_top ?_ hIfin
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hlat]
  exact ENNReal.ofReal_ne_top

/-! ## The pointwise workhorse, at an ARBITRARY weight radius -/

/-- **The Sobolev–Gevrey weight is beaten by a Gevrey envelope at every weight radius**, with a
stretched-exponential margin:

    Ψ_{σ+1,μ,s}(k,η)·‖c(k,η)‖ ≤ K·e^{−(λ'/2)⟨k,η⟩^{s_*}} ,

for **any** `μ ≥ 0` and **any** `λ' > 0`, with `K` bound outside `c`, `k` and `η`.

⚠ **This is not `Limit.weighted_gevBound_le` with the radii renamed.** That lemma runs on the
*radius* surplus `λ'(τ) − λ†(τ) = 3δ(τ)/2` and is therefore confined to the pair
`(gevUpgradeRadius P τ, lam P τ)`; a weight radius exceeding the envelope's — which is exactly the
case here, since `P.lam1 > gevUpgradeRadius P τ` — is out of its reach. What replaces the radius
surplus is the **exponent gap** `P.s < P.sstar` (`LDParameters.hs`): at `ρ = P.s/P.sstar < 1`,
`AnalysisBase`'s `GevreyGaussianScalar.rpow_le_mul_add_const` gives
`⟨k,η⟩^{P.s} = (⟨k,η⟩^{P.sstar})^{ρ} ≤ δ⟨k,η⟩^{P.sstar} + C_ρ` at an arbitrarily small `δ`, and
`δ := λ'/(4(μ+1))` makes `μ·δ ≤ λ'/4` whatever `μ` is. Of the envelope's `λ'`, one quarter is spent
buying the weight's Gevrey factor, one quarter absorbs the Sobolev factor `⟨k,η⟩^{σ+1}` through
`Analysis.rpow_mul_exp_neg_rpow_le`, and the remaining half is the conclusion's margin.

The constant is `max G 0 · e^{μ C_ρ} · polyGevAbsorbConst (σ+1) (λ'/4) s_*`; `max G 0` rather than
`G` only because `K` must be produced before any `c` is in hand, and `Limit.GevBound.nonneg` needs
one.

Interval and regime: every `d`, every `μ ≥ 0`, every `λ' > 0`, every real `G`, every coefficient
field. `P.s`, `P.sstar` and `P.sigma + 1` are the parameters' own; `0 < P.sstar` and
`0 ≤ P.sigma + 1` come from `LDParameters`.

Faithfulness: exact (helper; no source label). -/
theorem exists_sobolevGevreyWeight_gevBound_exp_le (P : LDParameters d) {mu lam' : ℝ}
    (hmu : 0 ≤ mu) (hlam' : 0 < lam') (G : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : MixedCoeffField d d, GevBound lam' P.sstar G c →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        sobolevGevreyWeight (P.sigma + 1) mu P.s k η * ‖c k η‖
          ≤ K * Real.exp (-(lam' / 2 * mixedBracket k η ^ P.sstar)) := by
  have hs0 : (0 : ℝ) < P.sstar := by
    have h1 := P.hs_lo
    have h2 := P.hs
    linarith
  have hslo : (0 : ℝ) < P.s := by have h1 := P.hs_lo; linarith
  have hsig : (0 : ℝ) ≤ P.sigma + 1 := by
    have h1 := P.hsigma
    have h2 := P.hb
    have h3 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  set rho : ℝ := P.s / P.sstar with hrhodef
  have hrho0 : 0 ≤ rho := (div_pos hslo hs0).le
  have hrho1 : rho < 1 := by rw [hrhodef, div_lt_one hs0]; exact P.hs
  have hden : (0 : ℝ) < 4 * (mu + 1) := by linarith
  set delta : ℝ := lam' / (4 * (mu + 1)) with hdeltadef
  have hdelta : 0 < delta := div_pos hlam' hden
  obtain ⟨Cr, hCr0, hCr⟩ := GevreyGaussianScalar.rpow_le_mul_add_const hrho0 hrho1 hdelta
  set A : ℝ := polyGevAbsorbConst (P.sigma + 1) (lam' / 4) P.sstar with hAdef
  have hA0 : 0 ≤ A := polyGevAbsorbConst_nonneg hsig (by linarith) hs0.le
  have hG0 : (0 : ℝ) ≤ max G 0 := le_max_right _ _
  -- `mu·δ ≤ λ'/4`: the whole point of the `mu + 1` in the denominator
  have hmudelta : mu * delta ≤ lam' / 4 := by
    have hdmul : delta * (4 * (mu + 1)) = lam' := by rw [hdeltadef]; field_simp
    have hmul : mu * delta * (4 * (mu + 1)) ≤ lam' / 4 * (4 * (mu + 1)) := by
      have e1 : mu * delta * (4 * (mu + 1)) = mu * lam' := by rw [← hdmul]; ring
      have e2 : lam' / 4 * (4 * (mu + 1)) = lam' * (mu + 1) := by ring
      rw [e1, e2]
      nlinarith [hlam'.le, hmu]
    exact le_of_mul_le_mul_right hmul hden
  refine ⟨max G 0 * Real.exp (mu * Cr) * A,
    mul_nonneg (mul_nonneg hG0 (Real.exp_pos _).le) hA0, ?_⟩
  intro c hc k η
  set B : ℝ := mixedBracket k η ^ P.sstar with hBdef
  have hB0 : (0 : ℝ) ≤ B := Real.rpow_nonneg (mixedBracket_nonneg k η) _
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ (P.sigma + 1) :=
    Real.rpow_nonneg (mixedBracket_nonneg k η) _
  -- the envelope, rearranged
  have hc' : Real.exp (lam' * B) * ‖c k η‖ ≤ max G 0 := le_trans (hc k η) (le_max_left _ _)
  have hnorm : ‖c k η‖ ≤ max G 0 * Real.exp (-(lam' * B)) := by
    have hpos : (0 : ℝ) < Real.exp (lam' * B) := Real.exp_pos _
    rw [← le_div_iff₀' hpos] at hc'
    refine hc'.trans (le_of_eq ?_)
    rw [Real.exp_neg]
    field_simp
  -- the exponent trade `s ↦ s_*`, which is where `P.s < P.sstar` is spent
  have hpow : B ^ rho = mixedBracket k η ^ P.s := by
    rw [hBdef, ← Real.rpow_mul (mixedBracket_nonneg k η)]
    congr 1
    rw [hrhodef]
    field_simp
  have hCB : mixedBracket k η ^ P.s ≤ delta * B + Cr := by
    rw [← hpow]; exact hCr B hB0
  have hs_le : mu * mixedBracket k η ^ P.s ≤ lam' / 4 * B + mu * Cr := by
    have h1 : mu * mixedBracket k η ^ P.s ≤ mu * (delta * B + Cr) :=
      mul_le_mul_of_nonneg_left hCB hmu
    nlinarith [mul_le_mul_of_nonneg_right hmudelta hB0]
  have hexp : Real.exp (mu * mixedBracket k η ^ P.s)
      ≤ Real.exp (mu * Cr) * Real.exp (lam' / 4 * B) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  -- the Sobolev factor is absorbed by a quarter of the envelope's radius
  have habs : mixedBracket k η ^ (P.sigma + 1) * Real.exp (-(lam' / 4 * B)) ≤ A := by
    rw [hAdef, polyGevAbsorbConst]
    exact Analysis.rpow_mul_exp_neg_rpow_le (p := P.sigma + 1) (lam := lam' / 4) (s := P.sstar)
      (u := mixedBracket k η) hsig (by linarith) hs0 (mixedBracket_nonneg k η)
  have hid : Real.exp (lam' / 4 * B) * Real.exp (-(lam' * B))
      = Real.exp (-(lam' / 4 * B)) * Real.exp (-(lam' / 2 * B)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hweight : sobolevGevreyWeight (P.sigma + 1) mu P.s k η
      = mixedBracket k η ^ (P.sigma + 1) * Real.exp (mu * mixedBracket k η ^ P.s) := rfl
  rw [hweight]
  calc mixedBracket k η ^ (P.sigma + 1) * Real.exp (mu * mixedBracket k η ^ P.s) * ‖c k η‖
      ≤ mixedBracket k η ^ (P.sigma + 1) * (Real.exp (mu * Cr) * Real.exp (lam' / 4 * B))
          * (max G 0 * Real.exp (-(lam' * B))) := by
        have h1 : mixedBracket k η ^ (P.sigma + 1) * Real.exp (mu * mixedBracket k η ^ P.s)
            ≤ mixedBracket k η ^ (P.sigma + 1)
              * (Real.exp (mu * Cr) * Real.exp (lam' / 4 * B)) :=
          mul_le_mul_of_nonneg_left hexp hw0
        exact mul_le_mul h1 hnorm (norm_nonneg _) (mul_nonneg hw0 (by positivity))
    _ = max G 0 * Real.exp (mu * Cr)
          * (mixedBracket k η ^ (P.sigma + 1) * Real.exp (-(lam' / 4 * B)))
          * Real.exp (-(lam' / 2 * B)) := by
        rw [show mixedBracket k η ^ (P.sigma + 1)
              * (Real.exp (mu * Cr) * Real.exp (lam' / 4 * B))
              * (max G 0 * Real.exp (-(lam' * B)))
            = max G 0 * Real.exp (mu * Cr) * mixedBracket k η ^ (P.sigma + 1)
              * (Real.exp (lam' / 4 * B) * Real.exp (-(lam' * B))) from by ring, hid]
        ring
    _ ≤ max G 0 * Real.exp (mu * Cr) * A * Real.exp (-(lam' / 2 * B)) := by
        have hlead : (0 : ℝ) ≤ max G 0 * Real.exp (mu * Cr) :=
          mul_nonneg hG0 (Real.exp_pos (mu * Cr)).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hlead)
          (Real.exp_pos (-(lam' / 2 * B))).le

/-- **The squared form of the workhorse**, which is the shape both consumers actually read: the
weighted coefficient square's integrand, and the dominating function of item C2's dominated
convergence, are both `Ψ²‖·‖²`. Squaring the previous bound and folding `e^{-(λ'/2)B}·e^{-(λ'/2)B}`
into `e^{-λ'B}`; the constant is the square of the previous one.

Faithfulness: exact (helper; no source label). -/
theorem exists_sq_sobolevGevreyWeight_gevBound_exp_le (P : LDParameters d) {mu lam' : ℝ}
    (hmu : 0 ≤ mu) (hlam' : 0 < lam') (G : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : MixedCoeffField d d, GevBound lam' P.sstar G c →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        sobolevGevreyWeight (P.sigma + 1) mu P.s k η ^ 2 * ‖c k η‖ ^ 2
          ≤ K * Real.exp (-(lam' * mixedBracket k η ^ P.sstar)) := by
  obtain ⟨K, _hK0, hK⟩ := exists_sobolevGevreyWeight_gevBound_exp_le P hmu hlam' G
  refine ⟨K ^ 2, sq_nonneg K, fun c hc k η => ?_⟩
  have h1 := hK c hc k η
  have hsq : (K * Real.exp (-(lam' / 2 * mixedBracket k η ^ P.sstar))) ^ 2
      = K ^ 2 * Real.exp (-(lam' * mixedBracket k η ^ P.sstar)) := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  rw [← mul_pow]
  calc (sobolevGevreyWeight (P.sigma + 1) mu P.s k η * ‖c k η‖) ^ 2
      ≤ (K * Real.exp (-(lam' / 2 * mixedBracket k η ^ P.sstar))) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg (sobolevGevreyWeight_pos _ _ _ k η).le (norm_nonneg _)) h1 2
    _ = K ^ 2 * Real.exp (-(lam' * mixedBracket k η ^ P.sstar)) := hsq

/-! ## Item C1 — finiteness at an ARBITRARY weight radius -/

/-- **P22 item C1 — a Gevrey envelope at any positive radius makes the Sobolev–Gevrey coefficient
square finite at every nonnegative weight radius.**

    𝓜_{Ψ_{σ+1,μ,s}}(c) = ∑_k ∫ Ψ²‖c‖² dη ≠ ⊤   whenever  GevBound λ' s_* G c,  λ' > 0,  μ ≥ 0 .

**The weight radius `μ` is arbitrary**, and that is the single most useful thing about this lemma.
`Limit.weightedCoeffSq_gevrey_of_gevBound_ne_top` is the landed statement of the same kind, but it
is pinned to the pair `(gevUpgradeRadius P τ, lam P τ)` and so cannot reach the *fixed* radius
`P.lam1` that `LandauDamping.enerModulus_of_gevrey_continuity`'s `hfin1` asks for — indeed
`lam P τ < P.lam1` on the forward half-line, so the landed lemma is on the wrong side. The exponent
gap `P.s < P.sstar` is what makes every `μ` admissible; see
`Limit.exists_sobolevGevreyWeight_gevBound_exp_le`.

⚠ **Three hypotheses of the blueprint's printed signature are not taken.** `0 ≤ G` is
`Limit.GevBound.nonneg`; `P.s < P.sstar` is the field `LDParameters.hs`; and the measurability of
`CylinderFourier.mixedCoeffUncurry c` is not used at all, because the proof is a pointwise
comparison under `∑'`/`∫⁻` (through `weightedCoeffSq_eq_tsum_lintegral_ofReal`) rather than an
integral comparison. Dropping them makes the statement strictly stronger and costs no caller
anything.

Interval and regime: every `d`, every `μ ≥ 0`, every `λ' > 0`, every real `G`, every coefficient
field — no time, no multi-index, no solution.

Faithfulness: exact. -/
theorem weightedCoeffSq_ne_top_of_gevBound (P : LDParameters d) {mu lam' G : ℝ}
    (hmu : 0 ≤ mu) (hlam' : 0 < lam') {c : MixedCoeffField d d}
    (h : GevBound lam' P.sstar G c) :
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) mu P.s) (mixedCoeffUncurry c) ≠ ⊤ := by
  have hs0 : (0 : ℝ) < P.sstar := by
    have h1 := P.hs_lo
    have h2 := P.hs
    linarith
  obtain ⟨K, hK0, hK⟩ := exists_sq_sobolevGevreyWeight_gevBound_exp_le P hmu hlam' G
  rw [weightedCoeffSq_eq_tsum_lintegral_ofReal
    (fun k η => (sobolevGevreyWeight_pos _ _ _ k η).le)]
  have hle : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) mu P.s k η ^ 2
          * ‖mixedCoeffUncurry c (k, η)‖ ^ 2))
      ≤ ∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (K * Real.exp (-(lam' * mixedBracket k η ^ P.sstar))) :=
    ENNReal.tsum_le_tsum fun k =>
      lintegral_mono fun η => ENNReal.ofReal_le_ofReal (hK c h k η)
  exact ne_top_of_le_ne_top
    (tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) (C := K) hK0 hlam' hs0) hle

end

end Limit

end LandauDamping
