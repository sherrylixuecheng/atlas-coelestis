import Mathlib
import LandauDamping.Base.FieldTrace.PullbackField.ChainRule

/-!
# The pullback field: the phase-space bound, the divergence identity, and Lipschitz continuity

P00A `L7`/`M011`, `L8`/`M012`, `L9`/`M013`. Three deliverables and the `C¹` corollaries they run
on.

* **`pullbackField_WNinf_bound`** -- `prop:P00A-main-pullback-field`, `eq:P00A-main-pullback-field`,
  `eq:P00A-main-field-bound`: for every order `N` a constant `C > 0`, uniform in `t ∈ [0,T]` and in
  the data, with `‖𝓕_ε[h](t)‖_{W^{N,∞}_{z,v}} ≤ C‖h‖_{L²}`.
* **`shiftedDiv_pullbackField_eq_zero`** -- `eq:P00A-main-shifted-div`, `eq:P00A-shifted-div-free`,
  `eq:P00A-Dt-annihilates-pullback`: the shifted divergence `𝒣_t · 𝓕_ε[h](t)` vanishes
  identically. An **exact identity, no constant**.
* **`pullbackField_lipschitz_diff`** -- `eq:P00A-field-difference`: the same constant `C` bounds
  `‖𝓕_ε[a₁](t) - 𝓕_ε[a₂](t)‖_{W^{N,∞}_{z,v}}` by `C‖a₁-a₂‖_{L²}`, so the field-trace map is linear
  and Lipschitz on `L²_{z,v}`.

## Both bounds are free, given slice 8

Neither `L7` nor `L9` is an estimate. `L7` is the chain rule `pullback_iteratedPhaseDeriv` plus one
scalar inequality: `∂_z^α∂_v^β 𝓕 = t^{|β|}(∂_x^{α+β}E)(z+t•v)`, the derivative factor is bounded by
slice 8's `field_WNinf_bound` **at the single point** `z + t•v`, and `t^{|β|} ≤ (max 1 T)^N` for
`t ∈ [0,T]` and `|β| ≤ N`. The constant is `(max 1 T)^N · C_{L5}`. `L9` is `L7` applied to the
difference `a₁ - a₂`, which is `L²` by `MixedCoeffL2_sub`, so it reports the *same* constant.

**The "sup over unbounded `v` reduces to sup over `𝕋^d`" step (`Q-LA-6`) costs nothing here**, and
this is worth being precise about because it looks like it should be the hard part. The
`W^{N,∞}_{z,v}` norm is an `iSup` over all of `(z,v)`-space; the `W^{N,∞}_x` norm is an `iSup` over
all of `x`-space; and the chain rule sends each `(z,v)` to the single point `z + t•v` of `x`-space.
So the reduction is `le_supSobolevNorm` at that point -- a projection out of an `iSup`, not a
periodicity argument. No compact `v`-support is assumed anywhere, and `fourierMode_periodic` is
never needed.

## The constant is not uniform in `ε`

`C` is bound outside `a` and `t`, and depends only on `d, ε, q, γ_W, C_W, T, N`, exactly as `L7`
states. It blows up as `ε ↓ 0`, which the packet's opening paragraph declares to be intended.

## Two labels arrive from slice 8

The Stage-5 blueprint's label table put `eq:P00A-main-field-bound` and `eq:P00A-field-difference`
on slice 8's `field_WNinf_bound`. Opening them (P00A lines 19 and 230) shows both are stated on the
**pullback** `𝓕_ε[f](t,z,v) = E_ε[f](t,z+tv)` in `W^{N,∞}_{z,v}`, so they belong here:
`eq:P00A-main-field-bound` is the packet's headline restatement of
`prop:P00A-main-pullback-field` -- character for character the same display -- and
`eq:P00A-field-difference` is the estimate whose linearity half slice 8 recorded `partial` against
`field_sub`. Its `proved` row is `pullbackField_lipschitz_diff` below.

## Migration notes

* **The `C¹` corollaries stay at `Differentiable ℝ`**, not `ContDiff ℝ ∞`, matching `lemma_006` and
  the source. `shiftedDiv_pullbackField_eq_zero` therefore asks `field_component_contDiff` for
  `N = 1` only, even though the field is `C^∞`.
* **`|k| = latticeNorm k`** in the kernel-decay hypothesis `D7`, in place of the source's
  `Real.sqrt (latticeFreqSq k)`; the Stage-4 re-typing, threaded through unchanged.
* **`hγW : 0 ≤ γW` is passed through, not used.** `field_WNinf_bound` retains it as `_hγW` for
  faithfulness to the packet's statement of `D7`; `pullbackField_WNinf_bound` and
  `pullbackField_lipschitz_diff` genuinely need it only to hand it on.
* `pullbackField_sub` needs neither `hγW` nor a bound -- it is `field_sub` precomposed with
  `z + t•v` -- but the source states it with the full `D7` signature and it is kept, since
  `field_sub` itself carries those hypotheses.

## Provenance

`PDE/HarmonicAnalysis/FieldTrace/PullbackField.lean` lines 436-635 at TestProject tag
`phase4-reference` (`d806e17`).
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open Geometry
open CoordSobolev
open scoped BigOperators ContDiff ENNReal NNReal

namespace FieldTrace

noncomputable section

variable {d : ℕ}

/-! ## Single-derivative corollaries (`C¹`), consumed by `L7`/`L8` -/

/-- **`lem:P00A-pullback-chain-rule`, `eq:P00A-chain-rule`** (the `∇_v` half):
`∂_{v_j}[Φ(z + t v)] = t · (∂_{x_j} Φ)(z + t v)`. Translation in `z` then scaling in `v`, each a
single-step chain rule.

The packet asks `Φ ∈ C^{m+1}`; only `Differentiable ℝ Φ` is used, so the Lean hypothesis is
weaker. -/
theorem pullback_coordDerivX_v {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin d) {Φ : X d → F} (hΦ : Differentiable ℝ Φ) (t : ℝ) (z v : X d) :
    coordDerivX j (fun w => Φ (z + t • w)) v = t • coordDerivX j Φ (z + t • v) := by
  have hΨ : Differentiable ℝ (fun y : X d => Φ (z + y)) :=
    hΦ.comp ((differentiable_const z).add differentiable_id)
  calc coordDerivX j (fun w => Φ (z + t • w)) v
      = coordDerivX j (fun w => (fun y : X d => Φ (z + y)) (t • w)) v := rfl
    _ = t • coordDerivX j (fun y : X d => Φ (z + y)) (t • v) :=
          congrFun (coordDerivX_scaling j t hΨ) v
    _ = t • coordDerivX j Φ (z + t • v) := by
          congr 1
          rw [show (fun y : X d => Φ (z + y)) = (fun y => Φ (y + z))
                from by funext y; rw [add_comm],
              coordDerivX_translation j hΦ z]
          change coordDerivX j Φ (t • v + z) = coordDerivX j Φ (z + t • v)
          rw [add_comm]

/-- **`lem:P00A-pullback-chain-rule`, `eq:P00A-chain-rule`** (the `∇_z` half):
`∂_{z_j}[Φ(z + t v)] = (∂_{x_j} Φ)(z + t v)`. Pure translation, no factor. -/
theorem pullback_coordDerivX_z {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin d) {Φ : X d → F} (hΦ : Differentiable ℝ Φ) (t : ℝ) (z v : X d) :
    coordDerivX j (fun y => Φ (y + t • v)) z = coordDerivX j Φ (z + t • v) := by
  rw [coordDerivX_translation j hΦ (t • v)]

/-- **`L6` core, `eq:P00A-Dt-annihilates-pullback` (shifted-derivative annihilation).** The
shifted velocity derivative
`𝒣_t = ∇_v - t∇_z` annihilates the affine pullback `(z,v) ↦ Φ(z + t v)`.

The two corollaries above give `∇_v 𝓕 = t(∇_x Φ)(z+tv)` and `∇_z 𝓕 = (∇_x Φ)(z+tv)`, and the
difference `t · X - t · X` is zero for the *same* `X`. Only `C¹` is needed. -/
theorem shiftedVelocityDeriv_pullback_eq_zero {Φ : X d → ℂ} (hΦ : Differentiable ℝ Φ)
    (t : ℝ) (z v : X d) (j : Fin d) :
    shiftedVelocityDeriv t (fun z' v' => Φ (z' + t • v')) z v j = 0 := by
  change coordDerivX j (fun w => Φ (z + t • w)) v
      - (t : ℂ) * coordDerivX j (fun y => Φ (y + t • v)) z = 0
  rw [pullback_coordDerivX_v j hΦ t z v, pullback_coordDerivX_z j hΦ t z v]
  exact sub_eq_zero_of_eq Complex.real_smul

/-- **`eq:P00A-shifted-div-free`.** The vector-valued form of the same identity: the shifted
divergence `𝒣_t · G` of *any* affine free-transport pullback `G(z,v) = Φ(z + t v)` of a
`ℂ^d`-valued `Φ` with differentiable components vanishes.

The packet states this for a general vector-valued `G`, so it is stated that way here; the source
only ever instantiates it at the field, and `shiftedDiv_pullbackField_eq_zero` below is that
instance. Componentwise it is the scalar identity above, summed. -/
theorem shiftedDivergence_pullback_eq_zero {Φ : X d → (Fin d → ℂ)}
    (hΦ : ∀ j : Fin d, Differentiable ℝ (fun x : X d => Φ x j)) (t : ℝ) (z v : X d) :
    shiftedDivergence t (fun z' v' => Φ (z' + t • v')) z v = 0 := by
  rw [shiftedDivergence_def]
  exact Finset.sum_eq_zero (fun j _ => shiftedVelocityDeriv_pullback_eq_zero (hΦ j) t z v j)

/-! ## `L7` / `M011` -- the pullback field `W^{N,∞}_{z,v}` bound -/

/-- **`L7` / `M011`. `prop:P00A-main-pullback-field`, `eq:P00A-main-pullback-field`,
`eq:P00A-main-field-bound`.** Under the kernel-decay hypothesis `D7`
(`‖Ŵ(k)‖ ≤ C_W |k|^{-(1+γ_W)}` for `k ≠ 0`, `γ_W ≥ 0`), for every order `N` there is a constant
`C > 0`, uniform in `t ∈ [0,T]` and in the data (**not** uniform in `ε`), with

    ‖𝓕_ε[h](t)‖_{W^{N,∞}_{z,v}} ≤ C · ‖h‖_{L²_{z,v}}

for every `L²` datum `a` with measurable fibres and every `t ∈ [0,T]`.

Three ingredients, none of them an estimate beyond slice 8's: the chain rule `S4`/`L6` transfers
`∂_z^α∂_v^β 𝓕` to `t^{|β|}(∂_x^{α+β}E_ε[h](t))(z+t•v)`; `field_contDiff` (`L5`) supplies the
`C^∞` regularity that licenses it; and `field_WNinf_bound` (`L5`) bounds the derivative factor at
the point `z+t•v`, since `|α+β| ≤ N`. The scalar `t^{|β|} ≤ (max 1 T)^N` is absorbed into
`C = (max 1 T)^N · C_{L5}`. -/
theorem pullbackField_WNinf_bound {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (hε : 0 < ε) (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) (T : ℝ) (N : ℕ) :
    ∃ C > 0, ∀ (a : MixedCoeffField d d)
      (_hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
      (_ha : MixedCoeffL2 a) (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) T),
      phaseSupSobolevNorm N (pullbackField ε W a t)
        ≤ ENNReal.ofReal (C * mixedL2Norm a) := by
  obtain ⟨C₀, hC₀pos, hC₀bound⟩ := field_WNinf_bound W hε hC_W hγW hW q hq T N
  have h1max : (1 : ℝ) ≤ max 1 T := le_max_left 1 T
  have hmax_nonneg : (0 : ℝ) ≤ max 1 T := le_trans zero_le_one h1max
  refine ⟨(max 1 T) ^ N * C₀, mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one h1max) N) hC₀pos, ?_⟩
  intro a hmeas ha t ht
  -- Smoothness of `x ↦ E_ε[h](t,x)`, the input to the chain rule `L6`.
  have hΦ : ContDiff ℝ ∞ (field ε W a t) :=
    field_contDiff W q hε hq T hC_W hW a hmeas ha t ht (⊤ : ℕ∞)
  rw [phaseSupSobolevNorm_def]
  refine iSup_le (fun α => iSup_le (fun β => iSup_le (fun hαβ =>
    iSup_le (fun z => iSup_le (fun v => ?_)))))
  -- The chain rule: `∂_z^α∂_v^β 𝓕 = t^{|β|}(∂_x^{α+β}E)(z+tv)`.
  have hpt : iteratedPhaseDeriv α β (pullbackField ε W a t) z v
      = t ^ (∑ i, β i) • iteratedCoordDerivX (α + β) (field ε W a t) (z + t • v) :=
    pullback_iteratedPhaseDeriv α β hΦ t z v
  -- `|α + β| ≤ N`, so the point value is controlled by the `W^{N,∞}_x` norm.
  have hsum : (∑ i, (α + β) i) ≤ N := by
    have heq : (∑ i, (α + β) i) = (∑ i, α i) + ∑ i, β i := by
      simp [Pi.add_apply, Finset.sum_add_distrib]
    rw [heq]; exact hαβ
  have hMle : (‖iteratedCoordDerivX (α + β) (field ε W a t) (z + t • v)‖₊ : ℝ≥0∞)
      ≤ ENNReal.ofReal (C₀ * mixedL2Norm a) :=
    le_trans (le_supSobolevNorm (field ε W a t) hsum (z + t • v))
      (hC₀bound a hmeas ha t ht)
  have hM : ‖iteratedCoordDerivX (α + β) (field ε W a t) (z + t • v)‖
      ≤ C₀ * mixedL2Norm a := by
    rw [← enorm_eq_nnnorm, ← ofReal_norm_eq_enorm] at hMle
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC₀pos.le (mixedL2Norm_nonneg a))).mp hMle
  -- The scalar factor `t^{|β|} ≤ (max 1 T)^N`, from `0 ≤ t ≤ T` and `|β| ≤ N`.
  have hbsum : (∑ i, β i) ≤ N := le_trans (Nat.le_add_left _ _) hαβ
  have ht_le : t ≤ max 1 T := le_trans ht.2 (le_max_right 1 T)
  have htpow : t ^ (∑ i, β i) ≤ (max 1 T) ^ N :=
    le_trans (pow_le_pow_left₀ ht.1 ht_le _) (pow_le_pow_right₀ h1max hbsum)
  -- Assemble the real bound and lift it through `ENNReal.ofReal`.
  have hphase : ‖iteratedPhaseDeriv α β (pullbackField ε W a t) z v‖
      ≤ (max 1 T) ^ N * C₀ * mixedL2Norm a := by
    rw [hpt]
    calc ‖t ^ (∑ i, β i) • iteratedCoordDerivX (α + β) (field ε W a t) (z + t • v)‖
        ≤ ‖t ^ (∑ i, β i)‖ * ‖iteratedCoordDerivX (α + β) (field ε W a t) (z + t • v)‖ :=
          norm_smul_le _ _
      _ = t ^ (∑ i, β i) * ‖iteratedCoordDerivX (α + β) (field ε W a t) (z + t • v)‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1 _)]
      _ ≤ (max 1 T) ^ N * (C₀ * mixedL2Norm a) :=
          mul_le_mul htpow hM (norm_nonneg _) (pow_nonneg hmax_nonneg N)
      _ = (max 1 T) ^ N * C₀ * mixedL2Norm a := by ring
  rw [← enorm_eq_nnnorm, ← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal hphase

/-! ## `L8` / `M012` -- the shifted divergence vanishes -/

/-- **`L8` / `M012`. `eq:P00A-main-shifted-div`, `eq:P00A-shifted-div-free`,
`eq:P00A-Dt-annihilates-pullback`.** Under `D7`, the shifted divergence

    𝒣_t · 𝓕_ε[h](t) = ∑_j (∂_{v_j} - t ∂_{z_j}) 𝓕_ε[h](t)_j

vanishes identically, for every `t ∈ [0,T]` and every `(z,v)`.

**Exact, with no constant.** Each component `(z,v) ↦ E_ε[h](t, z + t v)_j` is an affine
free-transport pullback of the scalar field `x ↦ E_ε[h](t,x)_j`, which `𝒣_t` annihilates
componentwise; the `C¹` regularity of that component is `field_component_contDiff` at `N = 1`. -/
theorem shiftedDiv_pullbackField_eq_zero {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (hε : 0 < ε) (hC_W : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) (T : ℝ) (a : MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
    (ha : MixedCoeffL2 a) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (z v : X d) :
    shiftedDivergence t (pullbackField ε W a t) z v = 0 := by
  -- `C¹` regularity of each field component, from `L5` at `N = 1`.
  have hΦ : ∀ j : Fin d, Differentiable ℝ (fun x : X d => field ε W a t x j) := fun j =>
    (field_component_contDiff W q hε hq T hC_W hW a hmeas ha t ht j 1).differentiable
      (by norm_num)
  exact shiftedDivergence_pullback_eq_zero hΦ t z v

/-! ## `L9` / `M013` -- linearity and the Lipschitz difference -/

/-- **`M013` (pullback `map_sub`).** The free-transport pullback is subtractive in the data:
`𝓕_ε[a₁-a₂](t,z,v) = 𝓕_ε[a₁](t,z,v) - 𝓕_ε[a₂](t,z,v)`. This is `field_sub` precomposed with the
affine point `z + t•v`. -/
theorem pullbackField_sub {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (q : ℕ) (hε : 0 < ε) (hq : d < 2 * q) (T : ℝ) (hC_W : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    {a₁ a₂ : MixedCoeffField d d}
    (hm₁ : ∀ k : LatticeVec d, AEStronglyMeasurable (a₁ k) volume) (ha₁ : MixedCoeffL2 a₁)
    (hm₂ : ∀ k : LatticeVec d, AEStronglyMeasurable (a₂ k) volume) (ha₂ : MixedCoeffL2 a₂)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (z v : X d) :
    pullbackField ε W (a₁ - a₂) t z v
      = pullbackField ε W a₁ t z v - pullbackField ε W a₂ t z v := by
  rw [pullbackField_apply, pullbackField_apply, pullbackField_apply,
      field_sub W q hε hq T hC_W hW hm₁ ha₁ hm₂ ha₂ t ht (z + t • v)]

/-- **`L9` / `M013`. `eq:P00A-field-difference`.** Under `D7`, for every order `N` there is a
constant `C > 0`, uniform in `t ∈ [0,T]` (and not in `ε`) -- the **same** constant as `L7` -- with

    ‖𝓕_ε[a₁](t) - 𝓕_ε[a₂](t)‖_{W^{N,∞}_{z,v}} ≤ C · ‖a₁ - a₂‖_{L²_{z,v}}

for all `L²` data `a₁, a₂` with measurable fibres and all `t ∈ [0,T]`.

By `pullbackField_sub` the difference field *is* `𝓕_ε[a₁-a₂](t)`, and `a₁ - a₂` is `L²` by
`MixedCoeffL2_sub`, so this is `L7` at the difference and nothing more. `R8`/`L9`: the field-trace
map is linear and Lipschitz on `L²_{z,v}`. -/
theorem pullbackField_lipschitz_diff {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (hε : 0 < ε) (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) (T : ℝ) (N : ℕ) :
    ∃ C > 0, ∀ (a₁ a₂ : MixedCoeffField d d)
      (_hm₁ : ∀ k : LatticeVec d, AEStronglyMeasurable (a₁ k) volume) (_ha₁ : MixedCoeffL2 a₁)
      (_hm₂ : ∀ k : LatticeVec d, AEStronglyMeasurable (a₂ k) volume) (_ha₂ : MixedCoeffL2 a₂)
      (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) T),
      phaseSupSobolevNorm N
          (fun z v => pullbackField ε W a₁ t z v - pullbackField ε W a₂ t z v)
        ≤ ENNReal.ofReal (C * mixedL2Norm (a₁ - a₂)) := by
  obtain ⟨C, hCpos, hCbound⟩ := pullbackField_WNinf_bound W hε hC_W hγW hW q hq T N
  refine ⟨C, hCpos, ?_⟩
  intro a₁ a₂ hm₁ ha₁ hm₂ ha₂ t ht
  have hm₁₂ : ∀ k : LatticeVec d, AEStronglyMeasurable ((a₁ - a₂) k) volume :=
    fun k => (hm₁ k).sub (hm₂ k)
  have ha₁₂ : MixedCoeffL2 (a₁ - a₂) := MixedCoeffL2_sub hm₁ hm₂ ha₁ ha₂
  have hpt : (fun z v => pullbackField ε W a₁ t z v - pullbackField ε W a₂ t z v)
      = pullbackField ε W (a₁ - a₂) t := by
    funext z v
    rw [pullbackField_sub W q hε hq T hC_W hW hm₁ ha₁ hm₂ ha₂ t ht]
  rw [hpt]
  exact hCbound (a₁ - a₂) hm₁₂ ha₁₂ t ht

end

end FieldTrace
