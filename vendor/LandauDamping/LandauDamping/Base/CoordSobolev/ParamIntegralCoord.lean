import LandauDamping.Base.CoordSobolev.ParamIntegral

/-!
# Keystone 2, part 2 - the parametric integral on the coordinate carrier

`Base/CoordSobolev/ParamIntegral.lean` proves `ContDiff ℝ ∞` of a parametric interval integral from
bounds on `iteratedFDeriv`. This module restates it with hypotheses in terms of
`CoordSobolev.iteratedCoordDerivX` - the form a per-order envelope hierarchy produces - and adds the
identity that moves `∂_x^β` inside the integral. The split from part 1 is by size only.

## The three declarations

3. `contDiff_intervalIntegral_of_iteratedCoordDerivX_bound` - keystone 2, in coordinate form.
4. `coordDerivX_intervalIntegral` - one derivative under the integral sign.
5. `iteratedCoordDerivX_intervalIntegral` - every multi-index, by peeling.

## Why the coordinate form is the useful one

`CoordSobolev.iteratedCoordDerivX` is a *scalar*-valued fold, so the hypothesis "continuous in the
time at each frozen frequency" is a statement about ordinary functions and is what the iterate class
of a Picard construction actually carries. Part 1's corresponding hypothesis is about
`ContinuousMultilinearMap`-valued functions, which no class carries. The bridge between them is
`MultilinearBasisBound.norm_le_of_norm_apply_single_le`: a multilinear map on
`EuclideanSpace ℝ (Fin d)` is controlled by its `dⁿ` values on basis tuples, so continuity in the
time of those finitely many scalar values *is* continuity of the multilinear map. That argument is
`continuousOn_iteratedFDeriv_of_coord` below, and it is the only genuinely new step of the two
modules. **The subtraction is performed on the multilinear maps, not on the functions**, which is
why no `iteratedFDeriv_sub_apply` and no linearity of `iteratedCoordDerivX` is needed.

The second mechanism is `fderiv_eq_sum_coordDerivX`: on the sup-normed carrier `Geometry.X d` the
Fréchet derivative *is* the coordinate-derivative vector,

    fderiv ℝ f ζ = ∑ i, (proj i).smulRight (coordDerivX i f ζ) ,

unconditionally (both sides are total and both vanish where `f` is not differentiable). That is what
makes `s ↦ fderiv ℝ (F s) ζ` continuous in the time from *coordinate* continuity alone, which items
4 and 5 need for the measurability slot of part 1's interchange.

## Two disclosed helper adjustments

Neither item carries a source `label:`, so both are infrastructure decisions and no fidelity verdict
is involved.

* **Item 4's third hypothesis quantifies over every coordinate** `i : Fin d`, not only over the
  single differentiated coordinate `j`. Building `fderiv ℝ (F s) ζ` out of coordinate derivatives
  needs all `d` of them, and item 4's only consumer (item 5) supplies the whole family anyway.
* **Item 3 does not carry the blueprint's `(∀ β, 0 ≤ B (∑ j, β j))` hypothesis.** It is not needed:
  the transport to part 1 goes through the dominator `fun n => (d:ℝ)^n * max 0 (B n)`, whose
  nonnegativity is free. Dropping it is a strengthening, so no caller is harmed.

## Interval and regime

Every base point `t0` and every endpoint `t` (no sign condition, no ordering), every dimension `d`.
Items 4 and 5 are at the target `ℂ` because that is where `coordDerivX`'s consumers live; item 3 is
at any complete real normed target in `Type`. **No Landau-damping object appears anywhere in this
module.**

## Promotion

Register entry `PROM-P20b-param-integral`, together with part 1. Item 5 additionally extends
`PROM-P10-coordderiv-linear`'s inventory (destination `Base/CoordSobolev/`, same batch, same
blocker: `iteratedCoordDerivX` is declared in this repository).

## Source

No source label; infrastructure. See part 1.
-/

open Geometry
open CoordSobolev
open FieldTrace
open MeasureTheory
open MultilinearBasisBound
open scoped BigOperators ContDiff

namespace CoordSobolev

noncomputable section

/-! ## Item 3 — the same, in coordinate-derivative form -/

/-- **Coordinate continuity implies multilinear continuity, in finite dimension.**

The only genuinely new step of the module. A multilinear map on `EuclideanSpace ℝ (Fin d)` is
controlled by its `dⁿ` values on basis tuples
(`MultilinearBasisBound.norm_le_of_norm_apply_single_le`), and those values are the coordinate
multi-derivatives
(`CoordSobolev.iteratedFDeriv_euclid_eq_iteratedCoordDerivX`). So the difference of two iterated
Fréchet derivatives is bounded by `dⁿ` times a **finite sum** of differences of coordinate
derivatives, each of which is continuous in the time and vanishes at the base time.

The subtraction is performed on the *multilinear maps*, not on the functions, which is why no
`iteratedFDeriv_sub_apply` and no linearity of `iteratedCoordDerivX` is needed. -/
private theorem continuousOn_iteratedFDeriv_of_coord {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {t0 t : ℝ} {F : ℝ → X d → G}
    (hsm : ∀ s ∈ Set.uIcc t0 t, ContDiff ℝ ∞ (F s))
    (hcont : ∀ (β : Fin d → ℕ) (ζ : X d),
      ContinuousOn (fun s => iteratedCoordDerivX β (F s) ζ) (Set.uIcc t0 t))
    (n : ℕ) (x : X d) :
    ContinuousOn
      (fun s => iteratedFDeriv ℝ n (F s ∘ (toEuclid d).symm) (toEuclid d x))
      (Set.uIcc t0 t) := by
  classical
  -- the multiplicity vector of a word, and the recompositions the norm bridge needs
  set bw : (Fin n → Fin d) → (Fin d → ℕ) :=
    fun jw k => (Finset.univ.filter fun i => jw i = k).card with hbwdef
  have hbw : ∀ (jw : Fin n → Fin d) (k : Fin d),
      (Finset.univ.filter fun i => jw i = k).card = bw jw k := fun _ _ => rfl
  have hFsm : ∀ s ∈ Set.uIcc t0 t, ContDiff ℝ ∞ (F s ∘ (toEuclid d).symm) :=
    fun s hs => (hsm s hs).comp (toEuclid d).symm.toContinuousLinearMap.contDiff
  have hcomp : ∀ s : ℝ,
      (F s ∘ (toEuclid d).symm) ∘ (toEuclid d).toContinuousLinearMap = F s := by
    intro s
    funext z
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  -- the word values of the iterated derivative are the coordinate multi-derivatives
  have hword : ∀ s ∈ Set.uIcc t0 t, ∀ jw : Fin n → Fin d,
      iteratedFDeriv ℝ n (F s ∘ (toEuclid d).symm) (toEuclid d x)
          (fun k => EuclideanSpace.single (jw k) (1 : ℝ))
        = iteratedCoordDerivX (bw jw) (F s) x := by
    intro s hs jw
    have h := iteratedFDeriv_euclid_eq_iteratedCoordDerivX (F s ∘ (toEuclid d).symm)
      (hFsm s hs) jw (bw jw) (hbw jw) x
    rw [h, hcomp s]
  intro s₀ hs₀
  set M : ℝ → ℝ := fun s => ∑ jw : Fin n → Fin d,
    ‖iteratedCoordDerivX (bw jw) (F s) x - iteratedCoordDerivX (bw jw) (F s₀) x‖ with hMdef
  have hM0 : ∀ s : ℝ, 0 ≤ M s := fun s => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMbase : M s₀ = 0 := by
    rw [hMdef]
    refine Finset.sum_eq_zero fun jw _ => ?_
    rw [sub_self, norm_zero]
  have hMcont : ContinuousOn M (Set.uIcc t0 t) := by
    rw [hMdef]
    refine continuousOn_finsetSum _ fun jw _ => ?_
    exact ((hcont (bw jw) x).sub continuousOn_const).norm
  -- the key bound: the difference of the two multilinear maps is `dⁿ · M s`
  have hkey : ∀ s ∈ Set.uIcc t0 t,
      ‖iteratedFDeriv ℝ n (F s ∘ (toEuclid d).symm) (toEuclid d x)
          - iteratedFDeriv ℝ n (F s₀ ∘ (toEuclid d).symm) (toEuclid d x)‖
        ≤ (d : ℝ) ^ n * M s := by
    intro s hs
    refine norm_le_of_norm_apply_single_le _ (hM0 s) fun jw => ?_
    have hsub : (iteratedFDeriv ℝ n (F s ∘ (toEuclid d).symm) (toEuclid d x)
          - iteratedFDeriv ℝ n (F s₀ ∘ (toEuclid d).symm) (toEuclid d x))
            (fun k => EuclideanSpace.single (jw k) (1 : ℝ))
        = iteratedCoordDerivX (bw jw) (F s) x - iteratedCoordDerivX (bw jw) (F s₀) x := by
      rw [ContinuousMultilinearMap.sub_apply, hword s hs jw, hword s₀ hs₀ jw]
    rw [hsub, hMdef]
    exact Finset.single_le_sum (f := fun jw : Fin n → Fin d =>
      ‖iteratedCoordDerivX (bw jw) (F s) x - iteratedCoordDerivX (bw jw) (F s₀) x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ jw)
  -- squeeze
  have hMtend : Filter.Tendsto (fun s => (d : ℝ) ^ n * M s)
      (nhdsWithin s₀ (Set.uIcc t0 t)) (nhds 0) := by
    have h1 : Filter.Tendsto M (nhdsWithin s₀ (Set.uIcc t0 t)) (nhds 0) := by
      have h : Filter.Tendsto M (nhdsWithin s₀ (Set.uIcc t0 t)) (nhds (M s₀)) := hMcont s₀ hs₀
      rw [hMbase] at h
      exact h
    simpa using h1.const_mul ((d : ℝ) ^ n)
  have hdiff : Filter.Tendsto
      (fun s => iteratedFDeriv ℝ n (F s ∘ (toEuclid d).symm) (toEuclid d x)
        - iteratedFDeriv ℝ n (F s₀ ∘ (toEuclid d).symm) (toEuclid d x))
      (nhdsWithin s₀ (Set.uIcc t0 t)) (nhds 0) := by
    refine squeeze_zero_norm' ?_ hMtend
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hkey s hs
  have hres := (tendsto_sub_nhds_zero_iff).mp hdiff
  exact hres

/-- **Keystone 2 in coordinate form.** Item 2 transported to the sup-normed carrier `Geometry.X d`,
with hypotheses stated in terms of `CoordSobolev.iteratedCoordDerivX` — the form a per-order
envelope hierarchy produces.

The dominator handed to item 2 is `fun n => (d:ℝ)^n * max 0 (B n)`, via the landed reverse bridge
`CoordSobolev.norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le`; the dimensional constant `dⁿ` is
harmless because item 2 needs no uniformity in the order.

⚠ The blueprint's `(∀ β, 0 ≤ B (∑ j, β j))` hypothesis is **not** carried — see the module
docstring.

Faithfulness: exact (an analysis fact; no source label). -/
theorem contDiff_intervalIntegral_of_iteratedCoordDerivX_bound {d : ℕ} {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {t0 t : ℝ} {F : ℝ → X d → G}
    {B : ℕ → ℝ}
    (hsm : ∀ s ∈ Set.uIcc t0 t, ContDiff ℝ ∞ (F s))
    (hcont : ∀ (β : Fin d → ℕ) (ζ : X d),
      ContinuousOn (fun s => iteratedCoordDerivX β (F s) ζ) (Set.uIcc t0 t))
    (hbd : ∀ (β : Fin d → ℕ), ∀ s ∈ Set.uIcc t0 t, ∀ ζ : X d,
      ‖iteratedCoordDerivX β (F s) ζ‖ ≤ B (∑ j, β j)) :
    ContDiff ℝ ∞ (fun ζ : X d => ∫ s in t0..t, F s ζ) := by
  classical
  have hFsm : ∀ s ∈ Set.uIcc t0 t, ContDiff ℝ ∞ (F s ∘ (toEuclid d).symm) :=
    fun s hs => (hsm s hs).comp (toEuclid d).symm.toContinuousLinearMap.contDiff
  have hcomp : ∀ s : ℝ,
      (F s ∘ (toEuclid d).symm) ∘ (toEuclid d).toContinuousLinearMap = F s := by
    intro s
    funext z
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have hmain : ContDiff ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin d) => ∫ s in t0..t, (F s ∘ (toEuclid d).symm) ξ) := by
    refine contDiff_intervalIntegral_of_iteratedFDeriv_bound
      (B := fun n => (d : ℝ) ^ n * max 0 (B n)) hFsm (fun n ξ => ?_) (fun n s hs ξ => ?_)
    · have h := continuousOn_iteratedFDeriv_of_coord hsm hcont n ((toEuclid d).symm ξ)
      rwa [(toEuclid d).apply_symm_apply ξ] at h
    · have h := norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le (n := n)
        (F s ∘ (toEuclid d).symm) (hFsm s hs) ((toEuclid d).symm ξ)
        (le_max_left 0 (B n)) (fun β hβ => ?_)
      · rwa [(toEuclid d).apply_symm_apply ξ] at h
      · rw [hcomp s]
        refine le_trans ?_ (le_max_right 0 (B n))
        rw [← hβ]
        exact hbd β s hs ((toEuclid d).symm ξ)
  have heq : (fun ζ : X d => ∫ s in t0..t, F s ζ)
      = (fun ξ : EuclideanSpace ℝ (Fin d) => ∫ s in t0..t, (F s ∘ (toEuclid d).symm) ξ)
          ∘ (toEuclid d).toContinuousLinearMap := by
    funext ζ
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [heq]
  exact hmain.comp (toEuclid d).toContinuousLinearMap.contDiff

/-! ## Items 4 and 5 — the derivative under the integral sign -/

/-- **The Fréchet derivative on `X d` is the coordinate-derivative vector.**

`X d = Fin d → ℝ` carries the standard basis, so `Df(ζ)·v = ∑ i, v i • ∂_i f ζ`, i.e.

    fderiv ℝ f ζ = ∑ i, (proj i).smulRight (coordDerivX i f ζ) .

Unconditional — both sides are total, and at a point of non-differentiability both are `0`.
This is what makes `s ↦ fderiv ℝ (F s) ζ` continuous in the time from *coordinate* continuity
alone.

**Public since R9 Stage 1d.** `Limit/EpsilonLimit/HkmClass/Naming.lean` passes a Fréchet derivative
to the `ε → 0` limit and needs the derivative *in coordinates* — the candidate limiting derivative
is assembled from the limiting first moments, one coordinate at a time, and
`hasFDerivAt_of_tendstoUniformlyOn` then needs it as a genuine `X d →L[ℝ] ℂ`. -/
theorem fderiv_eq_sum_coordDerivX {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : X d → G) (ζ : X d) :
    fderiv ℝ f ζ = ∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight (coordDerivX i f ζ) := by
  classical
  ext v
  have hv : v = ∑ j : Fin d, v j • (Pi.single j (1 : ℝ) : X d) := by
    have h : ∀ j : Fin d, v j • (Pi.single j (1 : ℝ) : X d) = Pi.single j (v j) := by
      intro j
      rw [← Pi.single_smul]
      simp
    rw [Finset.sum_congr rfl (fun j _ => h j), Finset.univ_sum_single]
  have hval : fderiv ℝ f ζ v = ∑ i : Fin d, v i • fderiv ℝ f ζ (Pi.single i (1 : ℝ)) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [hval, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, coordDerivX_def]

/-- `‖(proj i).smulRight g‖ ≤ ‖g‖` on the **sup**-normed carrier: a coordinate is dominated by the
norm, so the rank-one operator has operator norm at most `‖g‖`.

**Public since R9 Stage 1d**, for the same reason as `CoordSobolev.fderiv_eq_sum_coordDerivX`: the
uniform convergence of the coordinate derivatives is turned into uniform convergence of the Fréchet
derivatives through exactly this rank-one bound. -/
theorem norm_projSmulRight_le {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (i : Fin d) (g : G) :
    ‖(ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight g‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun v => ?_
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg g)

/-- A uniform bound on the `d` coordinate derivatives bounds the Fréchet derivative, at the price
of one factor `d`. This is the sup-norm counterpart of
`CoordSobolev.norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le` at order one. -/
private theorem norm_fderiv_le_of_coordDerivX_le {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {C : ℝ} (f : X d → G) (ζ : X d)
    (h : ∀ i : Fin d, ‖coordDerivX i f ζ‖ ≤ C) : ‖fderiv ℝ f ζ‖ ≤ (d : ℝ) * C := by
  rw [fderiv_eq_sum_coordDerivX f ζ]
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ i : Fin d,
      ‖(ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight (coordDerivX i f ζ)‖ ≤ C :=
    fun i => le_trans (norm_projSmulRight_le i _) (h i)
  calc ∑ i : Fin d, ‖(ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight (coordDerivX i f ζ)‖
      ≤ ∑ _i : Fin d, C := Finset.sum_le_sum fun i _ => hterm i
    _ = (d : ℝ) * C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Continuity in the time of the Fréchet derivative, from continuity of the `d` coordinate
derivatives. This is what makes item 4's hypotheses purely coordinate-level. -/
private theorem continuousOn_fderiv_of_coordDerivX {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {t0 t : ℝ} {F : ℝ → X d → G}
    (hcont1 : ∀ (i : Fin d) (ζ : X d),
      ContinuousOn (fun s => coordDerivX i (F s) ζ) (Set.uIcc t0 t)) (ζ : X d) :
    ContinuousOn (fun s => fderiv ℝ (F s) ζ) (Set.uIcc t0 t) := by
  have heq : (fun s => fderiv ℝ (F s) ζ)
      = fun s => ∑ i : Fin d,
          (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight (coordDerivX i (F s) ζ) := by
    funext s
    exact fderiv_eq_sum_coordDerivX (F s) ζ
  rw [heq]
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact (StrongDual.smulRightL ℝ (X d) G
    (ContinuousLinearMap.proj i)).continuous.comp_continuousOn (hcont1 i ζ)

/-- **One derivative under the integral sign.**

`coordDerivX j g ζ = fderiv ℝ g ζ (coordinateDirection j)` by definition, so item 1 plus
`ContinuousLinearMap.intervalIntegral_comp_comm` at the (continuous, linear) evaluation
`ContinuousLinearMap.apply ℝ ℂ (coordinateDirection j)` moves the derivative inside.

⚠ The third hypothesis quantifies over **every** coordinate `i`, not only `j` — see the module
docstring's helper-adjustment note.

Faithfulness: exact (an analysis fact; no source label). -/
theorem coordDerivX_intervalIntegral {d : ℕ} {t0 t B : ℝ} {F : ℝ → X d → ℂ} (j : Fin d)
    (hsm : ∀ s ∈ Set.uIcc t0 t, ContDiff ℝ ∞ (F s))
    (hcont0 : ∀ ζ : X d, ContinuousOn (fun s => F s ζ) (Set.uIcc t0 t))
    (hcont1 : ∀ (i : Fin d) (ζ : X d),
      ContinuousOn (fun s => coordDerivX i (F s) ζ) (Set.uIcc t0 t))
    (hbd : ∀ s ∈ Set.uIcc t0 t, ∀ ζ : X d, ‖fderiv ℝ (F s) ζ‖ ≤ B) :
    coordDerivX j (fun ζ : X d => ∫ s in t0..t, F s ζ)
      = fun ζ : X d => ∫ s in t0..t, coordDerivX j (F s) ζ := by
  funext ζ
  have hfd : ContinuousOn (fun s => fderiv ℝ (F s) ζ) (Set.uIcc t0 t) :=
    continuousOn_fderiv_of_coordDerivX hcont1 ζ
  have hderiv : HasFDerivAt (fun x : X d => ∫ s in t0..t, F s x)
      (∫ s in t0..t, fderiv ℝ (F s) ζ) ζ := by
    refine hasFDerivAt_intervalIntegral_of_uniform_deriv_bound' (B := B)
      (F' := fun s x => fderiv ℝ (F s) x) ζ (fun x => ?_) ?_ ?_ (fun s hs x => ?_)
      (fun s hs x => ?_)
    · exact ((hcont0 x).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · exact (hcont0 ζ).intervalIntegrable
    · exact (hfd.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · exact (((hsm s (Set.uIoc_subset_uIcc hs)).differentiable (by simp)) x).hasFDerivAt
    · exact hbd s (Set.uIoc_subset_uIcc hs) x
  have hfdint : IntervalIntegrable (fun s => fderiv ℝ (F s) ζ) volume t0 t :=
    hfd.intervalIntegrable
  have hcomm := (ContinuousLinearMap.apply ℝ ℂ
    (coordinateDirection j : X d)).intervalIntegral_comp_comm hfdint
  rw [coordDerivX_def, hderiv.fderiv]
  have h1 : (∫ s in t0..t, fderiv ℝ (F s) ζ) (Pi.single j (1 : ℝ))
      = (ContinuousLinearMap.apply ℝ ℂ (coordinateDirection j : X d))
          (∫ s in t0..t, fderiv ℝ (F s) ζ) := rfl
  rw [h1, ← hcomm]
  rfl

/-- **Every multi-index derivative passes the interval integral.**

Induction on the total order `∑ j, β j`, peeling one coordinate with
`FieldTrace.iteratedCoordDerivX_add_single` and `FieldTrace.coordDerivX_comm_iteratedCoordDerivX`
(the repo's Clairaut chain, which needs `ContDiff ℝ ∞` of the integral — item 3 — and of each
integrand fibre), then item 4 at the peeled index applied to `s ↦ iteratedCoordDerivX β' (F s)`.

Faithfulness: exact (an analysis fact; no source label). -/
theorem iteratedCoordDerivX_intervalIntegral {d : ℕ} {t0 t : ℝ} {F : ℝ → X d → ℂ} {B : ℕ → ℝ}
    (hsm : ∀ s ∈ Set.uIcc t0 t, ContDiff ℝ ∞ (F s))
    (hcont : ∀ (β : Fin d → ℕ) (ζ : X d),
      ContinuousOn (fun s => iteratedCoordDerivX β (F s) ζ) (Set.uIcc t0 t))
    (hbd : ∀ (β : Fin d → ℕ), ∀ s ∈ Set.uIcc t0 t, ∀ ζ : X d,
      ‖iteratedCoordDerivX β (F s) ζ‖ ≤ B (∑ j, β j))
    (β : Fin d → ℕ) :
    iteratedCoordDerivX β (fun ζ : X d => ∫ s in t0..t, F s ζ)
      = fun ζ : X d => ∫ s in t0..t, iteratedCoordDerivX β (F s) ζ := by
  classical
  have hI : ContDiff ℝ ∞ (fun ζ : X d => ∫ s in t0..t, F s ζ) :=
    contDiff_intervalIntegral_of_iteratedCoordDerivX_bound hsm hcont hbd
  -- the peeling identity, at every time of the interval
  have hpeel : ∀ (γ : Fin d → ℕ) (i : Fin d), ∀ s ∈ Set.uIcc t0 t, ∀ ζ : X d,
      iteratedCoordDerivX (γ + Pi.single i 1) (F s) ζ
        = coordDerivX i (iteratedCoordDerivX γ (F s)) ζ := fun γ i s hs ζ =>
    congrFun (FieldTrace.iteratedCoordDerivX_add_single γ i (hsm s hs)) ζ
  suffices h : ∀ (n : ℕ) (γ : Fin d → ℕ), (∑ j, γ j) = n →
      iteratedCoordDerivX γ (fun ζ : X d => ∫ s in t0..t, F s ζ)
        = fun ζ : X d => ∫ s in t0..t, iteratedCoordDerivX γ (F s) ζ from
    h (∑ j, β j) β rfl
  intro n
  induction n with
  | zero =>
      intro γ hγ
      have hγ0 : γ = fun _ => 0 := by
        funext j
        exact (Finset.sum_eq_zero_iff.mp hγ) j (Finset.mem_univ j)
      rw [hγ0]
      simp only [iteratedCoordDerivX_zero]
  | succ n ih =>
      intro γ hγ
      have hex : ∃ i : Fin d, 0 < γ i := by
        by_contra hcon
        have hz : ∀ i : Fin d, γ i = 0 := by
          intro i
          by_contra hne
          exact hcon ⟨i, Nat.pos_of_ne_zero hne⟩
        rw [Finset.sum_congr rfl (fun i _ => hz i)] at hγ
        simp at hγ
      obtain ⟨i, hi⟩ := hex
      obtain ⟨γ', hsplit⟩ : ∃ γ' : Fin d → ℕ, γ = γ' + Pi.single i 1 := by
        refine ⟨γ - Pi.single i 1, ?_⟩
        funext k
        by_cases hk : k = i
        · subst hk
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hk]
          omega
      subst hsplit
      have hone : ∀ (γ0 : Fin d → ℕ) (i0 : Fin d),
          (∑ j, ((γ0 + Pi.single i0 (1 : ℕ) : Fin d → ℕ)) j) = (∑ j, γ0 j) + 1 := by
        intro γ0 i0
        simp [Pi.add_apply, Finset.sum_add_distrib]
      have hγ'sum : (∑ j, γ' j) = n := by
        rw [hone γ' i] at hγ
        omega
      -- the peeled integrand, and its own hypothesis package
      have hsm' : ∀ s ∈ Set.uIcc t0 t, ContDiff ℝ ∞ (iteratedCoordDerivX γ' (F s)) :=
        fun s hs => FieldTrace.contDiff_iteratedCoordDerivX γ' (hsm s hs)
      have hcont0' : ∀ ζ : X d,
          ContinuousOn (fun s => iteratedCoordDerivX γ' (F s) ζ) (Set.uIcc t0 t) := hcont γ'
      have hcont1' : ∀ (i' : Fin d) (ζ : X d),
          ContinuousOn (fun s => coordDerivX i' (iteratedCoordDerivX γ' (F s)) ζ)
            (Set.uIcc t0 t) := by
        intro i' ζ
        exact (hcont (γ' + Pi.single i' 1) ζ).congr fun s hs => (hpeel γ' i' s hs ζ).symm
      have hbd' : ∀ s ∈ Set.uIcc t0 t, ∀ ζ : X d,
          ‖fderiv ℝ (iteratedCoordDerivX γ' (F s)) ζ‖ ≤ (d : ℝ) * max 0 (B (n + 1)) := by
        intro s hs ζ
        refine norm_fderiv_le_of_coordDerivX_le _ _ fun i' => ?_
        have hsum3 : (∑ j, ((γ' + Pi.single i' (1 : ℕ) : Fin d → ℕ)) j) = n + 1 := by
          rw [hone γ' i', hγ'sum]
        have hb := hbd (γ' + Pi.single i' 1) s hs ζ
        rw [hsum3] at hb
        rw [← hpeel γ' i' s hs ζ]
        exact le_trans hb (le_max_right 0 (B (n + 1)))
      rw [FieldTrace.iteratedCoordDerivX_add_single γ' i hI, ih γ' hγ'sum,
        coordDerivX_intervalIntegral (B := (d : ℝ) * max 0 (B (n + 1))) i hsm' hcont0' hcont1'
          hbd']
      funext ζ
      exact intervalIntegral.integral_congr fun s hs => (hpeel γ' i s hs ζ).symm

end

end CoordSobolev
