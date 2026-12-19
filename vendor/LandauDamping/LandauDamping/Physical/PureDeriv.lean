import LandauDamping.Physical.PositionSup

/-!
# Pure directional derivatives against the iterated Fréchet derivative

`Limit.MemPhysHkEll`'s analytic content is stated through `iteratedFDeriv ℝ j (physMoment α u)`,
while every multiplier identity of the coefficient layer is stated through **pure one-directional**
derivatives — `CoordSobolev.coordDerivX j` iterated in position, `Limit.velocityStepDeriv j`
iterated in velocity.  This module is the bridge, and it is the one every size estimate of the
physical uniqueness argument passes through:

    ‖iteratedPositionDeriv j m u x v‖ ≤ ‖iteratedFDeriv ℝ m (uncurried u) (x, v)‖ ,
    ‖iteratedVelocityDeriv j m u x v‖ ≤ ‖iteratedFDeriv ℝ m (uncurried u) (x, v)‖ .

## Why not the landed bridge

`CoordSobolev.norm_iteratedCoordDerivX_le_norm_iteratedFDeriv` is the same statement for a
multi-index, but it hypothesises `ContDiff ℝ ∞`.  A physical competitor is `C^K` for a finite `K`,
so that hypothesis is unavailable here and the finite-order route has to be taken.  It is in fact
shorter: at a **pure** index the whole content is two Mathlib composition lemmas,

* `ContinuousLinearMap.norm_iteratedFDeriv_comp_left` — one derivative is an evaluation of
  `fderiv` against a fixed unit vector, i.e. a composition with a continuous linear map on the
  left, so `‖iteratedFDeriv n (∂_j w)‖ ≤ ‖e_j‖·‖iteratedFDeriv n (fderiv w)‖`;
* `norm_iteratedFDeriv_fderiv` — and `‖iteratedFDeriv n (fderiv w)‖ = ‖iteratedFDeriv (n+1) w‖`.

Iterating gives the position statement on a single variable, and one composition with
`ContinuousLinearMap.iteratedFDeriv_comp_right` (plus `iteratedFDeriv_comp_add_right`, since the
fibre map `x ↦ (x, v)` is affine rather than linear) carries it to a fibre of a joint function.

## Regime

Every `d`, every order `m`, every direction `j`, every point.  The hypotheses are exactly
`ContDiff ℝ m` of the function being differentiated — no periodicity, no integrability, no decay.

## Fidelity

Helpers throughout; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Evaluation against a fixed vector -/

/-- The evaluation map `L ↦ L v` has operator norm at most `‖v‖`. -/
theorem norm_applyCLM_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : E) :
    ‖(ContinuousLinearMap.apply ℝ F v : (E →L[ℝ] F) →L[ℝ] F)‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L => ?_
  calc ‖(ContinuousLinearMap.apply ℝ F v) L‖ = ‖L v‖ := rfl
    _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    _ = ‖v‖ * ‖L‖ := by ring

/-! ## The position direction, on a single variable -/

/-- **One position derivative costs one order of the Fréchet derivative.** -/
theorem norm_iteratedFDeriv_coordDerivX_le (j : Fin d) {n : ℕ} {w : X d → ℂ}
    (hw : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) w) (x : X d) :
    ‖iteratedFDeriv ℝ n (CoordSobolev.coordDerivX j w) x‖
      ≤ ‖iteratedFDeriv ℝ (n + 1) w x‖ := by
  have hfd : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞) (fderiv ℝ w) := by
    refine hw.fderiv_right ?_
    have hcast : ((n : ℕ) : WithTop ℕ∞) + 1 = ((n + 1 : ℕ) : WithTop ℕ∞) := by
      push_cast
      ring
    rw [hcast]
  have hrw : CoordSobolev.coordDerivX j w
      = fun y : X d => (fderiv ℝ w y) (Geometry.coordinateDirection (d := d) j) := rfl
  have hcomp := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (f := fderiv ℝ w)
    (c := Geometry.coordinateDirection (d := d) j) (x := x) (n := n) hfd.contDiffAt le_rfl
  rw [hrw]
  refine hcomp.trans (le_of_eq ?_)
  calc ‖Geometry.coordinateDirection (d := d) j‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ w) x‖
      = ‖iteratedFDeriv ℝ n (fderiv ℝ w) x‖ := by
        rw [Geometry.norm_coordinateDirection, one_mul]
    _ = ‖iteratedFDeriv ℝ (n + 1) w x‖ := norm_iteratedFDeriv_fderiv

/-- **`m` position derivatives cost `m` orders**, on a single variable. -/
theorem norm_iterate_coordDerivX_le (j : Fin d) :
    ∀ (m : ℕ) {w : X d → ℂ}, ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) w → ∀ x : X d,
      ‖(CoordSobolev.coordDerivX j)^[m] w x‖ ≤ ‖iteratedFDeriv ℝ m w x‖ := by
  intro m
  induction m with
  | zero =>
    intro w _ x
    simp
  | succ m ih =>
    intro w hw x
    -- peel the *outermost* derivative
    have hiter : (CoordSobolev.coordDerivX j)^[m + 1] w
        = (CoordSobolev.coordDerivX j)^[m] (CoordSobolev.coordDerivX j w) :=
      Function.iterate_succ_apply _ _ _
    have hstep : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (CoordSobolev.coordDerivX j w) := by
      refine contDiff_coordDerivX_natOrder j ?_
      exact hw
    have hIH := ih (w := CoordSobolev.coordDerivX j w) hstep x
    rw [hiter]
    refine hIH.trans ?_
    refine norm_iteratedFDeriv_coordDerivX_le j ?_ x
    exact hw

/-! ## The velocity direction, on a single variable -/

/-- **One velocity derivative costs one order of the Fréchet derivative.** -/
theorem norm_iteratedFDeriv_velocityStepDeriv_le (j : Fin d) {n : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g) (v : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n (velocityStepDeriv j g) v‖ ≤ ‖iteratedFDeriv ℝ (n + 1) g v‖ := by
  have hfd : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞) (fderiv ℝ g) := by
    refine hg.fderiv_right ?_
    have hcast : ((n : ℕ) : WithTop ℕ∞) + 1 = ((n + 1 : ℕ) : WithTop ℕ∞) := by
      push_cast
      ring
    rw [hcast]
  have hrw : velocityStepDeriv j g
      = fun w : EuclideanSpace ℝ (Fin d) =>
        (fderiv ℝ g w) (EuclideanSpace.single j (1 : ℝ)) := rfl
  have hcomp := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (f := fderiv ℝ g)
    (c := (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))) (x := v) (n := n)
    hfd.contDiffAt le_rfl
  rw [hrw]
  have hone : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    rw [PiLp.norm_single]
    norm_num
  refine hcomp.trans (le_of_eq ?_)
  calc ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖
        * ‖iteratedFDeriv ℝ n (fderiv ℝ g) v‖
      = ‖iteratedFDeriv ℝ n (fderiv ℝ g) v‖ := by rw [hone, one_mul]
    _ = ‖iteratedFDeriv ℝ (n + 1) g v‖ := norm_iteratedFDeriv_fderiv

/-- One velocity derivative costs one order of smoothness. -/
theorem contDiff_velocityStepDeriv (j : Fin d) {n : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g) :
    ContDiff ℝ ((n : ℕ) : WithTop ℕ∞) (velocityStepDeriv j g) := by
  have hfd : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞) (fderiv ℝ g) := by
    refine hg.fderiv_right ?_
    have hcast : ((n : ℕ) : WithTop ℕ∞) + 1 = ((n + 1 : ℕ) : WithTop ℕ∞) := by
      push_cast
      ring
    rw [hcast]
  have happ : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞)
      (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ =>
        L (EuclideanSpace.single j (1 : ℝ))) :=
    (ContinuousLinearMap.apply ℝ ℂ
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))).contDiff
  exact happ.comp hfd

/-- **`m` velocity derivatives cost `m` orders**, on a single variable. -/
theorem norm_iterate_velocityStepDeriv_le (j : Fin d) :
    ∀ (m : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ},
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) g → ∀ v : EuclideanSpace ℝ (Fin d),
        ‖(velocityStepDeriv j)^[m] g v‖ ≤ ‖iteratedFDeriv ℝ m g v‖ := by
  intro m
  induction m with
  | zero =>
    intro g _ v
    simp
  | succ m ih =>
    intro g hg v
    have hiter : (velocityStepDeriv j)^[m + 1] g
        = (velocityStepDeriv j)^[m] (velocityStepDeriv j g) :=
      Function.iterate_succ_apply _ _ _
    have hstep : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (velocityStepDeriv j g) :=
      contDiff_velocityStepDeriv j hg
    have hIH := ih (g := velocityStepDeriv j g) hstep v
    rw [hiter]
    exact hIH.trans (norm_iteratedFDeriv_velocityStepDeriv_le j hg v)

/-! ## From a fibre to the joint function -/

/-- **A position fibre's iterated derivative is dominated by the joint one.**

The fibre map `x ↦ (x, v)` is affine: a continuous linear inclusion followed by a translation.
`ContinuousLinearMap.iteratedFDeriv_comp_right` handles the first and
`iteratedFDeriv_comp_add_right` the second, and the inclusion has norm at most `1`. -/
theorem norm_iteratedFDeriv_positionFibre_le {m : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ m (fun y : X d => u y v) x‖
      ≤ ‖iteratedFDeriv ℝ m (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (x, v)‖ := by
  set W : X d × EuclideanSpace ℝ (Fin d) → ℂ := fun p => u p.1 p.2 with hW
  set c : X d × EuclideanSpace ℝ (Fin d) := ((0 : X d), v) with hc
  set A : X d →L[ℝ] X d × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.inl ℝ (X d) (EuclideanSpace ℝ (Fin d)) with hA
  have hshift : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fun z => W (z + c)) :=
    hu.comp (contDiff_id.add contDiff_const)
  have hfun : (fun y : X d => u y v) = (fun z => W (z + c)) ∘ A := by
    funext y
    simp [hW, hc, hA]
  have hstep : iteratedFDeriv ℝ m ((fun z => W (z + c)) ∘ A) x
      = (iteratedFDeriv ℝ m (fun z => W (z + c)) (A x)).compContinuousLinearMap fun _ => A :=
    A.iteratedFDeriv_comp_right hshift x le_rfl
  have hAnorm : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul, hA]
    simp [Prod.norm_def]
  have htrans : iteratedFDeriv ℝ m (fun z => W (z + c)) (A x)
      = iteratedFDeriv ℝ m W (A x + c) := iteratedFDeriv_comp_add_right m c (A x)
  have hpt : A x + c = (x, v) := by
    simp [hA, hc]
  rw [hfun, hstep, htrans, hpt]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnn : (0 : ℝ) ≤ ‖iteratedFDeriv ℝ m W (x, v)‖ := norm_nonneg _
  have hp : ‖A‖ ^ m ≤ 1 := by
    refine pow_le_one₀ (norm_nonneg _) hAnorm
  calc ‖iteratedFDeriv ℝ m W (x, v)‖ * ‖A‖ ^ m
      ≤ ‖iteratedFDeriv ℝ m W (x, v)‖ * 1 := mul_le_mul_of_nonneg_left hp hnn
    _ = ‖iteratedFDeriv ℝ m W (x, v)‖ := mul_one _

/-- **A velocity fibre's iterated derivative is dominated by the joint one** — the twin of
`norm_iteratedFDeriv_positionFibre_le`, with the roles of the two factors exchanged. -/
theorem norm_iteratedFDeriv_velocityFibre_le {m : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ m (u x) v‖
      ≤ ‖iteratedFDeriv ℝ m (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (x, v)‖ := by
  set W : X d × EuclideanSpace ℝ (Fin d) → ℂ := fun p => u p.1 p.2 with hW
  set c : X d × EuclideanSpace ℝ (Fin d) := (x, (0 : EuclideanSpace ℝ (Fin d))) with hc
  set A : EuclideanSpace ℝ (Fin d) →L[ℝ] X d × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.inr ℝ (X d) (EuclideanSpace ℝ (Fin d)) with hA
  have hshift : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fun z => W (z + c)) :=
    hu.comp (contDiff_id.add contDiff_const)
  have hfun : (u x) = (fun z => W (z + c)) ∘ A := by
    funext w
    simp [hW, hc, hA]
  have hstep : iteratedFDeriv ℝ m ((fun z => W (z + c)) ∘ A) v
      = (iteratedFDeriv ℝ m (fun z => W (z + c)) (A v)).compContinuousLinearMap fun _ => A :=
    A.iteratedFDeriv_comp_right hshift v le_rfl
  have hAnorm : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul, hA]
    simp [Prod.norm_def]
  have htrans : iteratedFDeriv ℝ m (fun z => W (z + c)) (A v)
      = iteratedFDeriv ℝ m W (A v + c) := iteratedFDeriv_comp_add_right m c (A v)
  have hpt : A v + c = (x, v) := by
    simp [hA, hc]
  rw [hfun, hstep, htrans, hpt]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnn : (0 : ℝ) ≤ ‖iteratedFDeriv ℝ m W (x, v)‖ := norm_nonneg _
  have hp : ‖A‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hAnorm
  calc ‖iteratedFDeriv ℝ m W (x, v)‖ * ‖A‖ ^ m
      ≤ ‖iteratedFDeriv ℝ m W (x, v)‖ * 1 := mul_le_mul_of_nonneg_left hp hnn
    _ = ‖iteratedFDeriv ℝ m W (x, v)‖ := mul_one _

/-! ## The two joint bounds -/

/-- **The position bound the size estimates spend**:

    ‖∂_{x_j}^m u (x,v)‖ ≤ ‖iteratedFDeriv ℝ m (uncurried u) (x,v)‖ . -/
theorem norm_iteratedPositionDeriv_le (j : Fin d) (m : ℕ)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedPositionDeriv j m u x v‖
      ≤ ‖iteratedFDeriv ℝ m (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (x, v)‖ := by
  have hfib : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fun y : X d => u y v) := by
    have hinc : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
        (fun y : X d => ((y, v) : X d × EuclideanSpace ℝ (Fin d))) :=
      contDiff_id.prodMk contDiff_const
    exact hu.comp hinc
  have h1 : ‖(CoordSobolev.coordDerivX j)^[m] (fun y : X d => u y v) x‖
      ≤ ‖iteratedFDeriv ℝ m (fun y : X d => u y v) x‖ :=
    norm_iterate_coordDerivX_le j m hfib x
  exact h1.trans (norm_iteratedFDeriv_positionFibre_le hu x v)

/-- **The velocity bound the size estimates spend**:

    ‖∂_{v_j}^m u (x,v)‖ ≤ ‖iteratedFDeriv ℝ m (uncurried u) (x,v)‖ . -/
theorem norm_iteratedVelocityDeriv_le (j : Fin d) (m : ℕ)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedVelocityDeriv j m u x v‖
      ≤ ‖iteratedFDeriv ℝ m (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (x, v)‖ := by
  have hfib : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (u x) := by
    have hinc : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
        (fun w : EuclideanSpace ℝ (Fin d) => ((x, w) : X d × EuclideanSpace ℝ (Fin d))) :=
      contDiff_const.prodMk contDiff_id
    exact hu.comp hinc
  have h1 : ‖(velocityStepDeriv j)^[m] (u x) v‖ ≤ ‖iteratedFDeriv ℝ m (u x) v‖ :=
    norm_iterate_velocityStepDeriv_le j m hfib v
  exact h1.trans (norm_iteratedFDeriv_velocityFibre_le hu x v)

/-! ## The joint representation, and joint continuity -/

/-- **The `m`-th derivative of `W` in one fixed direction `y`**, as a scalar function of the base
point.  Introduced because the *fibrewise* iterates `Limit.iteratedPositionDeriv` and
`Limit.iteratedVelocityDeriv` say nothing about joint regularity, and joint measurability is what
every integrability statement on `Q_d × ℝ^d` needs. -/
def dirDerivIter {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (y : P) (m : ℕ) (W : P → ℂ) : P → ℂ :=
  fun p => iteratedFDeriv ℝ m W p (fun _ => y)

theorem dirDerivIter_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (y : P) (W : P → ℂ) : dirDerivIter y 0 W = W := by
  funext p
  rw [dirDerivIter, iteratedFDeriv_zero_apply]

/-- Each step of `dirDerivIter` is one directional derivative — `iteratedFDeriv_succ_apply_left`
together with `fderiv_continuousMultilinear_apply_const_apply`. -/
theorem dirDerivIter_succ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (y : P) {m : ℕ} {W : P → ℂ} (hW : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) W) (p : P) :
    dirDerivIter y (m + 1) W p = fderiv ℝ (dirDerivIter y m W) p y := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m W) p := by
    have hlt : (m : WithTop ℕ∞) < ((m + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self m
    exact (hW.differentiable_iteratedFDeriv hlt) p
  have happ : (fderiv ℝ (dirDerivIter y m W) p) y
      = (fderiv ℝ (iteratedFDeriv ℝ m W) p) y (fun _ : Fin m => y) :=
    fderiv_continuousMultilinear_apply_const_apply hdiff (fun _ : Fin m => y) y
  have hcons : (Fin.cons y (fun _ : Fin m => y) : Fin (m + 1) → P) = fun _ => y := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rw [Fin.cons_zero]
    · intro i
      rw [Fin.cons_succ]
  rw [happ, dirDerivIter, ← hcons, iteratedFDeriv_succ_apply_left]
  simp [Fin.cons_zero, Fin.tail_cons]

/-- `dirDerivIter` is jointly continuous — it is the (continuous) iterated Fréchet derivative
evaluated at a fixed tuple. -/
theorem continuous_dirDerivIter {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (y : P) {m : ℕ} {W : P → ℂ} (hW : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) W) :
    Continuous (dirDerivIter y m W) := by
  have hcont : Continuous (iteratedFDeriv ℝ m W) := hW.continuous_iteratedFDeriv le_rfl
  have heval : Continuous fun L : ContinuousMultilinearMap ℝ (fun _ : Fin m => P) ℂ =>
      L (fun _ => y) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => P) ℂ (fun _ => y)).continuous
  exact heval.comp hcont

/-- The directional derivative of a fibre is the joint one against the injected direction. -/
theorem fderiv_fibre_apply {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {G : P × Q → ℂ} {x : P} {v : Q}
    (hG : DifferentiableAt ℝ G (x, v)) (e : P) :
    fderiv ℝ (fun z : P => G (z, v)) x e = fderiv ℝ G (x, v) (e, 0) := by
  have hinc : HasFDerivAt (fun z : P => ((z, v) : P × Q))
      (ContinuousLinearMap.inl ℝ P Q) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have hcomp : HasFDerivAt (fun z : P => G (z, v))
      ((fderiv ℝ G (x, v)).comp (ContinuousLinearMap.inl ℝ P Q)) x :=
    (hG.hasFDerivAt).comp x hinc
  rw [hcomp.fderiv]
  rfl

/-- The same with the two factors exchanged. -/
theorem fderiv_fibre_apply' {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {G : P × Q → ℂ} {x : P} {v : Q}
    (hG : DifferentiableAt ℝ G (x, v)) (e : Q) :
    fderiv ℝ (fun w : Q => G (x, w)) v e = fderiv ℝ G (x, v) (0, e) := by
  have hinc : HasFDerivAt (fun w : Q => ((x, w) : P × Q))
      (ContinuousLinearMap.inr ℝ P Q) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have hcomp : HasFDerivAt (fun w : Q => G (x, w))
      ((fderiv ℝ G (x, v)).comp (ContinuousLinearMap.inr ℝ P Q)) v :=
    (hG.hasFDerivAt).comp v hinc
  rw [hcomp.fderiv]
  rfl

/-- **The position iterate IS the joint directional derivative** along `(e_j, 0)`.

This is what makes `Limit.iteratedPositionDeriv` a *jointly* continuous object: the fibrewise
iterate alone says nothing about the velocity variable. -/
theorem iteratedPositionDeriv_eq_dirDerivIter (j : Fin d) :
    ∀ (m : ℕ) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ},
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
        (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) →
      ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
        iteratedPositionDeriv j m u x v
          = dirDerivIter ((Geometry.coordinateDirection (d := d) j, (0 : EuclideanSpace ℝ (Fin d))))
              m (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (x, v) := by
  intro m
  induction m with
  | zero =>
    intro u _ x v
    rw [iteratedPositionDeriv_zero, dirDerivIter_zero]
  | succ m ih =>
    intro u hu x v
    set W : X d × EuclideanSpace ℝ (Fin d) → ℂ := fun p => u p.1 p.2 with hW
    set y : X d × EuclideanSpace ℝ (Fin d) :=
      (Geometry.coordinateDirection (d := d) j, (0 : EuclideanSpace ℝ (Fin d))) with hy
    have hum : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) W := by
      refine hu.of_le ?_
      exact_mod_cast Nat.le_succ m
    -- the inner iterate, as a function of the position fibre, is `dirDerivIter y m W (·, v)`
    have hfib : (fun z : X d => iteratedPositionDeriv j m u z v)
        = fun z : X d => dirDerivIter y m W (z, v) := by
      funext z
      exact ih (u := u) hum z v
    have hiter : iteratedPositionDeriv j (m + 1) u x v
        = CoordSobolev.coordDerivX j (fun z : X d => iteratedPositionDeriv j m u z v) x := by
      rw [iteratedPositionDeriv_succ]
    have hdiff : DifferentiableAt ℝ (dirDerivIter y m W) (x, v) := by
      have hcd : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) W := hu
      have hstep : ∀ p : X d × EuclideanSpace ℝ (Fin d),
          dirDerivIter y (m + 1) W p = fderiv ℝ (dirDerivIter y m W) p y := fun p =>
        dirDerivIter_succ y hcd p
      -- differentiability of `dirDerivIter y m W` comes from `iteratedFDeriv` being differentiable
      have hlt : (m : WithTop ℕ∞) < ((m + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.lt_succ_self m
      have hdF : DifferentiableAt ℝ (iteratedFDeriv ℝ m W) (x, v) :=
        (hcd.differentiable_iteratedFDeriv hlt) (x, v)
      have := (hdF.hasFDerivAt.continuousMultilinear_apply_const (fun _ : Fin m => y))
      exact this.differentiableAt
    rw [hiter, hfib]
    have hcd : CoordSobolev.coordDerivX j (fun z : X d => dirDerivIter y m W (z, v)) x
        = fderiv ℝ (fun z : X d => dirDerivIter y m W (z, v)) x
            (Geometry.coordinateDirection (d := d) j) := rfl
    rw [hcd, fderiv_fibre_apply hdiff (Geometry.coordinateDirection (d := d) j)]
    have hyval : ((Geometry.coordinateDirection (d := d) j, (0 : EuclideanSpace ℝ (Fin d)))
        : X d × EuclideanSpace ℝ (Fin d)) = y := rfl
    rw [hyval, ← dirDerivIter_succ y (hu) (x, v)]

/-- **The velocity iterate IS the joint directional derivative** along `(0, e_j)` — the twin of
`iteratedPositionDeriv_eq_dirDerivIter`. -/
theorem iteratedVelocityDeriv_eq_dirDerivIter (j : Fin d) :
    ∀ (m : ℕ) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ},
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
        (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) →
      ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
        iteratedVelocityDeriv j m u x v
          = dirDerivIter (((0 : X d), EuclideanSpace.single j (1 : ℝ)))
              m (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (x, v) := by
  intro m
  induction m with
  | zero =>
    intro u _ x v
    rw [iteratedVelocityDeriv_zero, dirDerivIter_zero]
  | succ m ih =>
    intro u hu x v
    set W : X d × EuclideanSpace ℝ (Fin d) → ℂ := fun p => u p.1 p.2 with hW
    set y : X d × EuclideanSpace ℝ (Fin d) :=
      ((0 : X d), EuclideanSpace.single j (1 : ℝ)) with hy
    have hum : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) W := by
      refine hu.of_le ?_
      exact_mod_cast Nat.le_succ m
    have hfib : (fun w : EuclideanSpace ℝ (Fin d) => iteratedVelocityDeriv j m u x w)
        = fun w : EuclideanSpace ℝ (Fin d) => dirDerivIter y m W (x, w) := by
      funext w
      exact ih (u := u) hum x w
    have hiter : iteratedVelocityDeriv j (m + 1) u x v
        = fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => iteratedVelocityDeriv j m u x w) v
            (EuclideanSpace.single j (1 : ℝ)) := by
      rw [iteratedVelocityDeriv_succ]
    have hdiff : DifferentiableAt ℝ (dirDerivIter y m W) (x, v) := by
      have hlt : (m : WithTop ℕ∞) < ((m + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.lt_succ_self m
      have hdF : DifferentiableAt ℝ (iteratedFDeriv ℝ m W) (x, v) :=
        (hu.differentiable_iteratedFDeriv hlt) (x, v)
      exact (hdF.hasFDerivAt.continuousMultilinear_apply_const
        (fun _ : Fin m => y)).differentiableAt
    rw [hiter, hfib, fderiv_fibre_apply' hdiff (EuclideanSpace.single j (1 : ℝ))]
    have hyval : (((0 : X d), EuclideanSpace.single j (1 : ℝ))
        : X d × EuclideanSpace ℝ (Fin d)) = y := rfl
    rw [hyval, ← dirDerivIter_succ y hu (x, v)]

/-- **Joint continuity of the position iterate.** -/
theorem continuous_iteratedPositionDeriv (j : Fin d) (m : ℕ)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)) :
    Continuous fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j m u p.1 p.2 := by
  have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) => iteratedPositionDeriv j m u p.1 p.2)
      = dirDerivIter ((Geometry.coordinateDirection (d := d) j, (0 : EuclideanSpace ℝ (Fin d))))
          m (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := by
    funext p
    exact iteratedPositionDeriv_eq_dirDerivIter j m hu p.1 p.2
  rw [hfun]
  exact continuous_dirDerivIter _ hu

/-- **Joint continuity of the velocity iterate.** -/
theorem continuous_iteratedVelocityDeriv (j : Fin d) (m : ℕ)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)) :
    Continuous fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedVelocityDeriv j m u p.1 p.2 := by
  have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) => iteratedVelocityDeriv j m u p.1 p.2)
      = dirDerivIter (((0 : X d), EuclideanSpace.single j (1 : ℝ)))
          m (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := by
    funext p
    exact iteratedVelocityDeriv_eq_dirDerivIter j m hu p.1 p.2
  rw [hfun]
  exact continuous_dirDerivIter _ hu

end

end Limit

end LandauDamping
