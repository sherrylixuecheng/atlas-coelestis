import Mathlib
import LandauDamping.Base.CoordSobolev

/-!
# The coordinate-derivative calculus on `EuclideanSpace`

`coordDerivE`, its multi-index fold `iteratedCoordDerivE`, and the four facts every consumer of
the `M007.b` Plancherel chain needs about them: smoothness preservation, Clairaut, the
commutation of one derivative past a fold, and the **peel-one** identity
`∂_i (∂^β f) = ∂^{β + e_i} f`.

Split out of `FiberSobolev/BracketWeight.lean` (whose one idea is the Japanese-bracket weight and
Plancherel for these derivatives) when the finite-order half below was added: the two ideas are
independent, and the combined file would have crossed the repository's size seam.

## Two orders, deliberately

Every statement appears twice.

* At `ContDiff R infinity`, which is what a mollified (`eps > 0`) profile satisfies and what the
  Gevrey-existence workflow has always used.
* At a **finite** order `C^N` with an explicit `ℕ` budget, added for
  `MATH-R9-limit-class-membership`: the `eps` limit of a truncated moment hierarchy is provably
  only finitely differentiable, so `FieldTrace.S3RegE`/`S3RegX` cannot ask for `C^∞`.

**The finite budgets are Mathlib's Clairaut cost, not sharpness claims.** `∂_i ∂_j = ∂_j ∂_i`
needs `C^2` (`ContDiffAt.isSymmSndFDerivAt`, sharp for two derivatives), so a swap performed at
the top of a fold of total degree `D` needs `C^{D+2}`, and the peel-one identity at degree `D` --
whose two sides carry `D + 1` derivatives -- lands at `C^{D+3}` rather than at the mathematically
sufficient `C^{D+1}`. Closing that gap would need an `n`-fold symmetry of `iteratedFDeriv`, which
Mathlib does not have; the cost is two velocity moments in the `eps`-limit budget and is recorded
on `MATH-R9-limit-class-membership`.

## Provenance

Statements and proofs of the `C^∞` half are verbatim from
`PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean`'s `M007.b` block, via
`FiberSobolev/BracketWeight.lean`.
-/

open FourierTransform Complex
open CoordSobolev
open scoped BigOperators ENNReal NNReal FourierTransform RealInnerProductSpace Real ContDiff

namespace FieldTrace

section CoordDerivE

variable {d : ℕ}

/-- Coordinate partial on `EuclideanSpace`: `∂_j f = fderiv f · e_j` with
`e_j = EuclideanSpace.single j 1`.

The `EuclideanSpace` analogue of `CoordSobolev.coordDerivX`; the `X d ↔ E` bridge is `M007.g`,
which the Stage-5 blueprint flags as the block's crux. **Note the direction vectors differ**:
`EuclideanSpace.single` here versus `Geometry.coordinateDirection` there, because the two
carry different norms. -/
noncomputable def coordDerivE (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  fun ξ => fderiv ℝ f ξ (EuclideanSpace.single j (1 : ℝ))

/-- Multi-index coordinate derivative on `EuclideanSpace`, folded **exactly** like
`CoordSobolev.iteratedCoordDerivX` -- same `foldr` over `List.finRange d`, so the two agree
under the `M007.g` bridge. -/
noncomputable def iteratedCoordDerivE (α : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  (List.finRange d).foldr (fun j g => (coordDerivE j)^[α j] g) f

/-- `coordDerivE j f = (apply e_j) ∘ fderiv f`. The form that makes the smoothness and
Clairaut arguments below compositions of continuous linear maps. -/
theorem coordDerivE_eq_comp (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    coordDerivE j f
      = (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ =>
          L (EuclideanSpace.single j (1 : ℝ))) ∘ (fderiv ℝ f) := rfl

theorem contDiff_coordDerivE (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (coordDerivE j f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  rw [coordDerivE_eq_comp]
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp h1

/-- **Clairaut.** Coordinate partials commute on `C^∞` functions. Mathlib's
`second_derivative_symmetric` does the work; everything above it is bookkeeping to present the
two iterated partials as the second derivative evaluated at `(eᵢ, eⱼ)` and `(eⱼ, eᵢ)`. -/
theorem coordDerivE_comm (i j : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    coordDerivE i (coordDerivE j f) = coordDerivE j (coordDerivE i f) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hfd' : Differentiable ℝ (fderiv ℝ f) := hfd.differentiable (by simp)
  funext ξ
  set ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ) with hei
  set ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ) with hej
  have hf2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) ξ) ξ :=
    (hfd'.differentiableAt).hasFDerivAt
  have hcj : HasFDerivAt (coordDerivE j f)
      ((ContinuousLinearMap.apply ℝ ℂ ej).comp (fderiv ℝ (fderiv ℝ f) ξ)) ξ := by
    rw [coordDerivE_eq_comp]
    exact (ContinuousLinearMap.apply ℝ ℂ ej).hasFDerivAt.comp ξ hf2
  have hci : HasFDerivAt (coordDerivE i f)
      ((ContinuousLinearMap.apply ℝ ℂ ei).comp (fderiv ℝ (fderiv ℝ f) ξ)) ξ := by
    rw [coordDerivE_eq_comp]
    exact (ContinuousLinearMap.apply ℝ ℂ ei).hasFDerivAt.comp ξ hf2
  have lhs : coordDerivE i (coordDerivE j f) ξ = fderiv ℝ (fderiv ℝ f) ξ ei ej := by
    have h0 : coordDerivE i (coordDerivE j f) ξ = fderiv ℝ (coordDerivE j f) ξ ei := rfl
    rw [h0, hcj.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have rhs : coordDerivE j (coordDerivE i f) ξ = fderiv ℝ (fderiv ℝ f) ξ ej ei := by
    have h0 : coordDerivE j (coordDerivE i f) ξ = fderiv ℝ (coordDerivE i f) ξ ej := rfl
    rw [h0, hci.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [lhs, rhs]
  exact second_derivative_symmetric (fun y => (hdf y).hasFDerivAt) hf2 ei ej

theorem contDiff_iterate_coordDerivE (j : Fin d) (m : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ ((coordDerivE j)^[m] f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact contDiff_coordDerivE j ih

theorem coordDerivE_comm_iterate (i l : Fin d) (m : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    coordDerivE i ((coordDerivE l)^[m] f) = (coordDerivE l)^[m] (coordDerivE i f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',
      coordDerivE_comm i l (contDiff_iterate_coordDerivE l m hf), ih,
      Function.iterate_succ_apply']

theorem coordDerivE_iterate_iterate_comm (a l : Fin d) (n m : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ ∞ f) :
    (coordDerivE a)^[n] ((coordDerivE l)^[m] f)
      = (coordDerivE l)^[m] ((coordDerivE a)^[n] f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      coordDerivE_comm_iterate a l m (contDiff_iterate_coordDerivE a n hf),
      Function.iterate_succ_apply']

theorem contDiff_foldDeriv (l : List (Fin d)) (β : Fin d → ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (l.foldr (fun j g => (coordDerivE j)^[β j] g) f) := by
  induction l with
  | nil => simpa using hf
  | cons a t ih => exact contDiff_iterate_coordDerivE a (β a) ih

theorem contDiff_iteratedCoordDerivE (β : Fin d → ℕ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (iteratedCoordDerivE β f) :=
  contDiff_foldDeriv _ _ hf

/-- The fold ignores updating `β` at an index not in the list. -/
theorem foldDeriv_update_notMem (l : List (Fin d)) (β : Fin d → ℕ) (i : Fin d) (v : ℕ)
    (hi : i ∉ l) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    l.foldr (fun j g => (coordDerivE j)^[Function.update β i v j] g) f
      = l.foldr (fun j g => (coordDerivE j)^[β j] g) f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : a ≠ i := fun h => hi (h ▸ List.mem_cons_self ..)
    have hit : i ∉ t := fun h => hi (List.mem_cons_of_mem _ h)
    simp only [List.foldr_cons, Function.update_of_ne ha, ih hit]

/-- Pull the `i`-derivatives of a fold to the front (Clairaut over a list). The nodup-ness of
`List.finRange` is what makes the erased tail's `β` untouched. -/
theorem foldDeriv_erase (l : List (Fin d)) (β : Fin d → ℕ) (i : Fin d) (hi : i ∈ l)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ ∞ f) :
    l.foldr (fun j g => (coordDerivE j)^[β j] g) f
      = (coordDerivE i)^[β i]
          ((l.erase i).foldr (fun j g => (coordDerivE j)^[β j] g) f) := by
  induction l with
  | nil => exact absurd hi (List.not_mem_nil)
  | cons a t ih =>
    by_cases hia : i = a
    · subst hia
      rw [List.erase_cons_head, List.foldr_cons]
    · have hit : i ∈ t := (List.mem_cons.1 hi).resolve_left hia
      have hai : a ≠ i := fun h => hia h.symm
      rw [List.foldr_cons, ih hit,
        coordDerivE_iterate_iterate_comm a i (β a) (β i)
          (contDiff_foldDeriv (t.erase i) β hf),
        List.erase_cons_tail (not_beq_of_ne hai), List.foldr_cons]

/-- **The add-one lemma (Clairaut, fold form).** Applying `coordDerivE i` to a fold-form
multi-index derivative of a `C^∞` function increments the `i`-th index.

**This is what keeps the whole `M007.b` induction inside the coordinate-partial bundle**: every
intermediate stays in fold form, so `S3RegE`'s hypotheses -- which are about
`iteratedCoordDerivE`, not about `iteratedFDeriv` -- suffice throughout. -/
theorem coordDerivE_iteratedCoordDerivE (i : Fin d) (β : Fin d → ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ ∞ f) :
    coordDerivE i (iteratedCoordDerivE β f)
      = iteratedCoordDerivE (Function.update β i (β i + 1)) f := by
  have hi : i ∈ List.finRange d := List.mem_finRange i
  rw [iteratedCoordDerivE, iteratedCoordDerivE,
    foldDeriv_erase (List.finRange d) β i hi hf,
    foldDeriv_erase (List.finRange d) (Function.update β i (β i + 1)) i hi hf,
    Function.update_self,
    foldDeriv_update_notMem _ β i (β i + 1) ((List.nodup_finRange d).not_mem_erase),
    Function.iterate_succ_apply']

/-- `∑ (update β k (β k + 1)) = ∑ β + 1`. The arithmetic that keeps the `M007.b` induction on
total degree, and the degree bookkeeping of the finite-order peel-one lemma below. -/
theorem sum_update_succ (β : Fin d → ℕ) (k : Fin d) :
    ∑ i, Function.update β k (β k + 1) i = (∑ i, β i) + 1 := by
  have hpt : ∀ i, Function.update β k (β k + 1) i = β i + (if i = k then 1 else 0) := by
    intro i
    by_cases h : i = k
    · subst h; simp [Function.update_self]
    · rw [Function.update_of_ne h, if_neg h, add_zero]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-! ## The same calculus at a finite smoothness order

Each statement above, restated with an explicit `ℕ` budget. See the module docstring for why the
budgets are what they are, and `MATH-R9-limit-class-membership` for why they are needed. -/

/-- **One coordinate derivative costs one order** on `EuclideanSpace`. -/
theorem contDiff_coordDerivE_of_le (j : Fin d) {N n : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ (N : WithTop ℕ∞) f) (hN : n + 1 ≤ N) :
    ContDiff ℝ (n : WithTop ℕ∞) (coordDerivE j f) := by
  have h1 : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ f) := by
    refine hf.fderiv_right ?_
    have hcast : ((n : WithTop ℕ∞) + 1) = ((n + 1 : ℕ) : WithTop ℕ∞) := by push_cast; ring
    rw [hcast]
    exact_mod_cast hN
  rw [coordDerivE_eq_comp]
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp h1

/-- **Clairaut at `C^2`**, the sharp hypothesis. -/
theorem coordDerivE_comm_of_le (i j : Fin d) {N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ (N : WithTop ℕ∞) f) (hN : 2 ≤ N) :
    coordDerivE i (coordDerivE j f) = coordDerivE j (coordDerivE i f) := by
  have hf2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) f := contDiff_of_natLe hf hN
  have hdf : Differentiable ℝ f := hf2.differentiable (by norm_num)
  have hfd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (fderiv ℝ f) := by
    refine hf2.fderiv_right ?_
    norm_num
  have hfd' : Differentiable ℝ (fderiv ℝ f) := hfd.differentiable (by norm_num)
  funext ξ
  set ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ) with hei
  set ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ) with hej
  have hf2' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) ξ) ξ :=
    (hfd'.differentiableAt).hasFDerivAt
  have hcj : HasFDerivAt (coordDerivE j f)
      ((ContinuousLinearMap.apply ℝ ℂ ej).comp (fderiv ℝ (fderiv ℝ f) ξ)) ξ := by
    rw [coordDerivE_eq_comp]
    exact (ContinuousLinearMap.apply ℝ ℂ ej).hasFDerivAt.comp ξ hf2'
  have hci : HasFDerivAt (coordDerivE i f)
      ((ContinuousLinearMap.apply ℝ ℂ ei).comp (fderiv ℝ (fderiv ℝ f) ξ)) ξ := by
    rw [coordDerivE_eq_comp]
    exact (ContinuousLinearMap.apply ℝ ℂ ei).hasFDerivAt.comp ξ hf2'
  have lhs : coordDerivE i (coordDerivE j f) ξ = fderiv ℝ (fderiv ℝ f) ξ ei ej := by
    have h0 : coordDerivE i (coordDerivE j f) ξ = fderiv ℝ (coordDerivE j f) ξ ei := rfl
    rw [h0, hcj.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have rhs : coordDerivE j (coordDerivE i f) ξ = fderiv ℝ (fderiv ℝ f) ξ ej ei := by
    have h0 : coordDerivE j (coordDerivE i f) ξ = fderiv ℝ (coordDerivE i f) ξ ej := rfl
    rw [h0, hci.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [lhs, rhs]
  exact second_derivative_symmetric (fun y => (hdf y).hasFDerivAt) hf2' ei ej

/-- **An `m`-fold single-axis iterate costs `m` orders.** -/
theorem contDiff_iterate_coordDerivE_of_le (j : Fin d) (m : ℕ) {N n : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ (N : WithTop ℕ∞) f) (hN : m + n ≤ N) :
    ContDiff ℝ (n : WithTop ℕ∞) ((coordDerivE j)^[m] f) := by
  induction m generalizing N f with
  | zero => simpa using contDiff_of_natLe hf (by omega)
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (N := N - 1) (contDiff_coordDerivE_of_le j hf (by omega)) (by omega)

/-- `∂_i` past the single-axis iterate `(∂_l)^[m]`, at `C^{m+2}`. -/
theorem coordDerivE_comm_iterate_of_le (i l : Fin d) (m : ℕ) {N : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ (N : WithTop ℕ∞) f) (hN : m + 2 ≤ N) :
    coordDerivE i ((coordDerivE l)^[m] f) = (coordDerivE l)^[m] (coordDerivE i f) := by
  induction m generalizing N f with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply,
        ih (N := N - 1) (contDiff_coordDerivE_of_le l hf (by omega)) (by omega),
        coordDerivE_comm_of_le i l hf (by omega), ← Function.iterate_succ_apply]

/-- Two single-axis iterates commute, at two orders above their total. -/
theorem coordDerivE_iterate_iterate_comm_of_le (a l : Fin d) (n m : ℕ) {N : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ (N : WithTop ℕ∞) f)
    (hN : n + m + 2 ≤ N) :
    (coordDerivE a)^[n] ((coordDerivE l)^[m] f)
      = (coordDerivE l)^[m] ((coordDerivE a)^[n] f) := by
  induction n generalizing N f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih hf (by omega),
      coordDerivE_comm_iterate_of_le a l m
        (contDiff_iterate_coordDerivE_of_le a n (n := m + 2) hf (by omega)) le_rfl,
      Function.iterate_succ_apply']

/-- **A fold costs the total degree it carries over the list.** -/
theorem contDiff_foldDeriv_of_le (l : List (Fin d)) (β : Fin d → ℕ) {N n : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ (N : WithTop ℕ∞) f)
    (hN : (l.map β).sum + n ≤ N) :
    ContDiff ℝ (n : WithTop ℕ∞) (l.foldr (fun j g => (coordDerivE j)^[β j] g) f) := by
  induction l generalizing n with
  | nil => exact contDiff_of_natLe hf (by simpa using hN)
  | cons a t ih =>
    rw [List.foldr_cons]
    refine contDiff_iterate_coordDerivE_of_le a (β a) (N := β a + n) (ih ?_) le_rfl
    simp only [List.map_cons, List.sum_cons] at hN
    omega

/-- **The fold at a finite order.** `C^N` with `|β| + n ≤ N` gives `∂^β f ∈ C^n`. -/
theorem contDiff_iteratedCoordDerivE_of_le (β : Fin d → ℕ) {N n : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ (N : WithTop ℕ∞) f)
    (hN : (∑ i, β i) + n ≤ N) :
    ContDiff ℝ (n : WithTop ℕ∞) (iteratedCoordDerivE β f) := by
  rw [iteratedCoordDerivE]
  exact contDiff_foldDeriv_of_le (List.finRange d) β hf (by rwa [← Fin.sum_univ_def])

/-- Pull the `i`-derivatives of a fold to the front, at two orders above the fold's degree. -/
theorem foldDeriv_erase_of_le (l : List (Fin d)) (β : Fin d → ℕ) (i : Fin d) (hi : i ∈ l)
    {N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ (N : WithTop ℕ∞) f)
    (hN : (l.map β).sum + 2 ≤ N) :
    l.foldr (fun j g => (coordDerivE j)^[β j] g) f
      = (coordDerivE i)^[β i]
          ((l.erase i).foldr (fun j g => (coordDerivE j)^[β j] g) f) := by
  induction l with
  | nil => exact absurd hi (List.not_mem_nil)
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at hN
    by_cases hia : i = a
    · subst hia
      rw [List.erase_cons_head, List.foldr_cons]
    · have hit : i ∈ t := (List.mem_cons.1 hi).resolve_left hia
      have hai : a ≠ i := fun h => hia h.symm
      have hperm : (t.map β).sum = β i + ((t.erase i).map β).sum := by
        have h := ((List.perm_cons_erase hit).map β).sum_eq
        simpa using h
      rw [List.foldr_cons, ih hit (by omega),
        coordDerivE_iterate_iterate_comm_of_le a i (β a) (β i)
          (contDiff_foldDeriv_of_le (t.erase i) β (n := β a + β i + 2) hf (by omega)) le_rfl,
        List.erase_cons_tail (not_beq_of_ne hai), List.foldr_cons]

/-- **The add-one lemma at a finite order**: applying `∂_i` to a fold-form multi-index derivative
of a `C^N` function increments the `i`-th index, provided `|β| + 3 ≤ N`.

The `+3` is Mathlib's Clairaut budget read at the *incremented* index `|β| + 1`; the identity
itself carries only `|β| + 1` derivatives. See the module docstring. -/
theorem coordDerivE_iteratedCoordDerivE_of_le (i : Fin d) (β : Fin d → ℕ) {N : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ (N : WithTop ℕ∞) f)
    (hN : (∑ j, β j) + 3 ≤ N) :
    coordDerivE i (iteratedCoordDerivE β f)
      = iteratedCoordDerivE (Function.update β i (β i + 1)) f := by
  have hi : i ∈ List.finRange d := List.mem_finRange i
  have hsum : ((List.finRange d).map β).sum = ∑ j, β j := (Fin.sum_univ_def β).symm
  have hsum' : ((List.finRange d).map (Function.update β i (β i + 1))).sum = (∑ j, β j) + 1 := by
    rw [← Fin.sum_univ_def, sum_update_succ]
  rw [iteratedCoordDerivE, iteratedCoordDerivE,
    foldDeriv_erase_of_le (List.finRange d) β i hi hf (by omega),
    foldDeriv_erase_of_le (List.finRange d) (Function.update β i (β i + 1)) i hi hf (by omega),
    Function.update_self,
    foldDeriv_update_notMem _ β i (β i + 1) ((List.nodup_finRange d).not_mem_erase),
    Function.iterate_succ_apply']

end CoordDerivE

end FieldTrace
