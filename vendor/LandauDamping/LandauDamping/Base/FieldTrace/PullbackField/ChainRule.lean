import Mathlib
import LandauDamping.Base.FieldTrace.FieldBound.Assembly

/-!
# The exact iterated affine-pullback chain rule

P00A `M005` / `L6` / `S4`, and `lem:P00A-pullback-chain-rule`, `eq:P00A-chain-rule`.

The one identity this module exists for: for `C^∞` data `Φ`,

    ∂_z^α ∂_v^β [Φ(z + t v)] = t^{|β|} (∂_x^{α+β} Φ)(z + t v),

i.e. `pullback_iteratedPhaseDeriv`. Every derivative of the free-transport pullback is a
derivative of `Φ` at the shifted point, times a power of `t` -- **no error term, no constant**,
which is why the `W^{N,∞}_{z,v}` bound of slice 9's `Bounds` module costs nothing beyond the
`W^{N,∞}_x` bound already proved in slice 8.

## The four ingredients

1. **`C^∞` is preserved by `coordDerivX`** and by its iterates and multi-index folds. Three of
   those four facts already exist, as `FieldBound/Assembly`'s `coordDerivX_contDiffInf`,
   `coordDerivX_iterate_contDiffInf` and `foldr_coordDerivX_contDiffInf`; this module adds only the
   multi-index form `contDiff_iteratedCoordDerivX`.
2. **Clairaut**, `coordDerivX_comm`: coordinate derivatives of a `C^∞` function commute, via
   Mathlib's `IsSymmSndFDerivAt`. This is what makes the fold order in `iteratedCoordDerivX` a
   harmless spelling choice rather than a real constraint.
3. **Multi-index additivity**, `iteratedCoordDerivX_add`: `∂_x^{α+β} = ∂_x^α ∂_x^β`, by
   commuting plus a one-derivative peel off a `Nodup` list.
4. **Two precomposition chain rules**, translation (`iteratedCoordDerivX_translation`) and scaling
   (`iteratedCoordDerivX_scaling`, which is where the `t^{|β|}` comes from).

The pullback identity is then three rewrites: scale in `v`, translate in `z`, and split the
multi-index.

## Why the additivity is the delicate one

`∂_x^{α+β} = ∂_x^α ∂_x^β` is *false* at the definitional level -- both sides are folds over
`List.finRange d` and the fold interleaves the axes differently on the two sides. It is recovered
only from Clairaut, and the induction has to peel a single derivative off a specific axis while
proving the remaining exponents unchanged. `foldr_add_single` is that peel, and it is stated with
the incremented multi-index supplied **abstractly** as `δ` with `δ i = γ i + 1` -- writing
`(γ + Pi.single i 1) j` literally inside the `foldr` binder makes the induction hypothesis
unusable.

## Regularity convention

`ContDiff ℝ ∞`, i.e. `C^∞`, for every iterated identity. The single-derivative corollaries
consumed by `L8` live in the `Bounds` module and are stated under the weaker `Differentiable ℝ`,
matching `lemma_006`. `∞` here is Mathlib's `((⊤ : ℕ∞) : WithTop ℕ∞)` and is **not** the analytic
order `ω = (⊤ : WithTop ℕ∞)`; the source writes it `(⊤ : ℕ∞)`, the same term.

The field this is applied to really is `C^∞`: `field_contDiff` (slice 8) supplies `ContDiff ℝ N`
for every `N : ℕ∞`, `∞` included.

## Migration notes

* **The three `C^∞`-preservation facts are imported, not re-proved.** The source states them here
  as `contDiff_coordDerivX_gen`, `contDiff_iterate_coordDerivX_gen` and `contDiff_foldr_iterate`;
  slice 8 had already needed them for the vector-to-component reduction in `FieldBound/Assembly`,
  where they were `private`. Slice 9 drops the `private` rather than duplicating three proofs. The
  import direction is the source's own (`PullbackField` imports `FieldBound`), so nothing is
  inverted; on promotion all of them travel together to `Base/CoordSobolev` under ledger entry
  `M4`.
* **`coordDerivX_const_smul` is the real-scalar sibling** of `ModeDerivatives.coordDerivX_const_mul`
  (complex multiplication). Both are needed: the scaling chain rule produces a real `t ^ m`, and the
  mode calculus a complex coefficient.
* The `foldr`-level scaffolding is `private`. The source exports all of it; nothing outside this
  file uses any of it, and the multi-index forms are the interface.

## Provenance

`PDE/HarmonicAnalysis/FieldTrace/PullbackField.lean` lines 1-435 at TestProject tag
`phase4-reference` (`d806e17`), less the three `C^∞`-preservation lemmas noted above.
-/

open Geometry
open CoordSobolev
open scoped BigOperators ContDiff

namespace FieldTrace

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## `C^∞` preservation, multi-index form -/

/-- The multi-index coordinate derivative `iteratedCoordDerivX γ` preserves `C^∞`. The three
`foldr`-level cases are `FieldBound/Assembly`'s. -/
theorem contDiff_iteratedCoordDerivX {d : ℕ} (γ : Fin d → ℕ) {f : X d → F}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (iteratedCoordDerivX γ f) := by
  rw [iteratedCoordDerivX_def]
  exact foldr_coordDerivX_contDiffInf γ hf (List.finRange d)

/-! ## Clairaut: coordinate derivatives commute -/

/-- For `C^∞` `f` the coordinate derivatives commute pointwise, `∂_i ∂_j f = ∂_j ∂_i f`.

Both sides are read as the second Fréchet derivative tested against the two coordinate
directions, and Mathlib's `IsSymmSndFDerivAt` (available at `C^2`, hence a fortiori here)
exchanges them. -/
theorem coordDerivX_comm {d : ℕ} (i j : Fin d) {f : X d → F} (hf : ContDiff ℝ ∞ f) :
    coordDerivX i (coordDerivX j f) = coordDerivX j (coordDerivX i f) := by
  funext x
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hle : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    simpa using WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt hle
  have key : ∀ a b : Fin d,
      coordDerivX a (coordDerivX b f) x
        = (fderiv ℝ (fderiv ℝ f) x (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ)) := by
    intro a b
    have hu : DifferentiableAt ℝ (fun _ : X d => (Pi.single b (1 : ℝ) : X d)) x :=
      differentiableAt_const _
    have hc : DifferentiableAt ℝ (fderiv ℝ f) x := hd.differentiable (by simp) x
    change fderiv ℝ (fun y => (fderiv ℝ f y) (Pi.single b (1 : ℝ))) x (Pi.single a (1 : ℝ)) = _
    rw [fderiv_clm_apply hc hu]
    simp
  rw [key i j, key j i, hsymm.eq]

/-- `coordDerivX i` commutes with the single-axis iterate `(coordDerivX j)^[m]`. -/
private theorem coordDerivX_comm_iterate {d : ℕ} (i j : Fin d) (m : ℕ) {f : X d → F}
    (hf : ContDiff ℝ ∞ f) :
    coordDerivX i ((coordDerivX j)^[m] f) = (coordDerivX j)^[m] (coordDerivX i f) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (coordDerivX_contDiffInf j hf),
        coordDerivX_comm i j hf, ← Function.iterate_succ_apply]

/-- `coordDerivX i` commutes with a `foldr` of iterated coordinate derivatives. -/
private theorem coordDerivX_comm_foldr {d : ℕ} (i : Fin d) (γ : Fin d → ℕ) (L : List (Fin d))
    {f : X d → F} (hf : ContDiff ℝ ∞ f) :
    coordDerivX i (L.foldr (fun j g => (coordDerivX j)^[γ j] g) f)
      = L.foldr (fun j g => (coordDerivX j)^[γ j] g) (coordDerivX i f) := by
  induction L with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons, List.foldr_cons,
        coordDerivX_comm_iterate i j (γ j) (foldr_coordDerivX_contDiffInf γ hf l), ih]

/-- `coordDerivX i` commutes with `iteratedCoordDerivX γ` for `C^∞` `f`. -/
theorem coordDerivX_comm_iteratedCoordDerivX {d : ℕ} (i : Fin d) (γ : Fin d → ℕ) {f : X d → F}
    (hf : ContDiff ℝ ∞ f) :
    coordDerivX i (iteratedCoordDerivX γ f) = iteratedCoordDerivX γ (coordDerivX i f) := by
  rw [iteratedCoordDerivX_def, iteratedCoordDerivX_def]
  exact coordDerivX_comm_foldr i γ (List.finRange d) hf

/-! ## Multi-index additivity `∂_x^{α+β} = ∂_x^α ∂_x^β` -/

/-- A `foldr` of iterated coordinate derivatives depends only on the values of the multi-index
at the elements of the list. -/
private theorem foldr_iterate_congr {d : ℕ} {γ₁ γ₂ : Fin d → ℕ} (L : List (Fin d))
    (h : ∀ j ∈ L, γ₁ j = γ₂ j) (f : X d → F) :
    L.foldr (fun j g => (coordDerivX j)^[γ₁ j] g) f
      = L.foldr (fun j g => (coordDerivX j)^[γ₂ j] g) f := by
  induction L with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, List.foldr_cons, h j (List.mem_cons_self),
        ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

/-- Peeling a single derivative on a `Nodup` list containing `i`. The incremented multi-index is
supplied **abstractly** as `δ` (with `δ i = γ i + 1` and `δ = γ` off `i`), which avoids writing
`(γ + e_i) j` literally inside the `foldr` binder -- the induction hypothesis would then be about
a different function. -/
private theorem foldr_add_single {d : ℕ} (γ δ : Fin d → ℕ) (i : Fin d)
    (hδi : δ i = γ i + 1) (hδne : ∀ k, k ≠ i → δ k = γ k) :
    ∀ L : List (Fin d), L.Nodup → i ∈ L → ∀ {f : X d → F}, ContDiff ℝ ∞ f →
    L.foldr (fun j g => (coordDerivX j)^[δ j] g) f
      = coordDerivX i (L.foldr (fun j g => (coordDerivX j)^[γ j] g) f) := by
  intro L
  induction L with
  | nil => intro _ hmem; simp at hmem
  | cons j l ih =>
    intro hnodup hmem f hf
    rw [List.nodup_cons] at hnodup
    obtain ⟨hjl, hl⟩ := hnodup
    rw [List.foldr_cons, List.foldr_cons]
    by_cases hij : i = j
    · -- `i = j`: then `i ∉ l`, so `δ = γ` on all of `l` and the extra derivative is the outermost
      subst hij
      have hcongr : l.foldr (fun j g => (coordDerivX j)^[δ j] g) f
          = l.foldr (fun j g => (coordDerivX j)^[γ j] g) f := by
        refine foldr_iterate_congr l (fun k hk => ?_) f
        exact hδne k (fun h => hjl (h ▸ hk))
      rw [hδi, hcongr, Function.iterate_succ_apply']
    · -- `i ≠ j`: the exponent of `j` is unchanged, recurse on `l` and commute past axis `j`
      have hmem' : i ∈ l := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h hij
        · exact h
      rw [hδne j (fun h => hij h.symm), ih hl hmem' hf,
          coordDerivX_comm_iterate i j (γ j) (foldr_coordDerivX_contDiffInf γ hf l)]

/-- Peel one coordinate derivative: `∂_x^{γ + e_i} f = ∂_i (∂_x^γ f)` for `C^∞` `f`. -/
theorem iteratedCoordDerivX_add_single {d : ℕ} (γ : Fin d → ℕ) (i : Fin d) {f : X d → F}
    (hf : ContDiff ℝ ∞ f) :
    iteratedCoordDerivX (γ + Pi.single i (1 : ℕ)) f = coordDerivX i (iteratedCoordDerivX γ f) := by
  rw [iteratedCoordDerivX_def, iteratedCoordDerivX_def]
  refine foldr_add_single γ (γ + Pi.single i (1 : ℕ)) i ?_ ?_
    (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i) hf
  · simp [Pi.add_apply, Pi.single_eq_same]
  · intro k hk; simp [Pi.add_apply, Pi.single_eq_of_ne hk]

/-! ## The same calculus at a finite smoothness order

`FieldTrace.S3RegX`/`S3RegE` ask for finitely many derivatives, not for `C^∞` (register entry
`MATH-R9-limit-class-membership`: the `ε` limit of a truncated moment hierarchy is provably only
finitely differentiable). Each `C^∞` statement above is restated here with an explicit `ℕ` budget.

**The budgets are what Mathlib's Clairaut costs, not a sharpness claim.** `∂_i ∂_j = ∂_j ∂_i`
needs `C^2` (`ContDiffAt.isSymmSndFDerivAt`, sharp), and each swap performed at the top of a fold
of total degree `D` therefore needs `C^{D+2}` — so the peel-one identity at degree `D`, whose two
sides carry `D + 1` derivatives, is available here at `C^{D+2}` and not at the mathematically
sufficient `C^{D+1}`. Closing that one-order gap would need an `n`-fold symmetry of
`iteratedFDeriv`, which Mathlib does not have. -/

/-- **The fold at a finite order.** `C^N` with `|γ| + n ≤ N` gives `∂_x^γ f ∈ C^n`.

Regime: every `d`, `γ`, `f`; the `C^∞` case is `contDiff_iteratedCoordDerivX`. -/
theorem contDiff_iteratedCoordDerivX_of_le {d : ℕ} (γ : Fin d → ℕ) {N n : ℕ} {f : X d → F}
    (hf : ContDiff ℝ (N : WithTop ℕ∞) f) (hN : (∑ i, γ i) + n ≤ N) :
    ContDiff ℝ (n : WithTop ℕ∞) (iteratedCoordDerivX γ f) := by
  rw [iteratedCoordDerivX_def]
  refine foldr_coordDerivX_contDiff_of_le γ (List.finRange d) hf ?_
  rwa [← Fin.sum_univ_def]

/-- **Clairaut at `C^2`**, the sharp hypothesis: `∂_i ∂_j f = ∂_j ∂_i f`.

Regime: every `d`, `i`, `j`, `f` with two orders of smoothness. -/
theorem coordDerivX_comm_of_le {d : ℕ} (i j : Fin d) {N : ℕ} {f : X d → F}
    (hf : ContDiff ℝ (N : WithTop ℕ∞) f) (hN : 2 ≤ N) :
    coordDerivX i (coordDerivX j f) = coordDerivX j (coordDerivX i f) := by
  have hf2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) f := contDiff_of_natLe hf hN
  have hd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (fderiv ℝ f) := by
    refine hf2.fderiv_right ?_
    norm_num
  have hle : minSmoothness ℝ 2 ≤ ((2 : ℕ) : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    norm_num
  funext x
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf2.contDiffAt.isSymmSndFDerivAt hle
  have key : ∀ a b : Fin d,
      coordDerivX a (coordDerivX b f) x
        = (fderiv ℝ (fderiv ℝ f) x (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ)) := by
    intro a b
    have hu : DifferentiableAt ℝ (fun _ : X d => (Pi.single b (1 : ℝ) : X d)) x :=
      differentiableAt_const _
    have hc : DifferentiableAt ℝ (fderiv ℝ f) x := hd.differentiable (by norm_num) x
    change fderiv ℝ (fun y => (fderiv ℝ f y) (Pi.single b (1 : ℝ))) x (Pi.single a (1 : ℝ)) = _
    rw [fderiv_clm_apply hc hu]
    simp
  rw [key i j, key j i, hsymm.eq]

/-- `∂_i` past the single-axis iterate `(∂_j)^[m]`, at `C^{m+2}`. -/
theorem coordDerivX_comm_iterate_of_le {d : ℕ} (i j : Fin d) (m : ℕ) {N : ℕ} {f : X d → F}
    (hf : ContDiff ℝ (N : WithTop ℕ∞) f) (hN : m + 2 ≤ N) :
    coordDerivX i ((coordDerivX j)^[m] f) = (coordDerivX j)^[m] (coordDerivX i f) := by
  induction m generalizing N f with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply,
        ih (N := N - 1) (coordDerivX_contDiff_of_le j hf (by omega)) (by omega),
        coordDerivX_comm_of_le i j hf (by omega), ← Function.iterate_succ_apply]

/-- `∂_i` past a fold, at two orders above the fold's total degree over the list. -/
theorem coordDerivX_comm_foldr_of_le {d : ℕ} (i : Fin d) (γ : Fin d → ℕ) (L : List (Fin d))
    {N : ℕ} {f : X d → F} (hf : ContDiff ℝ (N : WithTop ℕ∞) f)
    (hN : (L.map γ).sum + 2 ≤ N) :
    coordDerivX i (L.foldr (fun j g => (coordDerivX j)^[γ j] g) f)
      = L.foldr (fun j g => (coordDerivX j)^[γ j] g) (coordDerivX i f) := by
  induction L with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons] at hN
    rw [List.foldr_cons, List.foldr_cons,
        coordDerivX_comm_iterate_of_le i j (γ j)
          (foldr_coordDerivX_contDiff_of_le γ l (N := N) (n := γ j + 2) hf (by omega)) le_rfl,
        ih (by omega)]

/-- `∂_i` past `∂_x^γ`, at `C^{|γ|+2}`. The finite-order form of
`coordDerivX_comm_iteratedCoordDerivX`. -/
theorem coordDerivX_comm_iteratedCoordDerivX_of_le {d : ℕ} (i : Fin d) (γ : Fin d → ℕ)
    {N : ℕ} {f : X d → F} (hf : ContDiff ℝ (N : WithTop ℕ∞) f) (hN : (∑ j, γ j) + 2 ≤ N) :
    coordDerivX i (iteratedCoordDerivX γ f) = iteratedCoordDerivX γ (coordDerivX i f) := by
  rw [iteratedCoordDerivX_def, iteratedCoordDerivX_def]
  exact coordDerivX_comm_foldr_of_le i γ (List.finRange d) hf (by rwa [← Fin.sum_univ_def])

/-- The finite-order form of `foldr_add_single`. -/
private theorem foldr_add_single_of_le {d : ℕ} (γ δ : Fin d → ℕ) (i : Fin d)
    (hδi : δ i = γ i + 1) (hδne : ∀ k, k ≠ i → δ k = γ k) :
    ∀ L : List (Fin d), L.Nodup → i ∈ L → ∀ {N : ℕ} {f : X d → F},
      ContDiff ℝ (N : WithTop ℕ∞) f → (L.map γ).sum + 2 ≤ N →
      L.foldr (fun j g => (coordDerivX j)^[δ j] g) f
        = coordDerivX i (L.foldr (fun j g => (coordDerivX j)^[γ j] g) f) := by
  intro L
  induction L with
  | nil => intro _ hmem; simp at hmem
  | cons j l ih =>
    intro hnodup hmem N f hf hN
    simp only [List.map_cons, List.sum_cons] at hN
    rw [List.nodup_cons] at hnodup
    obtain ⟨hjl, hl⟩ := hnodup
    rw [List.foldr_cons, List.foldr_cons]
    by_cases hij : i = j
    · subst hij
      have hcongr : l.foldr (fun j g => (coordDerivX j)^[δ j] g) f
          = l.foldr (fun j g => (coordDerivX j)^[γ j] g) f := by
        refine foldr_iterate_congr l (fun k hk => ?_) f
        exact hδne k (fun h => hjl (h ▸ hk))
      rw [hδi, hcongr, Function.iterate_succ_apply']
    · have hmem' : i ∈ l := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h hij
        · exact h
      rw [hδne j (fun h => hij h.symm), ih hl hmem' hf (by omega),
          coordDerivX_comm_iterate_of_le i j (γ j)
            (foldr_coordDerivX_contDiff_of_le γ l (N := N) (n := γ j + 2) hf (by omega)) le_rfl]

/-- **Peel one coordinate derivative at a finite order**: `∂_x^{γ + e_i} f = ∂_i (∂_x^γ f)` for
`f ∈ C^N` with `|γ| + 2 ≤ N`.

The `+2` is Mathlib's Clairaut budget, not the sharp order — see the section docstring. -/
theorem iteratedCoordDerivX_add_single_of_le {d : ℕ} (γ : Fin d → ℕ) (i : Fin d) {N : ℕ}
    {f : X d → F} (hf : ContDiff ℝ (N : WithTop ℕ∞) f) (hN : (∑ j, γ j) + 2 ≤ N) :
    iteratedCoordDerivX (γ + Pi.single i (1 : ℕ)) f
      = coordDerivX i (iteratedCoordDerivX γ f) := by
  rw [iteratedCoordDerivX_def, iteratedCoordDerivX_def]
  refine foldr_add_single_of_le γ (γ + Pi.single i (1 : ℕ)) i ?_ ?_
    (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i) hf ?_
  · simp [Pi.add_apply, Pi.single_eq_same]
  · intro k hk; simp [Pi.add_apply, Pi.single_eq_of_ne hk]
  · rwa [← Fin.sum_univ_def]

/-- **Multi-index additivity** for `C^∞` `f`: `∂_x^{α+β} f = ∂_x^α (∂_x^β f)`.

By induction on `|β|`, peeling one derivative at a time off an axis where `β` is positive. Not a
definitional identity: the two sides interleave the axes differently, and only Clairaut identifies
them. -/
theorem iteratedCoordDerivX_add {d : ℕ} (α β : Fin d → ℕ) {f : X d → F} (hf : ContDiff ℝ ∞ f) :
    iteratedCoordDerivX (α + β) f = iteratedCoordDerivX α (iteratedCoordDerivX β f) := by
  suffices H : ∀ n (β : Fin d → ℕ), (∑ i, β i) = n →
      ∀ {f : X d → F}, ContDiff ℝ ∞ f →
        iteratedCoordDerivX (α + β) f = iteratedCoordDerivX α (iteratedCoordDerivX β f) by
    exact H _ β rfl hf
  intro n
  induction n with
  | zero =>
    intro β hβ f hf
    have hβ0 : β = fun _ => 0 := by
      funext i
      have hle : β i ≤ ∑ j, β j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    subst hβ0
    rw [iteratedCoordDerivX_zero,
        show (α + fun _ : Fin d => (0 : ℕ)) = α from by funext j; simp]
  | succ n ih =>
    intro β hβ f hf
    have hpos : ∃ i, 0 < β i := by
      by_contra h
      simp only [not_exists, not_lt, Nat.le_zero] at h
      have : ∑ i, β i = 0 := Finset.sum_eq_zero (fun i _ => h i)
      omega
    obtain ⟨i, hi⟩ := hpos
    set β' : Fin d → ℕ := Function.update β i (β i - 1) with hβ'
    have hsplit : β = β' + Pi.single i (1 : ℕ) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [hβ', Pi.add_apply, Function.update_self, Pi.single_eq_same]
        omega
      · simp [hβ', Pi.add_apply, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    have hsum' : (∑ j, β' j) = n := by
      have hupd : (∑ j, β' j) = (β i - 1) + ∑ j ∈ Finset.univ \ {i}, β j := by
        rw [hβ']; exact Finset.sum_update_of_mem (Finset.mem_univ i) β (β i - 1)
      have hβsum : (∑ j, β j) = β i + ∑ j ∈ Finset.univ \ {i}, β j := by
        rw [← Finset.sum_update_of_mem (Finset.mem_univ i) β (β i)]
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp [Function.update_self]
        · simp [Function.update_of_ne hj]
      omega
    rw [hsplit, iteratedCoordDerivX_add_single β' i hf,
        ← coordDerivX_comm_iteratedCoordDerivX i α (contDiff_iteratedCoordDerivX β' hf),
        ← ih β' hsum' hf, ← iteratedCoordDerivX_add_single (α + β') i hf, ← add_assoc]

/-! ## Single-step precomposition chain rules -/

/-- Pulling a **real** constant through one coordinate derivative. The complex-multiplication
sibling is `ModeDerivatives.coordDerivX_const_mul`. -/
theorem coordDerivX_const_smul {d : ℕ} (j : Fin d) (c : ℝ) {G : X d → F}
    (hG : Differentiable ℝ G) :
    coordDerivX j (c • G) = c • coordDerivX j G := by
  funext x
  change fderiv ℝ (c • G) x (Pi.single j 1) = (c • coordDerivX j G) x
  rw [fderiv_const_smul (hG x) c]
  rfl

/-- Translation chain rule: `∂_j (Ψ(· + c)) = (∂_j Ψ)(· + c)`. No factor -- the translation has
derivative the identity. -/
theorem coordDerivX_translation {d : ℕ} (j : Fin d) {Ψ : X d → F} (hΨ : Differentiable ℝ Ψ)
    (c : X d) :
    coordDerivX j (fun y => Ψ (y + c)) = fun z => coordDerivX j Ψ (z + c) := by
  funext z
  have hcomp : HasFDerivAt (fun y : X d => Ψ (y + c)) (fderiv ℝ Ψ (z + c)) z := by
    have h1 : HasFDerivAt (fun y : X d => y + c) (ContinuousLinearMap.id ℝ (X d)) z :=
      (hasFDerivAt_id z).add_const c
    have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ (z + c)) (z + c) := (hΨ (z + c)).hasFDerivAt
    simpa using! h2.comp z h1
  change fderiv ℝ (fun y => Ψ (y + c)) z (Pi.single j 1) = _
  rw [hcomp.fderiv]; rfl

/-- Scaling chain rule: `∂_j (Ψ(t • ·)) = t • (∂_j Ψ)(t • ·)`. **This is where the `t^{|β|}` of
the pullback identity is born**, one factor of `t` per derivative. -/
theorem coordDerivX_scaling {d : ℕ} (j : Fin d) (t : ℝ) {Ψ : X d → F}
    (hΨ : Differentiable ℝ Ψ) :
    coordDerivX j (fun w => Ψ (t • w)) = fun v => t • coordDerivX j Ψ (t • v) := by
  funext v
  have hcomp : HasFDerivAt (fun w : X d => Ψ (t • w))
      ((fderiv ℝ Ψ (t • v)).comp (t • ContinuousLinearMap.id ℝ (X d))) v := by
    have h1 : HasFDerivAt (fun w : X d => t • w) (t • ContinuousLinearMap.id ℝ (X d)) v :=
      (hasFDerivAt_id v).const_smul t
    have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ (t • v)) (t • v) := (hΨ (t • v)).hasFDerivAt
    simpa using! h2.comp v h1
  change fderiv ℝ (fun w => Ψ (t • w)) v (Pi.single j 1) = _
  rw [hcomp.fderiv]
  simp [coordDerivX, coordinateDirection]

/-! ## Iterated and `foldr` precomposition chain rules -/

private theorem iterate_coordDerivX_const_smul {d : ℕ} (j : Fin d) (m : ℕ) (c : ℝ) {G : X d → F}
    (hG : ContDiff ℝ ∞ G) :
    (coordDerivX j)^[m] (c • G) = c • (coordDerivX j)^[m] G := by
  induction m generalizing G with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih hG,
        coordDerivX_const_smul j c
          ((coordDerivX_iterate_contDiffInf j hG m).differentiable (by simp)),
        Function.iterate_succ_apply']

private theorem iterate_coordDerivX_translation {d : ℕ} (j : Fin d) (m : ℕ) {Ψ : X d → F}
    (hΨ : ContDiff ℝ ∞ Ψ) (c : X d) :
    (coordDerivX j)^[m] (fun y => Ψ (y + c)) = fun z => (coordDerivX j)^[m] Ψ (z + c) := by
  induction m generalizing Ψ with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, coordDerivX_translation j (hΨ.differentiable (by simp)) c,
        ih (coordDerivX_contDiffInf j hΨ)]
    funext z
    simp only [Function.iterate_succ_apply]

private theorem iterate_coordDerivX_scaling {d : ℕ} (j : Fin d) (m : ℕ) {Ψ : X d → F}
    (hΨ : ContDiff ℝ ∞ Ψ) (t : ℝ) :
    (coordDerivX j)^[m] (fun w => Ψ (t • w)) = fun v => t ^ m • (coordDerivX j)^[m] Ψ (t • v) := by
  induction m generalizing Ψ with
  | zero => simp
  | succ m ih =>
    have hH : ContDiff ℝ ∞ ((coordDerivX j)^[m] Ψ) := coordDerivX_iterate_contDiffInf j hΨ m
    have hHcomp : Differentiable ℝ (fun v : X d => (coordDerivX j)^[m] Ψ (t • v)) :=
      (hH.differentiable (by simp)).comp (differentiable_id.const_smul t)
    rw [Function.iterate_succ_apply', ih hΨ,
        show (fun v => t ^ m • (coordDerivX j)^[m] Ψ (t • v))
            = (t ^ m) • (fun v => (coordDerivX j)^[m] Ψ (t • v)) from rfl,
        coordDerivX_const_smul j (t ^ m) hHcomp,
        coordDerivX_scaling j t (hH.differentiable (by simp))]
    funext v
    simp only [Pi.smul_apply, smul_smul]
    rw [← pow_succ, Function.iterate_succ_apply']

private theorem foldr_const_smul {d : ℕ} (α : Fin d → ℕ) (L : List (Fin d)) (c : ℝ) {G : X d → F}
    (hG : ContDiff ℝ ∞ G) :
    L.foldr (fun j g => (coordDerivX j)^[α j] g) (c • G)
      = c • L.foldr (fun j g => (coordDerivX j)^[α j] g) G := by
  induction L with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons]
    rw [ih]
    exact iterate_coordDerivX_const_smul j (α j) c (foldr_coordDerivX_contDiffInf α hG l)

/-- A real constant passes through the multi-index derivative. -/
theorem iteratedCoordDerivX_const_smul {d : ℕ} (α : Fin d → ℕ) (c : ℝ) {G : X d → F}
    (hG : ContDiff ℝ ∞ G) :
    iteratedCoordDerivX α (c • G) = c • iteratedCoordDerivX α G := by
  simp only [iteratedCoordDerivX_def]
  exact foldr_const_smul α (List.finRange d) c hG

private theorem foldr_translation {d : ℕ} (α : Fin d → ℕ) (L : List (Fin d)) {Ψ : X d → F}
    (hΨ : ContDiff ℝ ∞ Ψ) (c : X d) :
    L.foldr (fun j g => (coordDerivX j)^[α j] g) (fun y => Ψ (y + c))
      = fun z => (L.foldr (fun j g => (coordDerivX j)^[α j] g) Ψ) (z + c) := by
  induction L with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons]
    rw [ih]
    exact iterate_coordDerivX_translation j (α j) (foldr_coordDerivX_contDiffInf α hΨ l) c

/-- **Translation chain rule, multi-index form**: `∂_x^α (Ψ(· + c)) = (∂_x^α Ψ)(· + c)`. -/
theorem iteratedCoordDerivX_translation {d : ℕ} (α : Fin d → ℕ) {Ψ : X d → F}
    (hΨ : ContDiff ℝ ∞ Ψ) (c : X d) :
    iteratedCoordDerivX α (fun y => Ψ (y + c)) = fun z => iteratedCoordDerivX α Ψ (z + c) := by
  simp only [iteratedCoordDerivX_def]
  exact foldr_translation α (List.finRange d) hΨ c

private theorem foldr_scaling {d : ℕ} (β : Fin d → ℕ) (L : List (Fin d)) {Ψ : X d → F}
    (hΨ : ContDiff ℝ ∞ Ψ) (t : ℝ) :
    L.foldr (fun j g => (coordDerivX j)^[β j] g) (fun w => Ψ (t • w))
      = fun v => t ^ ((L.map β).sum) •
          (L.foldr (fun j g => (coordDerivX j)^[β j] g) Ψ) (t • v) := by
  induction L with
  | nil => simp
  | cons j l ih =>
    have hG : ContDiff ℝ ∞ (l.foldr (fun j g => (coordDerivX j)^[β j] g) Ψ) :=
      foldr_coordDerivX_contDiffInf β hΨ l
    have hGcomp : ContDiff ℝ ∞
        (fun v : X d => (l.foldr (fun j g => (coordDerivX j)^[β j] g) Ψ) (t • v)) :=
      hG.comp (contDiff_id.const_smul t)
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [ih,
        show (fun v => t ^ (l.map β).sum •
              (l.foldr (fun j g => (coordDerivX j)^[β j] g) Ψ) (t • v))
            = (t ^ (l.map β).sum) •
              (fun v => (l.foldr (fun j g => (coordDerivX j)^[β j] g) Ψ) (t • v)) from rfl,
        iterate_coordDerivX_const_smul j (β j) (t ^ (l.map β).sum) hGcomp,
        iterate_coordDerivX_scaling j (β j) hG t]
    funext v
    simp only [Pi.smul_apply, smul_smul]
    rw [← pow_add, Nat.add_comm (l.map β).sum (β j)]

/-- The sum of a multi-index over `Fin d` equals the `finRange`-list-map sum: the `foldr` counts
each axis exactly once because `List.finRange d` is `Nodup`. -/
private theorem sum_map_finRange {d : ℕ} (β : Fin d → ℕ) :
    ((List.finRange d).map β).sum = ∑ i, β i := by
  rw [← List.sum_toFinset β (List.nodup_finRange d), List.toFinset_finRange]

/-- **Scaling chain rule, multi-index form**: `∂_x^β (Ψ(t • ·)) = t^{|β|} (∂_x^β Ψ)(t • ·)`. -/
theorem iteratedCoordDerivX_scaling {d : ℕ} (β : Fin d → ℕ) {Ψ : X d → F}
    (hΨ : ContDiff ℝ ∞ Ψ) (t : ℝ) :
    iteratedCoordDerivX β (fun w => Ψ (t • w))
      = fun v => t ^ (∑ i, β i) • iteratedCoordDerivX β Ψ (t • v) := by
  simp only [iteratedCoordDerivX_def]
  rw [foldr_scaling β (List.finRange d) hΨ t, sum_map_finRange β]

/-! ## The exact iterated affine-pullback chain rule (`S4` / `L6`) -/

/-- **`S4` / `L6`. `lem:P00A-pullback-chain-rule`, `eq:P00A-chain-rule`.** For `C^∞` `Φ`,

    ∂_z^α ∂_v^β [Φ(z + t v)] = t^{|β|} (∂_x^{α+β} Φ)(z + t v).

Exact, with no error term. Three steps: the `v`-derivatives see the affine map `v ↦ z + t•v` as a
translation followed by a scaling, producing `t^{|β|}` and `∂_x^β Φ` at the shifted point; the
`z`-derivatives then see a pure translation; and `∂_x^α ∂_x^β = ∂_x^{α+β}` recombines the two
multi-indices.

The `C^∞` hypothesis is what licenses the recombination (Clairaut) and every intermediate
differentiation; `field_contDiff` supplies it for the field this is applied to. -/
theorem pullback_iteratedPhaseDeriv {d : ℕ} (α β : Fin d → ℕ) {Φ : X d → F}
    (hΦ : ContDiff ℝ ∞ Φ) (t : ℝ) (z v : X d) :
    iteratedPhaseDeriv α β (fun z v => Φ (z + t • v)) z v
      = t ^ (∑ i, β i) • iteratedCoordDerivX (α + β) Φ (z + t • v) := by
  have key : (fun z' : X d => iteratedCoordDerivX β (fun v' => Φ (z' + t • v')) v)
      = (t ^ (∑ i, β i)) • (fun z' : X d => iteratedCoordDerivX β Φ (z' + t • v)) := by
    funext z'
    simp only [Pi.smul_apply]
    have hΨ : ContDiff ℝ ∞ (fun y : X d => Φ (z' + y)) :=
      hΦ.comp (contDiff_const.add contDiff_id)
    calc iteratedCoordDerivX β (fun v' => Φ (z' + t • v')) v
        = iteratedCoordDerivX β (fun w => (fun y : X d => Φ (z' + y)) (t • w)) v := rfl
      _ = t ^ (∑ i, β i) • iteratedCoordDerivX β (fun y : X d => Φ (z' + y)) (t • v) :=
            congrFun (iteratedCoordDerivX_scaling β hΨ t) v
      _ = t ^ (∑ i, β i) • iteratedCoordDerivX β Φ (z' + t • v) := by
            congr 1
            rw [show (fun y : X d => Φ (z' + y)) = (fun y => Φ (y + z'))
                  from by funext y; rw [add_comm],
                iteratedCoordDerivX_translation β hΦ z']
            change iteratedCoordDerivX β Φ (t • v + z') = iteratedCoordDerivX β Φ (z' + t • v)
            rw [add_comm]
  have hGz : ContDiff ℝ ∞ (fun z' : X d => iteratedCoordDerivX β Φ (z' + t • v)) :=
    (contDiff_iteratedCoordDerivX β hΦ).comp (contDiff_id.add contDiff_const)
  rw [iteratedPhaseDeriv_def]
  change iteratedCoordDerivX α
    (fun z' => iteratedCoordDerivX β (fun v' => Φ (z' + t • v')) v) z = _
  rw [key, iteratedCoordDerivX_const_smul α (t ^ (∑ i, β i)) hGz,
      iteratedCoordDerivX_translation α (contDiff_iteratedCoordDerivX β hΦ) (t • v)]
  simp only [Pi.smul_apply]
  rw [← iteratedCoordDerivX_add α β hΦ]

end

end FieldTrace
