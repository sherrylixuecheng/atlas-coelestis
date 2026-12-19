import Mathlib
import LandauDamping.Base.FieldTrace.PullbackField.ChainRule

/-!
# Word derivatives, and the sup-norm / `ℓ²` bridge for `iteratedCoordDerivX`

Two facts that together identify the repo's multi-index coordinate derivative
`CoordSobolev.iteratedCoordDerivX` on `Geometry.X d = Fin d → ℝ` (Mathlib's Pi **sup** norm) with
Mathlib's `iteratedFDeriv` on `EuclideanSpace ℝ (Fin d) = PiLp 2 fun _ => ℝ` (the **ℓ²** norm),
tested on coordinate directions:

1. **Word derivatives.** `wordCoordDerivX jw f` differentiates once along each letter of a word
   `jw : Fin N → Fin d`, innermost letter last. It is `iteratedFDeriv ℝ N f x` evaluated on the
   word's coordinate directions (`wordCoordDerivX_eq_iteratedFDeriv`), and it is
   `iteratedCoordDerivX β f` for `β` the word's coordinate-multiplicity vector
   (`wordCoordDerivX_eq_iteratedCoordDerivX`). The second is where Clairaut enters.
2. **The norm bridge.** The two carriers are *the same type* with two different norms, so the
   change of norm is composition with a continuous linear equivalence and Mathlib's
   `ContinuousLinearMap.iteratedFDeriv_comp_right` transports the whole iterated derivative in one
   step (`iteratedFDeriv_comp_toEuclid`). **No new analysis is needed for the norms**: sup and `ℓ²`
   on a finite product are equivalent, so differentiability is the same notion and the derivatives
   differ only by transport.

The headline is `iteratedFDeriv_euclid_eq_iteratedCoordDerivX`.

## Why `ContDiff ℝ ∞`, and where it is really needed

Only one of the two ingredients forces it. The norm bridge holds at any order (its Mathlib input
takes `i ≤ n`), and so does the word/`iteratedFDeriv` identification. **`ContDiff ℝ ∞` is forced by
Clairaut**: `wordCoordDerivX_eq_iteratedCoordDerivX` runs on
`FieldTrace.coordDerivX_comm_iteratedCoordDerivX` and `FieldTrace.iteratedCoordDerivX_add_single`,
and that chain is stated at `∞` throughout `PullbackField/ChainRule.lean`.

That is not a defect of this file, and it is not a Mathlib gap that can be routed around:
**Mathlib has permutation symmetry of `iteratedFDeriv` only for *analytic* functions**
(`ContDiffAt.domDomCongr_iteratedFDeriv`, hypothesis `ContDiffAt 𝕜 ω f x`; second order alone is
`ContDiffAt.isSymmSndFDerivAt`). A finite-order `C^n` version of the repo's Clairaut chain is a
separate development; register entry `MATH-P07-normseam` records what that costs.

## Promotion

Generic `coordDerivX`/`iteratedFDeriv` calculus with no field, mode, Fourier or Landau-damping
content, so it travels to `AnalysisBase` with `M4` (register entries `M-batch`, `M-4-pile`), like
`Base/CoordSobolev/Leibniz.lean` beside it.
-/

open Geometry
open CoordSobolev
open FieldTrace
open scoped BigOperators ContDiff

namespace CoordSobolev

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The word derivative -/

/-- **Differentiate once along each letter of a word.** `wordCoordDerivX jw f` applies
`coordDerivX (jw i)` for every `i`, with the **last** letter innermost, i.e.

    wordCoordDerivX jw f = ∂_{jw 0} (∂_{jw 1} (… (∂_{jw (N-1)} f) …)).

Regime: every `d`, `N`, `jw`, `f`. **Total and junk-tolerant**, inheriting `coordDerivX`'s
convention that `fderiv` is `0` off the differentiability set.

The letter order is fixed to match `iteratedFDeriv_succ_apply_right`, which peels the *last*
direction as the innermost `fderiv`; that is what makes `wordCoordDerivX_eq_iteratedFDeriv` an
induction with no reindexing. -/
noncomputable def wordCoordDerivX {d N : ℕ} (jw : Fin N → Fin d) (f : X d → F) : X d → F :=
  (List.ofFn jw).foldr (fun i g => coordDerivX i g) f

@[simp]
theorem wordCoordDerivX_zero {d : ℕ} (jw : Fin 0 → Fin d) (f : X d → F) :
    wordCoordDerivX jw f = f := by
  simp [wordCoordDerivX]

/-- Peel the **last** letter of the word: it is the innermost derivative. -/
theorem wordCoordDerivX_succ_last {d N : ℕ} (jw : Fin (N + 1) → Fin d) (f : X d → F) :
    wordCoordDerivX jw f
      = wordCoordDerivX (fun i : Fin N => jw i.castSucc) (coordDerivX (jw (Fin.last N)) f) := by
  rw [wordCoordDerivX, wordCoordDerivX, List.ofFn_succ', List.concat_eq_append,
    List.foldr_append]
  rfl

/-- `C^∞` is preserved. Regime: `ContDiff ℝ ∞ f`; every word. -/
theorem contDiff_wordCoordDerivX {d N : ℕ} (jw : Fin N → Fin d) {f : X d → F}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (wordCoordDerivX jw f) := by
  induction N generalizing f with
  | zero => simpa using hf
  | succ N ih =>
    rw [wordCoordDerivX_succ_last]
    exact ih _ (coordDerivX_contDiffInf (jw (Fin.last N)) hf)

/-! ## The word derivative **is** `iteratedFDeriv` on the word's directions -/

/-- Peel the innermost direction off `iteratedFDeriv` at a **fixed** direction tuple.

Mathlib's `iteratedFDeriv_succ_apply_right` peels `m (last n)` but leaves the inner object as the
`E →L[ℝ] F`-valued `fderiv`, applied afterwards. Commuting the evaluation-at-`v` continuous linear
map past `iteratedFDeriv` (`ContinuousLinearMap.iteratedFDeriv_comp_left`) turns it into the
directional derivative, which is the shape an induction over the word needs.

Regime: `ContDiff ℝ ∞ f`; every `m`, `x`. -/
theorem iteratedFDeriv_succ_apply_right_dir {d N : ℕ} {f : X d → F} (hf : ContDiff ℝ ∞ f)
    (m : Fin (N + 1) → X d) (x : X d) :
    iteratedFDeriv ℝ (N + 1) f x m
      = iteratedFDeriv ℝ N (fun y => fderiv ℝ f y (m (Fin.last N))) x (Fin.init m) := by
  rw [iteratedFDeriv_succ_apply_right]
  rw [show (fun y => fderiv ℝ f y (m (Fin.last N)))
      = (ContinuousLinearMap.apply ℝ F (m (Fin.last N))) ∘ (fun y => fderiv ℝ f y) from rfl]
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left (n := ∞) _
    (hf.fderiv_right (le_of_eq rfl)).contDiffAt (by exact_mod_cast le_top)]
  rfl

/-- **The word derivative is `iteratedFDeriv` tested on the word's coordinate directions.**

    wordCoordDerivX jw f x = iteratedFDeriv ℝ N f x (fun k => Pi.single (jw k) 1).

Regime: `ContDiff ℝ ∞ f`; every word and every `x`. This is a pure change of *spelling* — no
Clairaut, no norm change — and it is what lets the repo's multi-index calculus meet Mathlib's
multilinear one. -/
theorem wordCoordDerivX_eq_iteratedFDeriv {d N : ℕ} (jw : Fin N → Fin d) {f : X d → F}
    (hf : ContDiff ℝ ∞ f) (x : X d) :
    wordCoordDerivX jw f x = iteratedFDeriv ℝ N f x (fun k => Pi.single (jw k) (1 : ℝ)) := by
  induction N generalizing f with
  | zero => simp
  | succ N ih =>
    rw [wordCoordDerivX_succ_last,
      iteratedFDeriv_succ_apply_right_dir hf (fun k => Pi.single (jw k) (1 : ℝ)) x,
      ih _ (coordDerivX_contDiffInf (jw (Fin.last N)) hf)]
    rfl

/-! ## The word derivative **is** the multi-index derivative — Clairaut -/

/-- The coordinate-multiplicity bookkeeping for peeling the last letter of a word:

    #{i : Fin (N+1) | jw i = k} = #{i : Fin N | jw i.castSucc = k} + [jw (last N) = k].

Regime: every word, every `k`. Pure counting. -/
theorem card_filter_word_succ {d N : ℕ} (jw : Fin (N + 1) → Fin d) (k : Fin d) :
    (Finset.univ.filter fun i : Fin (N + 1) => jw i = k).card
      = (Finset.univ.filter fun i : Fin N => jw i.castSucc = k).card
        + (if jw (Fin.last N) = k then 1 else 0) := by
  classical
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]

/-- **The word derivative is the multi-index derivative** at the word's coordinate-multiplicity
vector:

    wordCoordDerivX jw f = iteratedCoordDerivX β f   whenever  β k = #{i | jw i = k}.

Regime: `ContDiff ℝ ∞ f`; every word and every `β` recording its multiplicities. **This is the
Clairaut step**, and the only reason the file carries `ContDiff ℝ ∞`: a word and its
multiplicity vector differ by a permutation of the differentiation order, and identifying them is
exactly commutation of coordinate derivatives
(`FieldTrace.coordDerivX_comm_iteratedCoordDerivX`, `FieldTrace.iteratedCoordDerivX_add_single`,
both stated at `∞`). -/
theorem wordCoordDerivX_eq_iteratedCoordDerivX {d N : ℕ} (jw : Fin N → Fin d) {f : X d → F}
    (hf : ContDiff ℝ ∞ f) (β : Fin d → ℕ)
    (hβ : ∀ k, (Finset.univ.filter fun i => jw i = k).card = β k) :
    wordCoordDerivX jw f = iteratedCoordDerivX β f := by
  classical
  induction N generalizing f β with
  | zero =>
    have hβ0 : β = fun _ => 0 := by
      funext k
      simpa using (hβ k).symm
    subst hβ0
    rw [wordCoordDerivX_zero, iteratedCoordDerivX_zero]
  | succ N ih =>
    set β' : Fin d → ℕ :=
      fun k => (Finset.univ.filter fun i : Fin N => jw i.castSucc = k).card with hβ'
    have hsplit : β = β' + Pi.single (jw (Fin.last N)) (1 : ℕ) := by
      funext k
      have h := (hβ k).symm
      rw [card_filter_word_succ jw k] at h
      rw [h, hβ', Pi.add_apply, Pi.single_apply]
      by_cases hk : k = jw (Fin.last N)
      · rw [if_pos hk, if_pos hk.symm]
      · rw [if_neg hk, if_neg (Ne.symm hk)]
    rw [wordCoordDerivX_succ_last,
      ih (fun i : Fin N => jw i.castSucc) (coordDerivX_contDiffInf (jw (Fin.last N)) hf) β'
        (fun k => rfl),
      hsplit, iteratedCoordDerivX_add_single β' (jw (Fin.last N)) hf,
      coordDerivX_comm_iteratedCoordDerivX (jw (Fin.last N)) β' hf]

/-! ## The norm bridge -/

/-- **The sup-normed carrier and the `ℓ²` carrier, as a continuous linear equivalence.**

`Geometry.X d = Fin d → ℝ` and `EuclideanSpace ℝ (Fin d) = PiLp 2 fun _ => ℝ` are the *same
carrier* with two different norms; on a finite product sup and `ℓ²` are equivalent, so the identity
is a continuous linear equivalence and coordinates are preserved
(`toEuclid_apply_coord`). Regime: every `d`. -/
noncomputable def toEuclid (d : ℕ) : X d ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

@[simp]
theorem toEuclid_apply_coord {d : ℕ} (x : X d) (j : Fin d) : (toEuclid d x) j = x j := rfl

@[simp]
theorem toEuclid_symm_apply_coord {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ((toEuclid d).symm ξ) j = ξ j := rfl

/-- The coordinate directions correspond: `toEuclid` sends `Pi.single j 1` to
`EuclideanSpace.single j 1`. -/
@[simp]
theorem toEuclid_single {d : ℕ} (j : Fin d) :
    toEuclid d (Pi.single j (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) := rfl

/-- **The norm bridge, in one Mathlib lemma.** Precomposing with the change of norm transports the
whole iterated derivative:

    iteratedFDeriv ℝ N (F ∘ toEuclid) x (Pi.single (jw ·) 1)
      = iteratedFDeriv ℝ N F (toEuclid x) (EuclideanSpace.single (jw ·) 1).

Regime: `ContDiff ℝ ∞ F`; every word and every `x`. The input is
`ContinuousLinearMap.iteratedFDeriv_comp_right`; **the sup-versus-`ℓ²` question costs exactly this
one rewrite**, because the two norms induce the same topology and the change of norm is a
continuous linear equivalence rather than a genuine change of space. -/
theorem iteratedFDeriv_comp_toEuclid {d N : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (F : EuclideanSpace ℝ (Fin d) → G) (hF : ContDiff ℝ ∞ F)
    (jw : Fin N → Fin d) (x : X d) :
    iteratedFDeriv ℝ N (F ∘ (toEuclid d).toContinuousLinearMap) x
        (fun k => Pi.single (jw k) (1 : ℝ))
      = iteratedFDeriv ℝ N F (toEuclid d x) (fun k => EuclideanSpace.single (jw k) (1 : ℝ)) := by
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right (n := ∞) _ hF x (by exact_mod_cast le_top)]
  rfl

/-- `C^∞` transports across the change of norm. -/
theorem contDiff_comp_toEuclid {d : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : EuclideanSpace ℝ (Fin d) → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (F ∘ (toEuclid d).toContinuousLinearMap) :=
  hF.comp (toEuclid d).toContinuousLinearMap.contDiff

/-- **THE BRIDGE.** Mathlib's iterated Fréchet derivative on the `ℓ²` frequency space, tested on a
word of coordinate directions, **is** the repo's multi-index coordinate derivative on the
sup-normed carrier, at the word's coordinate-multiplicity vector:

    iteratedFDeriv ℝ N F (toEuclid x) (EuclideanSpace.single (jw ·) 1)
      = iteratedCoordDerivX β (F ∘ toEuclid) x,       β k = #{i | jw i = k}.

Regime: `ContDiff ℝ ∞ F`; every word, every `β` recording its multiplicities, every `x`. The
smoothness is forced by the Clairaut half only — see the module docstring. -/
theorem iteratedFDeriv_euclid_eq_iteratedCoordDerivX {d N : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : EuclideanSpace ℝ (Fin d) → G)
    (hF : ContDiff ℝ ∞ F) (jw : Fin N → Fin d) (β : Fin d → ℕ)
    (hβ : ∀ k, (Finset.univ.filter fun i => jw i = k).card = β k) (x : X d) :
    iteratedFDeriv ℝ N F (toEuclid d x) (fun k => EuclideanSpace.single (jw k) (1 : ℝ))
      = iteratedCoordDerivX β (F ∘ (toEuclid d).toContinuousLinearMap) x := by
  rw [← iteratedFDeriv_comp_toEuclid F hF jw x,
    ← wordCoordDerivX_eq_iteratedFDeriv jw (contDiff_comp_toEuclid hF) x,
    wordCoordDerivX_eq_iteratedCoordDerivX jw (contDiff_comp_toEuclid hF) β hβ]

end

/-! ## Every multi-index is realized by a word, and the norm domination that follows

The two facts P11 item 11a needs to convert a bound on `iteratedFDeriv` into a bound on
`iteratedCoordDerivX`. `wordCoordDerivX_eq_iteratedCoordDerivX` above says a *given* word
computes the multi-index derivative at its multiplicity vector; what was missing is that **every**
multiplicity vector is realized by some word, which is what makes the conversion available at an
arbitrary `β`. -/

/-- **Every multi-index is the multiplicity vector of some word.** For every `β : Fin d → ℕ`
there is
a word of length `∑ j, β j` in which each letter `k` occurs
exactly `β k` times.

Proved by peeling one letter at a time, which is exactly the recursion
`card_filter_word_succ` describes: pick any `j₀` with `β j₀ > 0` (one exists because the total is
positive), realize `β - e_{j₀}` by induction, and append `j₀` with `Fin.snoc`. No list detour and no
`count`/`card_filter` bridge is needed — the counting identity the induction consumes is
`card_filter_word_succ` itself. -/
theorem exists_word_of_multiplicities {d : ℕ} (β : Fin d → ℕ) :
    ∃ jw : Fin (∑ j, β j) → Fin d,
      ∀ k, (Finset.univ.filter fun i => jw i = k).card = β k := by
  classical
  suffices H : ∀ N : ℕ, ∀ γ : Fin d → ℕ, (∑ j, γ j) = N →
      ∃ jw : Fin N → Fin d, ∀ k, (Finset.univ.filter fun i => jw i = k).card = γ k by
    exact H (∑ j, β j) β rfl
  intro N
  induction N with
  | zero =>
    intro γ hγ
    have hγ0 : ∀ k, γ k = 0 := by
      intro k
      have hle : γ k ≤ ∑ j, γ j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    refine ⟨Fin.elim0, fun k => ?_⟩
    rw [hγ0 k]
    simp
  | succ N ih =>
    intro γ hγ
    -- some letter still has a positive multiplicity
    have hex : ∃ j₀, 0 < γ j₀ := by
      by_contra hcon
      have hcon' : ∀ j, γ j = 0 := by
        intro j
        by_contra hj
        exact hcon ⟨j, Nat.pos_of_ne_zero hj⟩
      have hz : (∑ j, γ j) = 0 := Finset.sum_eq_zero fun j _ => hcon' j
      omega
    obtain ⟨j₀, hj₀⟩ := hex
    -- the multiplicity vector with one `j₀` removed, written out so `omega` can see it
    have hrecover : ∀ k,
        (γ k - (if j₀ = k then 1 else 0)) + (if j₀ = k then 1 else 0) = γ k := by
      intro k
      by_cases hk : j₀ = k
      · subst hk
        have hif : (if j₀ = j₀ then (1 : ℕ) else 0) = 1 := by simp
        rw [hif]
        omega
      · have hif : (if j₀ = k then (1 : ℕ) else 0) = 0 := by simp [hk]
        rw [hif]
        omega
    have hsum' : (∑ j, (γ j - (if j₀ = j then 1 else 0))) = N := by
      have h1 : (∑ k, ((γ k - (if j₀ = k then 1 else 0)) + (if j₀ = k then 1 else 0)))
          = ∑ k, γ k := Finset.sum_congr rfl fun k _ => hrecover k
      rw [Finset.sum_add_distrib] at h1
      have h2 : (∑ k : Fin d, (if j₀ = k then 1 else 0)) = 1 := by simp
      rw [h2] at h1
      omega
    obtain ⟨jw', hjw'⟩ := ih (fun k => γ k - (if j₀ = k then 1 else 0)) hsum'
    refine ⟨Fin.snoc jw' j₀, fun k => ?_⟩
    rw [card_filter_word_succ]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hjw' k]
    exact hrecover k

/-- **The forward norm domination.** A coordinate multi-index derivative of total order `N = ∑ β j`
is bounded by the operator norm of the `N`-th iterated Fréchet derivative:

`‖∂^β_coord (F ∘ toEuclid) x‖ ≤ ‖iteratedFDeriv ℝ (∑ j, β j) F (toEuclid x)‖`.

`exists_word_of_multiplicities` supplies a word realizing `β`;
`iteratedFDeriv_euclid_eq_iteratedCoordDerivX` identifies the coordinate derivative with the
iterated Fréchet derivative *evaluated at that word's basis vectors*; and those basis vectors are
unit (`EuclideanSpace.norm_single`), so the multilinear operator bound loses nothing.

This is the bridge that lets a bound proved on `iteratedFDeriv` — where Mathlib's Leibniz and
composition estimates live, and where P11 items 9 and 10 are stated — be used against the
`iteratedCoordDerivX`-defined Sobolev norms of `Base/CoordSobolev.lean` and
`FiberSobolev/`. **Only this direction is available**: the reverse bound would be a supremum over
all unit vectors rather than over basis words, and is false without a dimensional constant. -/
theorem norm_iteratedCoordDerivX_le_norm_iteratedFDeriv {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : EuclideanSpace ℝ (Fin d) → G)
    (hF : ContDiff ℝ ∞ F) (β : Fin d → ℕ) (x : X d) :
    ‖iteratedCoordDerivX β (F ∘ (toEuclid d).toContinuousLinearMap) x‖
      ≤ ‖iteratedFDeriv ℝ (∑ j, β j) F (toEuclid d x)‖ := by
  classical
  obtain ⟨jw, hjw⟩ := exists_word_of_multiplicities β
  have heq := iteratedFDeriv_euclid_eq_iteratedCoordDerivX F hF jw β hjw x
  rw [← heq]
  have hle := (iteratedFDeriv ℝ (∑ j, β j) F (toEuclid d x)).le_opNorm
    (fun k => EuclideanSpace.single (jw k) (1 : ℝ))
  refine le_trans hle (le_of_eq ?_)
  have hone : ∀ k : Fin (∑ j, β j),
      ‖(EuclideanSpace.single (jw k) (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    intro k
    rw [PiLp.norm_single]
    norm_num
  rw [Finset.prod_congr rfl fun k _ => hone k]
  simp

end CoordSobolev
