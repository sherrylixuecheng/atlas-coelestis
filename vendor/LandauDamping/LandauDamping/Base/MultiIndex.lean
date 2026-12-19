import Mathlib

/-!
# Multi-indices: bounded total degree, and Pascal's rule -- quarantined D1 promotion candidate

Two independent pieces of multi-index combinatorics.

The finite index set `multiIndexLeDeg d q` of multi-indices `α : Fin d → ℕ` with
`|α| = ∑ i, α i ≤ q`, together with its membership characterisation.

Then Pascal's rule for the multi-index binomial coefficient `C(γ,β) = ∏_j C(γ_j,β_j)` and the
`Finset.Iic` sum split it licenses, added in P08 slice 4 as the combinatorial half of
`eq:P08-vSeps`'s multi-index induction. Deliberately stated over an opaque `AddCommMonoid`: the
consumer's induction has one analytic step and one combinatorial step, and only the second is
fiddly (truncated `ℕ` subtraction), so keeping them in separate files makes each debuggable on
its own.

## Why this is here and not in `AnalysisBase`

It arrives with Phase 4 Stage 4, where `Gevrey/BootstrapQuantities.lean` and
`Gevrey/InitialBounds.lean` sum a Gevrey norm over `α ∈ multiIndexLeDeg d q`. It is
**purely combinatorial** -- `Finset (Fin d → ℕ)` built from Mathlib's
`Finset.Nat.antidiagonalTuple`, mentioning no Landau-damping object whatsoever (no
`LDParameters`, no echo, no Vlasov-Poisson, no ε-regularization). By decision **D1**'s
promotion test that makes it a **promotion candidate** for `AnalysisBase`, and it is
quarantined here under `LandauDamping/Base/` only to avoid blocking the migration on a
cross-repository edit.

Nothing about it is specific to this repo, so promote it as-is; the only question at
promotion time is the target namespace.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/Defs.lean` (lines 393-404) at TestProject
tag `phase4-volterra-split` (`adf5841`). Statements and proofs verbatim; only the
namespace changed, from `FieldTrace` to `MultiIndex`, because keeping a domain-agnostic
combinatorial fact behind a field-trace name is exactly what hides reusable content --
the same call the countable-`L²` Minkowski toolkit got in Stage 3 slice 2.
-/

namespace MultiIndex

/-! ## Pascal's rule at a multi-index, and the sum split it licenses

Everything in this section is `Finset`/`ℕ` combinatorics with no analysis in it whatsoever: the
`AddCommMonoid` `M` is an opaque parameter, so no derivative, transform or norm can enter. It is
here rather than at the consumer for that reason — the consumer (`eq:P08-vSeps`'s induction on
`γ`) has an analytic step and a combinatorial step, and only the combinatorial one is fiddly.

The multi-index binomial coefficient is written out as `∏ j, Nat.choose (γ j) (β j)` rather than
through a named abbreviation, because the consumer's `Nonlinear.multiChoose` is exactly this term
and closes the gap by `rfl`.

**The hazard is truncated `ℕ` subtraction.** `β - Pi.single i 1` is `β` itself when `β i = 0`, so
the naive Pascal rule `C(γ + e_i, β) = C(γ, β) + C(γ, β − e_i)` is *false* at `β i = 0` (it would
read `1 = 1 + 1` on the `i`-th factor). The `if β i = 0 then 0 else …` below is not decoration; it
is what makes the identity true at every `β`.
-/

/-- Membership in `Finset.Iic` on a multi-index is the pointwise bound, unpacked once so the
bookkeeping below never has to see `Pi.le_def`. -/
theorem mem_Iic_pi {d : ℕ} {β γ : Fin d → ℕ} : β ∈ Finset.Iic γ ↔ ∀ j, β j ≤ γ j :=
  Finset.mem_Iic.trans Pi.le_def

/-- `|β + e_i| = |β| + 1`: shifting a multi-index by a unit vector raises the total degree by one.
-/
theorem sum_add_single {d : ℕ} (β : Fin d → ℕ) (i : Fin d) :
    (∑ j, (β + Pi.single i 1 : Fin d → ℕ) j) = (∑ j, β j) + 1 := by
  classical
  have hpt : ∀ j : Fin d, (β + Pi.single i 1 : Fin d → ℕ) j
      = β j + (Pi.single i 1 : Fin d → ℕ) j := fun j => rfl
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib]
  congr 1
  simp

/-- `(γ + e_i) − (β + e_i) = γ − β`, with truncated `ℕ` subtraction and no hypothesis: the shift
cancels coordinatewise because `(a + 1) − (b + 1) = a − b` holds in `ℕ` even where truncation
bites. -/
theorem add_single_sub_add_single {d : ℕ} (γ β : Fin d → ℕ) (i : Fin d) :
    (γ + Pi.single i 1 : Fin d → ℕ) - (β + Pi.single i 1) = γ - β := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]
    omega
  · simp [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hj]

/-- `(γ + e_i) − β = (γ − β) + e_i`, **given `β ≤ γ`**.

The hypothesis is not removable: at `β i = γ i + 1` the left side is `0` in the `i`-th slot and
the right side is `1`. This is exactly the place a multi-index Leibniz induction can silently go
wrong, so the bound is a hypothesis rather than a side condition discharged by `simp`. -/
theorem add_single_sub_of_le {d : ℕ} {γ β : Fin d → ℕ} (h : ∀ j, β j ≤ γ j) (i : Fin d) :
    (γ + Pi.single i 1 : Fin d → ℕ) - β = (γ - β) + Pi.single i 1 := by
  funext j
  have hj0 : β j ≤ γ j := h j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]
    omega
  · simp [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hj]

/-- **Pascal's rule for the multi-index binomial coefficient.**

    C(γ + e_i, β) = C(γ, β) + [β_i ≠ 0] · C(γ, β − e_i),   C(γ, β) = ∏_j C(γ_j, β_j).

The guard `[β_i ≠ 0]` is forced by truncated `ℕ` subtraction: at `β i = 0` the multi-index
`β − e_i` is `β` again, so the second term would duplicate the first. Regime: every `d`, `γ`, `β`
and `i` — no hypothesis at all. -/
theorem prod_choose_add_single {d : ℕ} (γ β : Fin d → ℕ) (i : Fin d) :
    (∏ j, Nat.choose ((γ + Pi.single i 1 : Fin d → ℕ) j) (β j))
      = (∏ j, Nat.choose (γ j) (β j))
        + (if β i = 0 then 0
            else ∏ j, Nat.choose (γ j) ((β - Pi.single i 1 : Fin d → ℕ) j)) := by
  classical
  set P : ℕ := ∏ j ∈ Finset.univ.erase i, Nat.choose (γ j) (β j) with hP
  have hsplit : ∀ F : Fin d → ℕ, (∏ j, F j) = F i * ∏ j ∈ Finset.univ.erase i, F j :=
    fun F => (Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i)).symm
  have hL : (∏ j, Nat.choose ((γ + Pi.single i 1 : Fin d → ℕ) j) (β j))
      = Nat.choose (γ i + 1) (β i) * P := by
    have hfac : Nat.choose ((γ + Pi.single i 1 : Fin d → ℕ) i) (β i)
        = Nat.choose (γ i + 1) (β i) := by simp
    have hrest : (∏ j ∈ Finset.univ.erase i,
        Nat.choose ((γ + Pi.single i 1 : Fin d → ℕ) j) (β j)) = P := by
      rw [hP]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Pi.single_eq_of_ne hne]
    calc (∏ j, Nat.choose ((γ + Pi.single i 1 : Fin d → ℕ) j) (β j))
        = Nat.choose ((γ + Pi.single i 1 : Fin d → ℕ) i) (β i)
            * ∏ j ∈ Finset.univ.erase i,
                Nat.choose ((γ + Pi.single i 1 : Fin d → ℕ) j) (β j) :=
          hsplit _
      _ = Nat.choose (γ i + 1) (β i) * P := by rw [hfac, hrest]
  have hR1 : (∏ j, Nat.choose (γ j) (β j)) = Nat.choose (γ i) (β i) * P := by
    calc (∏ j, Nat.choose (γ j) (β j))
        = Nat.choose (γ i) (β i) * ∏ j ∈ Finset.univ.erase i, Nat.choose (γ j) (β j) :=
          hsplit _
      _ = Nat.choose (γ i) (β i) * P := by rw [hP]
  rcases Nat.eq_zero_or_pos (β i) with hbeta0 | hbetapos
  · rw [hL, hR1, hbeta0, if_pos rfl]
    simp
  · obtain ⟨b, hb⟩ : ∃ b, β i = b + 1 := ⟨β i - 1, by omega⟩
    have hne : β i ≠ 0 := by omega
    have hR2 : (∏ j, Nat.choose (γ j) ((β - Pi.single i 1 : Fin d → ℕ) j))
        = Nat.choose (γ i) b * P := by
      have hfac : Nat.choose (γ i) ((β - Pi.single i 1 : Fin d → ℕ) i)
          = Nat.choose (γ i) b := by
        have hi : (β - Pi.single i 1 : Fin d → ℕ) i = b := by
          simp only [Pi.sub_apply, Pi.single_eq_same, hb]
          omega
        rw [hi]
      have hrest : (∏ j ∈ Finset.univ.erase i,
          Nat.choose (γ j) ((β - Pi.single i 1 : Fin d → ℕ) j)) = P := by
        rw [hP]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjne : j ≠ i := Finset.ne_of_mem_erase hj
        simp [Pi.single_eq_of_ne hjne]
      calc (∏ j, Nat.choose (γ j) ((β - Pi.single i 1 : Fin d → ℕ) j))
          = Nat.choose (γ i) ((β - Pi.single i 1 : Fin d → ℕ) i)
              * ∏ j ∈ Finset.univ.erase i,
                  Nat.choose (γ j) ((β - Pi.single i 1 : Fin d → ℕ) j) := hsplit _
        _ = Nat.choose (γ i) b * P := by rw [hfac, hrest]
    rw [hL, hR1, hR2, if_neg hne, hb, Nat.choose_succ_succ]
    ring

/-- **The sum split that Pascal's rule licenses**, in the shape a multi-index induction consumes:
a `C(γ + e_i, ·)`-weighted sum over `Finset.Iic (γ + e_i)` is the sum of two `C(γ, ·)`-weighted
sums over `Finset.Iic γ`, one of them shifted by `e_i` in the *argument*:

    ∑_{β ≤ γ+e_i} C(γ+e_i,β) • T β
      = ∑_{β ≤ γ} C(γ,β) • T (β+e_i) + ∑_{β ≤ γ} C(γ,β) • T β.

`M` is an arbitrary `AddCommMonoid` and `T` an arbitrary family, so this carries no analysis.

Two reindexings do the work, and both are places truncated `ℕ` subtraction can bite. The
unshifted sum extends from `Iic γ` to `Iic (γ + e_i)` for free because `C(γ,β) = 0` at
`β i = γ i + 1`. The shifted sum is the image of `Iic γ` under `β ↦ β + e_i`, whose complement in
`Iic (γ + e_i)` is exactly `{β : β i = 0}`, where `prod_choose_add_single`'s guard vanishes. -/
theorem sum_Iic_add_single {d : ℕ} {M : Type*} [AddCommMonoid M]
    (γ : Fin d → ℕ) (i : Fin d) (T : (Fin d → ℕ) → M) :
    (∑ β ∈ Finset.Iic (γ + Pi.single i 1),
        (∏ j, Nat.choose ((γ + Pi.single i 1 : Fin d → ℕ) j) (β j)) • T β)
      = (∑ β ∈ Finset.Iic γ, (∏ j, Nat.choose (γ j) (β j)) • T (β + Pi.single i 1))
        + ∑ β ∈ Finset.Iic γ, (∏ j, Nat.choose (γ j) (β j)) • T β := by
  classical
  -- the `e_i`-shift and its two coordinate readings, named once
  have hshift_same : ∀ a : Fin d → ℕ, (a + Pi.single i 1 : Fin d → ℕ) i = a i + 1 := by
    intro a; simp
  have hshift_ne : ∀ (a : Fin d → ℕ) (j : Fin d), j ≠ i →
      (a + Pi.single i 1 : Fin d → ℕ) j = a j := by
    intro a j hj; simp [Pi.single_eq_of_ne hj]
  have hunshift_same : ∀ a : Fin d → ℕ, (a - Pi.single i 1 : Fin d → ℕ) i = a i - 1 := by
    intro a; simp
  have hunshift_ne : ∀ (a : Fin d → ℕ) (j : Fin d), j ≠ i →
      (a - Pi.single i 1 : Fin d → ℕ) j = a j := by
    intro a j hj; simp [Pi.single_eq_of_ne hj]
  set D : (Fin d → ℕ) → ℕ := fun β =>
    if β i = 0 then 0 else ∏ j, Nat.choose (γ j) ((β - Pi.single i 1 : Fin d → ℕ) j) with hDdef
  -- Step 1: split every coefficient by Pascal's rule.
  have hstep1 : (∑ β ∈ Finset.Iic (γ + Pi.single i 1),
        (∏ j, Nat.choose ((γ + Pi.single i 1 : Fin d → ℕ) j) (β j)) • T β)
      = (∑ β ∈ Finset.Iic (γ + Pi.single i 1), (∏ j, Nat.choose (γ j) (β j)) • T β)
        + ∑ β ∈ Finset.Iic (γ + Pi.single i 1), D β • T β := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [prod_choose_add_single γ β i, add_smul, hDdef]
  -- Step 2: the unshifted sum contracts to `Iic γ`, because `C(γ, β) = 0` off it.
  have hstep2 : (∑ β ∈ Finset.Iic (γ + Pi.single i 1), (∏ j, Nat.choose (γ j) (β j)) • T β)
      = ∑ β ∈ Finset.Iic γ, (∏ j, Nat.choose (γ j) (β j)) • T β := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro β hβ
      rw [mem_Iic_pi] at hβ ⊢
      intro j
      by_cases hj : j = i
      · subst hj
        rw [hshift_same γ]
        exact Nat.le_succ_of_le (hβ j)
      · rw [hshift_ne γ j hj]
        exact hβ j
    · intro β hβ hnot
      rw [mem_Iic_pi] at hβ
      rw [mem_Iic_pi] at hnot
      obtain ⟨j, hj⟩ := not_forall.mp hnot
      have hji : j = i := by
        by_contra hne
        refine hj ?_
        have hb := hβ j
        rwa [hshift_ne γ j hne] at hb
      subst hji
      have hbound : β j ≤ γ j + 1 := by
        have hb := hβ j
        rwa [hshift_same γ] at hb
      have hgt : γ j < β j := by omega
      have hfac : Nat.choose (γ j) (β j) = 0 := Nat.choose_eq_zero_of_lt hgt
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hfac, zero_smul]
  -- Step 3: the guarded sum is the `e_i`-shifted copy of `Iic γ`.
  have hDshift : ∀ b : Fin d → ℕ,
      D (b + Pi.single i 1) = ∏ j, Nat.choose (γ j) (b j) := by
    intro b
    have hne : (b + Pi.single i 1 : Fin d → ℕ) i ≠ 0 := by rw [hshift_same b]; omega
    have hsub : (b + Pi.single i 1 : Fin d → ℕ) - Pi.single i 1 = b := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [hunshift_same, hshift_same]
        omega
      · rw [hunshift_ne _ j hj, hshift_ne b j hj]
    rw [hDdef]
    simp only [if_neg hne]
    rw [hsub]
  have hstep3 : (∑ β ∈ Finset.Iic (γ + Pi.single i 1), D β • T β)
      = ∑ β ∈ Finset.Iic γ, (∏ j, Nat.choose (γ j) (β j)) • T (β + Pi.single i 1) := by
    have himage : (∑ β ∈ (Finset.Iic γ).image (fun b => b + Pi.single i 1), D β • T β)
        = ∑ b ∈ Finset.Iic γ, D (b + Pi.single i 1) • T (b + Pi.single i 1) :=
      Finset.sum_image (fun a _ b _ h => add_right_cancel h)
    have hext : (∑ β ∈ (Finset.Iic γ).image (fun b => b + Pi.single i 1), D β • T β)
        = ∑ β ∈ Finset.Iic (γ + Pi.single i 1), D β • T β := by
      refine Finset.sum_subset ?_ ?_
      · intro β hβ
        simp only [Finset.mem_image] at hβ
        obtain ⟨b, hb, rfl⟩ := hβ
        rw [mem_Iic_pi] at hb ⊢
        intro j
        by_cases hj : j = i
        · subst hj
          rw [hshift_same b, hshift_same γ]
          exact Nat.succ_le_succ (hb j)
        · rw [hshift_ne b j hj, hshift_ne γ j hj]
          exact hb j
      · intro β hβ hnot
        rw [mem_Iic_pi] at hβ
        have hbetai : β i = 0 := by
          by_contra hne
          refine hnot ?_
          simp only [Finset.mem_image]
          refine ⟨β - Pi.single i 1, ?_, ?_⟩
          · rw [mem_Iic_pi]
            intro j
            by_cases hj : j = i
            · subst hj
              have hb : β j ≤ γ j + 1 := by
                have hb0 := hβ j
                rwa [hshift_same γ] at hb0
              rw [hunshift_same β]
              omega
            · have hb : β j ≤ γ j := by
                have hb0 := hβ j
                rwa [hshift_ne γ j hj] at hb0
              rw [hunshift_ne β j hj]
              exact hb
          · funext j
            by_cases hj : j = i
            · subst hj
              rw [hshift_same, hunshift_same]
              omega
            · rw [hshift_ne _ j hj, hunshift_ne β j hj]
        rw [hDdef]
        simp only [if_pos hbetai, zero_smul]
    rw [← hext, himage]
    exact Finset.sum_congr rfl fun b _ => by rw [hDshift b]
  rw [hstep1, hstep2, hstep3, add_comm]

/-- **The total mass of the multi-index binomial coefficients**:

    ∑_{γ ≤ β} C(β,γ) = 2^{|β|},   C(β,γ) = ∏_j C(β_j, γ_j),  |β| = ∑_j β_j.

Proved through the *same* engine as `sum_Iic_add_single`, at the constant family `T ≡ 1`: the
sum split then reads `S(β + e_i) = S β + S β`, and `sum_add_single` supplies `|β + e_i| = |β| + 1`.
No one-dimensional `Nat.sum_range_choose` and no product-over-axes bookkeeping is needed.

Regime: every `d` and every `β` -- no hypothesis at all, including `d = 0` (where both sides are
`1`). This is the constant a multi-index Leibniz estimate produces once each of its two factors has
been bounded uniformly over `Finset.Iic β`; see
`CoordSobolev.norm_iteratedCoordDerivX_mul_le_of_bounds`. -/
theorem sum_Iic_prod_choose {d : ℕ} (β : Fin d → ℕ) :
    (∑ γ ∈ Finset.Iic β, ∏ j, Nat.choose (β j) (γ j)) = 2 ^ (∑ j, β j) := by
  classical
  suffices H : ∀ n (b : Fin d → ℕ), (∑ j, b j) = n →
      (∑ γ ∈ Finset.Iic b, ∏ j, Nat.choose (b j) (γ j)) = 2 ^ (∑ j, b j) by
    exact H _ β rfl
  intro n
  induction n with
  | zero =>
    intro b hb
    have hb0 : b = fun _ => 0 := by
      funext k
      have hle : b k ≤ ∑ l, b l :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    subst hb0
    have hIic : Finset.Iic (fun _ => 0 : Fin d → ℕ) = {fun _ => 0} := by
      ext γ
      rw [mem_Iic_pi, Finset.mem_singleton]
      constructor
      · intro h
        funext j
        exact Nat.le_zero.mp (h j)
      · intro h j
        rw [h]
    rw [hIic, Finset.sum_singleton]
    simp
  | succ n ih =>
    intro b hb
    obtain ⟨i, hi⟩ : ∃ i, 0 < b i := by
      by_contra hcon
      simp only [not_exists, not_lt, Nat.le_zero] at hcon
      have hz : ∑ j, b j = 0 := Finset.sum_eq_zero fun j _ => hcon j
      omega
    set b' : Fin d → ℕ := Function.update b i (b i - 1) with hb'
    have hsplit : b = b' + Pi.single i (1 : ℕ) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [hb', Pi.add_apply, Function.update_self, Pi.single_eq_same]
        omega
      · simp [hb', Pi.add_apply, Function.update_of_ne hk, Pi.single_eq_of_ne hk]
    have hsum' : (∑ j, b' j) = n := by
      have hupd : (∑ j, b' j) = (b i - 1) + ∑ j ∈ Finset.univ \ {i}, b j := by
        rw [hb']; exact Finset.sum_update_of_mem (Finset.mem_univ i) b (b i - 1)
      have hbsum : (∑ j, b j) = b i + ∑ j ∈ Finset.univ \ {i}, b j := by
        rw [← Finset.sum_update_of_mem (Finset.mem_univ i) b (b i)]
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp [Function.update_self]
        · simp [Function.update_of_ne hj]
      omega
    have hone : ∀ m : ℕ, m • (1 : ℕ) = m := by intro m; simp
    have hcomb := sum_Iic_add_single (M := ℕ) b' i (fun _ => (1 : ℕ))
    simp only [hone] at hcomb
    rw [hsplit, hcomb, ih b' hsum', sum_add_single b' i, hsum']
    ring

/-- The finite index set of multi-indices `α : Fin d → ℕ` of total degree
`|α| = ∑ i, α i ≤ q`.

Regime: every `d` and `q`, including the degenerate `d = 0` (a single empty multi-index)
and `q = 0` (the zero multi-index alone). Built as a `biUnion` over exact total degrees
`m ≤ q` of Mathlib's `Finset.Nat.antidiagonalTuple d m`. -/
noncomputable def multiIndexLeDeg (d q : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.range (q + 1)).biUnion (fun m => Finset.Nat.antidiagonalTuple d m)

/-- Membership in `multiIndexLeDeg` is exactly the total-degree bound. This is the only
fact consumers need; they never unfold the `biUnion`. -/
theorem mem_multiIndexLeDeg {d q : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndexLeDeg d q ↔ ∑ i, α i ≤ q := by
  unfold multiIndexLeDeg
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple]
  constructor
  · rintro ⟨m, hm, rfl⟩
    omega
  · intro h
    exact ⟨∑ i, α i, by omega, rfl⟩

end MultiIndex
