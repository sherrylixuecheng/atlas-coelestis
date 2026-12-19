import Mathlib
import LandauDamping.Base.MultiIndex
import LandauDamping.Base.CoordSobolev.Separable

/-!
# The multi-index Leibniz (product) rule for `∂_x^β`

For `C^∞` factors `f, g : X d → 𝔸` valued in a normed algebra,

    ∂_x^β (f · g) = ∑_{γ ≤ β} C(β,γ) · ∂_x^γ f · ∂_x^{β-γ} g,   C(β,γ) = ∏_j C(β_j, γ_j),

together with the norm bound the estimates actually consume,

    ‖∂_x^β (f · g)(x)‖ ≤ ∑_{γ ≤ β} C(β,γ) ‖∂_x^γ f (x)‖ ‖∂_x^{β-γ} g (x)‖,

its uniform corollary `‖∂_x^β(f·g)(x)‖ ≤ 2^{|β|} A B`, the `ℂ`-cast restatement, and the two
`ℓ²`-carrier transports through `euclidCoordDerivFamily`.

## The scalar generality, and why the factor order is load-bearing

`𝔸` is an arbitrary real normed algebra (`[NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]`), so the statements
cover `ℝ`, `ℂ` and any operator algebra a later development brings. `𝔸` is **not** assumed
commutative, so the order `∂^γ f · ∂^{β-γ} g` in every display above is part of the statement and
must not be flipped; correspondingly the one-step rule is proved from Mathlib's
`HasFDerivAt.mul'` (the non-commutative product rule) rather than from `HasFDerivAt.mul`.
Submultiplicativity `‖a·b‖ ≤ ‖a‖‖b‖` is all a `NormedRing` gives, which is why item 5 below is an
inequality; at `𝔸 = ℂ` it happens to be an equality.

## Regularity: `ContDiff ℝ ∞` is a hypothesis, not a weakening

`iteratedCoordDerivX` is **total and junk-tolerant** — `fderiv` is `0` off the differentiability
set — so the multi-index identity is simply *false* without smoothness on both factors, by the same
argument `Base/CoordSobolev/Leibniz.lean` records for the degree-one case. Only the three one-step
lemmas (`coordDerivX_mul`, `coordDerivX_finset_sum`, `coordDerivX_nsmul`) are stated at pointwise
`DifferentiableAt`, deliberately: that is the strength the induction needs at each summand and
nothing more.

**The order is finite.** The rule is proved at `C^N` with `|β| + 1 ≤ N`
(`leibniz_iteratedCoordDerivX_mul_of_le`, `norm_iteratedCoordDerivX_mul_le_of_le`), and the `C^∞`
statements are its specializations. The `+1` is exactly Mathlib's Clairaut budget in the ambient
peeling chain (`FieldTrace.iteratedCoordDerivX_add_single_of_le`,
`FieldTrace.contDiff_iteratedCoordDerivX_of_le` in `Base/FieldTrace/PullbackField/ChainRule.lean`),
not a sharpness claim. The finite order is what `FiberSobolev`'s `S3RegX q g` supplies: since
`MATH-R9-limit-class-membership`'s item (a) that predicate asks for `C^{q+2}`, not for `C^∞`,
because the `ε` limit of a truncated moment hierarchy is provably only finitely differentiable.

## Why this file is here

Nothing below mentions a lattice, a mode, a field, a weight, `LDParameters`, `ε`, a Fourier
transform or Landau damping: it is the product rule for coordinate multi-index derivatives on
`Fin d → ℝ`, and it would read the same in any PDE development. It sits beside
`Base/CoordSobolev/{Leibniz,Separable,WordDeriv}.lean` for the reason those do, and travels to
`AnalysisBase` with the `M-batch`/`M-4-pile` promotion of the `CoordSobolev` layer — a file move
with no statement change. It is a **new file** rather than an addition to `Leibniz.lean` because
that module's one idea is the degree-one case `∂^α(ξ_j · f)`, which is *not* a special case of the
rule below in either direction (it multiplies by a coordinate function, not by a `C^∞` factor).

`coordDerivX_mul` and `coordDerivX_finset_sum` were previously duplicated at `𝔸 = ℂ` inside
`Gevrey/Nonlinear/Witness/{Drift,Lift}.lean`; they were **moved** here, generalized, and those call
sites re-pointed, rather than left as a second copy.

## No `alignment:` rows

No labelled source statement is formalized here; every item of
`_formalization/coordsobolev_leibniz.blueprint.md` carries `faithfulness: helper`. Same shape as
`Gevrey/Nonlinear/Witness/Drift.lean`'s page.
-/

open Geometry
open FieldTrace
open scoped BigOperators ContDiff

namespace CoordSobolev

noncomputable section

variable {d : ℕ}

/-! ## The one-step rules -/

/-- **The product rule for one coordinate derivative**, at a general real normed algebra:

    ∂_i (f · g)(x) = ∂_i f(x) · g(x) + f(x) · ∂_i g(x).

Regime: every `d`, `i`, `x`, and both factors merely `DifferentiableAt ℝ … x` — **no smoothness**.
`𝔸` is not assumed commutative, so the factor order on the right is part of the statement.

The `ℓ²`-carrier sibling is `CoordSobolev.euclidCoordDerivX_mul` (`Separable.lean`, at `ℂ`). -/
theorem coordDerivX_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (i : Fin d) {f g : X d → 𝔸} (x : X d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDerivX i (fun y => f y * g y) x
      = coordDerivX i f x * g x + f x * coordDerivX i g x := by
  -- `HasFDerivAt.mul'` is the **non-commutative** product rule; its second term is
  -- `fderiv f x <• g x` in `RightActions` notation, i.e. `MulOpposite.op (g x) • fderiv f x`,
  -- which applied at a direction `v` is `fderiv f x v * g x` — the right factor order.
  have hprod : HasFDerivAt (fun y => f y * g y)
      (f x • fderiv ℝ g x + MulOpposite.op (g x) • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul' hg.hasFDerivAt
  rw [coordDerivX_def i (fun y => f y * g y) x, coordDerivX_def i f x, coordDerivX_def i g x,
    hprod.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, op_smul_eq_mul,
    smul_eq_mul]
  exact add_comm _ _

/-- **`coordDerivX` is additive over a `Finset` sum**, given differentiability of every summand at
the point. Needed because the Leibniz induction differentiates a `Finset.Iic`-indexed sum term by
term.

Regime: every index type, every finite index set, every real normed space codomain; pointwise
differentiability only. The `ℓ²`-carrier sibling is `CoordSobolev.euclidCoordDerivX_sum`. -/
theorem coordDerivX_finset_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (i : Fin d) (s : Finset ι) (f : ι → X d → F) (x : X d)
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    coordDerivX i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, coordDerivX i (f a) x := by
  have h : HasFDerivAt (fun y : X d => ∑ a ∈ s, f a y) (∑ a ∈ s, fderiv ℝ (f a) x) x :=
    HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt
  rw [coordDerivX_def i (fun y : X d => ∑ a ∈ s, f a y) x, h.fderiv,
    ContinuousLinearMap.sum_apply]
  rfl

/-- **A natural-number scalar passes through `coordDerivX`**, `∂_i (n • F) = n • ∂_i F`.

Its own lemma rather than a use of `ChainRule.lean`'s `coordDerivX_const_smul` for two reasons: the
coefficient produced by `MultiIndex.sum_Iic_add_single` is an `ℕ`-smul (that lemma is stated at an
opaque `AddCommMonoid`), and `coordDerivX_const_smul` is an `ℝ`-smul carrying a *global*
`Differentiable` hypothesis, which the induction does not want to carry pointwise.

Regime: every `d`, `i`, `n`, and `F'` differentiable at `x`. -/
theorem coordDerivX_nsmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (n : ℕ) {F' : X d → F} (x : X d) (hF : DifferentiableAt ℝ F' x) :
    coordDerivX i (fun y => n • F' y) x = n • coordDerivX i F' x := by
  have hcast : ∀ a : F, ((n : ℝ)) • a = n • a := fun a => Nat.cast_smul_eq_nsmul ℝ n a
  have hfun : (fun y => n • F' y) = fun y => ((n : ℝ)) • F' y := by
    funext y; rw [hcast]
  have h : HasFDerivAt (fun y => ((n : ℝ)) • F' y) ((n : ℝ) • fderiv ℝ F' x) x :=
    hF.hasFDerivAt.const_smul ((n : ℝ))
  rw [hfun, ← hcast (coordDerivX i F' x), coordDerivX_def i (fun y => ((n : ℝ)) • F' y) x,
    coordDerivX_def i F' x, h.fderiv]
  rfl

/-- Differentiability of an `ℕ`-scaled field, routed through the `ℝ`-scaling so that no
`ContinuousConstSMul ℕ _` instance is needed. Used only to feed `coordDerivX_finset_sum` inside the
Leibniz induction. -/
private theorem differentiableAt_nsmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) {A : X d → F} {x : X d} (hA : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y => n • A y) x := by
  have hfun : (fun y => n • A y) = fun y => ((n : ℝ)) • A y := by
    funext y
    rw [Nat.cast_smul_eq_nsmul ℝ n (A y)]
  rw [hfun]
  exact hA.const_smul ((n : ℝ))

/-! ## The multi-index Leibniz rule -/

/-- **The multi-index Leibniz (product) rule for `∂_x^β`:**

    ∂_x^β (f · g) = ∑_{γ ≤ β} (∏_j C(β_j, γ_j)) • (∂_x^γ f · ∂_x^{β-γ} g),

with `β - γ` pointwise **truncated `ℕ` subtraction**, which is harmless because the sum runs over
`γ ∈ Finset.Iic β`.

Regime: every `d`, every multi-index `β`, every real normed algebra `𝔸` (not assumed commutative,
so the factor order is part of the statement), and both factors of class `C^N` with
`|β| + 1 ≤ N` — **one order above the degree being differentiated**, which is Mathlib's Clairaut
budget for the peel-one step (`FieldTrace.iteratedCoordDerivX_add_single_of_le`). **The smoothness
hypotheses are essential, not a weakening** — see the module docstring; `C^∞` is
`leibniz_iteratedCoordDerivX_mul` below.

The proof is an induction on `|β| = ∑_j β_j` on the strengthened statement (`f`, `g` fixed): peel
one derivative with `FieldTrace.iteratedCoordDerivX_add_single`, differentiate the `Finset.Iic` sum
termwise, and reindex with `MultiIndex.sum_Iic_add_single` at the **shifted** target exponent
`(β' + e_i) - γ`. The two exponent reconciliations are exactly
`MultiIndex.add_single_sub_add_single` (shifted summand) and `MultiIndex.add_single_sub_of_le`
(unshifted summand, whose `γ ≤ β'` hypothesis is what guards the `ℕ` truncation). -/
theorem leibniz_iteratedCoordDerivX_mul_of_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (β : Fin d → ℕ) {N : ℕ} {f g : X d → 𝔸}
    (hf : ContDiff ℝ (N : WithTop ℕ∞) f) (hg : ContDiff ℝ (N : WithTop ℕ∞) g)
    (hN : (∑ j, β j) + 1 ≤ N) :
    iteratedCoordDerivX β (fun x => f x * g x)
      = fun x => ∑ γ ∈ Finset.Iic β, (∏ j, Nat.choose (β j) (γ j)) •
          (iteratedCoordDerivX γ f x * iteratedCoordDerivX (β - γ) g x) := by
  classical
  have hfg : ContDiff ℝ (N : WithTop ℕ∞) (fun x : X d => f x * g x) := hf.mul hg
  have hFdiff : ∀ (γ : Fin d → ℕ), (∑ j, γ j) + 1 ≤ N → ∀ y : X d,
      DifferentiableAt ℝ (iteratedCoordDerivX γ f) y :=
    fun γ hγ y =>
      ((contDiff_iteratedCoordDerivX_of_le γ (n := 1) hf hγ).differentiable (by norm_num)) y
  have hGdiff : ∀ (γ : Fin d → ℕ), (∑ j, γ j) + 1 ≤ N → ∀ y : X d,
      DifferentiableAt ℝ (iteratedCoordDerivX γ g) y :=
    fun γ hγ y =>
      ((contDiff_iteratedCoordDerivX_of_le γ (n := 1) hg hγ).differentiable (by norm_num)) y
  suffices H : ∀ n (b : Fin d → ℕ), (∑ j, b j) = n → n + 1 ≤ N →
      iteratedCoordDerivX b (fun x => f x * g x)
        = fun x => ∑ γ ∈ Finset.Iic b, (∏ j, Nat.choose (b j) (γ j)) •
            (iteratedCoordDerivX γ f x * iteratedCoordDerivX (b - γ) g x) by
    exact H _ β rfl hN
  intro n
  induction n with
  | zero =>
    intro b hb _
    have hb0 : b = fun _ => 0 := by
      funext k
      have hle : b k ≤ ∑ l, b l :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    subst hb0
    have hIic : Finset.Iic (fun _ => 0 : Fin d → ℕ) = {fun _ => 0} := by
      ext γ
      rw [MultiIndex.mem_Iic_pi, Finset.mem_singleton]
      constructor
      · intro h
        funext j
        exact Nat.le_zero.mp (h j)
      · intro h j
        rw [h]
    have hsub : ((fun _ => 0 : Fin d → ℕ) - (fun _ => 0 : Fin d → ℕ)) = fun _ => 0 := by
      funext j
      simp
    -- `funext` first: `Finset.sum_singleton`'s motive cannot be abstracted under the outer
    -- `fun x =>` binder.
    funext x
    rw [iteratedCoordDerivX_zero (fun y : X d => f y * g y), hIic, Finset.sum_singleton, hsub,
      iteratedCoordDerivX_zero f, iteratedCoordDerivX_zero g]
    simp
  | succ n ih =>
    intro b hb hbN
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
    -- Peel one derivative off the product, then apply the induction hypothesis at `b'`.
    rw [hsplit, iteratedCoordDerivX_add_single_of_le b' i hfg (by omega),
      ih b' hsum' (by omega)]
    funext x
    -- Both legs of every Leibniz term sit at total degree `≤ n`, one order inside the budget.
    have hdeg : ∀ γ ∈ Finset.Iic b', (∑ j, γ j) ≤ n := by
      intro γ hγ
      have hγle : ∀ j, γ j ≤ b' j := MultiIndex.mem_Iic_pi.mp hγ
      calc (∑ j, γ j) ≤ ∑ j, b' j := Finset.sum_le_sum fun j _ => hγle j
        _ = n := hsum'
    have hdegsub : ∀ γ : Fin d → ℕ, (∑ j, (b' - γ) j) ≤ n := by
      intro γ
      calc (∑ j, (b' - γ) j) ≤ ∑ j, b' j :=
            Finset.sum_le_sum fun j _ => Nat.sub_le _ _
        _ = n := hsum'
    have hdiffterm : ∀ γ ∈ Finset.Iic b', DifferentiableAt ℝ
        (fun y : X d => (∏ j, Nat.choose (b' j) (γ j)) •
          (iteratedCoordDerivX γ f y * iteratedCoordDerivX (b' - γ) g y)) x :=
      fun γ hγ => differentiableAt_nsmul _
        ((hFdiff γ (by have := hdeg γ hγ; omega) x).mul
          (hGdiff (b' - γ) (by have := hdegsub γ; omega) x))
    -- The combinatorial reindexing, at the **shifted** target exponent `(b' + e_i) - γ`.
    have hcomb := MultiIndex.sum_Iic_add_single (M := 𝔸) b' i
      (fun γ => iteratedCoordDerivX γ f x
        * iteratedCoordDerivX ((b' + Pi.single i (1 : ℕ)) - γ) g x)
    -- One summand: push `∂_i` through the `ℕ`-smul and across the product, then restore
    -- multi-indices on both factors.
    have hterm : ∀ γ ∈ Finset.Iic b',
        coordDerivX i (fun y : X d => (∏ j, Nat.choose (b' j) (γ j)) •
            (iteratedCoordDerivX γ f y * iteratedCoordDerivX (b' - γ) g y)) x
          = (∏ j, Nat.choose (b' j) (γ j)) •
              (iteratedCoordDerivX (γ + Pi.single i (1 : ℕ)) f x
                * iteratedCoordDerivX
                    ((b' + Pi.single i (1 : ℕ)) - (γ + Pi.single i (1 : ℕ))) g x)
            + (∏ j, Nat.choose (b' j) (γ j)) •
              (iteratedCoordDerivX γ f x
                * iteratedCoordDerivX ((b' + Pi.single i (1 : ℕ)) - γ) g x) := by
      intro γ hγ
      have hγle : ∀ j, γ j ≤ b' j := MultiIndex.mem_Iic_pi.mp hγ
      have hidx1 : (b' + Pi.single i (1 : ℕ)) - (γ + Pi.single i (1 : ℕ)) = b' - γ :=
        MultiIndex.add_single_sub_add_single b' γ i
      have hidx2 : (b' + Pi.single i (1 : ℕ)) - γ = (b' - γ) + Pi.single i (1 : ℕ) :=
        MultiIndex.add_single_sub_of_le hγle i
      have hAd : coordDerivX i (iteratedCoordDerivX γ f) x
          = iteratedCoordDerivX (γ + Pi.single i (1 : ℕ)) f x := by
        rw [iteratedCoordDerivX_add_single_of_le γ i hf (by have := hdeg γ hγ; omega)]
      have hBd : coordDerivX i (iteratedCoordDerivX (b' - γ) g) x
          = iteratedCoordDerivX ((b' - γ) + Pi.single i (1 : ℕ)) g x := by
        rw [iteratedCoordDerivX_add_single_of_le (b' - γ) i hg
          (by have := hdegsub γ; omega)]
      have hfγ : DifferentiableAt ℝ (iteratedCoordDerivX γ f) x :=
        hFdiff γ (by have := hdeg γ hγ; omega) x
      have hgγ : DifferentiableAt ℝ (iteratedCoordDerivX (b' - γ) g) x :=
        hGdiff (b' - γ) (by have := hdegsub γ; omega) x
      rw [hidx1, hidx2,
        coordDerivX_nsmul (F' := fun y : X d =>
            iteratedCoordDerivX γ f y * iteratedCoordDerivX (b' - γ) g y)
          i (∏ j, Nat.choose (b' j) (γ j)) x (hfγ.mul hgγ),
        coordDerivX_mul i x hfγ hgγ, hAd, hBd, smul_add]
    rw [coordDerivX_finset_sum i (Finset.Iic b')
        (fun γ (y : X d) => (∏ j, Nat.choose (b' j) (γ j)) •
          (iteratedCoordDerivX γ f y * iteratedCoordDerivX (b' - γ) g y)) x hdiffterm,
      hcomb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm

/-- **The multi-index Leibniz rule at `C^∞`**, the specialization of
`leibniz_iteratedCoordDerivX_mul_of_le` every regularized (`ε > 0`) profile consumes. -/
theorem leibniz_iteratedCoordDerivX_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (β : Fin d → ℕ) {f g : X d → 𝔸} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    iteratedCoordDerivX β (fun x => f x * g x)
      = fun x => ∑ γ ∈ Finset.Iic β, (∏ j, Nat.choose (β j) (γ j)) •
          (iteratedCoordDerivX γ f x * iteratedCoordDerivX (β - γ) g x) :=
  leibniz_iteratedCoordDerivX_mul_of_le (N := (∑ j, β j) + 1) β
    (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top)) le_rfl

/-- **The Leibniz norm bound**, the form estimates consume:

    ‖∂_x^β (f·g)(x)‖ ≤ ∑_{γ ≤ β} C(β,γ) ‖∂_x^γ f (x)‖ ‖∂_x^{β-γ} g (x)‖.

An inequality rather than an identity because submultiplicativity `‖a·b‖ ≤ ‖a‖‖b‖` is all a
`NormedRing` provides; at `𝔸 = ℂ` it is an equality. Mode-free, parameter-free, no hypothesis
beyond smoothness of both factors. Regime: every `d`, `β`, `𝔸`, `x`, and both factors of class
`C^N` with `|β| + 1 ≤ N`. -/
theorem norm_iteratedCoordDerivX_mul_le_of_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (β : Fin d → ℕ) {N : ℕ} {f g : X d → 𝔸}
    (hf : ContDiff ℝ (N : WithTop ℕ∞) f) (hg : ContDiff ℝ (N : WithTop ℕ∞) g)
    (hN : (∑ j, β j) + 1 ≤ N) (x : X d) :
    ‖iteratedCoordDerivX β (fun y => f y * g y) x‖
      ≤ ∑ γ ∈ Finset.Iic β, (∏ j, Nat.choose (β j) (γ j) : ℝ)
          * ‖iteratedCoordDerivX γ f x‖ * ‖iteratedCoordDerivX (β - γ) g x‖ := by
  rw [congrFun (leibniz_iteratedCoordDerivX_mul_of_le β hf hg hN) x]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun γ _ => ?_
  have hnn : (0 : ℝ) ≤ ((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcast : (∏ j, (Nat.choose (β j) (γ j) : ℝ))
      = ((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
  have hnorm : ‖((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℝ)‖
      = ((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℝ) := by simp
  rw [hcast, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, hnorm]
  calc ((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℝ)
        * ‖iteratedCoordDerivX γ f x * iteratedCoordDerivX (β - γ) g x‖
      ≤ ((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℝ)
        * (‖iteratedCoordDerivX γ f x‖ * ‖iteratedCoordDerivX (β - γ) g x‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) hnn
    _ = ((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℝ) * ‖iteratedCoordDerivX γ f x‖
        * ‖iteratedCoordDerivX (β - γ) g x‖ := by ring

/-- **The Leibniz norm bound at `C^∞`**, the specialization of
`norm_iteratedCoordDerivX_mul_le_of_le` at an infinitely differentiable pair. -/
theorem norm_iteratedCoordDerivX_mul_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (β : Fin d → ℕ) {f g : X d → 𝔸} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X d) :
    ‖iteratedCoordDerivX β (fun y => f y * g y) x‖
      ≤ ∑ γ ∈ Finset.Iic β, (∏ j, Nat.choose (β j) (γ j) : ℝ)
          * ‖iteratedCoordDerivX γ f x‖ * ‖iteratedCoordDerivX (β - γ) g x‖ :=
  norm_iteratedCoordDerivX_mul_le_of_le (N := (∑ j, β j) + 1) β
    (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top)) le_rfl x

/-- **The `ℂ` restatement of `leibniz_iteratedCoordDerivX_mul`**, with the multi-index binomial
coefficient written as a cast rather than as an `ℕ`-smul:

    ∂_x^β (f·g)(x) = ∑_{γ ≤ β} (C(β,γ) : ℂ) · ∂_x^γ f (x) · ∂_x^{β-γ} g (x).

This is the spelling a `Gevrey/Nonlinear/*` consumer can `rw` with: those modules write such
coefficients as `(multiChoose β γ : ℂ) * …`, and `Nonlinear.multiChoose β γ` is
`∏ j, Nat.choose (β j) (γ j)` by `rfl`. Regime: every `d`, `β`, `x`, both factors `C^∞`. -/
theorem leibniz_iteratedCoordDerivX_mul_complex (β : Fin d → ℕ) {f g : X d → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X d) :
    iteratedCoordDerivX β (fun y => f y * g y) x
      = ∑ γ ∈ Finset.Iic β, ((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℂ)
          * iteratedCoordDerivX γ f x * iteratedCoordDerivX (β - γ) g x := by
  -- A `calc` rather than a `rw`: at `𝔸 = ℂ` the `NormedAddCommGroup ℂ` / `NormedSpace ℝ ℂ`
  -- instances reached through `NormedRing`/`NormedAlgebra` are defeq to but not syntactically
  -- equal to the ones synthesized directly here, so `rw` cannot find the pattern while `exact`
  -- (which `calc` uses) can. AGENTS.md records this measured hazard.
  calc iteratedCoordDerivX β (fun y => f y * g y) x
      = ∑ γ ∈ Finset.Iic β, (∏ j, Nat.choose (β j) (γ j)) •
          (iteratedCoordDerivX γ f x * iteratedCoordDerivX (β - γ) g x) :=
        congrFun (leibniz_iteratedCoordDerivX_mul β hf hg) x
    _ = ∑ γ ∈ Finset.Iic β, ((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℂ)
          * iteratedCoordDerivX γ f x * iteratedCoordDerivX (β - γ) g x := by
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [nsmul_eq_mul, mul_assoc]

/-- **The uniform Leibniz bound**: if *every* derivative of order `≤ β` of `f` is bounded by `A` at
the point and every derivative of order `≤ β` of `g` by `B`, then

    ‖∂_x^β (f·g)(x)‖ ≤ 2^{|β|} · (A · B),   |β| = ∑_j β_j.

The constant `2^{|β|}` is `MultiIndex.sum_Iic_prod_choose`, the total mass of the multi-index
binomial coefficients, and it depends on nothing else — in particular not on `d`, `𝔸`, `x`, `f` or
`g`. `A` and `B` are bound **outside** the multi-index and the point, which is the shape a
downstream Sobolev estimate wants and the reason this corollary lives here rather than at each
consumer. Regime: every `d`, `β`, `𝔸`, `x`, both factors `C^∞`. -/
theorem norm_iteratedCoordDerivX_mul_le_of_bounds {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] (β : Fin d → ℕ) {f g : X d → 𝔸}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X d) {A B : ℝ}
    (hA : ∀ γ ∈ Finset.Iic β, ‖iteratedCoordDerivX γ f x‖ ≤ A)
    (hB : ∀ δ ∈ Finset.Iic β, ‖iteratedCoordDerivX δ g x‖ ≤ B) :
    ‖iteratedCoordDerivX β (fun y => f y * g y) x‖ ≤ 2 ^ (∑ j, β j) * (A * B) := by
  have hA0 : (0 : ℝ) ≤ A :=
    le_trans (norm_nonneg _) (hA β (Finset.mem_Iic.mpr le_rfl))
  refine (norm_iteratedCoordDerivX_mul_le β hf hg x).trans ?_
  have hstep : ∀ γ ∈ Finset.Iic β,
      (∏ j, (Nat.choose (β j) (γ j) : ℝ)) * ‖iteratedCoordDerivX γ f x‖
          * ‖iteratedCoordDerivX (β - γ) g x‖
        ≤ (∏ j, (Nat.choose (β j) (γ j) : ℝ)) * (A * B) := by
    intro γ hγ
    have hγle : ∀ j, γ j ≤ β j := MultiIndex.mem_Iic_pi.mp hγ
    have hsubmem : (β - γ) ∈ Finset.Iic β := by
      refine MultiIndex.mem_Iic_pi.mpr fun j => ?_
      have h := hγle j
      have hj : (β - γ) j = β j - γ j := rfl
      omega
    have h1 : ‖iteratedCoordDerivX γ f x‖ ≤ A := hA γ hγ
    have h2 : ‖iteratedCoordDerivX (β - γ) g x‖ ≤ B := hB (β - γ) hsubmem
    have hc : (0 : ℝ) ≤ ∏ j, (Nat.choose (β j) (γ j) : ℝ) := by positivity
    have hprod : ‖iteratedCoordDerivX γ f x‖ * ‖iteratedCoordDerivX (β - γ) g x‖ ≤ A * B :=
      mul_le_mul h1 h2 (norm_nonneg _) hA0
    calc (∏ j, (Nat.choose (β j) (γ j) : ℝ)) * ‖iteratedCoordDerivX γ f x‖
            * ‖iteratedCoordDerivX (β - γ) g x‖
        = (∏ j, (Nat.choose (β j) (γ j) : ℝ))
            * (‖iteratedCoordDerivX γ f x‖ * ‖iteratedCoordDerivX (β - γ) g x‖) := by ring
      _ ≤ (∏ j, (Nat.choose (β j) (γ j) : ℝ)) * (A * B) :=
          mul_le_mul_of_nonneg_left hprod hc
  have hsum : (∑ γ ∈ Finset.Iic β, ∏ j, (Nat.choose (β j) (γ j) : ℝ))
      = 2 ^ (∑ j, β j) := by
    have h := MultiIndex.sum_Iic_prod_choose β
    have hc1 : (∑ γ ∈ Finset.Iic β, ∏ j, (Nat.choose (β j) (γ j) : ℝ))
        = ((∑ γ ∈ Finset.Iic β, ∏ j, Nat.choose (β j) (γ j) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hc1, h]
    push_cast
    ring
  refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, hsum]

/-! ## The `ℓ²`-carrier transports -/

/-- **The multi-index Leibniz rule on the `ℓ²` carrier**, for `euclidCoordDerivFamily`:

    ∂_ξ^β (f·g)(ξ) = ∑_{γ ≤ β} (C(β,γ) : ℂ) · ∂_ξ^γ f (ξ) · ∂_ξ^{β-γ} g (ξ).

One composition with the change of norm `toEuclid` on each factor — the transport pattern of every
lemma in `Separable.lean`. `LandauDamping.Background.coordDerivFamily` is the `ℂ` instance of
`euclidCoordDerivFamily` on the nose (the bodies agree syntactically), so this serves that spelling
too with no third statement. Regime: every `d`, `β`, `ξ`, both factors `C^∞`. -/
theorem euclidCoordDerivFamily_mul (β : Fin d → ℕ) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (ξ : EuclideanSpace ℝ (Fin d)) :
    euclidCoordDerivFamily (fun z => f z * g z) β ξ
      = ∑ γ ∈ Finset.Iic β, ((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℂ)
          * euclidCoordDerivFamily f γ ξ * euclidCoordDerivFamily g (β - γ) ξ := by
  have hpull : (fun z : EuclideanSpace ℝ (Fin d) => f z * g z)
        ∘ (toEuclid d).toContinuousLinearMap
      = fun x : X d => (f ∘ (toEuclid d).toContinuousLinearMap) x
          * (g ∘ (toEuclid d).toContinuousLinearMap) x := rfl
  rw [euclidCoordDerivFamily_apply, hpull,
    leibniz_iteratedCoordDerivX_mul_complex β (contDiff_comp_toEuclid hf)
      (contDiff_comp_toEuclid hg)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [euclidCoordDerivFamily_apply, euclidCoordDerivFamily_apply]

/-- **The Leibniz norm bound on the `ℓ²` carrier**, the form a symbol-times-coefficient estimate
consumes:

    ‖∂_ξ^β (f·g)(ξ)‖ ≤ ∑_{γ ≤ β} C(β,γ) ‖∂_ξ^γ f (ξ)‖ ‖∂_ξ^{β-γ} g (ξ)‖.

Regime: every `d`, `β`, `ξ`, both factors `C^∞`. -/
theorem norm_euclidCoordDerivFamily_mul_le (β : Fin d → ℕ)
    {f g : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖euclidCoordDerivFamily (fun z => f z * g z) β ξ‖
      ≤ ∑ γ ∈ Finset.Iic β, (∏ j, Nat.choose (β j) (γ j) : ℝ)
          * ‖euclidCoordDerivFamily f γ ξ‖ * ‖euclidCoordDerivFamily g (β - γ) ξ‖ := by
  rw [euclidCoordDerivFamily_mul β hf hg ξ]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun γ _ => le_of_eq ?_
  have hnc : ‖((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℂ)‖
      = ((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℝ) := by simp
  rw [norm_mul, norm_mul, hnc, Nat.cast_prod]

end

end CoordSobolev
