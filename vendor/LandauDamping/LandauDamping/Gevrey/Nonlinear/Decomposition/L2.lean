import Mathlib
import LandauDamping.Base.MixedL2Sum
import LandauDamping.Gevrey.Nonlinear.Commutator.Pairing
import LandauDamping.Gevrey.Nonlinear.Decomposition.FieldSum
import LandauDamping.Gevrey.Nonlinear.Decomposition.ShearSum
import LandauDamping.Gevrey.Nonlinear.VelocityNorm

/-!
# P08 slice 10, item 68 — `lem:P08-L2`, the four `L²` memberships

`lem:P08-L2` of `IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` (tex 1856–1946):

> Assume `ass:P08-W`, `ass:P08-S`, `ass:P08-R`, let `ε > 0` and `0 ≤ t ≤ T < ∞`. Then for every `γ`
> with `|γ| ≤ m` and every `j` the **four** functions
> `B v^γ S_ε(Lg)`, `B(v^γ Lg)`, `B L w_γ`, `B(𝓕_{ε,j} w_γ)` belong to `L²(𝕋^d × ℝ^d)`.

## Four objects, four theorems — the blueprint's three names were incomplete

The blueprint names three declarations (`BLw_memL2`, `B_velocityMul_Lg_memL2`,
`B_field_mul_memL2`) while calling `lem:P08-L2` "the four `L²` memberships". Resolved **against the
tex** (tex 1861–1866, the displayed list): the source lists four objects, and the one with no
blueprint name is the *first*, `B v^γ S_ε(Lg)`. It is landed here as
`B_velocityMul_Seps_Lg_memL2`, so all four displayed objects have a declaration. Nothing was folded
together and nothing was dropped.

| tex object | declaration |
|---|---|
| `B v^γ S_ε(Lg)` | `B_velocityMul_Seps_Lg_memL2` |
| `B(v^γ Lg)` | `B_velocityMul_Lg_memL2` |
| `B L w_γ` | `BLw_memL2` |
| `B(𝓕_{ε,j} w_γ)` | `B_field_mul_memL2` |

## "Belongs to `L²`" is the pair `MemLp` + `Summable`, and it is the conclusion

Every statement in this development lives on the coefficient side, where `lem:P08-isometry`
(Plancherel with constant exactly `1`) makes `L²(𝕋^d × ℝ^d)` the mixed space `ℓ²_k L²_η`. Membership
in that space is **two** clauses — each velocity fibre is `L²`, and the fibre norms are
square-summable — and both are in **conclusion** position, conjoined with the norm bound, for
blueprint item 36's reason: `mixedL2` is `√(∑' k, (eLpNorm ·).toReal²)` and returns `0` on either
junk branch (`toReal ⊤ = 0`; a real `tsum` of a non-summable family is `0`), so the inequality alone
would be satisfiable with the object outside the space. `lem:P08-H1` (item 41) is stated the same
way and for the same reason; this module is the sixth and seventh site of that rule.

## The route is the tex's three steps

* **Step 1** (`eq:P08-Xi`, `Ξ_ε(t) < ∞`) is `Decomposition/FieldSum.lean`; it enters here only as
  the hypothesis `Summable (fun ℓ => B(t;ℓ,tℓ)‖Ê(ℓ)‖)`.
* **Step 2** is item 41, `exists_memLp_summable_and_mixedL2_bracket_velocityField_le`; it enters as
  the two finiteness clauses on the **bracket-weighted** field `⟨Y⟩B(Y)ŵ_γ(Y)`.
* **Step 3** is `eq:P08-crude-product` (`symbolB_prod_le_of_bare`: Peetre at `p = σ+1` plus the
  exp-split) together with `lem:P08-Dt` (`norm_sub_smul_le_jbr_mul_mixedBracket_shifted`), and then
  the `ℓ`-sum estimate `memLp_summable_and_mixedL2_le_of_enorm_le_shearConv`.

Step 3's `ℓ`-sum estimate itself — the sheared `ℓ¹ ∗ ℓ²_k L²_η → ℓ²_k L²_η` bound, with the tex's
two invariances and the single `[0,∞] → ℝ` conversion — is `Decomposition/ShearSum.lean`; that
module records why the route is weighted Cauchy–Schwarz rather than countable Minkowski, and why the
conversion carries its own finiteness.

## Every constant here is `ε`- and `T`-dependent, and that is legitimate

`rem:P08-eps-dep`. The constants of `lem:P08-L2` are `Ξ_ε(t)` and `lem:P08-H1`'s `C(γ,ε)`, and both
blow up as `ε ↓ 0`: `Ξ_ε(t)` converges only through the Gaussian `e^{-cε²|ℓ|²}` of
`eq:P08-P04trace`, and `C(γ,ε)` carries a factor `ε^{-1}`. **This is not an `ε`-uniformity failure
of `thm:P08-main`.** `lem:P08-L2` exists only to license exact identities — the self-adjointness
move of `prop:P08-decomp`'s Step 2 and the vanishing `eq:P08-topgone` — and neither `Ξ_ε(t)`
nor `C(γ,ε)`
occurs in `eq:P08-Csharp` or anywhere in §`sec:P08-tri`–§`sec:P08-proof`. A qualitative hypothesis
used to justify an identity may depend on `ε`; a constant in an estimate may not. The `T`-dependence
enters the same way, through `eq:P08-P04trace`'s `C_{ε,r,T}`.

All constants are bound **outside** the objects they are uniform in: each theorem's bound is a fixed
expression in `(d, σ, lam, s, t, E)` and holds for every field `A` and every `k`, `η`.

## What this module does *not* claim

Nothing here is `prop:P08-decomp`, `thm:P08-main`, or any part of the nonlinear energy estimate, and
nothing here may be cited as one. `lem:P08-L2` is a licensing lemma: it says the pairings of
`eq:P08-decomp` are pairings of `L²` functions. Items 69–71 (`prop:P08-decomp`, `eq:P08-topgone`,
`eq:P08-vaLg`) landed 2026-08-07 in `Gevrey/Nonlinear/Algebraic{,/Steps}.lean` and **do not consume
this module**: they are identities of `CylinderL2 d d` elements, whose `L²`-ness is carried by their
type, so the licensing this lemma supplies is never spent there. Nothing in this module is any part
of them.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-L2` (tex 1856–1946),
`eq:P08-Xi`, `eq:P08-crude-product`, `eq:P08-prodfourier`, `eq:P08-prodfourier2`, `eq:P08-leibniz`,
`lem:P08-vSeps-norm`, `lem:P08-Dt`, `rem:P08-eps-dep`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier FieldTrace MultiIndex
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The two weighted fields of `lem:P08-L2` -/

/-- `B·A` with `B = sobolevGevreyWeight (σ+1) lam s`: the coefficient field of `B h` when `A` is the
coefficient field of `h`. `B w_γ`'s field is this at `A = ŵ_γ`. -/
def symbolBMul (σ lam s : ℝ) (A : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun k η => ((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ) * A k η

/-- `⟨k,η⟩·B·A`: the coefficient field of `⟨∇⟩B h`, which is `lem:P08-H1`'s object and Step 2's. -/
def bracketSymbolBMul (σ lam s : ℝ) (A : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun k η => ((mixedBracket k η * sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ) * A k η

/-- **Reuse certificate.** At the velocity-moment field of a slice family, `symbolBMul` is the
`weightedVelocityField` of items 37/41 — so their conclusions are hypotheses of the theorems below
with no glue. -/
theorem symbolBMul_velocityMul (σ lam s : ℝ) (γ : Fin d → ℕ)
    (ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    symbolBMul σ lam s (fun k η => srcFourierVelocityMul γ (ψ k) η)
      = weightedVelocityField (sobolevGevreyWeight (σ + 1) lam s) γ ψ := rfl

/-- **Reuse certificate**, bracket-weighted: this is exactly item 41's conclusion object. -/
theorem bracketSymbolBMul_velocityMul (σ lam s : ℝ) (γ : Fin d → ℕ)
    (ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    bracketSymbolBMul σ lam s (fun k η => srcFourierVelocityMul γ (ψ k) η)
      = weightedVelocityField
          (fun k η => mixedBracket k η * sobolevGevreyWeight (σ + 1) lam s k η) γ ψ := rfl

theorem enorm_symbolBMul (σ lam s : ℝ) (A : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    ‖symbolBMul σ lam s A k η‖ₑ
      = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖A k η‖ₑ := by
  rw [symbolBMul, enorm_mul, enorm_ofReal_of_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _)]

theorem enorm_bracketSymbolBMul (σ lam s : ℝ)
    (A : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖bracketSymbolBMul σ lam s A k η‖ₑ
      = ENNReal.ofReal (mixedBracket k η * sobolevGevreyWeight (σ + 1) lam s k η) * ‖A k η‖ₑ := by
  rw [bracketSymbolBMul, enorm_mul,
    enorm_ofReal_of_nonneg
      (mul_nonneg (mixedBracket_nonneg _ _) (sobolevGevreyWeight_nonneg _ _ _ _ _))]

/-! ## `eq:P08-crude-product`, in the two shapes Step 3 uses -/

/-- **`eq:P08-crude-product`.** For all `(k, η, ℓ)`, with `X = (k,η)`, `Y = (k-ℓ, η-tℓ)` and
`Z = (ℓ, tℓ)`,

    B(t,X) · F ≤ 2^{(σ+1)/2} · (B(t,Z)·F) · B(t,Y).

Peetre at `p = σ+1` plus the exp-split, i.e. `LandauDamping.symbolB_prod_le_of_bare` with the two
`Z`-factors recombined into the on-line weight `B(t,Z) = ⟨Z⟩^{σ+1}e^{λ⟨Z⟩^s}`. `F ≥ 0` is a
spectator (the field modulus, in the application).

Regime: every `d`, `t`, `k`, `ℓ`, `η`; `σ ≥ 0`, `0 ≤ s ≤ 1`, `lam ≥ 0`, `F ≥ 0`. **No `ℓ ≠ 0`.** -/
theorem symbolB_crude_product_le {σ lam s : ℝ} (hσ : 0 ≤ σ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlam : 0 ≤ lam) (t : ℝ) (k ℓ : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) {F : ℝ}
    (hF : 0 ≤ F) :
    sobolevGevreyWeight (σ + 1) lam s k η * F
      ≤ 2 ^ ((σ + 1) / 2)
          * (sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * F)
          * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  have hpeetre := symbolB_prod_le_of_bare (d := d) hσ hs0 hs1 hlam k ℓ η
    (t • latticeToEuclidean ℓ)
  have hrw : (2 : ℝ) ^ ((σ + 1) / 2)
        * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ)
        * Real.exp (lam * mixedBracket ℓ (t • latticeToEuclidean (d := d) ℓ) ^ s)
        * mixedBracket ℓ (t • latticeToEuclidean (d := d) ℓ) ^ (σ + 1)
      = 2 ^ ((σ + 1) / 2)
          * sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ)
          * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
    simp only [sobolevGevreyWeight]
    ring
  rw [hrw] at hpeetre
  calc sobolevGevreyWeight (σ + 1) lam s k η * F
      ≤ (2 ^ ((σ + 1) / 2)
          * sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ)
          * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ)) * F :=
        mul_le_mul_of_nonneg_right hpeetre hF
    _ = 2 ^ ((σ + 1) / 2)
          * (sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * F)
          * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ) := by ring

/-- **`eq:P08-crude-product` with the `𝒟ₜ` factor**, which is the form `B L w_γ` needs:

    B(t,X) · (F · |η - tk|) ≤ 2^{(σ+1)/2}⟨t⟩ · (B(t,Z)·F) · (⟨Y⟩ B(t,Y)).

The extra `⟨t⟩⟨Y⟩` is `lem:P08-Dt` (`norm_sub_smul_le_jbr_mul_mixedBracket_shifted`), and it is what
moves the bound from `B w_γ` to the **bracket-weighted** `⟨∇⟩B w_γ` of `lem:P08-H1` — the reason
Step 2 is stated with one derivative on the profile.

Regime: as `symbolB_crude_product_le`. -/
theorem symbolB_crude_product_dt_le {σ lam s : ℝ} (hσ : 0 ≤ σ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlam : 0 ≤ lam) (t : ℝ) (k ℓ : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) {F : ℝ}
    (hF : 0 ≤ F) :
    sobolevGevreyWeight (σ + 1) lam s k η * (F * ‖η - t • latticeToEuclidean k‖)
      ≤ 2 ^ ((σ + 1) / 2) * jbr t
          * (sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * F)
          * (mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)
              * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ)) := by
  have hcrude := symbolB_crude_product_le (d := d) hσ hs0 hs1 hlam t k ℓ η hF
  have hdt : ‖η - t • latticeToEuclidean (d := d) k‖
      ≤ jbr t * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) :=
    norm_sub_smul_le_jbr_mul_mixedBracket_shifted t k ℓ η
  have hB0 : (0 : ℝ) ≤ sobolevGevreyWeight (σ + 1) lam s k η :=
    sobolevGevreyWeight_nonneg _ _ _ _ _
  have hcr0 : (0 : ℝ) ≤ 2 ^ ((σ + 1) / 2)
      * (sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * F)
      * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
    have h1 : (0 : ℝ) ≤ sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean (d := d) ℓ) :=
      sobolevGevreyWeight_nonneg _ _ _ _ _
    have h2 : (0 : ℝ)
        ≤ sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean (d := d) ℓ) :=
      sobolevGevreyWeight_nonneg _ _ _ _ _
    have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ ((σ + 1) / 2) := Real.rpow_nonneg (by norm_num) _
    positivity
  calc sobolevGevreyWeight (σ + 1) lam s k η * (F * ‖η - t • latticeToEuclidean (d := d) k‖)
      = sobolevGevreyWeight (σ + 1) lam s k η * F
          * ‖η - t • latticeToEuclidean (d := d) k‖ := by ring
    _ ≤ (2 ^ ((σ + 1) / 2)
          * (sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * F)
          * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ))
          * (jbr t * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)) :=
        mul_le_mul hcrude hdt (norm_nonneg _) hcr0
    _ = 2 ^ ((σ + 1) / 2) * jbr t
          * (sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * F)
          * (mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)
              * sobolevGevreyWeight (σ + 1) lam s (k - ℓ)
                  (η - t • latticeToEuclidean ℓ)) := by ring

/-! ## `B L w_γ ∈ L²` -/

/-- **`lem:P08-L2`, third object: `B L w_γ ∈ L²`.**  Given the coefficient identity of
`eq:P08-prodfourier` (`PacketCFourier.prod_deriv`, then `lem:P08-mult-diag-note` to bring `B(X)`
inside),

    (B L w_γ)^(X) = B(X) ∑'_ℓ (Ê(ℓ)·i(η−tk)) ŵ_γ(Y),   Y = (k−ℓ, η−tℓ),

the field lies in `ℓ²_k L²_η` — i.e. in `L²(𝕋^d×ℝ^d)` by `lem:P08-isometry` — with

    ‖B L w_γ‖ ≤ 2^{(σ+1)/2} ⟨t⟩ · Ξ_ε(t) · ‖⟨∇⟩ B v^γ S_ε f_ε(t)‖,

the tex's own display. **The two finiteness clauses are in the conclusion**, conjoined with the
bound; see the module docstring.

The three inputs are the tex's three steps, as hypotheses in the exact shape the cited lemmas
produce them: `hΞ` is Step 1 (`summable_symbolBOnLine_mul_norm_field`); `hA`, `hAs` are Step 2 at
the bracket-weighted field (item 41,
`exists_memLp_summable_and_mixedL2_bracket_velocityField_le`, whose object is
`bracketSymbolBMul` by `bracketSymbolBMul_velocityMul`); Step 3 is internal.

⚠️ `Ξ_ε(t)` is `ε`- and `T`-dependent and that is legitimate (`rem:P08-eps-dep`); see the module
docstring. The constant `2^{(σ+1)/2}⟨t⟩` is bound outside `A`, `k`, `η` and depends only on
`(σ, t)`.

Regime: every `d`, every `t` (no sign condition), `σ ≥ 0`, `0 ≤ s ≤ 1`, `lam ≥ 0`, every field
family `E` with `hΞ`, and every coefficient field `A` whose bracket-weighted form lies in the space.
`|γ| ≤ m` does not appear: it is used only to *obtain* `hA`, `hAs` from item 41. -/
theorem BLw_memL2 {σ lam s : ℝ} (hσ : 0 ≤ σ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : 0 ≤ lam)
    (t : ℝ) (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
    (hΞ : Summable fun ℓ : Fin d → ℤ =>
      sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * ‖E ℓ‖)
    (A Φ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hA : ∀ k, MemLp (bracketSymbolBMul σ lam s A k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hAs : Summable fun k : Fin d → ℤ => fiberL2 (bracketSymbolBMul σ lam s A) k ^ 2)
    (hΦm : ∀ k, AEStronglyMeasurable (Φ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hΦ : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)), Φ k η
      = ((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)
          * ∑' ℓ : Fin d → ℤ, (∑ j, E ℓ j * dtSymbol t k η j)
              * A (k - ℓ) (η - t • latticeToEuclidean ℓ)) :
    (∀ k, MemLp (Φ k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k : Fin d → ℤ => fiberL2 Φ k ^ 2)
      ∧ mixedL2 Φ ≤ 2 ^ ((σ + 1) / 2) * jbr t
          * (∑' ℓ : Fin d → ℤ,
              sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * ‖E ℓ‖)
          * mixedL2 (bracketSymbolBMul σ lam s A) := by
  set H : (Fin d → ℤ) → ℝ := fun ℓ => 2 ^ ((σ + 1) / 2) * jbr t
    * (sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * ‖E ℓ‖) with hHdef
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((σ + 1) / 2) := Real.rpow_nonneg (by norm_num) _
  have hH0 : ∀ ℓ, 0 ≤ H ℓ := by
    intro ℓ
    rw [hHdef]
    have h1 : (0 : ℝ) ≤ sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean (d := d) ℓ) :=
      sobolevGevreyWeight_nonneg _ _ _ _ _
    have h3 : (0 : ℝ) < jbr t := jbr_pos t
    positivity
  have hHs : Summable H := by
    rw [hHdef]
    exact hΞ.mul_left _
  have hHtsum : (∑' ℓ : Fin d → ℤ, H ℓ) = 2 ^ ((σ + 1) / 2) * jbr t
      * ∑' ℓ : Fin d → ℤ,
          sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * ‖E ℓ‖ := by
    rw [hHdef]
    exact tsum_mul_left
  -- the pointwise majorant
  have hmaj : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)), ‖Φ k η‖ₑ
      ≤ ∑' ℓ : Fin d → ℤ, ENNReal.ofReal (H ℓ)
          * ‖bracketSymbolBMul σ lam s A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
    intro k η
    have hterm : ∀ ℓ : Fin d → ℤ,
        ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖(∑ j, E ℓ j * dtSymbol t k η j)
                * A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ
          ≤ ENNReal.ofReal (H ℓ)
              * ‖bracketSymbolBMul σ lam s A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
      intro ℓ
      have hreal : sobolevGevreyWeight (σ + 1) lam s k η
            * (‖E ℓ‖ * ‖η - t • latticeToEuclidean k‖)
          ≤ H ℓ * (mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)
              * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ)) := by
        rw [hHdef]
        exact symbolB_crude_product_dt_le (d := d) hσ hs0 hs1 hlam t k ℓ η (norm_nonneg _)
      calc ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖(∑ j, E ℓ j * dtSymbol t k η j)
                  * A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ
          = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖∑ j, E ℓ j * dtSymbol t k η j‖ₑ
              * ‖A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
            rw [enorm_mul, mul_assoc]
        _ ≤ ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * (‖E ℓ‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
              * ‖A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
            gcongr
            exact enorm_field_dot_dtSymbol_le t (E ℓ) k η
        _ = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η
                * (‖E ℓ‖ * ‖η - t • latticeToEuclidean k‖))
              * ‖A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
            rw [← ofReal_norm_eq_enorm (E ℓ), ← ofReal_norm_eq_enorm
              (η - t • latticeToEuclidean (d := d) k), ← ENNReal.ofReal_mul (norm_nonneg _),
              ← ENNReal.ofReal_mul (sobolevGevreyWeight_nonneg _ _ _ _ _)]
        _ ≤ ENNReal.ofReal (H ℓ * (mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)
                * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ)))
              * ‖A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl
        _ = ENNReal.ofReal (H ℓ)
              * ‖bracketSymbolBMul σ lam s A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
            rw [enorm_bracketSymbolBMul, ENNReal.ofReal_mul (hH0 ℓ), mul_assoc]
    calc ‖Φ k η‖ₑ
        = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖∑' ℓ : Fin d → ℤ, (∑ j, E ℓ j * dtSymbol t k η j)
                * A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
          rw [hΦ k η, enorm_mul,
            enorm_ofReal_of_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _)]
      _ ≤ ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ∑' ℓ : Fin d → ℤ, ‖(∑ j, E ℓ j * dtSymbol t k η j)
                * A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
          gcongr
          exact enorm_tsum_le_tsum_enorm
      _ = ∑' ℓ : Fin d → ℤ, ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖(∑ j, E ℓ j * dtSymbol t k η j)
                * A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' ℓ : Fin d → ℤ, ENNReal.ofReal (H ℓ)
            * ‖bracketSymbolBMul σ lam s A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ :=
          ENNReal.tsum_le_tsum hterm
  obtain ⟨h1, h2', h3⟩ := memLp_summable_and_mixedL2_le_of_enorm_le_shearConv t H hH0 hHs
    (bracketSymbolBMul σ lam s A) Φ hA hAs hΦm hmaj
  exact ⟨h1, h2', by rwa [hHtsum] at h3⟩

/-! ## `B(𝓕_{ε,j} w_γ) ∈ L²` -/

/-- **`lem:P08-L2`, fourth object: `B(𝓕_{ε,j} w_γ) ∈ L²`.** Given the coefficient identity of
`eq:P08-prodfourier2` (`PacketCFourier.prod_plain`, then `lem:P08-mult-diag-note`),

    (B 𝓕_{ε,j} w_γ)^(X) = B(X) ∑'_ℓ Ê_j(ℓ) ŵ_γ(Y),

the field lies in `ℓ²_k L²_η` with

    ‖B(𝓕_{ε,j} w_γ)‖ ≤ 2^{(σ+1)/2} Ξ_ε(t) ‖B w_γ‖,

the tex's own display. **There is no factor `⟨t⟩⟨Y⟩` here** — the tex records exactly that ("there
is then no factor `|η−tk|`, hence no factor `⟨t⟩⟨Y⟩`") — so the right-hand side carries the *plain*
`B w_γ` rather than `lem:P08-H1`'s bracket-weighted field. Both finiteness clauses are in the
conclusion.

`‖Ê_j(ℓ)‖ ≤ ‖Ê(ℓ)‖` is the one extra step: the component of a Euclidean vector is bounded by its
norm, which is why the same `Ξ_ε(t)` serves for every component `j`.

Regime: every `d`, `t`, `j`, `σ ≥ 0`, `0 ≤ s ≤ 1`, `lam ≥ 0`; `A` with `symbolBMul σ lam s A` in the
space. -/
theorem B_field_mul_memL2 {σ lam s : ℝ} (hσ : 0 ≤ σ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : 0 ≤ lam)
    (t : ℝ) (j : Fin d) (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
    (hΞ : Summable fun ℓ : Fin d → ℤ =>
      sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * ‖E ℓ‖)
    (A Φ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hA : ∀ k, MemLp (symbolBMul σ lam s A k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hAs : Summable fun k : Fin d → ℤ => fiberL2 (symbolBMul σ lam s A) k ^ 2)
    (hΦm : ∀ k, AEStronglyMeasurable (Φ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hΦ : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)), Φ k η
      = ((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)
          * ∑' ℓ : Fin d → ℤ, E ℓ j * A (k - ℓ) (η - t • latticeToEuclidean ℓ)) :
    (∀ k, MemLp (Φ k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k : Fin d → ℤ => fiberL2 Φ k ^ 2)
      ∧ mixedL2 Φ ≤ 2 ^ ((σ + 1) / 2)
          * (∑' ℓ : Fin d → ℤ,
              sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * ‖E ℓ‖)
          * mixedL2 (symbolBMul σ lam s A) := by
  set H : (Fin d → ℤ) → ℝ := fun ℓ => 2 ^ ((σ + 1) / 2)
    * (sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * ‖E ℓ‖) with hHdef
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((σ + 1) / 2) := Real.rpow_nonneg (by norm_num) _
  have hH0 : ∀ ℓ, 0 ≤ H ℓ := by
    intro ℓ
    rw [hHdef]
    have h1 : (0 : ℝ) ≤ sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean (d := d) ℓ) :=
      sobolevGevreyWeight_nonneg _ _ _ _ _
    positivity
  have hHs : Summable H := by
    rw [hHdef]
    exact hΞ.mul_left _
  have hHtsum : (∑' ℓ : Fin d → ℤ, H ℓ) = 2 ^ ((σ + 1) / 2)
      * ∑' ℓ : Fin d → ℤ,
          sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * ‖E ℓ‖ := by
    rw [hHdef]
    exact tsum_mul_left
  have hmaj : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)), ‖Φ k η‖ₑ
      ≤ ∑' ℓ : Fin d → ℤ, ENNReal.ofReal (H ℓ)
          * ‖symbolBMul σ lam s A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
    intro k η
    have hterm : ∀ ℓ : Fin d → ℤ,
        ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖E ℓ j * A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ
          ≤ ENNReal.ofReal (H ℓ)
              * ‖symbolBMul σ lam s A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
      intro ℓ
      have hcoord : ‖E ℓ j‖ₑ ≤ ‖E ℓ‖ₑ := PiLp.enorm_apply_le (E ℓ) j
      have hreal : sobolevGevreyWeight (σ + 1) lam s k η * ‖E ℓ‖
          ≤ H ℓ * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
        rw [hHdef]
        exact symbolB_crude_product_le (d := d) hσ hs0 hs1 hlam t k ℓ η (norm_nonneg _)
      calc ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖E ℓ j * A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ
          = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖E ℓ j‖ₑ
              * ‖A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
            rw [enorm_mul, mul_assoc]
        _ ≤ ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖E ℓ‖ₑ
              * ‖A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ :=
            mul_le_mul' (mul_le_mul' le_rfl hcoord) le_rfl
        _ = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η * ‖E ℓ‖)
              * ‖A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
            rw [← ofReal_norm_eq_enorm (E ℓ),
              ← ENNReal.ofReal_mul (sobolevGevreyWeight_nonneg _ _ _ _ _)]
        _ ≤ ENNReal.ofReal (H ℓ
                * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ))
              * ‖A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl
        _ = ENNReal.ofReal (H ℓ)
              * ‖symbolBMul σ lam s A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
            rw [enorm_symbolBMul, ENNReal.ofReal_mul (hH0 ℓ), mul_assoc]
    calc ‖Φ k η‖ₑ
        = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖∑' ℓ : Fin d → ℤ, E ℓ j * A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
          rw [hΦ k η, enorm_mul,
            enorm_ofReal_of_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _)]
      _ ≤ ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ∑' ℓ : Fin d → ℤ, ‖E ℓ j * A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := by
          gcongr
          exact enorm_tsum_le_tsum_enorm
      _ = ∑' ℓ : Fin d → ℤ, ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖E ℓ j * A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' ℓ : Fin d → ℤ, ENNReal.ofReal (H ℓ)
            * ‖symbolBMul σ lam s A (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ :=
          ENNReal.tsum_le_tsum hterm
  obtain ⟨h1, h2', h3⟩ := memLp_summable_and_mixedL2_le_of_enorm_le_shearConv t H hH0 hHs
    (symbolBMul σ lam s A) Φ hA hAs hΦm hmaj
  exact ⟨h1, h2', by rwa [hHtsum] at h3⟩

/-! ## `B(v^γ Lg) ∈ L²` -/

/-- **`lem:P08-L2`, second object: `B(v^γ Lg) ∈ L²`.** The tex: "By `lem:P08-leibniz` and the
triangle inequality, `B(v^γ Lg)` is a finite combination of these two types, hence in `L²`."

`eq:P08-leibniz` (item 67, `velocityMul_transport_leibniz`) is
`v^γ(Lg) = L(v^γ g) − ∑_j γ_j 𝓕_{ε,j} v^{γ−e_j} g`, so at `g = S_ε f_ε` — where `v^γ g = w_γ` —
multiplying by `B` gives

    B(v^γ Lg) = B L w_γ − ∑_j γ_j B(𝓕_{ε,j} w_{γ−e_j}),

**exactly `d` terms, all at one order below `|γ|`** (`rem:P08-moment-drop`, correction C8). This
lemma is that decomposition plus the triangle inequality on the mixed norm: `Φ₀` is supplied by
`BLw_memL2` and `Φ₁ j` by `B_field_mul_memL2` at the multi-index `γ − e_j`, and the two finiteness
clauses of each are what make the sum's clauses derivable at all.

The coefficient-side decomposition is carried as the hypothesis `hΦ` rather than re-derived: item 67
proves it on the phase-space carrier `Geometry.X d × Geometry.X d`, and the transfer to mixed
coefficients is `PacketCFourier`'s business, not this lemma's.

Regime: every `d`, every `γ`, every family of fields with the two clauses. No parameter hypothesis
at all — this step is linear algebra plus `Base/MixedL2Sum.lean`'s triangle inequality. -/
theorem B_velocityMul_Lg_memL2 (γ : Fin d → ℕ)
    (Φ Φ₀ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (Φ₁ : Fin d → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hΦ₀ : ∀ k, MemLp (Φ₀ k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hΦ₀s : Summable fun k : Fin d → ℤ => fiberL2 Φ₀ k ^ 2)
    (hΦ₁ : ∀ (j : Fin d) (k : Fin d → ℤ),
      MemLp (Φ₁ j k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hΦ₁s : ∀ j : Fin d, Summable fun k : Fin d → ℤ => fiberL2 (Φ₁ j) k ^ 2)
    (hΦ : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      Φ k η = Φ₀ k η - ∑ j : Fin d, (γ j : ℂ) * Φ₁ j k η) :
    (∀ k, MemLp (Φ k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k : Fin d → ℤ => fiberL2 Φ k ^ 2)
      ∧ mixedL2 Φ ≤ mixedL2 Φ₀ + ∑ j : Fin d, (γ j : ℝ) * mixedL2 (Φ₁ j) := by
  classical
  -- the `d` velocity-moment drops, as a single `Finset (Fin d)`-indexed sum
  set G : Fin d → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun j k η => (-(γ j : ℂ)) * Φ₁ j k η with hGdef
  have hGnorm : ∀ j : Fin d, ‖(-(γ j : ℂ))‖ = (γ j : ℝ) := by
    intro j
    rw [norm_neg, Complex.norm_natCast]
  have hGmem : ∀ j ∈ (Finset.univ : Finset (Fin d)), ∀ k,
      MemLp (G j k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro j _ k
    exact (hΦ₁ j k).const_mul (-(γ j : ℂ))
  have hGsum : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      Summable fun k : Fin d → ℤ => fiberL2 (G j) k ^ 2 := by
    intro j _
    refine ((hΦ₁s j).mul_left ((γ j : ℝ) ^ 2)).congr fun k => ?_
    rw [hGdef, fiberL2_const_mul, hGnorm j, mul_pow]
  have hGmixed : ∀ j : Fin d, mixedL2 (G j) = (γ j : ℝ) * mixedL2 (Φ₁ j) := by
    intro j
    rw [hGdef, mixedL2_const_mul, hGnorm j]
  obtain ⟨hSmem, hSsum, hStri⟩ :=
    memLp_summable_and_mixedL2_sum_le (Finset.univ : Finset (Fin d)) G hGmem hGsum
  -- `eq:P08-leibniz` rearranged as `Φ₀ + ∑_j (−γ_j)Φ₁ j`
  have hexp : (fun (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) =>
      Φ₀ k η + ∑ j ∈ (Finset.univ : Finset (Fin d)), G j k η) = Φ := by
    funext k η
    have hneg : (∑ j ∈ (Finset.univ : Finset (Fin d)), G j k η)
        = -∑ j : Fin d, (γ j : ℂ) * Φ₁ j k η := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hGdef]; ring
    rw [hΦ k η, hneg, ← sub_eq_add_neg]
  obtain ⟨hAmem, hAsum, hAtri⟩ := memLp_summable_and_mixedL2_add_le Φ₀
    (fun k η => ∑ j ∈ (Finset.univ : Finset (Fin d)), G j k η) hΦ₀ hSmem hΦ₀s hSsum
  have hstep : mixedL2 (fun (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) =>
      ∑ j ∈ (Finset.univ : Finset (Fin d)), G j k η)
      ≤ ∑ j : Fin d, (γ j : ℝ) * mixedL2 (Φ₁ j) := by
    refine hStri.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => hGmixed j
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [← hexp]
    exact hAmem k
  · rw [← hexp]
    exact hAsum
  · rw [← hexp]
    exact hAtri.trans (add_le_add le_rfl hstep)

/-! ## `B v^γ S_ε(Lg) ∈ L²` -/

/-- **`lem:P08-L2`, first object: `B v^γ S_ε(Lg) ∈ L²`.** The tex: "by `lem:P08-vSeps` (with
`h = Lg`), `B v^γ S_ε(Lg)` is a finite combination of `T_{∂^β_η σ_ε} B(v^{γ−β} Lg)`, and each
`T_{∂^β_η σ_ε}` is bounded on `L²` with norm `≤ Σ^{(|β|)}` (`lem:P08-sigma-deriv`); so it too is in
`L²`."

That *is* `lem:P08-vSeps-norm` (item 37,
`memLp_summable_and_mixedL2_velocityField_sepsSymbol_le`) applied at the profile `Lg` and at the
plain weight `M = 1`; this declaration is that instance, with the `M`-slot discharged so a consumer
does not have to. **No new mathematics is claimed here**: the content is item 37's, and the input
`hmem`/`hsumf` — that `B v^β Lg` lies in `ℓ²_k L²_η` at every `|β| ≤ m` — is what
`B_velocityMul_Lg_memL2` supplies, one `β` at a time. Recording it as a separate declaration is what
makes all **four** objects of `lem:P08-L2` visible in the fidelity record.

`φ` is the velocity-slice family of `Lg` and `ψ` that of `S_ε(Lg)`, linked by `hSeps`
(`srcFourier (ψ k) = σ_ε(k,·)·srcFourier (φ k)`, i.e. `def:P08-Seps` on the coefficient side).

⚠️ `Γ_m` is **`ε`-free** (`sum_multiChoose_mul_SigmaConst_le_GammaConst`), so this object's constant
is the one constant of `lem:P08-L2` that does *not* degenerate as `ε ↓ 0` — the `ε`-dependence sits
in `hmem`/`hsumf`, which come from `Ξ_ε(t)`. `0 < ε` is still needed, by
`eq:P08-sigma-deriv`.

Regime: every `d`, `m`, `ε > 0`, `γ` with `|γ| ≤ m`, every real `σ`, `lam`, `s`, and every
profile pair satisfying `ass:P08-S`'s integrability and the `S_ε` link. -/
theorem B_velocityMul_Seps_Lg_memL2 {m : ℕ} {ε : ℝ} (hε : 0 < ε) (γ : Fin d → ℕ)
    (hγ : (∑ j, γ j) ≤ m) (σ lam s : ℝ)
    (φ ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖φ k v‖))
    (hφm : ∀ k, AEStronglyMeasurable (φ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hψ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖ψ k v‖))
    (hψm : ∀ k, AEStronglyMeasurable (ψ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : ∀ (k : Fin d → ℤ) (ζ : EuclideanSpace ℝ (Fin d)),
      Background.srcFourier (ψ k) ζ
        = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (φ k) ζ)
    (hmem : ∀ β ∈ multiIndexLeDeg d m, ∀ k,
      MemLp (symbolBMul σ lam s (fun k η => srcFourierVelocityMul β (φ k) η) k) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumf : ∀ β ∈ multiIndexLeDeg d m, Summable fun k : Fin d → ℤ =>
      fiberL2 (symbolBMul σ lam s (fun k η => srcFourierVelocityMul β (φ k) η)) k ^ 2) :
    (∀ k, MemLp (symbolBMul σ lam s (fun k η => srcFourierVelocityMul γ (ψ k) η) k) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k : Fin d → ℤ =>
          fiberL2 (symbolBMul σ lam s (fun k η => srcFourierVelocityMul γ (ψ k) η)) k ^ 2)
      ∧ mixedL2 (symbolBMul σ lam s (fun k η => srcFourierVelocityMul γ (ψ k) η))
        ≤ GammaConst d m * sumMixedL2 m
            (fun β => symbolBMul σ lam s (fun k η => srcFourierVelocityMul β (φ k) η)) := by
  have hone : (fun (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) =>
      (1 : ℝ) * sobolevGevreyWeight (σ + 1) lam s k η)
      = sobolevGevreyWeight (σ + 1) lam s := by
    funext k η
    rw [one_mul]
  have hbase := memLp_summable_and_mixedL2_velocityField_sepsSymbol_le (d := d) (m := m) hε γ hγ
    (fun _ _ => (1 : ℝ)) σ lam s φ ψ hφ hφm hψ hψm hSeps
    (by simpa only [hone, symbolBMul_velocityMul] using hmem)
    (by simpa only [hone, symbolBMul_velocityMul] using hsumf)
  simpa only [hone, symbolBMul_velocityMul] using hbase

end

end LandauDamping.Nonlinear
