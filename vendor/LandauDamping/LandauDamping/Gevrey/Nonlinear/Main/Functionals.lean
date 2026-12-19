import Mathlib
import LandauDamping.Gevrey.Nonlinear.Constants
import LandauDamping.Gevrey.Nonlinear.Decomposition.Extensionality
import LandauDamping.Gevrey.Nonlinear.VelocityNorm

/-!
# P08 slice 11a — the two functionals of `thm:P08-main`, and the four bridges it needs

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `sec:P08-main`.  This is the definitions
layer of §8.5: `eq:P08-Efunctional`, `eq:P08-Dfunctional` and `eq:P08-D1`, plus the small facts that
make items 66 and 37 talk about the *same* number.

## `𝖤(t)`, `𝖣₁(t)`, `𝖣(t)` and `∑‖F_β‖²` are one functional at two families

`sumMixedL2` and `sumMixedL2Sq` (`Gevrey/Nonlinear/VelocityWeight.lean`) are the linear and squared
sums over `{β : |β| ≤ m}`.  The source's four symbols are those two functionals applied to the two
families named here:

| source | here | family |
|---|---|---|
| `𝖤(t)` (`eq:P08-Efunctional`) | `Efun` | `energyFamily` |
| `∑_{|β| ≤ m}‖F_β‖²` (Step 5's first factor) | `Fsq` | `energyFamily` |
| `𝖣₁(t)` (`eq:P08-D1`'s left side) | `Dfun1` | `dissipFamily` |
| `𝖣(t)` (`eq:P08-Dfunctional`) | `Dfun` | `dissipFamily` |

So `Efun_sq_le` and `Dfun1_sq_le` are **one** Cauchy–Schwarz (`sumMixedL2_sq_le`) at two families;
the source states them as two displays and the repository records that they are the same
inequality, rather than duplicating it.

## `𝖣(t)` is real-valued, and the finiteness travels in conclusion position

`eq:P08-Dfunctional` is `[0,∞]`-valued and `rem:P08-R-is-rhs` lets `eq:P08-main` hold vacuously at
`𝖣(t) = +∞`.  `sumMixedL2Sq` is the **real** functional and returns `0` on a divergent branch, so
the carrier had to be decided before `thm:P08-main` was stated (register entry
`MATH-P08-sumMixedL2Sq-real`).  The decision is forced upstream rather than chosen:
`abs_inner_commutator_le` already demands `MemLp` per fibre and `Summable` of the fibre norms
squared, which item 74 can obtain only from the corresponding data at `f`.  Those hypotheses are
carried by `Nonlinear.MainData` and re-exported as `≠ ⊤` conjuncts of `thm:P08-main`'s conclusion.

## The two bridges nobody had costed

`weightMul_srcCoeffIntegral_eq_energyFamily` and its `⟨∇⟩^{s/2}` twin are what make item 66's
right-hand side — `mixedL2 (weightMul B (srcCoeffIntegral d d w_β))` — and item 37's right-hand
side — `mixedL2 (weightedVelocityField (M·B) β (fiberCoeff f))` — the same real number.  They rest
on `srcCoeffIntegral_velocityMul` (`Gevrey/Nonlinear/Decomposition/Extensionality.lean`), which
commutes `v^β` past `fiberCoeff` from the naming equation alone.  **The docstring of
`Gevrey/Nonlinear/VelocityWeight.lean` still describes that commutation as the seam this module
lacks; it is supplied, and this is where it is spent.**

`sobolevGevreyWeight_half_split` is the second: item 66's dissipation weight is
`B(σ+1+s/2)` while item 37's `M`-slot is a factor multiplying `B(σ+1)`, and the two meet at
`M = ⟨k,η⟩^{s/2}`.

## Regime

Everything in this file is an identity or a `Finset` comparison, valid at **every** `d`, `m`, every
real `σ`, `lam`, `s`, every `t`, and every `f`.  No positivity, no smallness and no parameter
bundle: the only inequalities are `Finset.single_le_sum` on nonnegative terms, the Cauchy–Schwarz
of `eq:P08-D1`, and the defining maximum of `eq:P08-Omega`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-Efunctional`,
`eq:P08-Dfunctional`, `eq:P08-D1`, `eq:P08-Omega`, and the `|Ê_j(ℓ)| ≤ |Ê(ℓ)|` step inside
`lem:P08-V`'s proof.
-/

namespace LandauDamping.Nonlinear

open CylinderFourier CoordSobolev FieldTrace MeasureTheory MultiIndex GaussianSymbol

variable {d : ℕ}

/-! ## Item 72.0 — the two families of `eq:P08-Efunctional` and `eq:P08-Dfunctional` -/

/-- **The `𝖤`-family of `eq:P08-Efunctional`.**  `β ↦ B·\widehat{v^β f}` with
`B = sobolevGevreyWeight (σ+1) lam s`, spelled through item 37's `M`-slot at `M = 1` so that
`lem:P08-vSeps-norm` applies to it with no glue.

The `1 *` is deliberate and is **not** cosmetic: item 37
(`memLp_summable_and_mixedL2_velocityField_sepsSymbol_le`)
is stated at the weight `fun k η => M k η * sobolevGevreyWeight (σ+1) lam s k η`, and writing the
family in that shape is what lets it be used at `M = fun _ _ => 1` by `exact` rather than by a
rewrite.  `weightMul_srcCoeffIntegral_eq_energyFamily` discharges the `one_mul`. -/
noncomputable def energyFamily (σ lam s : ℝ) (f : CylinderL2 d d) :
    (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun β => weightedVelocityField
    (fun k η => (1 : ℝ) * sobolevGevreyWeight (σ + 1) lam s k η) β (fiberCoeff f)

/-- **The `𝖣`-family of `eq:P08-Dfunctional`.**  `β ↦ ⟨k,η⟩^{s/2}·B·\widehat{v^β f}`, i.e. the
same family at item 37's `M`-slot `M = ⟨k,η⟩^{s/2}`.

`sobolevGevreyWeight_half_split` says this is `sobolevGevreyWeight (σ+1+s/2) lam s` times the
transform, which is the weight `cor:P08-maincomm` produces. -/
noncomputable def dissipFamily (σ lam s : ℝ) (f : CylinderL2 d d) :
    (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun β => weightedVelocityField
    (fun k η => mixedBracket k η ^ (s / 2) * sobolevGevreyWeight (σ + 1) lam s k η) β
    (fiberCoeff f)

/-! ## Item 72.0b — the four functionals -/

/-- **`eq:P08-Efunctional`.**  `𝖤(t) = ∑_{|β| ≤ m}‖B v^β f_ε(t)‖_{ℓ²_k L²_η}`. -/
noncomputable def Efun (m : ℕ) (σ lam s : ℝ) (f : CylinderL2 d d) : ℝ :=
  sumMixedL2 m (energyFamily σ lam s f)

/-- **`eq:P08-D1`'s left-hand side.**  `𝖣₁(t) = ∑_{|β| ≤ m}‖⟨∇⟩^{s/2}B v^β f_ε(t)‖_{ℓ²_k L²_η}`. -/
noncomputable def Dfun1 (m : ℕ) (σ lam s : ℝ) (f : CylinderL2 d d) : ℝ :=
  sumMixedL2 m (dissipFamily σ lam s f)

/-- **`eq:P08-Dfunctional`.**  `𝖣(t) = ∑_{|β| ≤ m}‖⟨∇⟩^{s/2}B v^β f_ε(t)‖²_{ℓ²_k L²_η}`, the
*squared* sum — the second term of `eq:P08-main`'s right-hand side.

Real-valued; see the module docstring for why the `[0,∞]` reading is not taken and where the
finiteness lives instead. -/
noncomputable def Dfun (m : ℕ) (σ lam s : ℝ) (f : CylinderL2 d d) : ℝ :=
  sumMixedL2Sq m (dissipFamily σ lam s f)

/-- **`∑_{|β| ≤ m}‖F_β‖²`, the first factor of `eq:P08-main`'s first term.**  The same functional as
`Dfun`, at the `𝖤`-family instead of the `𝖣`-family. -/
noncomputable def Fsq (m : ℕ) (σ lam s : ℝ) (f : CylinderL2 d d) : ℝ :=
  sumMixedL2Sq m (energyFamily σ lam s f)

theorem Efun_nonneg (m : ℕ) (σ lam s : ℝ) (f : CylinderL2 d d) : 0 ≤ Efun m σ lam s f :=
  sumMixedL2_nonneg m _

theorem Dfun1_nonneg (m : ℕ) (σ lam s : ℝ) (f : CylinderL2 d d) : 0 ≤ Dfun1 m σ lam s f :=
  sumMixedL2_nonneg m _

theorem Dfun_nonneg (m : ℕ) (σ lam s : ℝ) (f : CylinderL2 d d) : 0 ≤ Dfun m σ lam s f :=
  sumMixedL2Sq_nonneg m _

theorem Fsq_nonneg (m : ℕ) (σ lam s : ℝ) (f : CylinderL2 d d) : 0 ≤ Fsq m σ lam s f :=
  sumMixedL2Sq_nonneg m _

/-! ## Item 72.1 — the `⟨∇⟩^{s/2}` half-split of the Gevrey weight -/

/-- **The dissipation weight of `cor:P08-maincomm` is item 37's `M`-slot at `M = ⟨k,η⟩^{s/2}.**

    B(σ+1+s/2) = ⟨k,η⟩^{s/2} · B(σ+1) .

Both sides are `⟨k,η⟩^a e^{λ⟨k,η⟩^s}` with the exponents adding; the Gevrey factor is untouched.
Regime: every `d`, every `(σ, lam, s)`, every `(k, η)` — `mixedBracket` is strictly positive, so
`Real.rpow_add` applies with no side condition. -/
theorem sobolevGevreyWeight_half_split (σ lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (σ + 1 + s / 2) lam s k η
      = mixedBracket k η ^ (s / 2) * sobolevGevreyWeight (σ + 1) lam s k η := by
  rw [sobolevGevreyWeight, sobolevGevreyWeight, ← mul_assoc,
    ← Real.rpow_add (mixedBracket_pos k η)]
  ring_nf

/-! ## Item 72.2 — item 66's carrier and item 37's carrier are the same field -/

/-- **The bridge between `cor:P08-maincomm`'s right-hand side and `lem:P08-vSeps-norm`'s.**

If `wβ` is an `L²` realization of `v^β f` — the naming equation `hw`, exactly as
`prop:P08-decomp` supplies it — then

    B · \widehat{wβ}  =  energyFamily σ lam s f β .

The left side is what item 66 bounds, the right side is what item 37 bounds; without this identity
`thm:P08-main` does not typecheck, and the failure surfaces only at the last step.

Proof: `srcCoeffIntegral_velocityMul` moves `v^β` past `fiberCoeff` using `hw` alone, then
`one_mul`.  Regime: every `d`, `β`, `(σ, lam, s)`, every pair `(f, wβ)` satisfying `hw`; no
integrability and no measurability. -/
theorem weightMul_srcCoeffIntegral_eq_energyFamily (σ lam s : ℝ) (β : Fin d → ℕ)
    (f wβ : CylinderL2 d d)
    (hw : (wβ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial β p.2 * (f : Cylinder d d → ℂ) p) :
    weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d wβ)
      = energyFamily σ lam s f β := by
  funext k η
  rw [energyFamily, weightedVelocityField_apply, weightMul_apply,
    srcCoeffIntegral_velocityMul β f wβ hw k, one_mul]

/-- **The `⟨∇⟩^{s/2}` twin of `weightMul_srcCoeffIntegral_eq_energyFamily`.**

    B(σ+1+s/2) · \widehat{wβ}  =  dissipFamily σ lam s f β ,

i.e. item 66's dissipation carrier is item 37's at `M = ⟨k,η⟩^{s/2}`.  Same regime; the extra step
is `sobolevGevreyWeight_half_split`. -/
theorem weightMul_srcCoeffIntegral_eq_dissipFamily (σ lam s : ℝ) (β : Fin d → ℕ)
    (f wβ : CylinderL2 d d)
    (hw : (wβ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial β p.2 * (f : Cylinder d d → ℂ) p) :
    weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s) (srcCoeffIntegral d d wβ)
      = dissipFamily σ lam s f β := by
  funext k η
  rw [dissipFamily, weightedVelocityField_apply, weightMul_apply,
    srcCoeffIntegral_velocityMul β f wβ hw k, sobolevGevreyWeight_half_split]

/-! ## Item 72.2b — `lem:P08-vSeps-norm` in the carrier `cor:P08-maincomm` uses -/

/-- **`lem:P08-vSeps-norm` at the packet's own carrier.**  For `|γ| ≤ m` and `w_γ` an `L²`
realization of `v^γ g` with `g = S_ε f` on the coefficient side,

    ||B . widehat{w_γ}||  ≤  Γ_m · 𝖤(t) ,

together with the two finiteness clauses `cor:P08-maincomm` and `lem:P08-V` need at the same
carrier.  This is `memLp_summable_and_mixedL2_velocityField_sepsSymbol_le` (item 37) at `M = 1`,
composed with `weightMul_srcCoeffIntegral_eq_energyFamily`; it exists so that items 72 and 73 spend
item 37 once each per multi-index instead of re-deriving the composition at every summand.

Regime: every `d`, `m`, `γ` with `|γ| ≤ m`, every `ε > 0`, every real `(σ, lam, s)`.  The
hypotheses are `ass:P08-R`(Rb)'s velocity-moment integrability at both profiles, `def:P08-Seps`'s
coefficient relation, and the `𝖤`-family's own finiteness — none of them stronger than the
source's. -/
theorem memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun
    {m : ℕ} {ε : ℝ} (hε : 0 < ε) (γ : Fin d → ℕ) (hγ : (∑ j, γ j) ≤ m) (σ lam s : ℝ)
    (f g wγ : CylinderL2 d d)
    (hφ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff f k v‖))
    (hφm : ∀ k, AEStronglyMeasurable (fiberCoeff f k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hψ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff g k v‖))
    (hψm : ∀ k, AEStronglyMeasurable (fiberCoeff g k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : ∀ (k : Fin d → ℤ) (ζ : EuclideanSpace ℝ (Fin d)),
      Background.srcFourier (fiberCoeff g k) ζ
        = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (fiberCoeff f k) ζ)
    (hmem : ∀ β ∈ multiIndexLeDeg d m, ∀ k, MemLp (energyFamily σ lam s f β k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumf : ∀ β ∈ multiIndexLeDeg d m, Summable fun k =>
      fiberL2 (energyFamily σ lam s f β) k ^ 2)
    (hw : (wγ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial γ p.2 * (g : Cylinder d d → ℂ) p) :
    (∀ k, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
        (srcCoeffIntegral d d wγ) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k => fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
          (srcCoeffIntegral d d wγ)) k ^ 2)
      ∧ mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d wγ))
        ≤ GammaConst d m * Efun m σ lam s f := by
  rw [weightMul_srcCoeffIntegral_eq_energyFamily σ lam s γ g wγ hw]
  exact memLp_summable_and_mixedL2_velocityField_sepsSymbol_le hε γ hγ (fun _ _ => (1 : ℝ))
    σ lam s (fiberCoeff f) (fiberCoeff g) hφ hφm hψ hψm hSeps hmem hsumf

/-- The `⟨∇⟩^{s/2}` twin of `memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun`:

    ||B(σ+1+s/2) . widehat{w_γ}||  ≤  Γ_m · 𝖣₁(t) ,

item 37 at `M = ⟨k,η⟩^{s/2}` through `weightMul_srcCoeffIntegral_eq_dissipFamily`.  Same regime;
`Γ_m` is the same `ε`-free constant, because `eq:P08-sigma-deriv` does not see `ε`. -/
theorem memLp_summable_and_mixedL2_weightMul_le_GammaConst_Dfun1
    {m : ℕ} {ε : ℝ} (hε : 0 < ε) (γ : Fin d → ℕ) (hγ : (∑ j, γ j) ≤ m) (σ lam s : ℝ)
    (f g wγ : CylinderL2 d d)
    (hφ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff f k v‖))
    (hφm : ∀ k, AEStronglyMeasurable (fiberCoeff f k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hψ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff g k v‖))
    (hψm : ∀ k, AEStronglyMeasurable (fiberCoeff g k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : ∀ (k : Fin d → ℤ) (ζ : EuclideanSpace ℝ (Fin d)),
      Background.srcFourier (fiberCoeff g k) ζ
        = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (fiberCoeff f k) ζ)
    (hmem : ∀ β ∈ multiIndexLeDeg d m, ∀ k, MemLp (dissipFamily σ lam s f β k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumf : ∀ β ∈ multiIndexLeDeg d m, Summable fun k =>
      fiberL2 (dissipFamily σ lam s f β) k ^ 2)
    (hw : (wγ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial γ p.2 * (g : Cylinder d d → ℂ) p) :
    (∀ k, MemLp (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
        (srcCoeffIntegral d d wγ) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k => fiberL2 (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
          (srcCoeffIntegral d d wγ)) k ^ 2)
      ∧ mixedL2 (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
          (srcCoeffIntegral d d wγ))
        ≤ GammaConst d m * Dfun1 m σ lam s f := by
  rw [weightMul_srcCoeffIntegral_eq_dissipFamily σ lam s γ g wγ hw]
  exact memLp_summable_and_mixedL2_velocityField_sepsSymbol_le hε γ hγ
    (fun k η => mixedBracket k η ^ (s / 2)) σ lam s (fiberCoeff f) (fiberCoeff g)
    hφ hφm hψ hψm hSeps hmem hsumf

/-! ## Item 72.3 — the field-component bound of `lem:P08-V`'s proof -/

/-- **`|Ê_j(ℓ)| ≤ |Ê(ℓ)|`**, the one step of `lem:P08-V`'s proof that replaces the single component
of the field by the whole vector, so that `lem:P08-T0` — which is stated at `‖Ê(ℓ)‖` — applies.

`fieldSymbol W ρ ℓ` lives in `EuclideanSpace ℂ (Fin d) = PiLp 2`, where the coordinate bound is
`PiLp.norm_apply_le`.  Regime: every `d`, every `(W, ρ)`, every `ℓ`, every `j`. -/
theorem norm_fieldSymbol_coord_le (W ρ : (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) (j : Fin d) :
    ‖fieldSymbol W ρ l j‖ ≤ ‖fieldSymbol W ρ l‖ :=
  PiLp.norm_apply_le _ j

/-! ## Item 72.4 — one member of a family is at most the sum -/

/-- Each `‖B v^β f‖` is at most `𝖤(t)`: the step `lem:P08-V` and `lem:P08-S` use to turn item 37's
per-`γ` bound `Γ_m·𝖤(t)` into a factor of the final estimate.

Regime: every `β` of degree `≤ m`; the sum is over nonnegative terms
(`mixedL2_nonneg`), so `Finset.single_le_sum` is the whole proof. -/
theorem mixedL2_energyFamily_le_Efun {m : ℕ} (σ lam s : ℝ) (f : CylinderL2 d d)
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d m) :
    mixedL2 (energyFamily σ lam s f β) ≤ Efun m σ lam s f :=
  Finset.single_le_sum (f := fun γ => mixedL2 (energyFamily σ lam s f γ))
    (fun _ _ => mixedL2_nonneg _) hβ

/-- The `𝖣₁` twin of `mixedL2_energyFamily_le_Efun`. -/
theorem mixedL2_dissipFamily_le_Dfun1 {m : ℕ} (σ lam s : ℝ) (f : CylinderL2 d d)
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d m) :
    mixedL2 (dissipFamily σ lam s f β) ≤ Dfun1 m σ lam s f :=
  Finset.single_le_sum (f := fun γ => mixedL2 (dissipFamily σ lam s f γ))
    (fun _ _ => mixedL2_nonneg _) hβ

/-- **`‖B û_γ‖ ≤ 𝖤(t)` for `u_γ = v^γ f_ε(t)` — the unregularized slot of `lem:P08-S`.**

`lem:P08-V` pairs two profiles carrying the regularizer (`w_γ = v^γ S_ε f`), so both of its factors
go through `lem:P08-vSeps-norm` and pick up `Γ_m`.  `𝒮ⁱⁿ` and `𝒮ᵒᵘᵗ` do not: one slot of each is
`B u_{γ}` with `u_γ = v^γ f_ε(t)` and **no** `S_ε`, and for that slot `B·\widehat{u_γ}` *is* the
`γ`-member of the `𝖤`-family — so the bound is `𝖤(t)` on the nose, by `Finset.single_le_sum`, with
no velocity-moment expansion and no `Γ_m`.  The `MemLp` and `Summable` clauses are the source's own
finiteness of `𝖤(t)`, re-exported at the carrier `cor:P08-maincomm`'s cores read.

Regime: every `d`, `m`, `γ` of degree `≤ m`, every real `(σ, lam, s)`, every `f` and every `u_γ`
satisfying the naming equation.  No `ε`, no `def:P08-Seps`, no integrability of velocity
moments. -/
theorem memLp_summable_and_mixedL2_weightMul_le_Efun {m : ℕ} (σ lam s : ℝ)
    (f uγ : CylinderL2 d d) {γ : Fin d → ℕ} (hγ : γ ∈ multiIndexLeDeg d m)
    (hu : (uγ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial γ p.2 * (f : Cylinder d d → ℂ) p)
    (hmem : ∀ β ∈ multiIndexLeDeg d m, ∀ k, MemLp (energyFamily σ lam s f β k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumf : ∀ β ∈ multiIndexLeDeg d m, Summable fun k =>
      fiberL2 (energyFamily σ lam s f β) k ^ 2) :
    (∀ k, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
        (srcCoeffIntegral d d uγ) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k => fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
          (srcCoeffIntegral d d uγ)) k ^ 2)
      ∧ mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uγ))
        ≤ Efun m σ lam s f := by
  rw [weightMul_srcCoeffIntegral_eq_energyFamily σ lam s γ f uγ hu]
  exact ⟨hmem γ hγ, hsumf γ hγ, mixedL2_energyFamily_le_Efun σ lam s f hγ⟩

/-! ## Item 72.5 — `eq:P08-D1` and Step 5 of `thm:P08-main`, one inequality at two families -/

/-- **Step 5 of `thm:P08-main`'s proof.**  `𝖤(t)² ≤ N_m ∑_{|β| ≤ m}‖F_β‖²`.

This is `sumMixedL2_sq_le` — Cauchy–Schwarz on the counting measure of `{|β| ≤ m}` — at the
`𝖤`-family.  `N_m` enters only as the cardinality of that set. -/
theorem Efun_sq_le (m : ℕ) (σ lam s : ℝ) (f : CylinderL2 d d) :
    Efun m σ lam s f ^ 2 ≤ (Nm d m : ℝ) * Fsq m σ lam s f :=
  sumMixedL2_sq_le m _

/-- **`eq:P08-D1`.**  `𝖣₁(t)² ≤ N_m 𝖣(t)`.

The *same* inequality as `Efun_sq_le`, at the `𝖣`-family; the source states the two separately. -/
theorem Dfun1_sq_le (m : ℕ) (σ lam s : ℝ) (f : CylinderL2 d d) :
    Dfun1 m σ lam s f ^ 2 ≤ (Nm d m : ℝ) * Dfun m σ lam s f :=
  sumMixedL2_sq_le m _

/-! ## Item 72.6 — `eq:P08-Omega` dominates Step 3's per-`α` bracket -/

/-- **`eq:P08-Omega` at its defining maximum.**  For `|α| ≤ m`,

    |α| + ∑_{0 ≠ β ≤ α} C(α,β)·Σ^{(|β|)}·(2 + |α| + |α−β|)  ≤  Ω_m .

`Ω_m` is *defined* as the maximum of this bracket over `{|α| ≤ m}`, so the proof is one
`Finset.le_fold_max`.  This is the only place `thm:P08-main` uses the definition of `Ω_m` rather
than its value, and it is Step 3 of the source's proof (the `S^out` weight `1 + |α−β|` and the
`S^in` weight `1 + |α|` added).

⚠️ `(∑ j, (α j - β j) : ℝ)` is **real** subtraction of casts, matching `OmegaConst`'s own spelling;
it is not truncated `ℕ` subtraction.  Regime: every `d`, `m`, and every `α` with `|α| ≤ m`. -/
theorem le_OmegaConst {m : ℕ} (α : Fin d → ℕ) (hα : ∑ j, α j ≤ m) :
    (∑ j, α j : ℝ)
        + ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
            (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j)
              * (2 + (∑ j, α j : ℝ) + (∑ j, (α j - β j) : ℝ))
      ≤ OmegaConst d m :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨α, mem_multiIndexLeDeg.mpr hα, le_rfl⟩)

end LandauDamping.Nonlinear
