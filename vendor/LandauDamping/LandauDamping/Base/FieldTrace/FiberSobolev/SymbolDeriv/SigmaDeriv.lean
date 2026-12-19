import Mathlib
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolBound
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.GaussianDeriv
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.SymbolConstants

/-!
# `lem:P08-sigma-deriv`: each `η`-derivative of `σ_ε` gains a bracket, `ε`-uniformly

The regularizer symbol is the Gaussian `σ_ε(k,η) = e^{−ε²⟨k,η⟩²}` (`FieldTrace.sepsSymbol`, which is
`eq:P08-sigmaeps` on the nose), and `eq:P08-sigma-deriv` says

    |∂^β_η σ_ε(k,η)| ≤ Σ^{(|β|)} ⟨k,η⟩^{−|β|}

with `Σ^{(n)} = max_{|β|=n} κ_β μ_n` depending only on `(d, n)` — **never on `ε`**.

The statement is about `FieldTrace.sepsSymbol`, an object this layer owns; the P08 packet that first
needed it merely consumes it, which is why the whole chain sits here rather than in
`Gevrey/Nonlinear/` (register entry `PROM-P08-sigmaderiv`, and the source's own flag F4).

## Why the `ε`-independence is the whole point

`rem:P08-P04-gap`: the `|β| = 1` case is available in the weaker `O(ε)` *smallness* form
`‖[v_j, S_ε]‖ ≤ ε√(2/e)`. That is worthless downstream, because the commutator is always composed
with `𝒟ₜS_ε`, whose norm is `O(ε^{−1})`; the product is `O(1)` with no structure, and it gives
nothing at all when the `ε`-dependence has to cancel. What is needed is the **bracket gain**
`⟨k,η⟩^{−|β|}` at fixed `ε`, which pays for `𝒟ₜ`'s loss `|η − tk| ≤ ⟨t⟩⟨k,η⟩` exactly, leaving `⟨t⟩`
and no `ε`. That last cancellation is `eq:P08-symbol-pays`, which names the packet's own `jbr` and
therefore stays in `Gevrey/Nonlinear/SymbolPays.lean`. The two statements are genuinely different
rather than two readings of one estimate: for `|β| = 1` the symbol is `−2iε²η_jσ_ε`, whose sup is
`O(ε)` while `sup ⟨k,η⟩|2ε²η_jσ_ε|` is `O(1)`.

## The route

Three inputs, all already in this layer:

* **`eq:P08-sigma-split`** is `FieldTrace.sepsSymbol_factor`:
  `σ_ε(k,η) = e^{−ε²(1+|k|²)}·e^{−ε²‖η‖²}`, the first factor free of `η`.
* **the chain rule at `y = εη`** is `CoordSobolev.euclidCoordDerivFamily_comp_smul`, the
  `ℓ²`-carrier dilation rule; it contributes exactly `ε^{|β|}` and no error term.
* **`eq:P08-hermite`** is `Hermite.euclidCoordDerivFamily_gaussian`.

Composing them gives `eq:P08-sigma-chain` as an identity
(`euclidCoordDerivFamily_sepsSymbol`), and everything after it is taking moduli.

The rescaling that produces the bracket gain is Step 4 of the source's proof and is worth naming:
`ε^{|β|} = R^{−|β|}(εR)^{|β|}` at `R = ⟨k,η⟩`, after which `μ_n = sup_{u≥0}uⁿe^{−u²/2}` is applied
at `u = εR ≥ 0`. `ε` cancels identically; it never reaches the constant.

## The derivative is said on the `ℓ²` carrier

`∂^β_η` here is `CoordSobolev.euclidCoordDerivFamily`, the multi-index coordinate derivative read on
`EuclideanSpace ℝ (Fin d)` — the space `sepsSymbol`'s velocity-frequency slot actually lives on. The
repository's `iteratedCoordDerivX` acts on the sup-normed `Geometry.X d`; the two carriers are the
same set with equivalent norms, and `Base/CoordSobolev/Separable.lean` is the bridge. Saying the
derivative on the other carrier instead would have been a change of variable, not a change of
statement, and is not what the source says.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-sigma-deriv`
(`eq:P08-sigma-deriv`), `eq:P08-sigma-split`, `eq:P08-sigma-chain`, `rem:P08-P04-gap`.
-/

namespace GaussianSymbol

open CylinderFourier CoordSobolev FieldTrace Hermite
open scoped ContDiff

variable {d : ℕ}

/-! ## Smoothness of the `ℓ²` Gaussian -/

/-- The Gaussian `z ↦ e^{−‖z‖²}` is `C^∞` on the `ℓ²` frequency space: the squared norm of an inner
product space is smooth (`contDiff_norm_sq`) and `Real.exp` is entire.

Needed because `euclidCoordDerivFamily` is junk-tolerant — every identity about it carries a
smoothness hypothesis, and this is the one that discharges it here. -/
theorem contDiff_gaussian_euclid :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-‖z‖ ^ 2)) :=
  Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg

/-! ## `eq:P08-sigma-split` and `eq:P08-sigma-chain` -/

/-- **`eq:P08-sigma-split`, in the shape the chain rule consumes.** The regularizer symbol is the
`η`-free factor `e^{−ε²(1+|k|²)}` times the dilated Gaussian `e^{−‖ε·η‖²}`.

`FieldTrace.sepsSymbol_factor` already proves the splitting; the only content here is recognising
the second factor as `(fun z => e^{−‖z‖²}) (ε • η)`, i.e. as a *dilation* of one fixed Gaussian.
That is what makes the substitution `y = εη` a chain rule rather than a reparametrisation. -/
theorem sepsSymbol_eq_mul_gaussian_smul (ε : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    sepsSymbol ε k η
      = Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) * Real.exp (-‖(ε : ℝ) • η‖ ^ 2) := by
  have hnn : Real.exp (-‖(ε : ℝ) • η‖ ^ 2) = Real.exp (-(ε ^ 2) * ‖η‖ ^ 2) := by
    congr 1
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [sepsSymbol_factor, hnn]

/-- **`eq:P08-sigma-chain`.** The exact `η`-derivative of the regularizer symbol:

    ∂^β_η σ_ε(k,η) = (−1)^{|β|} ε^{|β|} e^{−ε²(1+|k|²)} H_β(εη) e^{−|εη|²}.

An identity, not an estimate — the `ε^{|β|}` is the dilation chain rule's exact factor and `H_β` is
`eq:P08-hermite`'s Hermite polynomial. The source verified this symbolically at `d = 1`, `|β| = 3`
(machine check S2); here it is the composition of three proved identities. -/
theorem euclidCoordDerivFamily_sepsSymbol (β : Fin d → ℕ) (ε : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η
      = (-1 : ℝ) ^ (∑ j, β j) * ε ^ (∑ j, β j)
          * Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2))
          * hermitePoly β (ε • η) * Real.exp (-‖(ε : ℝ) • η‖ ^ 2) := by
  set A : ℝ := Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) with hA
  have hsplit : (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ)
      = fun ζ => A • (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-‖z‖ ^ 2)) (ε • ζ) := by
    funext ζ
    rw [sepsSymbol_eq_mul_gaussian_smul ε k ζ, hA, smul_eq_mul]
  have hdil : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin d) =>
        (fun w : EuclideanSpace ℝ (Fin d) => Real.exp (-‖w‖ ^ 2)) (ε • z)) :=
    contDiff_gaussian_euclid.comp (contDiff_id.const_smul ε)
  rw [hsplit, euclidCoordDerivFamily_const_smul β A hdil,
    euclidCoordDerivFamily_comp_smul β ε contDiff_gaussian_euclid,
    euclidCoordDerivFamily_gaussian β (ε • η)]
  simp only [smul_eq_mul]
  ring

/-! ## Step 4 of `lem:P08-sigma-deriv` — the Gaussian form -/

/-- **Step 4 of `lem:P08-sigma-deriv`, the Gaussian bound.**

    |∂^β_η σ_ε(k,η)| ≤ κ_β ε^{|β|} e^{−ε²⟨k,η⟩²/2}.

Two moves on `eq:P08-sigma-chain`: `|H_β(y)|e^{−|y|²} = (|H_β(y)|e^{−|y|²/2})e^{−|y|²/2}
≤ κ_β e^{−|y|²/2}` at `y = εη`, and `e^{−x} ≤ e^{−x/2}` for `x ≥ 0` on the `k`-factor; the two
half-exponents then recombine through `⟨k,η⟩² = 1 + |k|² + ‖η‖²`.

**This form, not `eq:P08-sigma-deriv`, is what `lem:P08-H1` needs**: there the
`e^{−ε²⟨k,η⟩²/2}` is what absorbs an extra factor of `⟨k,η⟩` at the price of one `ε^{−1}`. The
bracket-gain form below is its corollary. -/
theorem abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian (β : Fin d → ℕ) {ε : ℝ} (hε : 0 < ε)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    |euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      ≤ hermiteSupConst β * ε ^ (∑ j, β j)
          * Real.exp (-(ε ^ 2) * mixedBracket k η ^ 2 / 2) := by
  set n : ℕ := ∑ j, β j with hn
  set y : EuclideanSpace ℝ (Fin d) := ε • η with hy
  have hynorm : ‖y‖ ^ 2 = ε ^ 2 * ‖η‖ ^ 2 := by
    rw [hy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  -- the exact value, then moduli
  have hval : |euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      = ε ^ n * Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2))
          * (|hermitePoly β y| * Real.exp (-‖y‖ ^ 2)) := by
    rw [euclidCoordDerivFamily_sepsSymbol β ε k η, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos (-(ε ^ 2) * (1 + latticeNorm k ^ 2))),
      abs_of_pos (Real.exp_pos (-‖(ε : ℝ) • η‖ ^ 2)), abs_of_pos (pow_pos hε n)]
    ring
  -- `|H_β| e^{-|y|²} ≤ κ_β e^{-|y|²/2}`
  have hherm : |hermitePoly β y| * Real.exp (-‖y‖ ^ 2)
      ≤ hermiteSupConst β * Real.exp (-‖y‖ ^ 2 / 2) := by
    have hfac : |hermitePoly β y| * Real.exp (-‖y‖ ^ 2)
        = (|hermitePoly β y| * Real.exp (-‖y‖ ^ 2 / 2)) * Real.exp (-‖y‖ ^ 2 / 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right (abs_hermitePoly_mul_gaussian_le β y)
      (Real.exp_pos _).le
  -- `e^{-x} ≤ e^{-x/2}` on the `k`-factor
  have hkfac : Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2))
      ≤ Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2) / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have h : (0 : ℝ) ≤ ε ^ 2 * (1 + latticeNorm k ^ 2) := by positivity
    nlinarith [h]
  -- recombine the two half-exponents through `⟨k,η⟩² = 1 + |k|² + ‖η‖²`
  have hcomb : Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2) / 2) * Real.exp (-‖y‖ ^ 2 / 2)
      = Real.exp (-(ε ^ 2) * mixedBracket k η ^ 2 / 2) := by
    rw [← Real.exp_add, mixedBracket_sq, hynorm]
    congr 1
    ring
  have hεn : (0 : ℝ) ≤ ε ^ n := (pow_pos hε n).le
  have hκ : (0 : ℝ) ≤ hermiteSupConst β := hermiteSupConst_nonneg β
  calc |euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      = ε ^ n * Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2))
          * (|hermitePoly β y| * Real.exp (-‖y‖ ^ 2)) := hval
    _ ≤ ε ^ n * Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2) / 2)
          * (hermiteSupConst β * Real.exp (-‖y‖ ^ 2 / 2)) := by
        gcongr
    _ = hermiteSupConst β * ε ^ n
          * (Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2) / 2) * Real.exp (-‖y‖ ^ 2 / 2)) := by
        ring
    _ = hermiteSupConst β * ε ^ n * Real.exp (-(ε ^ 2) * mixedBracket k η ^ 2 / 2) := by
        rw [hcomb]

/-! ## `eq:P08-sigma-deriv` -/

/-- **`lem:P08-sigma-deriv` / `eq:P08-sigma-deriv`.**

    |∂^β_η σ_ε(k,η)| ≤ Σ^{(|β|)} ⟨k,η⟩^{−|β|}   for all ε > 0, k, η, β.

**The constant `Σ^{(|β|)}` depends only on `d` and `|β|`, never on `ε`** — visible in the
signature, since `SigmaConst d (∑ j, β j)` takes no `ε` argument. That is the entire content of the
lemma and of `rem:P08-P04-gap`; see the module docstring for why an `O(ε)` bound is not a
substitute.

Step 4 of the source's proof, verbatim: write `ε^{|β|} = R^{−|β|}(εR)^{|β|}` at `R = ⟨k,η⟩ ≥ 1`,
then apply `μ_n = sup_{u≥0}uⁿe^{−u²/2}` at `u = εR ≥ 0`, then `κ_β μ_{|β|} ≤ Σ^{(|β|)}`. The `ε`
cancels identically at the first step. -/
theorem abs_euclidCoordDerivFamily_sepsSymbol_le (β : Fin d → ℕ) {ε : ℝ} (hε : 0 < ε)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    |euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      ≤ SigmaConst d (∑ j, β j) * mixedBracket k η ^ (-((∑ j, β j : ℕ) : ℝ)) := by
  set n : ℕ := ∑ j, β j with hn
  set R : ℝ := mixedBracket k η with hR
  have hR1 : 1 ≤ R := one_le_mixedBracket k η
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hrpow : R ^ (-(n : ℝ)) = (R ^ n)⁻¹ := by
    rw [Real.rpow_neg hR0.le, Real.rpow_natCast]
  -- `ε^n = (R^n)⁻¹ · (εR)^n`
  have hRn : (R : ℝ) ^ n ≠ 0 := by positivity
  have hsplit : ε ^ n = (R ^ n)⁻¹ * (ε * R) ^ n := by
    rw [mul_pow]
    field_simp
  -- the Gaussian in the rescaled variable
  have hexp : Real.exp (-(ε ^ 2) * R ^ 2 / 2) = Real.exp (-(ε * R) ^ 2 / 2) := by
    congr 1
    ring
  have hu : (0 : ℝ) ≤ ε * R := by positivity
  have hmu : (ε * R) ^ n * Real.exp (-(ε * R) ^ 2 / 2) ≤ muConst n :=
    pow_mul_gaussian_le_muConst n hu
  have hκ : (0 : ℝ) ≤ hermiteSupConst β := hermiteSupConst_nonneg β
  have hRinv : (0 : ℝ) ≤ (R ^ n)⁻¹ := by positivity
  calc |euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      ≤ hermiteSupConst β * ε ^ n * Real.exp (-(ε ^ 2) * R ^ 2 / 2) :=
        abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian β hε k η
    _ = hermiteSupConst β * (R ^ n)⁻¹ * ((ε * R) ^ n * Real.exp (-(ε * R) ^ 2 / 2)) := by
        rw [hsplit, hexp]; ring
    _ ≤ hermiteSupConst β * (R ^ n)⁻¹ * muConst n := by
        gcongr
    _ = hermiteSupConst β * muConst n * (R ^ n)⁻¹ := by ring
    _ ≤ SigmaConst d n * (R ^ n)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_SigmaConst (d := d) (β := β) hn.symm) hRinv
    _ = SigmaConst d n * R ^ (-(n : ℝ)) := by rw [hrpow]

/-- **`eq:P08-sigma-deriv` with the bracket dropped**: `|∂^β_η σ_ε| ≤ Σ^{(|β|)}`.

Since `⟨k,η⟩ ≥ 1` and the exponent `−|β|` is `≤ 0`. This is the multiplier-norm form —
`lem:P08-vSeps-norm` and `lem:P08-S` both consume it, and at `β = 0` it is exactly the source's
remark that `eq:P08-sigma-deriv` reduces to `0 < σ_ε ≤ 1`. -/
theorem abs_euclidCoordDerivFamily_sepsSymbol_le_one (β : Fin d → ℕ) {ε : ℝ} (hε : 0 < ε)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    |euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      ≤ SigmaConst d (∑ j, β j) := by
  have hR1 : 1 ≤ mixedBracket k η := one_le_mixedBracket k η
  have hle : mixedBracket k η ^ (-((∑ j, β j : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR1 (neg_nonpos.mpr (Nat.cast_nonneg _))
  refine (abs_euclidCoordDerivFamily_sepsSymbol_le β hε k η).trans ?_
  calc SigmaConst d (∑ j, β j) * mixedBracket k η ^ (-((∑ j, β j : ℕ) : ℝ))
      ≤ SigmaConst d (∑ j, β j) * 1 :=
        mul_le_mul_of_nonneg_left hle (SigmaConst_nonneg d _)
    _ = SigmaConst d (∑ j, β j) := mul_one _

end GaussianSymbol
