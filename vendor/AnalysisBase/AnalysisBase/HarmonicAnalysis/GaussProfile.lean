import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import AnalysisBase.HarmonicAnalysis.TemperateCalculus
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.EtaDeriv

/-!
# Gaussian profiles: a class of Schwartz velocity profiles closed under the multiplier bundle

A **Gaussian profile of width `τ`** is a temperate-growth symbol `μ`, read as the Schwartz map

`Φ(η) = μ(η) · exp (-τ‖η‖²)`.

The point of the class is not that it is large — it is that it is **closed** under every operation a
Fourier-multiplier bundle applies to a velocity profile, and closed *effectively*: each closure
constructor produces the new symbol explicitly, so the resulting object is again a concrete Schwartz
map that a consumer can evaluate pointwise.

## The closure table

| operation | constructor | width |
|---|---|---|
| multiplication by a temperate symbol | `GaussProfile.mulTemperate` | `τ ↦ τ` |
| addition | `GaussProfile.add` | `τ ↦ τ` |
| one `η`-derivative | `GaussProfile.deriv` | `τ ↦ τ` |
| reading at a smaller width | `GaussProfile.mono` | `τ ↦ τ' ≤ τ` |
| translation by `c` (a chirp, Fourier side) | `GaussProfile.translate` | `τ ↦ τ/2` |
| **multiplication by the weight `W_{σ,λ,s}(k, ·)`** | `GaussProfile.weight` | `τ ↦ τ/2` |
| multiplication by the Gaussian regularizer symbol | `GaussProfile.sepsMul` | `τ ↦ τ` |

Because only two of the seven halve the width, and because no chain of interest applies more than
one translation and one weight, a whole bundle of derived objects can be stated at the single fixed
width `τ/4` with `GaussProfile.mono` reconciling the survivors. No induction on depth is needed.

## `GaussProfile.weight` is the payoff

`GaussProfile.weight` puts the Sobolev–Gevrey weight `W_{σ,λ,s}(k, η) = ⟨k,η⟩^σ · exp(λ⟨k,η⟩^s)`
*inside* the class at **arbitrary real `σ` and arbitrary real Gevrey radius `λ`**, on the whole
range `0 ≤ s < 2`. The weight is not a temperate multiplier when `λ ≠ 0` and no lemma can make it
one; what is true is that the Gaussian absorbs it, and Stage A's
`CylinderFourier.hasTemperateGrowth_sobolevGevreyWeight_mul_gaussian` is exactly that statement.
Splitting `exp(-τ‖η‖²) = exp(-(τ/2)‖η‖²) · exp(-(τ/2)‖η‖²)` and feeding one half to the weight
leaves a temperate symbol times a Gaussian of width `τ/2`.

**No sign hypothesis is placed on `σ` or on `λ`, in either direction.** A consumer that finds
itself needing `λ = 0` has taken a wrong turn.

## `GaussProfile.sepsMul` and the naming of the regularizer symbol

The Gaussian Fourier regularizer's symbol is `exp(-ε²⟨k,η⟩²)` with `⟨k,η⟩` the mixed bracket
`√(1 + |k|² + ‖η‖²)`. It is spelled here in `mixedBracket` terms rather than by name, because the
named form (`FieldTrace.sepsSymbol` in the Landau-damping repository) is a downstream definition
whose body is *definitionally* this expression; a consumer rewrites with its own `rfl`-lemma. The
whole `ε` line is covered, including `ε = 0`, where the symbol degenerates to the constant `1`.
-/

open scoped SchwartzMap LineDeriv

namespace CylinderFourier

variable {d n : ℕ}

/-! ## The centred Gaussian as a Schwartz map -/

/-- The complex centred Gaussian `η ↦ exp (-τ‖η‖²)` as a Schwartz map.

This is the `σ = λ = s = 0` instance of Stage A's `sobolevGevreyGaussianSchwartzC`, whose weight is
then identically `1`. It is *not* `GaussianSchwartz.velocityGaussianSchwartz τ`, which carries the
heat-kernel normalization `(4πτ)^{-n/2} exp(-‖v‖²/(4τ))`; the convention used throughout this file
and throughout Stage A is the unnormalized `exp(-τ‖η‖²)`. -/
noncomputable def gaussSchwartzC (n : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  sobolevGevreyGaussianSchwartzC (d := 0) (n := n) 0 0 0 τ le_rfl (by norm_num) hτ 0

@[simp] theorem gaussSchwartzC_apply (τ : ℝ) (hτ : 0 < τ) (η : EuclideanSpace ℝ (Fin n)) :
    gaussSchwartzC n τ hτ η = ((Real.exp (-τ * ‖η‖ ^ 2) : ℝ) : ℂ) := by
  rw [gaussSchwartzC, sobolevGevreyGaussianSchwartzC_apply, sobolevGevreyWeight]
  norm_num

/-! ## The class -/

/-- **A Gaussian profile of width `τ`**: a temperate-growth symbol `mu`, read as the Schwartz map
`η ↦ mu η · exp (-τ‖η‖²)` (`GaussProfile.toSchwartz`).

The width `τ` is a *parameter of the type*, so a closure constructor that halves the width changes
the type and cannot be applied twice by accident. -/
structure GaussProfile (n : ℕ) (τ : ℝ) where
  /-- The temperate symbol multiplying the Gaussian. -/
  mu : EuclideanSpace ℝ (Fin n) → ℂ
  /-- The symbol has temperate growth. -/
  hmu : Function.HasTemperateGrowth mu

namespace GaussProfile

/-- The Schwartz map a Gaussian profile denotes: `η ↦ mu η · exp (-τ‖η‖²)`. -/
noncomputable def toSchwartz {τ : ℝ} (hτ : 0 < τ) (P : GaussProfile n τ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ P.mu (gaussSchwartzC n τ hτ)

/-- The defining formula, in the real-`exp` spelling that Stage A uses. -/
@[simp] theorem toSchwartz_apply {τ : ℝ} (hτ : 0 < τ) (P : GaussProfile n τ)
    (η : EuclideanSpace ℝ (Fin n)) :
    P.toSchwartz hτ η = P.mu η * ((Real.exp (-τ * ‖η‖ ^ 2) : ℝ) : ℂ) := by
  rw [GaussProfile.toSchwartz, SchwartzMap.smulLeftCLM_apply_apply P.hmu, gaussSchwartzC_apply,
    smul_eq_mul]

/-- The same formula in the complex-`exp` spelling. -/
theorem toSchwartz_apply_cexp {τ : ℝ} (hτ : 0 < τ) (P : GaussProfile n τ)
    (η : EuclideanSpace ℝ (Fin n)) :
    P.toSchwartz hτ η = P.mu η * Complex.exp (-(τ : ℂ) * (‖η‖ : ℂ) ^ 2) := by
  rw [GaussProfile.toSchwartz_apply]
  congr 1
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

/-! ## Width bookkeeping -/

/-- **Reading a profile at a smaller width.** `μ·exp(-τ‖η‖²) = (μ·exp(-(τ-τ')‖η‖²))·exp(-τ'‖η‖²)`,
and the new symbol is temperate because `τ - τ' ≥ 0`.

This is what lets an entire bundle of derived objects be stated at one common width: every
constructor below either preserves the width or halves it, and `mono` reconciles the survivors. -/
noncomputable def mono {τ τ' : ℝ} (h : τ' ≤ τ) (P : GaussProfile n τ) : GaussProfile n τ' where
  mu := fun η => P.mu η * ((Real.exp (-(τ - τ') * ‖η‖ ^ 2) : ℝ) : ℂ)
  hmu := P.hmu.mul (Function.HasTemperateGrowth.ofReal
    (GaussianSchwartz.hasTemperateGrowth_gaussian (τ - τ') (by linarith)))

@[simp] theorem mono_toSchwartz {τ τ' : ℝ} (h : τ' ≤ τ) (hτ : 0 < τ) (hτ' : 0 < τ')
    (P : GaussProfile n τ) : (P.mono h).toSchwartz hτ' = P.toSchwartz hτ := by
  ext η
  rw [GaussProfile.toSchwartz_apply, GaussProfile.toSchwartz_apply, GaussProfile.mono]
  simp only
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  ring_nf

/-! ## Closure under the width-preserving operations -/

/-- **Multiplication by a temperate symbol.** -/
noncomputable def mulTemperate {τ : ℝ} (ν : EuclideanSpace ℝ (Fin n) → ℂ)
    (hν : Function.HasTemperateGrowth ν) (P : GaussProfile n τ) : GaussProfile n τ where
  mu := fun η => ν η * P.mu η
  hmu := hν.mul P.hmu

@[simp] theorem mulTemperate_toSchwartz_apply {τ : ℝ} (hτ : 0 < τ)
    (ν : EuclideanSpace ℝ (Fin n) → ℂ) (hν : Function.HasTemperateGrowth ν)
    (P : GaussProfile n τ) (η : EuclideanSpace ℝ (Fin n)) :
    (P.mulTemperate ν hν).toSchwartz hτ η = ν η * P.toSchwartz hτ η := by
  rw [GaussProfile.toSchwartz_apply, GaussProfile.toSchwartz_apply, GaussProfile.mulTemperate]
  simp only
  ring

/-- **Sums.** -/
noncomputable def add {τ : ℝ} (P Q : GaussProfile n τ) : GaussProfile n τ where
  mu := fun η => P.mu η + Q.mu η
  hmu := P.hmu.add Q.hmu

@[simp] theorem add_toSchwartz_apply {τ : ℝ} (hτ : 0 < τ) (P Q : GaussProfile n τ)
    (η : EuclideanSpace ℝ (Fin n)) :
    (P.add Q).toSchwartz hτ η = P.toSchwartz hτ η + Q.toSchwartz hτ η := by
  rw [GaussProfile.toSchwartz_apply, GaussProfile.toSchwartz_apply, GaussProfile.toSchwartz_apply,
    GaussProfile.add]
  simp only
  ring

/-- **One `η`-derivative**, along the `j`-th coordinate: `∂_j(μ·G) = (∂_jμ - 2τη_jμ)·G`.

The new symbol is temperate by `Function.HasTemperateGrowth.lineDeriv` for the first summand and by
`hasTemperateGrowth_coord` for the second, so the width is unchanged. -/
noncomputable def deriv {τ : ℝ} (j : Fin n) (P : GaussProfile n τ) : GaussProfile n τ where
  mu := fun η => fderiv ℝ P.mu η (EuclideanSpace.single j (1 : ℝ))
      - 2 * (τ : ℂ) * ((η j : ℝ) : ℂ) * P.mu η
  hmu := (P.hmu.lineDeriv _).sub
    (((Function.HasTemperateGrowth.const (2 * (τ : ℂ))).mul
      (hasTemperateGrowth_coord j)).mul P.hmu)

/-- The certificate for `GaussProfile.deriv`: it really is the directional derivative of the
Schwartz map, in the direction of the `j`-th coordinate. -/
theorem deriv_toSchwartz {τ : ℝ} (hτ : 0 < τ) (j : Fin n) (P : GaussProfile n τ) :
    (P.deriv j).toSchwartz hτ
      = ∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))} (P.toSchwartz hτ) := by
  ext η
  have hmu : HasFDerivAt P.mu (fderiv ℝ P.mu η) η :=
    (P.hmu.1.differentiable (by simp) η).hasFDerivAt
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ η)) η := (hasStrictFDerivAt_norm_sq η).hasFDerivAt
  have hq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => -τ * ‖x‖ ^ 2)
      ((-τ) • ((2 : ℕ) • (innerSL ℝ η))) η := hsq.const_mul (-τ)
  have hg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-τ * ‖x‖ ^ 2))
      (Real.exp (-τ * ‖η‖ ^ 2) • ((-τ) • ((2 : ℕ) • (innerSL ℝ η)))) η := hq.exp
  have hgc : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) => ((Real.exp (-τ * ‖x‖ ^ 2) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp
        (Real.exp (-τ * ‖η‖ ^ 2) • ((-τ) • ((2 : ℕ) • (innerSL ℝ η))))) η :=
    Complex.ofRealCLM.hasFDerivAt.comp η hg
  have hco : (P.toSchwartz hτ : EuclideanSpace ℝ (Fin n) → ℂ)
      = P.mu * fun x : EuclideanSpace ℝ (Fin n) => ((Real.exp (-τ * ‖x‖ ^ 2) : ℝ) : ℂ) :=
    funext fun x => P.toSchwartz_apply hτ x
  have hR : (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))}
        (P.toSchwartz hτ)) η
      = fderiv ℝ (P.mu * fun x : EuclideanSpace ℝ (Fin n) =>
          ((Real.exp (-τ * ‖x‖ ^ 2) : ℝ) : ℂ)) η
          (EuclideanSpace.single j (1 : ℝ)) := by
    change fderiv ℝ (P.toSchwartz hτ : EuclideanSpace ℝ (Fin n) → ℂ) η _ = _
    rw [hco]
  rw [hR, fderiv_mul (𝕜 := ℝ) hmu.differentiableAt hgc.differentiableAt]
  erw [hgc.fderiv]
  simp only [GaussProfile.toSchwartz_apply, GaussProfile.deriv,
    ContinuousLinearMap.add_apply]
  erw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply]
  simp [inner_single_eq_apply]
  ring

/-! ## Closure under translation -/

/-- **Translation by `c`**, at the price `τ ↦ τ/2`.

`μ(η-c)·exp(-τ‖η-c‖²) = [exp(τ‖c‖²)·μ(η-c)·exp(-(τ/2)‖η-2c‖²)]·exp(-(τ/2)‖η‖²)`, by
`GaussianSchwartz.gaussian_shift_split`, and the bracket is temperate by
`GaussianSchwartz.hasTemperateGrowth_gaussian_shift`.

This is the item that makes a transport chirp affordable: multiplying a velocity profile by
`e^{i t⟪ℓ,v⟫}` translates its source-normalized transform by `t·ℓ` (`srcFtCLM_chirpMul`), and the
class absorbs that translation instead of leaving it. -/
noncomputable def translate {τ : ℝ} (hτ : 0 < τ) (c : EuclideanSpace ℝ (Fin n))
    (P : GaussProfile n τ) : GaussProfile n (τ / 2) where
  mu := fun η => ((Real.exp (τ * ‖c‖ ^ 2) : ℝ) : ℂ) * P.mu (η - c)
      * ((Real.exp (-(τ / 2) * ‖η - (2 : ℝ) • c‖ ^ 2) : ℝ) : ℂ)
  hmu := ((Function.HasTemperateGrowth.const (((Real.exp (τ * ‖c‖ ^ 2) : ℝ) : ℂ))).mul
      (P.hmu.comp (Function.hasTemperateGrowth_sub_const c))).mul
      (Function.HasTemperateGrowth.ofReal
        (GaussianSchwartz.hasTemperateGrowth_gaussian_shift (τ / 2) (by linarith)
          ((2 : ℝ) • c)))

@[simp] theorem translate_toSchwartz_apply {τ : ℝ} (hτ : 0 < τ)
    (c : EuclideanSpace ℝ (Fin n)) (P : GaussProfile n τ) (η : EuclideanSpace ℝ (Fin n)) :
    (P.translate hτ c).toSchwartz (by linarith : (0 : ℝ) < τ / 2) η
      = P.toSchwartz hτ (η - c) := by
  rw [GaussProfile.toSchwartz_apply, GaussProfile.toSchwartz_apply, GaussProfile.translate]
  simp only
  rw [GaussianSchwartz.gaussian_shift_split τ c η]
  push_cast
  ring

/-! ## Closure under the Sobolev–Gevrey weight -/

/-- **The Sobolev–Gevrey weight maps the class into itself**, at the price `τ ↦ τ/2`, for
**arbitrary real `σ`, arbitrary real Gevrey radius `lam`, and every `s` with `0 ≤ s < 2`.**

`W_{σ,λ,s}(k,η)·μ(η)·exp(-τ‖η‖²) = [μ(η)·W_{σ,λ,s}(k,η)·exp(-(τ/2)‖η‖²)]·exp(-(τ/2)‖η‖²)`, and
the bracket is temperate by Stage A's
`hasTemperateGrowth_sobolevGevreyWeight_mul_gaussian`, which carries no sign hypothesis on `σ` or
`lam`.

The weight itself is **not** a temperate multiplier for `lam ≠ 0`, and this lemma does not claim it
is; what it says is that the Gaussian absorbs it. This is the item that removes any need to retreat
to `lam = 0`. -/
noncomputable def weight {τ : ℝ} (σ lam s : ℝ) (hs0 : 0 ≤ s) (hs2 : s < 2) (hτ : 0 < τ)
    (k : Fin d → ℤ) (P : GaussProfile n τ) : GaussProfile n (τ / 2) where
  mu := fun η =>
    P.mu η * ((sobolevGevreyWeight σ lam s k η * Real.exp (-(τ / 2) * ‖η‖ ^ 2) : ℝ) : ℂ)
  hmu := P.hmu.mul (Function.HasTemperateGrowth.ofReal
    (hasTemperateGrowth_sobolevGevreyWeight_mul_gaussian σ lam s (τ / 2) hs0 hs2
      (by linarith) k))

@[simp] theorem weight_toSchwartz_apply {τ : ℝ} (σ lam s : ℝ) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (hτ : 0 < τ) (k : Fin d → ℤ) (P : GaussProfile n τ) (η : EuclideanSpace ℝ (Fin n)) :
    (P.weight σ lam s hs0 hs2 hτ k).toSchwartz (by linarith : (0 : ℝ) < τ / 2) η
      = ((sobolevGevreyWeight σ lam s k η : ℝ) : ℂ) * P.toSchwartz hτ η := by
  have key : sobolevGevreyWeight σ lam s k η * Real.exp (-(τ / 2) * ‖η‖ ^ 2)
      * Real.exp (-(τ / 2) * ‖η‖ ^ 2)
      = sobolevGevreyWeight σ lam s k η * Real.exp (-τ * ‖η‖ ^ 2) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [GaussProfile.toSchwartz_apply, GaussProfile.toSchwartz_apply, GaussProfile.weight]
  simp only
  calc P.mu η * ((sobolevGevreyWeight σ lam s k η * Real.exp (-(τ / 2) * ‖η‖ ^ 2) : ℝ) : ℂ)
        * ((Real.exp (-(τ / 2) * ‖η‖ ^ 2) : ℝ) : ℂ)
      = P.mu η * (((sobolevGevreyWeight σ lam s k η * Real.exp (-(τ / 2) * ‖η‖ ^ 2))
          * Real.exp (-(τ / 2) * ‖η‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
    _ = P.mu η * ((sobolevGevreyWeight σ lam s k η * Real.exp (-τ * ‖η‖ ^ 2) : ℝ) : ℂ) := by
        rw [key]
    _ = ((sobolevGevreyWeight σ lam s k η : ℝ) : ℂ)
          * (P.mu η * ((Real.exp (-τ * ‖η‖ ^ 2) : ℝ) : ℂ)) := by push_cast; ring

end GaussProfile

/-! ## The Gaussian regularizer symbol -/

/-- **The Gaussian Fourier-regularizer symbol has temperate growth**, at every real `ε` (including
`ε = 0`) and every lattice mode `k`.

The symbol is `exp(-ε²⟨k,η⟩²)` with `⟨k,η⟩ = mixedBracket k η = √(1 + |k|² + ‖η‖²)`. Since
`⟨k,η⟩² = 1 + |k|² + ‖η‖²` exactly, it factors as the **constant** `exp(-ε²(1+|k|²))` times the
centred Gaussian `exp(-ε²‖η‖²)`; the mode enters only through that constant.

This is stated in `mixedBracket` terms rather than under the downstream name `FieldTrace.sepsSymbol`
(which lives in the Landau-damping repository and whose body is definitionally this expression),
because this library may not depend on that one. -/
theorem hasTemperateGrowth_exp_neg_sq_mul_mixedBracket_sq (ε : ℝ) (k : Fin d → ℤ) :
    Function.HasTemperateGrowth (fun η : EuclideanSpace ℝ (Fin n) =>
      ((Real.exp (-(ε ^ 2) * mixedBracket k η ^ 2) : ℝ) : ℂ)) := by
  have hb : ∀ η : EuclideanSpace ℝ (Fin n),
      Real.exp (-(ε ^ 2) * mixedBracket k η ^ 2)
        = Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) * Real.exp (-(ε ^ 2) * ‖η‖ ^ 2) := by
    intro η
    rw [← Real.exp_add, mixedBracket, Real.sq_sqrt (by positivity)]
    ring_nf
  have heq : (fun η : EuclideanSpace ℝ (Fin n) =>
      ((Real.exp (-(ε ^ 2) * mixedBracket k η ^ 2) : ℝ) : ℂ))
      = fun η : EuclideanSpace ℝ (Fin n) =>
        ((Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(ε ^ 2) * ‖η‖ ^ 2) : ℝ) : ℂ) := by
    funext η
    rw [hb η]
    push_cast
    ring
  rw [heq]
  exact (Function.HasTemperateGrowth.const _).mul (Function.HasTemperateGrowth.ofReal
    (GaussianSchwartz.hasTemperateGrowth_gaussian (ε ^ 2) (by positivity)))

/-- **Multiplication by the Gaussian regularizer symbol keeps the class**, with the width
unchanged. See `hasTemperateGrowth_exp_neg_sq_mul_mixedBracket_sq` for why the symbol is spelled
out rather than named. -/
noncomputable def GaussProfile.sepsMul {τ : ℝ} (ε : ℝ) (k : Fin d → ℤ)
    (P : GaussProfile n τ) : GaussProfile n τ :=
  P.mulTemperate _ (hasTemperateGrowth_exp_neg_sq_mul_mixedBracket_sq (n := n) ε k)

@[simp] theorem GaussProfile.sepsMul_toSchwartz_apply {τ : ℝ} (hτ : 0 < τ) (ε : ℝ)
    (k : Fin d → ℤ) (P : GaussProfile n τ) (η : EuclideanSpace ℝ (Fin n)) :
    (P.sepsMul ε k).toSchwartz hτ η
      = ((Real.exp (-(ε ^ 2) * mixedBracket k η ^ 2) : ℝ) : ℂ) * P.toSchwartz hτ η :=
  GaussProfile.mulTemperate_toSchwartz_apply hτ _ _ P η

end CylinderFourier
