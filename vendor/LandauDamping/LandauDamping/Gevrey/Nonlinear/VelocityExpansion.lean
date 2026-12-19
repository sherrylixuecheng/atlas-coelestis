import Mathlib
import LandauDamping.Gevrey.Nonlinear.VelocityWeight

/-!
# P08 slice 4 — `eq:P08-vSeps` at a general multi-index, and its commutator form

`S_ε` does not commute with multiplication by `v^γ`. `eq:P08-vSeps` is the exact expansion of the
mismatch,

    \widehat{v^γ S_ε h} = ∑_{β ≤ γ} C(γ,β) i^{|β|} (∂^β_η σ_ε) · \widehat{v^{γ-β} h},

and `eq:P08-vSeps-comm` is the same identity with the `β = 0` term — the one that *is*
`S_ε(v^γ h)` — moved to the other side.

## Gate G4-A: why the `h` side stays on the Fourier side and the `σ_ε` side does not

This is the whole design of the file, and it is a **human-gated route decision** (`G4-A`), not a
mid-run one. See `Gevrey/Nonlinear/VelocityWeight.lean`'s tripwire.

The induction is on `n = |γ|`, applying `eq:P08-calculus` **only at `|δ| = 1`**
(`srcFourier_velocityMul_eq_deriv`) at each step. Concretely, one step of the induction needs two
different "peel one derivative" facts, and they are peeled on opposite sides:

* on the symbol side, `∂_{η_i}(∂^β_η σ_ε) = ∂^{β+e_i}_η σ_ε`
  (`CoordSobolev.euclidCoordDerivFamily_add_single`). This **is** Clairaut, and it is affordable
  only because `σ_ε` is a Gaussian and so `C^∞` for free (`contDiff_sepsSymbol`);
* on the profile side, `i ∂_{η_i} \widehat{v^δ h} = \widehat{v^{δ+e_i} h}`, which is
  `eq:P08-calculus` at order one and needs **no** Clairaut and **no** smoothness of `ĥ` beyond
  what the velocity moments of `h` already give.

The tex's own route (`G4-B`) would instead prove `\widehat{v^γ u} = i^{|γ|}∂^γ_η û` at a bare
multi-index and then apply a multi-index Leibniz rule to `∂^γ_η(σ_ε · û)`. That needs the profile
side's peel too — and at finite order, where Mathlib has permutation symmetry of `iteratedFDeriv`
only for analytic functions. It was measured, priced at +250–400 lines, and rejected; it would
also fire `MATH-P07-wordindex` and force `ĥ ∈ C^∞`. **Nothing below proves the bare-multi-index
frequency-derivative rule, and nothing below builds a general multi-index Leibniz rule.**

## The statement is fibrewise, and that is not a weakening

`eq:P08-vSeps` is an identity between mixed coefficient fields. It is stated here one lattice mode
`k` at a time, in terms of the velocity transform `Background.srcFourier` of the `k`-th
torus-Fourier fiber, because `VelocityWeight.lean`'s
`srcCoeffIntegral_eq_srcFourier_fiberCoeff` reaches only the right-hand side of `eq:P08-calculus`:
commuting `v_j` past `fiberCoeff` needs `v_j · F ∈ L²`, which the fibrewise route is chosen to
avoid. Every consumer of this expansion (`lem:P08-vSeps-norm`, `lem:P08-H1`) uses norms that are
themselves fibrewise — `fiberL2` depends only on `F k` — so the mixed statement follows from this
one by `funext k` at the point of use, with no bridge.

The two functions `φ` and `ψ` are the mode-`k` fibers of `h` and of `S_ε h`, and `hSeps` is the
one relation between them that `def:P08-Seps` supplies: `\widehat{S_ε h}(k,·) = σ_ε(k,·)ĥ(k,·)`.

Everything below is *universally quantified* over a witness `ψ` satisfying `hSeps`, which is **more
general** than the source's determined `S_ε h` and is not a weakening.

⚠️ **`hSeps` IS dischargeable, as of 2026-08-07 — corrected here.** This paragraph used to read
"`hSeps` is not dischargeable from anything in this repository", on the grounds that
`FieldTrace.Seps` is coefficient-side only, that there is no physical-space `S_ε`, and that there is
no velocity-side inverse transform. **The last two were never needed.**
`Nonlinear.srcFourier_fiberCoeff_of_srcRealizes` (`Gevrey/Nonlinear/SepsWitness.lean`) discharges it
from the `L²` element the bounded-multiplier theorem produces at the dilated symbol, using only
`σ_ε ≤ 1` — the symbol is *bounded*, so `exists_unique_realizes_of_bound` applies to it, and no
differentiation appears anywhere. `exists_seps_fibre_pair` packages the triple.

What genuinely remains is smaller and is one hypothesis: `Integrable (fiberCoeff Ψ k)`, which the
construction cannot supply because `Ψ` is only an `L²` class, and which is load-bearing because
`srcRealizes` gives the identity only a.e. in the frequency while `hSeps` is pointwise — the upgrade
is by continuity. That is the register entry `MATH-P08-Seps-fibre-L1`, and a consumer must still
instantiate the triple at `f_ε`.

Which consumer, as of 2026-08-07: **not** blueprint items 65 or 67, both of which have landed
without it. Item 65 (`Nonlinear/Commutator.lean`) takes a `PacketCFourier` and never touches this
expansion; item 67 (`lem:P08-leibniz`, `Nonlinear/Decomposition.lean`) is a physical-space
differentiation identity that mentions no `S_ε` at all and carries `deps: []`. The obligation falls
to item 69, which landed 2026-08-07 (`Nonlinear.decomposition`) still carrying `hSeps` as a
hypothesis, twice — Steps 1 and 3 each need one instance; item 68 (`lem:P08-L2`,
`Nonlinear/Decomposition/L2.lean`) landed 2026-08-07 but carries the `S_ε` link as the explicit
hypothesis `hSeps` rather than instantiating the pair. `Nonlinear/SepsWitness.lean` builds the pair
from any `L²` profile up to two `L¹` fibre hypotheses (`MATH-P08-Seps-fibre-L1`), so what is left
is those hypotheses and the instantiation at `f_ε`.

## The combinatorics is elsewhere

Pascal's rule for `C(γ,β) = ∏_j C(γ_j,β_j)` and the reindexing of `∑_{β ≤ γ+e_i}` into two sums
over `Finset.Iic γ` are `MultiIndex.prod_choose_add_single` and `MultiIndex.sum_Iic_add_single`,
in `Base/MultiIndex.lean`, stated over an opaque `AddCommMonoid`. That is deliberate: truncated
`ℕ` subtraction is the one hazard of this induction (`β - e_i = β` when `β i = 0`,
`(γ+e_i) - β ≠ (γ-β)+e_i` when `β i > γ i`), and keeping it in a file with no analysis in it is
what makes the two failure modes debuggable separately.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-vSeps` (`eq:P08-vSeps`) at a
general multi-index, and `eq:P08-vSeps-comm`.
-/

namespace LandauDamping.Nonlinear

open CylinderFourier CoordSobolev FieldTrace MeasureTheory MultiIndex
open scoped ContDiff

variable {d : ℕ}

/-! ## The velocity monomial `v^γ` -/

/-- **The velocity monomial `v^γ = ∏_j v_j^{γ_j}`**, complex-valued.

This is the exact term `Background.calculus_deriv_fourier_multiIndex` and
`calculus_fourier_velocityMonomial` already carry, so nothing has to be converted at the call
site. (`RegularizedVP.Carrier.vMonomial` is the real-valued analogue in an unrelated tree; it is
not imported here, and neither definition wraps the other.) -/
noncomputable def velocityMonomial (γ : Fin d → ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ j, ((v j : ℝ) : ℂ) ^ γ j

@[simp]
theorem velocityMonomial_zero (v : EuclideanSpace ℝ (Fin d)) :
    velocityMonomial (fun _ => 0) v = 1 := by
  rw [velocityMonomial]
  simp

/-- Peeling one velocity factor off the monomial: `v^{γ+e_i} = v_i · v^γ`. This is the only
algebraic fact about `velocityMonomial` the induction uses. -/
theorem velocityMonomial_add_single (γ : Fin d → ℕ) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    velocityMonomial (γ + Pi.single i 1) v = ((v i : ℝ) : ℂ) * velocityMonomial γ v := by
  classical
  have hsplit : ∀ F : Fin d → ℂ, (∏ j, F j) = F i * ∏ j ∈ Finset.univ.erase i, F j :=
    fun F => (Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i)).symm
  have hi : (γ + Pi.single i 1 : Fin d → ℕ) i = γ i + 1 := by simp
  have hrest : (∏ j ∈ Finset.univ.erase i,
      ((v j : ℝ) : ℂ) ^ (γ + Pi.single i 1 : Fin d → ℕ) j)
      = ∏ j ∈ Finset.univ.erase i, ((v j : ℝ) : ℂ) ^ γ j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    have hval : (γ + Pi.single i 1 : Fin d → ℕ) j = γ j := by
      simp [Pi.single_eq_of_ne hne]
    rw [hval]
  have hL : (∏ j, ((v j : ℝ) : ℂ) ^ (γ + Pi.single i 1 : Fin d → ℕ) j)
      = ((v i : ℝ) : ℂ) ^ (γ i + 1)
        * ∏ j ∈ Finset.univ.erase i, ((v j : ℝ) : ℂ) ^ γ j := by
    refine (hsplit _).trans ?_
    rw [hi, hrest]
  have hR : (∏ j, ((v j : ℝ) : ℂ) ^ γ j)
      = ((v i : ℝ) : ℂ) ^ γ i * ∏ j ∈ Finset.univ.erase i, ((v j : ℝ) : ℂ) ^ γ j :=
    hsplit _
  rw [velocityMonomial, velocityMonomial, hL, hR, pow_succ]
  ring

theorem continuous_velocityMonomial (γ : Fin d → ℕ) :
    Continuous (velocityMonomial γ : EuclideanSpace ℝ (Fin d) → ℂ) := by
  have hfun : (velocityMonomial γ : EuclideanSpace ℝ (Fin d) → ℂ)
      = fun v => ∏ j, ((v j : ℝ) : ℂ) ^ γ j := rfl
  rw [hfun]
  refine continuous_finsetProd _ fun j _ => ?_
  exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j)).pow (γ j)

/-- `|v^γ| ≤ ‖v‖^{|γ|}`: each coordinate is bounded by the `ℓ²` norm. -/
theorem norm_velocityMonomial_le (γ : Fin d → ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖velocityMonomial γ v‖ ≤ ‖v‖ ^ (∑ j, γ j) := by
  rw [velocityMonomial, norm_prod]
  have hstep : ∀ j : Fin d, ‖((v j : ℝ) : ℂ) ^ γ j‖ ≤ ‖v‖ ^ γ j := by
    intro j
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (CylinderFourier.abs_apply_le_norm v j) (γ j)
  calc (∏ j, ‖((v j : ℝ) : ℂ) ^ γ j‖)
      ≤ ∏ j, ‖v‖ ^ γ j :=
        Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hstep j)
    _ = ‖v‖ ^ (∑ j, γ j) := Finset.prod_pow_eq_pow_sum _ _ _

theorem aestronglyMeasurable_velocityMonomial_mul (δ : Fin d → ℕ)
    {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hum : AEStronglyMeasurable u (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (fun v => velocityMonomial δ v * u v)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (continuous_velocityMonomial δ).aestronglyMeasurable.mul hum

/-- **Velocity moments transfer to the weighted profile.** If `‖v‖^p‖u‖ ∈ L¹` for every
`p ≤ N`, then `‖v‖^p‖v^δ u‖ ∈ L¹` whenever `p + |δ| ≤ N`: the monomial costs exactly `|δ|`
moments and nothing else.

This is the bookkeeping that lets the induction of `eq:P08-vSeps` inherit its integrability
hypothesis at one lower order at every step. -/
theorem integrable_norm_pow_mul_velocityMonomial_mul {N : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ∀ p : ℕ, p ≤ N →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖u v‖))
    (hum : AEStronglyMeasurable u (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (δ : Fin d → ℕ) (p : ℕ) (hp : p + ∑ j, δ j ≤ N) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ p * ‖velocityMonomial δ v * u v‖) := by
  have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ (p + ∑ j, δ j) * ‖u v‖) := hu _ hp
  have hmeas : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ p * ‖velocityMonomial δ v * u v‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (((continuous_norm.comp continuous_id).pow p).aestronglyMeasurable).mul
      (aestronglyMeasurable_velocityMonomial_mul δ hum).norm
  refine hdom.mono' hmeas ?_
  filter_upwards with v
  have hbound : ‖v‖ ^ p * ‖velocityMonomial δ v * u v‖
      ≤ ‖v‖ ^ (p + ∑ j, δ j) * ‖u v‖ := by
    rw [norm_mul, pow_add]
    have h1 : ‖v‖ ^ p * (‖velocityMonomial δ v‖ * ‖u v‖)
        ≤ ‖v‖ ^ p * (‖v‖ ^ (∑ j, δ j) * ‖u v‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (norm_velocityMonomial_le δ v) (norm_nonneg _))
        (by positivity)
    calc ‖v‖ ^ p * (‖velocityMonomial δ v‖ * ‖u v‖)
        ≤ ‖v‖ ^ p * (‖v‖ ^ (∑ j, δ j) * ‖u v‖) := h1
      _ = ‖v‖ ^ p * ‖v‖ ^ (∑ j, δ j) * ‖u v‖ := by ring
  have hnn : (0 : ℝ) ≤ ‖v‖ ^ p * ‖velocityMonomial δ v * u v‖ := by positivity
  rwa [Real.norm_of_nonneg hnn]

/-! ## `\widehat{v^δ u}`, and the two facts the induction needs about it -/

/-- **`\widehat{v^δ u}`**, the velocity transform of the monomial-weighted profile: the object the
right-hand side of `eq:P08-vSeps` applies the multiplier `∂^β_η σ_ε` to. -/
noncomputable def srcFourierVelocityMul (δ : Fin d → ℕ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  Background.srcFourier (fun v => velocityMonomial δ v * u v)

theorem srcFourierVelocityMul_apply (δ : Fin d → ℕ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) :
    srcFourierVelocityMul δ u η
      = Background.srcFourier (fun v => velocityMonomial δ v * u v) η :=
  rfl

@[simp]
theorem srcFourierVelocityMul_zero (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    srcFourierVelocityMul (fun _ => 0) u = Background.srcFourier u := by
  rw [srcFourierVelocityMul]
  congr 1
  funext v
  rw [velocityMonomial_zero, one_mul]

/-- `\widehat{v^δ u}` is differentiable in the velocity frequency, from one velocity moment above
`|δ|`. `Background.calculus_contDiff_srcFourier` at `N = 1` applied to `v^δ u`. -/
theorem differentiableAt_srcFourierVelocityMul (δ : Fin d → ℕ)
    {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ∀ p : ℕ, p ≤ 1 + ∑ j, δ j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖u v‖))
    (hum : AEStronglyMeasurable u (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (srcFourierVelocityMul δ u) η := by
  have hint : ∀ p : ℕ, p ≤ 1 → Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ p * ‖velocityMonomial δ v * u v‖) :=
    fun p hp => integrable_norm_pow_mul_velocityMonomial_mul hu hum δ p (by omega)
  have hcd : ContDiff ℝ ((1 : ℕ) : ℕ∞)
      (Background.srcFourier (fun v => velocityMonomial δ v * u v)) :=
    Background.calculus_contDiff_srcFourier _ hint
  exact (hcd.differentiable (by simp)) η

/-- **`eq:P08-calculus` at `|δ| = 1`, applied to a monomial-weighted profile**:

    \widehat{v^{δ+e_i} u}(η) = i ∂_{η_i} \widehat{v^δ u}(η).

This is the *only* Fourier-side input of the whole expansion, and it is used only at order one —
which is exactly what gate `G4-A` buys. -/
theorem srcFourierVelocityMul_add_single (δ : Fin d → ℕ) (i : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ∀ p : ℕ, p ≤ 1 + ∑ j, δ j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖u v‖))
    (hum : AEStronglyMeasurable u (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : EuclideanSpace ℝ (Fin d)) :
    srcFourierVelocityMul (δ + Pi.single i 1) u η
      = Complex.I * euclidCoordDerivX i (srcFourierVelocityMul δ u) η := by
  have hint : ∀ p : ℕ, p ≤ 1 → Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ p * ‖velocityMonomial δ v * u v‖) :=
    fun p hp => integrable_norm_pow_mul_velocityMonomial_mul hu hum δ p (by omega)
  have hmeas : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) =>
      velocityMonomial δ v * u v) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    aestronglyMeasurable_velocityMonomial_mul δ hum
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) =>
      velocityMonomial (δ + Pi.single i 1) v * u v)
      = fun v => ((v i : ℝ) : ℂ) * (velocityMonomial δ v * u v) := by
    funext v
    rw [velocityMonomial_add_single, mul_assoc]
  calc srcFourierVelocityMul (δ + Pi.single i 1) u η
      = Background.srcFourier (fun v => ((v i : ℝ) : ℂ) * (velocityMonomial δ v * u v)) η := by
        rw [srcFourierVelocityMul_apply, hfun]
    _ = Complex.I * euclidCoordDerivX i (srcFourierVelocityMul δ u) η :=
        srcFourier_velocityMul_eq_deriv _ hint hmeas i η

/-! ## `eq:P08-vSeps` -/

/-- **`lem:P08-vSeps` / `eq:P08-vSeps`**, at a general multi-index `γ`:

    \widehat{v^γ S_ε h}(k,η)
      = ∑_{β ≤ γ} C(γ,β) i^{|β|} (∂^β_η σ_ε)(k,η) · \widehat{v^{γ-β} h}(k,η),

with `C(γ,β) = multiChoose γ β = ∏_j C(γ_j,β_j)` and `β − γ` pointwise truncated `ℕ`
subtraction. Read through `def:P08-mult` the `β`-th summand is `T_{∂^β_ησ_ε}` applied to
`\widehat{v^{γ-β}h}`, which is the source's own display.

`φ` and `ψ` are the mode-`k` fibers of `h` and of `S_ε h`; `hSeps` is `def:P08-Seps` on that
fiber, `\widehat{S_ε h}(k,·) = σ_ε(k,·)·ĥ(k,·)`. See the module docstring for why the statement is
fibrewise and why that costs nothing downstream.

**Regime.** Every `d`, every `ε` (no sign hypothesis — `σ_ε`'s smoothness needs none), every mode
`k`, every multi-index `γ`, every `η`. The velocity-moment hypotheses are required at **every**
order `p ≤ |γ|`, which is what licenses each inductive step; they are inherited at one lower order
as the induction descends. They are the repository's disclosed form of the source's `⟨v⟩^{|γ|}u ∈
L¹`, unchanged from `Background.calculus_deriv_fourier`.

**Route: gate `G4-A`.** Induction on `|γ|`, with `eq:P08-calculus` invoked only at `|δ| = 1`. No
bare-multi-index frequency-derivative rule and no general multi-index Leibniz rule appears; see
the module docstring. -/
theorem srcFourierVelocityMul_sepsSymbol_expand (ε : ℝ) (k : Fin d → ℤ) (γ : Fin d → ℕ)
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ p : ℕ, p ≤ ∑ j, γ j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖φ v‖))
    (hφm : AEStronglyMeasurable φ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hψ : ∀ p : ℕ, p ≤ ∑ j, γ j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖ψ v‖))
    (hψm : AEStronglyMeasurable ψ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Background.srcFourier ψ ζ = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier φ ζ)
    (η : EuclideanSpace ℝ (Fin d)) :
    srcFourierVelocityMul γ ψ η
      = ∑ β ∈ Finset.Iic γ, (multiChoose γ β : ℂ) * Complex.I ^ (∑ j, β j)
          * ((euclidCoordDerivFamily
              (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η : ℝ) : ℂ)
          * srcFourierVelocityMul (γ - β) φ η := by
  classical
  -- Smoothness of the symbol's derivative family, on both the real and the complex side.
  have hcdS : ∀ β : Fin d → ℕ, ContDiff ℝ ∞
      (euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β) :=
    fun β => contDiff_euclidCoordDerivFamily β (contDiff_sepsSymbol (n := d) ε k)
  have hdiffSr : ∀ (β : Fin d → ℕ) (ζ : EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ
      (euclidCoordDerivFamily (fun z : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k z) β) ζ :=
    fun β ζ => ((hcdS β).differentiable (by simp)) ζ
  have hdiffS : ∀ (β : Fin d → ℕ) (ζ : EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin d) =>
        ((euclidCoordDerivFamily
          (fun w : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k w) β z : ℝ) : ℂ)) ζ :=
    fun β ζ => Complex.ofRealCLM.differentiableAt.comp ζ (hdiffSr β ζ)
  have hpeel : ∀ (β : Fin d → ℕ) (i : Fin d) (ζ : EuclideanSpace ℝ (Fin d)),
      euclidCoordDerivX i (fun z : EuclideanSpace ℝ (Fin d) =>
          ((euclidCoordDerivFamily
            (fun w : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k w) β z : ℝ) : ℂ)) ζ
        = ((euclidCoordDerivFamily
            (fun w : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k w)
              (β + Pi.single i 1) ζ : ℝ) : ℂ) := by
    intro β i ζ
    rw [euclidCoordDerivX_ofReal i ζ (hdiffSr β ζ),
      euclidCoordDerivFamily_add_single β i (contDiff_sepsSymbol (n := d) ε k)]
  suffices H : ∀ n : ℕ, ∀ c : Fin d → ℕ, (∑ j, c j) = n →
      (∀ p : ℕ, p ≤ n → Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖φ v‖)) →
      (∀ p : ℕ, p ≤ n → Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖ψ v‖)) →
      ∀ ξ : EuclideanSpace ℝ (Fin d), srcFourierVelocityMul c ψ ξ
        = ∑ β ∈ Finset.Iic c, (multiChoose c β : ℂ) * Complex.I ^ (∑ j, β j)
            * ((euclidCoordDerivFamily
                (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β ξ : ℝ) : ℂ)
            * srcFourierVelocityMul (c - β) φ ξ by
    exact H (∑ j, γ j) γ rfl hφ hψ η
  intro n
  induction n with
  | zero =>
    intro c hc _ _ ξ
    have hc0 : c = fun _ => 0 := by
      funext j
      have hle : c j ≤ ∑ l, c l :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    subst hc0
    have hIic : Finset.Iic (fun _ => 0 : Fin d → ℕ) = {fun _ => 0} := by
      ext β
      rw [mem_Iic_pi, Finset.mem_singleton]
      constructor
      · intro h
        funext j
        exact Nat.le_zero.mp (h j)
      · intro h j
        rw [h]
    have hsub : ((fun _ => 0 : Fin d → ℕ) - (fun _ => 0 : Fin d → ℕ)) = fun _ => 0 := by
      funext j
      simp
    rw [hIic, Finset.sum_singleton, multiChoose_self_zero, hsub,
      srcFourierVelocityMul_zero, srcFourierVelocityMul_zero,
      euclidCoordDerivFamily_zero, hSeps ξ]
    simp
  | succ n ih =>
    intro c hc hφ' hψ' ξ
    obtain ⟨i, hi⟩ : ∃ i, 0 < c i := by
      by_contra hcon
      simp only [not_exists, not_lt, Nat.le_zero] at hcon
      have hz : ∑ j, c j = 0 := Finset.sum_eq_zero fun j _ => hcon j
      omega
    set c' : Fin d → ℕ := Function.update c i (c i - 1) with hc'
    have hsplit : c = c' + Pi.single i (1 : ℕ) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [hc', Pi.add_apply, Function.update_self, Pi.single_eq_same]
        omega
      · simp [hc', Pi.add_apply, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    have hsum' : (∑ j, c' j) = n := by
      have hupd : (∑ j, c' j) = (c i - 1) + ∑ j ∈ Finset.univ \ {i}, c j := by
        rw [hc']; exact Finset.sum_update_of_mem (Finset.mem_univ i) c (c i - 1)
      have hcsum : (∑ j, c j) = c i + ∑ j ∈ Finset.univ \ {i}, c j := by
        rw [← Finset.sum_update_of_mem (Finset.mem_univ i) c (c i)]
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp [Function.update_self]
        · simp [Function.update_of_ne hj]
      omega
    -- The two velocity-moment budgets, at the two orders the step consumes.
    have hφ'' : ∀ p : ℕ, p ≤ n →
        Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖φ v‖) :=
      fun p hp => hφ' p (by omega)
    have hψ'' : ∀ p : ℕ, p ≤ n →
        Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖ψ v‖) :=
      fun p hp => hψ' p (by omega)
    have hIH := ih c' hsum' hφ'' hψ''
    -- `|c' - β| ≤ |c'|`, the budget for every profile factor on the right.
    have hsubdeg : ∀ β : Fin d → ℕ, (∑ j, (c' - β) j) ≤ ∑ j, c' j := by
      intro β
      refine Finset.sum_le_sum fun j _ => ?_
      exact Nat.sub_le _ _
    have hφB : ∀ β : Fin d → ℕ, ∀ p : ℕ, p ≤ 1 + ∑ j, (c' - β) j →
        Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖φ v‖) := by
      intro β p hp
      have := hsubdeg β
      exact hφ' p (by omega)
    have hdiffB : ∀ β : Fin d → ℕ,
        DifferentiableAt ℝ (srcFourierVelocityMul (c' - β) φ) ξ :=
      fun β => differentiableAt_srcFourierVelocityMul (c' - β) (hφB β) hφm ξ
    -- Step 1: one velocity factor comes off the left, as `eq:P08-calculus` at order one.
    have hA : srcFourierVelocityMul c ψ ξ
        = Complex.I * euclidCoordDerivX i (srcFourierVelocityMul c' ψ) ξ := by
      rw [hsplit]
      exact srcFourierVelocityMul_add_single c' i (fun p hp => hψ' p (by omega)) hψm ξ
    -- Step 2: the induction hypothesis, as an identity of functions of the frequency.
    have hfun : srcFourierVelocityMul c' ψ
        = fun ζ : EuclideanSpace ℝ (Fin d) =>
            ∑ β ∈ Finset.Iic c', ((multiChoose c' β : ℂ) * Complex.I ^ (∑ j, β j))
              * (((euclidCoordDerivFamily
                  (fun z : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k z) β ζ : ℝ) : ℂ)
                * srcFourierVelocityMul (c' - β) φ ζ) := by
      funext ζ
      rw [hIH ζ]
      refine Finset.sum_congr rfl fun β _ => ?_
      ring
    -- Step 3: differentiate the sum term by term, and each term by the product rule.
    have hdiffG : ∀ β ∈ Finset.Iic c', DifferentiableAt ℝ
        (fun ζ : EuclideanSpace ℝ (Fin d) =>
          ((multiChoose c' β : ℂ) * Complex.I ^ (∑ j, β j))
            * (((euclidCoordDerivFamily
                (fun z : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k z) β ζ : ℝ) : ℂ)
              * srcFourierVelocityMul (c' - β) φ ζ)) ξ := by
      intro β _
      exact (differentiableAt_const _).mul ((hdiffS β ξ).mul (hdiffB β))
    have hterm : ∀ β ∈ Finset.Iic c',
        Complex.I * euclidCoordDerivX i
            (fun ζ : EuclideanSpace ℝ (Fin d) =>
              ((multiChoose c' β : ℂ) * Complex.I ^ (∑ j, β j))
                * (((euclidCoordDerivFamily
                    (fun z : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k z) β ζ : ℝ) : ℂ)
                  * srcFourierVelocityMul (c' - β) φ ζ)) ξ
          = (∏ j, Nat.choose (c' j) (β j)) •
              (Complex.I ^ (∑ j, (β + Pi.single i 1 : Fin d → ℕ) j)
                * ((euclidCoordDerivFamily
                    (fun z : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k z)
                      (β + Pi.single i 1) ξ : ℝ) : ℂ)
                * srcFourierVelocityMul (c - (β + Pi.single i 1)) φ ξ)
            + (∏ j, Nat.choose (c' j) (β j)) •
              (Complex.I ^ (∑ j, β j)
                * ((euclidCoordDerivFamily
                    (fun z : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k z) β ξ : ℝ) : ℂ)
                * srcFourierVelocityMul (c - β) φ ξ) := by
      intro β hβ
      have hβle : ∀ j, β j ≤ c' j := mem_Iic_pi.mp hβ
      -- the two index identities, both places truncated subtraction could bite
      have hidx1 : c - (β + Pi.single i (1 : ℕ)) = c' - β := by
        rw [hsplit]
        exact add_single_sub_add_single c' β i
      have hidx2 : c - β = (c' - β) + Pi.single i (1 : ℕ) := by
        rw [hsplit]
        exact add_single_sub_of_le hβle i
      have hdeg : (∑ j, (β + Pi.single i (1 : ℕ) : Fin d → ℕ) j) = (∑ j, β j) + 1 :=
        sum_add_single β i
      -- the profile factor gains one velocity power
      have hB : Complex.I * euclidCoordDerivX i (srcFourierVelocityMul (c' - β) φ) ξ
          = srcFourierVelocityMul ((c' - β) + Pi.single i (1 : ℕ)) φ ξ :=
        (srcFourierVelocityMul_add_single (c' - β) i (hφB β) hφm ξ).symm
      have hdiffprod : DifferentiableAt ℝ
          (fun ζ : EuclideanSpace ℝ (Fin d) =>
            ((euclidCoordDerivFamily
              (fun z : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k z) β ζ : ℝ) : ℂ)
              * srcFourierVelocityMul (c' - β) φ ζ) ξ :=
        (hdiffS β ξ).mul (hdiffB β)
      rw [euclidCoordDerivX_const_mul i _ ξ hdiffprod,
        euclidCoordDerivX_mul i ξ (hdiffS β ξ) (hdiffB β), hpeel β i ξ,
        hidx1, hidx2, hdeg, nsmul_eq_mul, nsmul_eq_mul, pow_succ]
      rw [show ((∏ j, Nat.choose (c' j) (β j) : ℕ) : ℂ) = (multiChoose c' β : ℂ) from rfl]
      have hBmul : Complex.I * (((euclidCoordDerivFamily
          (fun z : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k z) β ξ : ℝ) : ℂ)
            * euclidCoordDerivX i (srcFourierVelocityMul (c' - β) φ) ξ)
          = ((euclidCoordDerivFamily
              (fun z : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k z) β ξ : ℝ) : ℂ)
            * srcFourierVelocityMul ((c' - β) + Pi.single i (1 : ℕ)) φ ξ := by
        rw [← hB]
        ring
      linear_combination ((multiChoose c' β : ℂ) * Complex.I ^ (∑ j, β j)) * hBmul
    -- Step 4: the combinatorial reindexing, which is where Pascal's rule is spent.
    have hcomb := sum_Iic_add_single (M := ℂ) c' i
      (fun β => Complex.I ^ (∑ j, β j)
        * ((euclidCoordDerivFamily
            (fun z : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k z) β ξ : ℝ) : ℂ)
        * srcFourierVelocityMul (c - β) φ ξ)
    have hRHS : (∑ β ∈ Finset.Iic c, (multiChoose c β : ℂ) * Complex.I ^ (∑ j, β j)
          * ((euclidCoordDerivFamily
              (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β ξ : ℝ) : ℂ)
          * srcFourierVelocityMul (c - β) φ ξ)
        = ∑ β ∈ Finset.Iic c, (∏ j, Nat.choose (c j) (β j)) •
            (Complex.I ^ (∑ j, β j)
              * ((euclidCoordDerivFamily
                  (fun z : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k z) β ξ : ℝ) : ℂ)
              * srcFourierVelocityMul (c - β) φ ξ) := by
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [nsmul_eq_mul]
      rw [show ((∏ j, Nat.choose (c j) (β j) : ℕ) : ℂ) = (multiChoose c β : ℂ) from rfl]
      ring
    rw [hRHS, hA, hfun, euclidCoordDerivX_sum i (Finset.Iic c')
      (fun β ζ => ((multiChoose c' β : ℂ) * Complex.I ^ (∑ j, β j))
        * (((euclidCoordDerivFamily
            (fun z : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k z) β ζ : ℝ) : ℂ)
          * srcFourierVelocityMul (c' - β) φ ζ)) ξ hdiffG,
      Finset.mul_sum]
    rw [← hsplit] at hcomb
    rw [hcomb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    exact hterm β hβ

/-! ## `eq:P08-vSeps-comm` -/

/-- **`eq:P08-vSeps-comm`.** The commutator form of `eq:P08-vSeps`: the `β = 0` term of the
expansion *is* `\widehat{S_ε(v^γ h)}`, so moving it to the other side gives

    \widehat{S_ε(v^γ h)} = \widehat{v^γ S_ε h}
      − ∑_{0 ≠ β ≤ γ} C(γ,β) i^{|β|} (∂^β_η σ_ε) · \widehat{v^{γ-β} h}.

The punctured sum is over `(Finset.Iic γ).erase 0`, and `multiChoose_self_zero` together with
`euclidCoordDerivFamily_zero` is what identifies the removed term with `σ_ε · \widehat{v^γ h}`.

Same regime and same hypotheses as `srcFourierVelocityMul_sepsSymbol_expand`; this is that
identity rearranged and nothing more. -/
theorem sepsSymbol_mul_srcFourierVelocityMul (ε : ℝ) (k : Fin d → ℤ) (γ : Fin d → ℕ)
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ p : ℕ, p ≤ ∑ j, γ j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖φ v‖))
    (hφm : AEStronglyMeasurable φ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hψ : ∀ p : ℕ, p ≤ ∑ j, γ j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖ψ v‖))
    (hψm : AEStronglyMeasurable ψ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Background.srcFourier ψ ζ = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier φ ζ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ((sepsSymbol ε k η : ℝ) : ℂ) * srcFourierVelocityMul γ φ η
      = srcFourierVelocityMul γ ψ η
        - ∑ β ∈ (Finset.Iic γ).erase (fun _ => 0),
            (multiChoose γ β : ℂ) * Complex.I ^ (∑ j, β j)
              * ((euclidCoordDerivFamily
                  (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η : ℝ) : ℂ)
              * srcFourierVelocityMul (γ - β) φ η := by
  classical
  have hmem : (fun _ => 0 : Fin d → ℕ) ∈ Finset.Iic γ := mem_Iic_pi.mpr fun j => Nat.zero_le _
  have hzero : γ - (fun _ => 0 : Fin d → ℕ) = γ := by
    funext j
    simp
  have hsplit : (∑ β ∈ Finset.Iic γ, (multiChoose γ β : ℂ) * Complex.I ^ (∑ j, β j)
        * ((euclidCoordDerivFamily
            (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η : ℝ) : ℂ)
        * srcFourierVelocityMul (γ - β) φ η)
      = ((multiChoose γ (fun _ => 0) : ℂ) * Complex.I ^ (∑ _j : Fin d, (0 : ℕ))
          * ((euclidCoordDerivFamily
              (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) (fun _ => 0) η : ℝ) : ℂ)
          * srcFourierVelocityMul (γ - (fun _ => 0)) φ η)
        + ∑ β ∈ (Finset.Iic γ).erase (fun _ => 0),
            (multiChoose γ β : ℂ) * Complex.I ^ (∑ j, β j)
              * ((euclidCoordDerivFamily
                  (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η : ℝ) : ℂ)
              * srcFourierVelocityMul (γ - β) φ η :=
    (Finset.add_sum_erase _ _ hmem).symm
  have hbase : (multiChoose γ (fun _ => 0) : ℂ) * Complex.I ^ (∑ _j : Fin d, (0 : ℕ))
      * ((euclidCoordDerivFamily
          (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) (fun _ => 0) η : ℝ) : ℂ)
      * srcFourierVelocityMul (γ - (fun _ => 0)) φ η
      = ((sepsSymbol ε k η : ℝ) : ℂ) * srcFourierVelocityMul γ φ η := by
    rw [multiChoose_self_zero, hzero, euclidCoordDerivFamily_zero]
    simp
  rw [srcFourierVelocityMul_sepsSymbol_expand ε k γ hφ hφm hψ hψm hSeps η, hsplit, hbase]
  ring

end LandauDamping.Nonlinear
