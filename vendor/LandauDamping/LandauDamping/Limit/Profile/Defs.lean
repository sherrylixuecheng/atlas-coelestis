import LandauDamping.Limit.CauchyRepair.Shear
import LandauDamping.Base.CoordSobolev.Leibniz
import LandauDamping.Base.FieldTrace.FieldBound.Assembly

/-!
# P10 Layer A — the operators `eq:reg-profile` is built from

The regularized profile equation

    ∂_t f_ε = -(𝓕_ε[f_ε] · ∇_v f⁰) - S_ε(𝓕_ε[f_ε] · 𝒟ₜ S_ε f_ε)

has, on the coefficient carrier `FieldTrace.MixedCoeffField d d`, every factor already named in
this repository **except two**: the streaming multiplier `𝒟ₜ` (the symbol `Nonlinear.dtSymbol` and
its shear invariance are landed, but nothing names the operator) and the coefficient-side
equilibrium gradient `∇_v f⁰`. This module supplies both, together with the two composite terms of
the equation and the collapse that the spatial homogeneity of `f⁰` buys.

## What is cited rather than rebuilt

* `shearDot` and its algebra — `Limit/CauchyRepair/Shear.lean` (P15a Layer A). **Never redefined
  here**; `GATE-B(a)` of `_formalization/p10_regprofile_coefficient_carrier.blueprint.md`.
* `Nonlinear.dtSymbol`, `Nonlinear.dtSymbol_shift` — `Gevrey/Nonlinear/Interface.lean`.
* `FieldTrace.Seps`, `fieldCoeff`, `densityTrace`, `Jeps`, `Pieps` —
  `Base/FieldTrace/Defs.lean`.
* `CoordSobolev.leibniz_iteratedCoordDerivX_coord_smul` — `Base/CoordSobolev/Leibniz.lean`, the
  `eq:P07-leibniz` engine of items 2 and 3.

## Two conventions this module fixes, and never revisits

* **`Complex.I` signs.** `Nonlinear.dtSymbol t k η j = i(η − t·k)_j` and
  `FieldTrace.fieldCoeff` carries `−i k_j Ŵ(k)`. The product of the two is `+k·(ξ − kτ)`, the
  source's `eq:P10-two-i`. Neither sign is "simplified" anywhere in `Limit/Profile/`; the single
  cancellation happens once, in `Limit/Profile/Mild.lean`'s trace items.
* **Truncated `ℕ` subtraction.** `α - Pi.single j 1` is `ℕ`-truncated: at `α j = 0` it returns
  `α`, and the offending term is killed only by its own coefficient `(α j : ℂ) = 0`. Items 2 and 3
  are stated with that in mind and `Moments.lean`'s `dtMoment_zero` discharges it once.

## Interval and regime

Every real `t` (no sign condition), every `d`, every `ε`, every kernel symbol `W`. Nothing in this
module is an inequality.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: `eq:reg-profile` / `def:P15-eqn`
(`:257–279`). `IntakeTex/P10_density_volterra_reduction_pedantic.tex`: `eq:P10-eqn` (`:540`),
`lem:P10-bg-symbol` (`:1718`). `eq:P07-leibniz` for items 2 and 3.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Three calculus helpers

All three are statements about `CoordSobolev.iteratedCoordDerivX` alone and carry no
Landau-damping object. They are here rather than in `Base/CoordSobolev/` because this packet
creates no `Base/` module (blueprint finding F6); register entry `PROM-P10-coordderiv-linear`
records them as promotion candidates. -/

/-- **`∂_x^α` is additive in the function.** Both summands must be `C^∞`, because
`iteratedCoordDerivX` is total (`fderiv`'s junk value `0` off the differentiable set), so the
identity is false for general summands.

Route: the landed `FieldTrace.iteratedCoordDerivX_clm` at the continuous linear map
`fst + snd : F × F →L[ℝ] F`, applied to the paired function `x ↦ (f x, g x)`; the two projections
recover the individual derivative families.

Faithfulness: exact (helper). -/
theorem iteratedCoordDerivX_add_fun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : Fin d → ℕ) {f g : X d → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    CoordSobolev.iteratedCoordDerivX α (fun x => f x + g x)
      = fun x => CoordSobolev.iteratedCoordDerivX α f x
          + CoordSobolev.iteratedCoordDerivX α g x := by
  have hpair : ContDiff ℝ ∞ (fun x : X d => (f x, g x)) := hf.prodMk hg
  have hfst : ∀ x : X d,
      (CoordSobolev.iteratedCoordDerivX α (fun y : X d => (f y, g y)) x).1
        = CoordSobolev.iteratedCoordDerivX α f x := fun x =>
    (FieldTrace.iteratedCoordDerivX_clm (ContinuousLinearMap.fst ℝ F F) hpair α x).symm
  have hsnd : ∀ x : X d,
      (CoordSobolev.iteratedCoordDerivX α (fun y : X d => (f y, g y)) x).2
        = CoordSobolev.iteratedCoordDerivX α g x := fun x =>
    (FieldTrace.iteratedCoordDerivX_clm (ContinuousLinearMap.snd ℝ F F) hpair α x).symm
  funext x
  have hsum := FieldTrace.iteratedCoordDerivX_clm
    (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F) hpair α x
  calc CoordSobolev.iteratedCoordDerivX α (fun y : X d => f y + g y) x
      = (CoordSobolev.iteratedCoordDerivX α (fun y : X d => (f y, g y)) x).1
          + (CoordSobolev.iteratedCoordDerivX α (fun y : X d => (f y, g y)) x).2 := hsum
    _ = CoordSobolev.iteratedCoordDerivX α f x
          + CoordSobolev.iteratedCoordDerivX α g x := by rw [hfst x, hsnd x]

/-- **A complex constant passes through `∂_x^α`.** The landed
`FieldTrace.iteratedCoordDerivX_const_smul` covers a *real* constant only; multiplication by a
complex scalar is still `ℝ`-linear, so `FieldTrace.iteratedCoordDerivX_clm` at
`c • ContinuousLinearMap.id ℝ ℂ` closes it.

Faithfulness: exact (helper). -/
theorem iteratedCoordDerivX_complex_const_mul (α : Fin d → ℕ) (c : ℂ) {G : X d → ℂ}
    (hG : ContDiff ℝ ∞ G) :
    CoordSobolev.iteratedCoordDerivX α (fun x => c * G x)
      = fun x => c * CoordSobolev.iteratedCoordDerivX α G x := by
  funext x
  exact FieldTrace.iteratedCoordDerivX_clm (c • ContinuousLinearMap.id ℝ ℂ) hG α x

/-- **The finite-order form of `iteratedCoordDerivX_add_fun`**: additivity of `∂_x^α` needs only
`|α|` orders of smoothness on each summand, no Clairaut. Added for
`MATH-R9-limit-class-membership`, whose `ε`-limit fibres are finitely differentiable only.

Faithfulness: exact (helper). -/
theorem iteratedCoordDerivX_add_fun_of_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : Fin d → ℕ) {N : ℕ} {f g : X d → F} (hf : ContDiff ℝ (N : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (N : WithTop ℕ∞) g) (hN : (∑ i, α i) ≤ N) :
    CoordSobolev.iteratedCoordDerivX α (fun x => f x + g x)
      = fun x => CoordSobolev.iteratedCoordDerivX α f x
          + CoordSobolev.iteratedCoordDerivX α g x := by
  have hpair : ContDiff ℝ (N : WithTop ℕ∞) (fun x : X d => (f x, g x)) := hf.prodMk hg
  have hfst : ∀ x : X d,
      (CoordSobolev.iteratedCoordDerivX α (fun y : X d => (f y, g y)) x).1
        = CoordSobolev.iteratedCoordDerivX α f x := fun x =>
    (FieldTrace.iteratedCoordDerivX_clm_of_le (ContinuousLinearMap.fst ℝ F F) hpair α hN x).symm
  have hsnd : ∀ x : X d,
      (CoordSobolev.iteratedCoordDerivX α (fun y : X d => (f y, g y)) x).2
        = CoordSobolev.iteratedCoordDerivX α g x := fun x =>
    (FieldTrace.iteratedCoordDerivX_clm_of_le (ContinuousLinearMap.snd ℝ F F) hpair α hN x).symm
  funext x
  have hsum := FieldTrace.iteratedCoordDerivX_clm_of_le
    (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F) hpair α hN x
  calc CoordSobolev.iteratedCoordDerivX α (fun y : X d => f y + g y) x
      = (CoordSobolev.iteratedCoordDerivX α (fun y : X d => (f y, g y)) x).1
          + (CoordSobolev.iteratedCoordDerivX α (fun y : X d => (f y, g y)) x).2 := hsum
    _ = CoordSobolev.iteratedCoordDerivX α f x
          + CoordSobolev.iteratedCoordDerivX α g x := by rw [hfst x, hsnd x]

/-- **The finite-order form of `iteratedCoordDerivX_complex_const_mul`.**

Faithfulness: exact (helper). -/
theorem iteratedCoordDerivX_complex_const_mul_of_le (α : Fin d → ℕ) (c : ℂ) {N : ℕ} {G : X d → ℂ}
    (hG : ContDiff ℝ (N : WithTop ℕ∞) G) (hN : (∑ i, α i) ≤ N) :
    CoordSobolev.iteratedCoordDerivX α (fun x => c * G x)
      = fun x => c * CoordSobolev.iteratedCoordDerivX α G x := by
  funext x
  exact FieldTrace.iteratedCoordDerivX_clm_of_le (c • ContinuousLinearMap.id ℝ ℂ) hG α hN x


/-- **`eq:P07-leibniz` in `ℂ`, with the real scalar action spelled as multiplication.**

    ∂_x^α (x_j · f) (x) = x_j · ∂_x^α f (x) + α_j · ∂_x^{α − e_j} f (x) .

This is `CoordSobolev.leibniz_iteratedCoordDerivX_coord_smul` at `F = ℂ`, with both `ℝ`-scalar
actions turned into complex multiplication. The restatement is **not decoration**: the landed
lemma is proved for a general normed space, so at `F = ℂ` its `•` carries the `NormedSpace ℝ ℂ`
scalar action rather than `ℂ`'s own, and `rw` cannot see through the difference
(`AGENTS.md`'s measured hazard). The `calc` below closes it by `exact`, which checks defeq.

`α - Pi.single j 1` is truncated `ℕ` subtraction; at `α j = 0` the second summand dies by its own
coefficient rather than by a case split.

Faithfulness: exact (helper). -/
theorem iteratedCoordDerivX_coord_mul_complex (α : Fin d → ℕ) (j : Fin d) {f : X d → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : X d) :
    CoordSobolev.iteratedCoordDerivX α (fun z : X d => ((z j : ℝ) : ℂ) * f z) x
      = ((x j : ℝ) : ℂ) * CoordSobolev.iteratedCoordDerivX α f x
          + (α j : ℂ) * CoordSobolev.iteratedCoordDerivX (α - Pi.single j 1) f x := by
  have hleib := congrFun
    (CoordSobolev.leibniz_iteratedCoordDerivX_coord_smul (F := ℂ) α j hf) x
  calc CoordSobolev.iteratedCoordDerivX α (fun z : X d => ((z j : ℝ) : ℂ) * f z) x
      = (x j : ℝ) • CoordSobolev.iteratedCoordDerivX α f x
          + ((α j : ℕ) : ℝ)
              • CoordSobolev.iteratedCoordDerivX (α - Pi.single j 1) f x := hleib
    _ = ((x j : ℝ) : ℂ) * CoordSobolev.iteratedCoordDerivX α f x
          + (α j : ℂ) * CoordSobolev.iteratedCoordDerivX (α - Pi.single j 1) f x := by
        rw [Complex.real_smul, Complex.real_smul]
        push_cast
        ring

/-! ## Item 1 — `𝒟ₜ` on the coefficient carrier -/

/-- **Item 1 — `𝒟ₜ = ∇_v − t∇_z` on the coefficient carrier.**

On `MixedCoeffField d d` the streaming operator is multiplication by `Nonlinear.dtSymbol`,
componentwise:

    (dtMul t a)_j (k, η) = i(η − t·k)_j · a(k, η) .

This is `def:P08-field`'s own description of `𝒟ₜ` ("a Fourier multiplier with symbol `i(η − tk)`
componentwise"). The repository already had the symbol and its shear invariance
(`Nonlinear.dtSymbol_shift`) but **no name for the operator**, which is why `eq:reg-profile` could
not be written down; this is that name.

Faithfulness: exact — the coefficient-side counterpart of `Nonlinear.IsDtCoeff`
(`Gevrey/Nonlinear/Interface.lean`), which says the same thing about a `CylinderL2` element
through a naming equation. Here it is a definition, because the carrier *is* the coefficients. -/
def dtMul (t : ℝ) (a : MixedCoeffField d d) : Fin d → MixedCoeffField d d :=
  fun j k η => Nonlinear.dtSymbol t k η j * a k η

@[simp]
theorem dtMul_apply (t : ℝ) (a : MixedCoeffField d d) (j : Fin d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    dtMul t a j k η = Nonlinear.dtSymbol t k η j * a k η := rfl

/-! ## Item 2 — `eq:P07-leibniz` against the streaming symbol -/

/-- **Item 2 — `eq:P07-leibniz` at the affine factor `i(η − t·k)_j`.**

    ∂_η^α [ i(η − t·k)_j · â_0(k, η) ]
      = i^{|α|} ( i(η − t·k)_j · â_α(k, η) + α_j · â_{α − e_j}(k, η) ) .

The symbol is **affine** in `η`, so `iteratedCoordDerivX_coord_mul_complex` applies with exactly
one surviving remainder; `ha` is then used twice, at `α` and at `α − e_j`, and
`i · i^{|α| − 1} = i^{|α|}` reconciles the two normalizations.

**The remainder coefficient is a bare `α_j`, with no factor of `i`** — sympy-checked for
`|α| ≤ 5`, and it is P15a item 9's `i·α_j·∂_η^{α−e_j}ŵ` after the `i^{|α|}` normalization of
`IsVelocityMomentFamily` is divided out. `α - Pi.single j 1` is truncated `ℕ` subtraction, so at
`α j = 0` it is `α` again and the term dies by its own coefficient `(α j : ℂ) = 0` rather than by
a case split in the statement.

Regime: every `t` (no sign condition), every `α`, `j`, `k`.

⚠ **Divergence from the blueprint's item 2, disclosed.** The blueprint states this with `deps:[]`
and no analytic hypothesis. `hreg` is added: `iteratedCoordDerivX` is total, and
`leibniz_iteratedCoordDerivX_coord_smul`'s own docstring records that its smoothness hypothesis
"is essential, not a weakening". `hreg` is standing data throughout this development (it is the
`S3RegX` bundle's content) and is exactly the hypothesis the landed
`isVelocityMomentFamily_shearDot` carries under the same name.

Faithfulness: weaker: a standing `ContDiff ℝ ∞` hypothesis on the `α = 0` velocity fibre is added,
which `eq:P07-leibniz` does not state, because `iteratedCoordDerivX` is total and the identity is
false without it. -/
theorem iteratedCoordDerivX_dtSymbol_mul {a : (Fin d → ℕ) → MixedCoeffField d d}
    (ha : IsVelocityMomentFamily a)
    (hreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    (t : ℝ) (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d) :
    CoordSobolev.iteratedCoordDerivX α
        (fun ζ : X d => Nonlinear.dtSymbol t k (xToEuclidean ζ) j * a 0 k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, α i)
          * (Nonlinear.dtSymbol t k (xToEuclidean ζ) j * a α k (xToEuclidean ζ)
              + (α j : ℂ) * a (α - Pi.single j 1) k (xToEuclidean ζ)) := by
  classical
  set A : X d → ℂ := fun ζ => a 0 k (xToEuclidean ζ) with hA
  set G : X d → ℂ := fun ζ => Complex.I * A ζ with hG
  have hAreg : ContDiff ℝ ∞ A := hreg k
  have hGreg : ContDiff ℝ ∞ G := (contDiff_const (c := Complex.I)).mul hAreg
  have hproj : ContDiff ℝ ∞ (fun ζ : X d => ((ζ j : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) j)
  have hcoord : ∀ ζ : X d, (xToEuclidean (n := d) ζ) j = ζ j := fun _ => rfl
  -- the affine splitting of the streaming symbol
  have hsplit : (fun ζ : X d =>
        Nonlinear.dtSymbol t k (xToEuclidean ζ) j * a 0 k (xToEuclidean ζ))
      = fun ζ : X d => ((ζ j : ℝ) : ℂ) * G ζ
          + ((-(t * ((k j : ℤ) : ℝ)) : ℝ) : ℂ) * G ζ := by
    funext ζ
    rw [Nonlinear.dtSymbol_apply, hG, hA]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, latticeToEuclidean_apply, hcoord]
    push_cast
    ring
  -- the derivative family of `G`, from the moment-naming equation
  have hGderiv : ∀ β : Fin d → ℕ, CoordSobolev.iteratedCoordDerivX β G
      = fun ζ : X d => Complex.I * (Complex.I ^ (∑ i, β i) * a β k (xToEuclidean ζ)) := by
    intro β
    rw [hG, iteratedCoordDerivX_complex_const_mul β Complex.I hAreg, hA, ha β k]
  -- the exponent bookkeeping for the remainder term
  have hrem : ∀ ζ : X d, (α j : ℂ)
        * (Complex.I * (Complex.I ^ (∑ i, (α - Pi.single j 1 : Fin d → ℕ) i)
            * a (α - Pi.single j 1) k (xToEuclidean ζ)))
      = Complex.I ^ (∑ i, α i) * ((α j : ℂ) * a (α - Pi.single j 1) k (xToEuclidean ζ)) := by
    intro ζ
    rcases Nat.eq_zero_or_pos (α j) with hj | hj
    · simp [hj]
    · have hdecomp : α = (α - Pi.single j 1 : Fin d → ℕ) + Pi.single j 1 := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hij]
      have hexp : (∑ i, α i) = (∑ i, (α - Pi.single j 1 : Fin d → ℕ) i) + 1 := by
        have h := MultiIndex.sum_add_single (α - Pi.single j 1 : Fin d → ℕ) j
        rw [← hdecomp] at h
        exact h
      rw [hexp, pow_succ]
      ring
  rw [hsplit]
  funext ζ
  -- `iteratedCoordDerivX_add_fun` is stated at a general normed target, so its `+` is the
  -- `NormedSpace ℝ ℂ` one rather than `ℂ`'s own; `refine … .trans` and `show` cross the seam by
  -- defeq, which `rw` cannot (AGENTS.md's measured hazard).
  refine (congrFun (iteratedCoordDerivX_add_fun (F := ℂ) α (hproj.mul hGreg)
    ((contDiff_const (c := ((-(t * ((k j : ℤ) : ℝ)) : ℝ) : ℂ))).mul hGreg)) ζ).trans ?_
  change CoordSobolev.iteratedCoordDerivX α (fun x : X d => ((x j : ℝ) : ℂ) * G x) ζ
      + CoordSobolev.iteratedCoordDerivX α
          (fun x : X d => ((-(t * ((k j : ℤ) : ℝ)) : ℝ) : ℂ) * G x) ζ
    = Complex.I ^ (∑ i, α i)
        * (Nonlinear.dtSymbol t k (xToEuclidean ζ) j * a α k (xToEuclidean ζ)
            + (α j : ℂ) * a (α - Pi.single j 1) k (xToEuclidean ζ))
  rw [iteratedCoordDerivX_coord_mul_complex α j hGreg ζ,
    congrFun (iteratedCoordDerivX_complex_const_mul α
      ((-(t * ((k j : ℤ) : ℝ)) : ℝ) : ℂ) hGreg) ζ]
  simp only [hGderiv, Nonlinear.dtSymbol_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    latticeToEuclidean_apply, hcoord]
  push_cast
  linear_combination hrem ζ

/-! ## Item 3 — the coefficient-side equilibrium gradient -/

/-- **Item 3 — `(∇_v f⁰)^_α`, the velocity gradient of the equilibrium on the coefficient
carrier.**

    gradVCoeff f⁰ α j (k, η) = i·η_j · f̂⁰_α(k, η) + α_j · f̂⁰_{α − e_j}(k, η) .

`(∇_v f⁰)^_j = i η_j f̂⁰` is the definition of the velocity gradient on the Fourier side; the
second summand is `eq:P07-leibniz`'s single remainder, exactly as in item 2 but at the factor
`η_j` instead of `(η − t·k)_j`.

**This is the first coefficient-side realization of `∇_v f⁰` in the repository.** The existing
`f0hat`/`gradf0hat` pair (`Gevrey/Density/Assembly.lean`) is hypothesis data on the velocity fibre
and is not it.

Faithfulness: exact — sympy-checked (blueprint math-check (i)). -/
def gradVCoeff (f0 : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) (j : Fin d) :
    MixedCoeffField d d :=
  fun k η => Complex.I * ((η j : ℝ) : ℂ) * f0 α k η + (α j : ℂ) * f0 (α - Pi.single j 1) k η

@[simp]
theorem gradVCoeff_apply (f0 : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) (j : Fin d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    gradVCoeff f0 α j k η
      = Complex.I * ((η j : ℝ) : ℂ) * f0 α k η
          + (α j : ℂ) * f0 (α - Pi.single j 1) k η := rfl

/-- **Item 3, the naming equation.** `gradVCoeff f⁰ α j` *is* the `α`-th velocity moment of
`(∇_v f⁰)_j`:

    ∂_η^α [ i·η_j · f̂⁰_0(k, η) ] = i^{|α|} · gradVCoeff f⁰ α j (k, η) .

Same engine as item 2 (`eq:P07-leibniz`), at the linear factor `η_j`, so **no additive splitting
is needed** — there is no shift.

⚠ Same disclosed divergence as item 2: `hreg` is added because
`leibniz_iteratedCoordDerivX_coord_smul` needs it and `iteratedCoordDerivX` is total.

Faithfulness: weaker: a standing `ContDiff ℝ ∞` hypothesis on the `α = 0` velocity fibre is added,
which `eq:P07-leibniz` does not state, because `iteratedCoordDerivX` is total. -/
theorem iteratedCoordDerivX_gradV {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0 : IsVelocityMomentFamily f0)
    (hreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f0 0 m (xToEuclidean ζ)))
    (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d) :
    CoordSobolev.iteratedCoordDerivX α
        (fun ζ : X d => Complex.I * ((xToEuclidean (n := d) ζ j : ℝ) : ℂ)
          * f0 0 k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, α i)
          * gradVCoeff f0 α j k (xToEuclidean ζ) := by
  classical
  set A : X d → ℂ := fun ζ => f0 0 k (xToEuclidean ζ) with hA
  set G : X d → ℂ := fun ζ => Complex.I * A ζ with hG
  have hAreg : ContDiff ℝ ∞ A := hreg k
  have hGreg : ContDiff ℝ ∞ G := (contDiff_const (c := Complex.I)).mul hAreg
  have hcoord : ∀ ζ : X d, (xToEuclidean (n := d) ζ) j = ζ j := fun _ => rfl
  have hsplit : (fun ζ : X d => Complex.I * ((xToEuclidean (n := d) ζ j : ℝ) : ℂ)
        * f0 0 k (xToEuclidean ζ))
      = fun ζ : X d => ((ζ j : ℝ) : ℂ) * G ζ := by
    funext ζ
    rw [hG, hA]
    simp only [hcoord]
    ring
  have hGderiv : ∀ β : Fin d → ℕ, CoordSobolev.iteratedCoordDerivX β G
      = fun ζ : X d => Complex.I * (Complex.I ^ (∑ i, β i) * f0 β k (xToEuclidean ζ)) := by
    intro β
    rw [hG, iteratedCoordDerivX_complex_const_mul β Complex.I hAreg, hA, hf0 β k]
  have hrem : ∀ ζ : X d, (α j : ℂ)
        * (Complex.I * (Complex.I ^ (∑ i, (α - Pi.single j 1 : Fin d → ℕ) i)
            * f0 (α - Pi.single j 1) k (xToEuclidean ζ)))
      = Complex.I ^ (∑ i, α i) * ((α j : ℂ) * f0 (α - Pi.single j 1) k (xToEuclidean ζ)) := by
    intro ζ
    rcases Nat.eq_zero_or_pos (α j) with hj | hj
    · simp [hj]
    · have hdecomp : α = (α - Pi.single j 1 : Fin d → ℕ) + Pi.single j 1 := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hij]
      have hexp : (∑ i, α i) = (∑ i, (α - Pi.single j 1 : Fin d → ℕ) i) + 1 := by
        have h := MultiIndex.sum_add_single (α - Pi.single j 1 : Fin d → ℕ) j
        rw [← hdecomp] at h
        exact h
      rw [hexp, pow_succ]
      ring
  rw [hsplit]
  funext ζ
  rw [iteratedCoordDerivX_coord_mul_complex α j hGreg ζ]
  simp only [hGderiv, gradVCoeff_apply, hcoord]
  linear_combination hrem ζ

/-! ## Items 4 and 5 — the two terms of `eq:reg-profile` -/

/-- **Item 4 — the quadratic term of `eq:reg-profile`,** `S_ε(𝓕_ε[b] · 𝒟ₜ S_ε b)`, on the
coefficient carrier.

Both regularizers are present, in the two positions `eq:reg-profile` puts them: the outer `Seps`
and the inner `Seps` under `dtMul`.

Faithfulness: exact — **the displayed form is not invented here.** `regQuad_apply` below is
`Nonlinear.NLeps_coeff`'s conclusion (`lem:P08-NLfourier` / `eq:P08-NLfourier`,
`Gevrey/Nonlinear/Interface.lean`) transcribed from `srcCoeffIntegral` to `MixedCoeffField`, and it
agrees term for term with the already-landed hypothesis at
`Gevrey/Density/BootstrapImprovement.lean:181–192`. -/
def regQuad (ε : ℝ) (W : LatticeVec d → ℂ) (t : ℝ) (b : MixedCoeffField d d) :
    MixedCoeffField d d :=
  Seps ε (shearDot t (fieldCoeff ε W b t) (dtMul t (Seps ε b)))

/-- **Item 4, the displayed form** — `eq:P08-NLfourier` on the coefficient carrier:

    regQuad ε W t b (k, η)
      = σ_ε(k,η) · Σ_ℓ (Σ_j Ê_ε[b](t,ℓ)_j · i(η − t·k)_j)
          · σ_ε(k − ℓ, η − t·ℓ) · b(k − ℓ, η − t·ℓ) .

The symbol of `𝒟ₜ` sits at the **outer** frequency `(k, η)`, by `Nonlinear.dtSymbol_shift`; that
is `lem:P15a-divfree` in Fourier variables and is why the factor can leave the `ℓ`-sum. -/
theorem regQuad_apply (ε : ℝ) (W : LatticeVec d → ℂ) (t : ℝ) (b : MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    regQuad ε W t b k η
      = (sepsSymbol ε k η : ℂ) * ∑' l : LatticeVec d,
          (∑ j : Fin d, fieldCoeff ε W b t l j * Nonlinear.dtSymbol t k η j)
            * ((sepsSymbol ε (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * b (k - l) (η - t • latticeToEuclidean l) := by
  rw [regQuad, Seps_apply, shearDot_apply]
  congr 1
  refine tsum_congr fun l => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dtMul_apply, Seps_apply, Nonlinear.dtSymbol_shift]
  ring

/-- **Item 5 — the background term of `eq:reg-profile`,** `𝓕_ε[b] · g`, the shear product of the
regularized field with a given vector family of coefficient fields.

Named separately from `regQuad` because the two terms behave differently under `∂_η^α` (this one
is closed with no remainder; item 4's is not) and have different traces (`Mild.lean` items 17
and 18).

Faithfulness: exact. -/
def regBg (ε : ℝ) (W : LatticeVec d → ℂ) (t : ℝ) (b : MixedCoeffField d d)
    (g : Fin d → MixedCoeffField d d) : MixedCoeffField d d :=
  shearDot t (fieldCoeff ε W b t) g

theorem regBg_apply (ε : ℝ) (W : LatticeVec d → ℂ) (t : ℝ) (b : MixedCoeffField d d)
    (g : Fin d → MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    regBg ε W t b g k η
      = ∑' l : LatticeVec d, ∑ j : Fin d,
          fieldCoeff ε W b t l j * g j (k - l) (η - t • latticeToEuclidean l) := rfl

/-! ## Item 6 — the homogeneous collapse -/

/-- **Item 6 — `lem:P10-bg-symbol`: a spatially homogeneous factor collapses the shear sum.**

If every component of `g` is supported on the zero mode `k = 0`, then

    shearDot t E g (k, η) = Σ_j E(k)_j · g_j(0, η − t·k) ,

a single term. For `ℓ ≠ k` the shifted lattice argument `k − ℓ` is nonzero, so `hg` kills the
term; **no summability hypothesis is needed**, because a `tsum` with one nonzero term is that term.

This is the blueprint's finding **F4**, and it is why the source's `Ĵ_εΦ` display
(`lem:P10-bg-symbol`) carries a bare `Ê_ε(τ,k)` with no `ℓ`-sum: `∇_v f⁰` is spatially
homogeneous, so its coefficient field lives on `k = 0`. It is the item that turns P10 Layer D
Step 3 from an assumed display into a computation.

Regime: every `t`, every `E`, every `k`, every `η`; no summability, no `k ≠ 0`.

Faithfulness: exact. -/
theorem shearDot_of_homogeneous (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (g : Fin d → MixedCoeffField d d)
    (hg : ∀ (j : Fin d) (m : LatticeVec d), m ≠ 0 → ∀ η, g j m η = 0)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    shearDot t E g k η = ∑ j : Fin d, E k j * g j 0 (η - t • latticeToEuclidean k) := by
  classical
  rw [shearDot_apply]
  have hvanish : ∀ l : LatticeVec d, l ≠ k →
      (∑ j : Fin d, E l j * g j (k - l) (η - t • latticeToEuclidean l)) = 0 := by
    intro l hl
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hg j (k - l) (sub_ne_zero_of_ne fun h => hl h.symm), mul_zero]
  rw [tsum_eq_single k hvanish, sub_self]

end

end Limit

end LandauDamping
