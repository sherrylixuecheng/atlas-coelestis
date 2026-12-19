import Mathlib
import LandauDamping.Base.CoordSobolev.WordDeriv
import LandauDamping.Base.FieldTrace.PullbackField.ChainRule

/-!
# Coordinate derivatives on the `ℓ²` carrier, and the multi-index derivative of a separable product

Two pieces of coordinate calculus, both domain-agnostic, both forced by the same seam.

## The seam

`CoordSobolev.coordDerivX` and `iteratedCoordDerivX` act on `Geometry.X d = Fin d → ℝ` with
Mathlib's **sup** (Pi) norm, while every frequency variable in the cylinder layer lives on
`EuclideanSpace ℝ (Fin d)` with the **ℓ²** norm. The two are the same carrier with equivalent
norms, so the change of norm is the continuous linear equivalence `CoordSobolev.toEuclid`, and
reading a function on the `ℓ²` carrier through it costs one composition.

`LandauDamping.Background.coordDerivFamily` already packages exactly that composition — but it is
`ℂ`-valued, and a real-valued symbol (the Gaussian regularizer symbol `σ_ε` of P08, for one) cannot
use it. `euclidCoordDerivFamily` below is the same definition with the codomain a general real
normed space; `Background.coordDerivFamily` is its `ℂ` instance on the nose (the bodies agree
syntactically), and re-pointing that declaration at this one is a mechanical follow-up rather than
a second definition to keep in sync.

## Separable products

The second piece is the reason the seam had to be bridged at all: a Gaussian on the `ℓ²` carrier
factorizes over coordinates, `e^{−|y|²} = ∏_j e^{−y_j²}`, and so does every multi-index derivative
of it. `iteratedCoordDerivX_sepProd` proves that for an arbitrary coordinate-separable product

    ∂_x^β ∏_j φ_j(x_j) = ∏_j (φ_j^{(β_j)})(x_j),

which turns a `d`-dimensional multi-index derivative into `d` one-variable derivatives. The
mechanism is `coordDerivX_eq_deriv_update`: one coordinate derivative is the one-variable
derivative along the corresponding coordinate line, so a factor not involving `x_i` is genuinely
constant there.

## Why this is here and not in the P08 tree

Nothing below mentions a lattice, a mode, a Fourier transform, a regularizer or Landau damping:
it is `coordDerivX` calculus on `Fin d → ℝ` and a product formula, and it would read the same in
any PDE development. It sits beside `Base/CoordSobolev/{Leibniz,WordDeriv}.lean` for the reason
those do, and travels to `AnalysisBase` with the `M-batch` promotion of `Base/CoordSobolev.lean`.

## Regularity is a hypothesis, not a weakening

`coordDerivX` is total and junk-tolerant (`fderiv` is `0` off the differentiability set), so every
identity below carries a smoothness hypothesis on the one-variable factors. `ContDiff ℝ ∞` rather
than a finite order only because the ambient iterate/`foldr` machinery
(`FieldTrace.coordDerivX_iterate_contDiffInf`, `foldr_coordDerivX_contDiffInf`) is stated at `∞`.
-/

open Geometry
open FieldTrace
open scoped BigOperators ContDiff

namespace CoordSobolev

noncomputable section

variable {d : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## The coordinate derivative of a function on the `ℓ²` carrier -/

/-- **One coordinate derivative of a function on the `ℓ²` frequency space**, `∂_{ξ_j} F`, defined
by reading `F` on the sup-normed carrier through the change of norm `toEuclid` and differentiating
there.

Regime: every `F`, `j`, `ξ`. **Total and junk-tolerant**, like `coordDerivX` itself. -/
def euclidCoordDerivX (j : Fin d) (F : EuclideanSpace ℝ (Fin d) → G) :
    EuclideanSpace ℝ (Fin d) → G :=
  fun ξ => coordDerivX j (F ∘ (toEuclid d).toContinuousLinearMap) ((toEuclid d).symm ξ)

theorem euclidCoordDerivX_apply (j : Fin d) (F : EuclideanSpace ℝ (Fin d) → G)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    euclidCoordDerivX j F ξ
      = coordDerivX j (F ∘ (toEuclid d).toContinuousLinearMap) ((toEuclid d).symm ξ) :=
  rfl

/-- **The multi-index derivative family of `F` on the `ℓ²` frequency space**, `β ↦ ∂^β_ξ F`.

This is `LandauDamping.Background.coordDerivFamily` with the codomain a general real normed space
instead of `ℂ`: the two bodies agree syntactically, so the `ℂ` instance of this definition *is*
that one. Regime: every `F`, `β`, `ξ`; total and junk-tolerant. -/
def euclidCoordDerivFamily (F : EuclideanSpace ℝ (Fin d) → G) (β : Fin d → ℕ) :
    EuclideanSpace ℝ (Fin d) → G :=
  fun ξ => iteratedCoordDerivX β (F ∘ (toEuclid d).toContinuousLinearMap) ((toEuclid d).symm ξ)

theorem euclidCoordDerivFamily_apply (F : EuclideanSpace ℝ (Fin d) → G) (β : Fin d → ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    euclidCoordDerivFamily F β ξ
      = iteratedCoordDerivX β (F ∘ (toEuclid d).toContinuousLinearMap) ((toEuclid d).symm ξ) :=
  rfl

/-- `∂^0_ξ F = F`, unconditionally: no derivative is taken. -/
@[simp]
theorem euclidCoordDerivFamily_zero (F : EuclideanSpace ℝ (Fin d) → G) :
    euclidCoordDerivFamily F (fun _ => 0) = F := by
  funext ξ
  rw [euclidCoordDerivFamily_apply, iteratedCoordDerivX_zero]
  simp

/-- A scalar constant passes through `∂^β_ξ`, on the `ℓ²` carrier. -/
theorem euclidCoordDerivFamily_const_smul (β : Fin d → ℕ) (c : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → G} (hF : ContDiff ℝ ∞ F)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    euclidCoordDerivFamily (fun z => c • F z) β ξ = c • euclidCoordDerivFamily F β ξ := by
  have hpull : (fun z => c • F z) ∘ (toEuclid d).toContinuousLinearMap
      = c • (F ∘ (toEuclid d).toContinuousLinearMap) := rfl
  rw [euclidCoordDerivFamily_apply, hpull,
    iteratedCoordDerivX_const_smul β c (contDiff_comp_toEuclid hF)]
  rfl

/-- **The dilation chain rule on the `ℓ²` carrier**: `∂^β_ξ [F(c·)] = c^{|β|}(∂^β F)(c·)`, one
factor of `c` per derivative.

This is what a substitution `y = εη` costs: exactly `ε^{|β|}`, with no error term. It is the
`ℓ²`-carrier reading of `FieldTrace.iteratedCoordDerivX_scaling`. -/
theorem euclidCoordDerivFamily_comp_smul (β : Fin d → ℕ) (c : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → G} (hF : ContDiff ℝ ∞ F)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    euclidCoordDerivFamily (fun z => F (c • z)) β ξ
      = c ^ (∑ j, β j) • euclidCoordDerivFamily F β (c • ξ) := by
  have hpull : (fun z => F (c • z)) ∘ (toEuclid d).toContinuousLinearMap
      = fun x : X d => (F ∘ (toEuclid d).toContinuousLinearMap) (c • x) := by
    funext x
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, map_smul]
  have hs : ((toEuclid d).symm (c • ξ) : X d) = c • (toEuclid d).symm ξ :=
    (toEuclid d).symm.map_smul c ξ
  rw [euclidCoordDerivFamily_apply, hpull,
    iteratedCoordDerivX_scaling β (contDiff_comp_toEuclid hF) c,
    euclidCoordDerivFamily_apply, hs]

/-- **`∂^β_ξ` preserves `C^∞` on the `ℓ²` carrier.** The sup-normed statement is
`FieldTrace.contDiff_iteratedCoordDerivX`; reading it on the `ℓ²` carrier costs one composition
with the change-of-norm equivalence at each end. -/
theorem contDiff_euclidCoordDerivFamily (β : Fin d → ℕ)
    {F : EuclideanSpace ℝ (Fin d) → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (euclidCoordDerivFamily F β) := by
  have hpull : euclidCoordDerivFamily F β
      = (iteratedCoordDerivX β (F ∘ (toEuclid d).toContinuousLinearMap))
          ∘ (toEuclid d).symm.toContinuousLinearMap := rfl
  rw [hpull]
  exact (contDiff_iteratedCoordDerivX β (contDiff_comp_toEuclid hF)).comp
    (toEuclid d).symm.toContinuousLinearMap.contDiff

/-- **Peeling one coordinate derivative off `∂^β_ξ` on the `ℓ²` carrier**:

    ∂^{β + e_i}_ξ F = ∂_{ξ_i} (∂^β_ξ F).

This is `FieldTrace.iteratedCoordDerivX_add_single` transported through the change of norm, and
it is where Clairaut is spent — the two sides interleave the axes differently, and only the
commutation of coordinate derivatives identifies them. That is why `ContDiff ℝ ∞` is a
hypothesis here and why the P08 velocity-weight induction applies it **only to the regularizer
symbol**, which is a Gaussian and so smooth for free; the other factor of that induction is
carried on the Fourier side precisely to avoid needing a finite-order Clairaut. -/
theorem euclidCoordDerivFamily_add_single (β : Fin d → ℕ) (i : Fin d)
    {F : EuclideanSpace ℝ (Fin d) → G} (hF : ContDiff ℝ ∞ F) :
    euclidCoordDerivFamily F (β + Pi.single i 1)
      = euclidCoordDerivX i (euclidCoordDerivFamily F β) := by
  funext ξ
  have hpull : (euclidCoordDerivFamily F β) ∘ (toEuclid d).toContinuousLinearMap
      = iteratedCoordDerivX β (F ∘ (toEuclid d).toContinuousLinearMap) := by
    funext x
    rw [Function.comp_apply, euclidCoordDerivFamily_apply]
    congr 1
  rw [euclidCoordDerivFamily_apply, euclidCoordDerivX_apply, hpull,
    iteratedCoordDerivX_add_single β i (contDiff_comp_toEuclid hF)]

/-- **The `ℓ²`-carrier coordinate derivative is the Fréchet derivative in the coordinate
direction**, `∂_{ξ_j} F (ξ) = DF(ξ)[e_j]` with `e_j = EuclideanSpace.single j 1`.

Regime: `F` differentiable at `ξ` — nothing more, and in particular **no `ContDiff ℝ ∞`**. That
matters: it is what lets a first-order statement be read on the `ℓ²` carrier without paying for the
Clairaut machinery, which is stated at `∞` throughout and is the residue
`MATH-P07-normseam` records. -/
theorem euclidCoordDerivX_eq_fderiv (j : Fin d) {F : EuclideanSpace ℝ (Fin d) → G}
    (ξ : EuclideanSpace ℝ (Fin d)) (hF : DifferentiableAt ℝ F ξ) :
    euclidCoordDerivX j F ξ = fderiv ℝ F ξ (EuclideanSpace.single j (1 : ℝ)) := by
  have hcomp : HasFDerivAt (F ∘ (toEuclid d).toContinuousLinearMap)
      ((fderiv ℝ F ξ).comp (toEuclid d).toContinuousLinearMap) ((toEuclid d).symm ξ) := by
    have hFx : HasFDerivAt F (fderiv ℝ F ξ)
        ((toEuclid d).toContinuousLinearMap ((toEuclid d).symm ξ)) := by
      simpa using hF.hasFDerivAt
    exact hFx.comp _ (toEuclid d).toContinuousLinearMap.hasFDerivAt
  rw [euclidCoordDerivX_apply]
  change fderiv ℝ (F ∘ (toEuclid d).toContinuousLinearMap) ((toEuclid d).symm ξ)
      (Pi.single j (1 : ℝ)) = _
  rw [hcomp.fderiv]
  simp

/-- **The product rule on the `ℓ²` carrier.** Regime: both factors differentiable at `ξ`; no
smoothness beyond that.

This is the whole of the `|γ| = 1` case of `eq:P08-vSeps` once the transform has been moved to the
derivative side — see `Gevrey/Nonlinear/VelocityWeight.lean`. -/
theorem euclidCoordDerivX_mul (j : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (ξ : EuclideanSpace ℝ (Fin d)) (hf : DifferentiableAt ℝ f ξ)
    (hg : DifferentiableAt ℝ g ξ) :
    euclidCoordDerivX j (fun z => f z * g z) ξ
      = euclidCoordDerivX j f ξ * g ξ + f ξ * euclidCoordDerivX j g ξ := by
  have hfg : DifferentiableAt ℝ (fun z => f z * g z) ξ := hf.mul hg
  rw [euclidCoordDerivX_eq_fderiv j ξ hfg, euclidCoordDerivX_eq_fderiv j ξ hf,
    euclidCoordDerivX_eq_fderiv j ξ hg]
  have h : HasFDerivAt (fun z => f z * g z)
      (f ξ • fderiv ℝ g ξ + g ξ • fderiv ℝ f ξ) ξ := hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    smul_eq_mul]
  ring

/-- A complex constant passes through `∂_{ξ_i}` on the `ℓ²` carrier. Regime: `f` differentiable
at `ξ`. -/
theorem euclidCoordDerivX_const_mul (i : Fin d) (c : ℂ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (ξ : EuclideanSpace ℝ (Fin d)) (hf : DifferentiableAt ℝ f ξ) :
    euclidCoordDerivX i (fun z => c * f z) ξ = c * euclidCoordDerivX i f ξ := by
  have h : HasFDerivAt (fun z => c * f z) (c • fderiv ℝ f ξ) ξ :=
    hf.hasFDerivAt.const_smul c
  rw [euclidCoordDerivX_eq_fderiv i ξ h.differentiableAt, euclidCoordDerivX_eq_fderiv i ξ hf,
    h.fderiv]
  simp

/-- **`∂_{ξ_i}` commutes with the inclusion `ℝ → ℂ`** on the `ℓ²` carrier: differentiating a real
symbol and then including is the same as including and then differentiating.

Not decoration. The P08 velocity-weight expansion states the regularizer symbol's derivatives on
the **real** side, because that is the side `eq:P08-sigma-deriv` bounds
(`abs_euclidCoordDerivFamily_sepsSymbol_le_one`); the expansion itself lives in `ℂ`. This lemma is
the only seam between the two, and it is first-order, so it costs no Clairaut. -/
theorem euclidCoordDerivX_ofReal (i : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin d)) (hF : DifferentiableAt ℝ F ξ) :
    euclidCoordDerivX i (fun z => ((F z : ℝ) : ℂ)) ξ
      = ((euclidCoordDerivX i F ξ : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun z => ((F z : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ F ξ)) ξ :=
    Complex.ofRealCLM.hasFDerivAt.comp ξ hF.hasFDerivAt
  rw [euclidCoordDerivX_eq_fderiv i ξ h.differentiableAt, euclidCoordDerivX_eq_fderiv i ξ hF,
    h.fderiv]
  rfl

/-- The additivity of `∂_{ξ_i}` in two summands, on the `ℓ²` carrier. Regime: both summands
differentiable at `ξ`. -/
theorem euclidCoordDerivX_add (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (ξ : EuclideanSpace ℝ (Fin d)) (hf : DifferentiableAt ℝ f ξ)
    (hg : DifferentiableAt ℝ g ξ) :
    euclidCoordDerivX i (fun z => f z + g z) ξ
      = euclidCoordDerivX i f ξ + euclidCoordDerivX i g ξ := by
  have h : HasFDerivAt (fun z => f z + g z) (fderiv ℝ f ξ + fderiv ℝ g ξ) ξ :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [euclidCoordDerivX_eq_fderiv i ξ h.differentiableAt, euclidCoordDerivX_eq_fderiv i ξ hf,
    euclidCoordDerivX_eq_fderiv i ξ hg, h.fderiv]
  rfl

/-- **`∂_{ξ_i}` is additive over a finite sum on the `ℓ²` carrier**, given differentiability of
every summand at the point. Needed because the P08 velocity-weight induction differentiates a
`Finset.Iic`-indexed sum term by term. -/
theorem euclidCoordDerivX_sum {ι : Type*} (i : Fin d) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d))
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) ξ) :
    euclidCoordDerivX i (fun z => ∑ a ∈ s, f a z) ξ
      = ∑ a ∈ s, euclidCoordDerivX i (f a) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [euclidCoordDerivX_eq_fderiv i ξ (differentiableAt_const (0 : ℂ))]
    simp
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) ξ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, DifferentiableAt ℝ (f b) ξ :=
      fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hsum : DifferentiableAt ℝ (fun z => ∑ b ∈ s, f b z) ξ := by
      have hfun : (fun z => ∑ b ∈ s, f b z) = ∑ b ∈ s, f b := by
        funext z
        rw [Finset.sum_apply]
      rw [hfun]
      exact DifferentiableAt.sum fun b hb => hfs b hb
    have hrw : (fun z => ∑ b ∈ insert a s, f b z)
        = fun z => f a z + ∑ b ∈ s, f b z := by
      funext z
      rw [Finset.sum_insert ha]
    rw [hrw, euclidCoordDerivX_add i ξ hfa hsum, ih hfs, Finset.sum_insert ha]

/-! ## A coordinate derivative is a one-variable derivative along a coordinate line -/

/-- **The coordinate derivative, restricted to its coordinate line.** For `f` differentiable at
`x`, `∂_{x_i} f (x)` is the ordinary one-variable derivative of `u ↦ f(x with x_i := u)` at
`u = x_i`.

This is what makes a factor not involving `x_i` genuinely constant for `∂_{x_i}`, and it is the
only step of `coordDerivX_sepProd` that touches `fderiv`. -/
theorem coordDerivX_eq_deriv_update (i : Fin d) {f : X d → G} (x : X d)
    (hf : DifferentiableAt ℝ f x) :
    coordDerivX i f x = deriv (fun u : ℝ => f (Function.update x i u)) (x i) := by
  set e : X d := Pi.single i (1 : ℝ) with he
  have hline : ∀ u : ℝ, Function.update x i u = x + (u - x i) • e := by
    intro u
    funext j
    by_cases hj : j = i
    · subst hj
      simp [he]
    · simp [he, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  have hfun : (fun u : ℝ => f (Function.update x i u))
      = fun u : ℝ => f (x + (u - x i) • e) := by
    funext u
    rw [hline u]
  have hg : HasDerivAt (fun u : ℝ => x + (u - x i) • e) e (x i) := by
    have h1 : HasDerivAt (fun u : ℝ => u - x i) 1 (x i) := (hasDerivAt_id (x i)).sub_const _
    simpa using (h1.smul_const e).const_add x
  have hx : x + ((x i) - x i) • e = x := by simp
  have hcomp : HasDerivAt (fun u : ℝ => f (x + (u - x i) • e)) (fderiv ℝ f x e) (x i) := by
    have hF : HasFDerivAt f (fderiv ℝ f x) (x + ((x i) - x i) • e) := by
      rw [hx]; exact hf.hasFDerivAt
    exact hF.comp_hasDerivAt (x i) hg
  rw [hfun]
  exact (hcomp.deriv).symm

/-! ## Coordinate-separable products -/

/-- **A coordinate-separable product** `x ↦ ∏_j φ_j(x_j)` on the sup-normed carrier. -/
def sepProd (φ : Fin d → ℝ → ℝ) : X d → ℝ := fun x => ∏ j, φ j (x j)

theorem sepProd_apply (φ : Fin d → ℝ → ℝ) (x : X d) : sepProd φ x = ∏ j, φ j (x j) := rfl

/-- A separable product of `C^∞` factors is `C^∞`. -/
theorem contDiff_sepProd {φ : Fin d → ℝ → ℝ} (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) :
    ContDiff ℝ ∞ (sepProd φ) :=
  contDiff_prod fun j _ => (hφ j).comp (ContinuousLinearMap.proj j : X d →L[ℝ] ℝ).contDiff

/-- Splitting off the `i`-th factor of a separable product. -/
theorem sepProd_eq_mul_erase (φ : Fin d → ℝ → ℝ) (i : Fin d) (x : X d) :
    sepProd φ x = φ i (x i) * ∏ j ∈ Finset.univ.erase i, φ j (x j) :=
  (Finset.mul_prod_erase Finset.univ (fun j => φ j (x j)) (Finset.mem_univ i)).symm

/-- **One coordinate derivative of a separable product** differentiates exactly one factor:

    ∂_{x_i} ∏_j φ_j(x_j) = ∏_j (φ with φ_i := φ_i')_j (x_j).

Stated as an update of the *family* rather than as a product-times-derivative, so that the
iterated statement is a fixed point of the same shape. -/
theorem coordDerivX_sepProd {φ : Fin d → ℝ → ℝ} (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (i : Fin d) :
    coordDerivX i (sepProd φ) = sepProd (Function.update φ i (deriv (φ i))) := by
  funext x
  have hdiff : DifferentiableAt ℝ (sepProd φ) x :=
    (contDiff_sepProd hφ).differentiable (by simp) x
  rw [coordDerivX_eq_deriv_update i x hdiff]
  set C : ℝ := ∏ j ∈ Finset.univ.erase i, φ j (x j) with hC
  have hres : (fun u : ℝ => sepProd φ (Function.update x i u)) = fun u : ℝ => C * φ i u := by
    funext u
    rw [sepProd_eq_mul_erase φ i, Function.update_self, hC, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hres, deriv_const_mul _ ((hφ i).differentiable (by simp) (x i)),
    sepProd_eq_mul_erase (Function.update φ i (deriv (φ i))) i, Function.update_self, hC]
  have hrest : ∏ j ∈ Finset.univ.erase i, Function.update φ i (deriv (φ i)) j (x j)
      = ∏ j ∈ Finset.univ.erase i, φ j (x j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, mul_comm]

/-- Iterated one-variable derivatives preserve `C^∞`. -/
theorem contDiff_iterate_deriv (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (deriv^[n] φ) := by
  induction n generalizing φ with
  | zero => simpa using hφ
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (contDiff_infty_iff_deriv.mp hφ).2

/-- Repeated differentiation along a single axis differentiates a single factor repeatedly. -/
theorem iterate_coordDerivX_sepProd (i : Fin d) (n : ℕ) {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) :
    (coordDerivX i)^[n] (sepProd φ) = sepProd (Function.update φ i (deriv^[n] (φ i))) := by
  induction n generalizing φ with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
  | succ n ih =>
    have hφ' : ∀ j, ContDiff ℝ ∞ (Function.update φ i (deriv (φ i)) j) := by
      intro j
      by_cases hj : j = i
      · rw [hj, Function.update_self]
        exact (contDiff_infty_iff_deriv.mp (hφ i)).2
      · rw [Function.update_of_ne hj]; exact hφ j
    rw [Function.iterate_succ_apply, coordDerivX_sepProd hφ i, ih hφ',
      Function.update_self, Function.update_idem, ← Function.iterate_succ_apply]

/-- The `foldr` form, over an arbitrary duplicate-free list of axes: each axis in the list has its
factor differentiated `β`-many times, the others are untouched. -/
private theorem foldr_sepProd (β : Fin d → ℕ) (L : List (Fin d)) (hL : L.Nodup)
    {φ : Fin d → ℝ → ℝ} (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) :
    L.foldr (fun j g => (coordDerivX j)^[β j] g) (sepProd φ)
      = sepProd (fun j => if j ∈ L then deriv^[β j] (φ j) else φ j) := by
  classical
  induction L generalizing φ with
  | nil => simp
  | cons j l ih =>
    have hjl : j ∉ l := (List.nodup_cons.mp hL).1
    set ψ : Fin d → ℝ → ℝ := fun i => if i ∈ l then deriv^[β i] (φ i) else φ i with hψ
    have hψc : ∀ i, ContDiff ℝ ∞ (ψ i) := by
      intro i
      by_cases hi : i ∈ l
      · simp only [hψ, if_pos hi]
        exact contDiff_iterate_deriv (β i) (hφ i)
      · simp only [hψ, if_neg hi]
        exact hφ i
    have hψj : ψ j = φ j := by simp only [hψ, if_neg hjl]
    rw [List.foldr_cons, ih (List.Nodup.of_cons hL) hφ,
      iterate_coordDerivX_sepProd j (β j) hψc, hψj]
    congr 1
    funext i
    by_cases hi : i = j
    · rw [hi, Function.update_self, if_pos (by simp : j ∈ j :: l)]
    · rw [Function.update_of_ne hi]
      simp only [hψ, List.mem_cons, hi, false_or]

/-- **The multi-index derivative of a separable product**, `eq:P08-hermite`'s mechanism:

    ∂_x^β ∏_j φ_j(x_j) = ∏_j φ_j^{(β_j)}(x_j).

Regime: every `β`, every family of `C^∞` one-variable factors. The `d`-dimensional derivative is
reduced to `d` one-variable derivatives with no cross terms, because `List.finRange d` is
duplicate-free and each axis sees the other factors as constants. -/
theorem iteratedCoordDerivX_sepProd (β : Fin d → ℕ) {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) :
    iteratedCoordDerivX β (sepProd φ) = sepProd fun j => deriv^[β j] (φ j) := by
  classical
  rw [iteratedCoordDerivX_def, foldr_sepProd β (List.finRange d) (List.nodup_finRange d) hφ]
  congr 1
  funext j
  rw [if_pos (List.mem_finRange j)]

/-! ## The consumer form on the `ℓ²` carrier -/

/-- **The multi-index derivative family of a separable function on the `ℓ²` carrier.** If `F`
factorizes coordinatewise, `F(ξ) = ∏_j φ_j(ξ_j)`, then so does every `∂^β_ξ F`:

    ∂^β_ξ F (ξ) = ∏_j φ_j^{(β_j)}(ξ_j).

The hypothesis is given as a pointwise identity rather than as a definitional equality so that
callers may state `F` in whatever `ℓ²` spelling they already have (`Real.exp (-‖ξ‖^2)`, say). -/
theorem euclidCoordDerivFamily_of_sepProd (β : Fin d → ℕ) {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ : EuclideanSpace ℝ (Fin d), F ξ = ∏ j, φ j (ξ j))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    euclidCoordDerivFamily F β ξ = ∏ j, deriv^[β j] (φ j) (ξ j) := by
  have hpull : F ∘ (toEuclid d).toContinuousLinearMap = sepProd φ := by
    funext x
    rw [Function.comp_apply, hF, sepProd_apply]
    rfl
  rw [euclidCoordDerivFamily_apply, hpull, iteratedCoordDerivX_sepProd β hφ, sepProd_apply]
  rfl

/-- The single-derivative form of `euclidCoordDerivFamily_of_sepProd`. -/
theorem euclidCoordDerivX_of_sepProd (i : Fin d) {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ : EuclideanSpace ℝ (Fin d), F ξ = ∏ j, φ j (ξ j))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    euclidCoordDerivX i F ξ
      = ∏ j, Function.update φ i (deriv (φ i)) j (ξ j) := by
  have hpull : F ∘ (toEuclid d).toContinuousLinearMap = sepProd φ := by
    funext x
    rw [Function.comp_apply, hF, sepProd_apply]
    rfl
  rw [euclidCoordDerivX_apply, hpull, coordDerivX_sepProd hφ i, sepProd_apply]
  rfl

end

end CoordSobolev
