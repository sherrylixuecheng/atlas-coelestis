import Mathlib
import LandauDamping.Base.FieldTrace.FieldBound.ModeDerivatives
import LandauDamping.RegularizedVP.SkewCancellation
import LandauDamping.Gevrey.Nonlinear.Decomposition.Extensionality
import LandauDamping.Gevrey.Nonlinear.Decomposition.L2
import LandauDamping.Gevrey.Nonlinear.VelocityExpansion

/-!
# P08 slice 10, item 67 — `lem:P08-leibniz`, the Leibniz rule for `v^γ` against `L = 𝓕_ε·𝒟ₜ`

`lem:P08-leibniz` (`eq:P08-leibniz`) of
`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` (tex 1681–1702):

    v^γ (L h) = L (v^γ h) − ∑_j γ_j 𝓕_{ε,j} v^{γ − e_j} h,    L = ∑_j 𝓕_{ε,j}(∂_{v_j} − t∂_{z_j}).

**Item 67 is what this file declares.** Item 68 (`lem:P08-L2`, the four `L²` memberships) is landed
in the submodules and reached through this file's imports:

* `Decomposition/FieldSum.lean` — Step 1, `eq:P08-Xi` (`Ξ_ε(t) < ∞`);
* `Decomposition/ShearSum.lean` — Step 3's engine, the sheared `ℓ¹ ∗ ℓ²_k L²_η → ℓ²_k L²_η` bound;
* `Decomposition/L2.lean` — the four memberships themselves.

**Items 69–71 landed 2026-08-07** and are reached through this file's imports as well:
`prop:P08-decomp` (item 69) is `Nonlinear.decomposition` in `Gevrey/Nonlinear/Algebraic.lean`,
`eq:P08-topgone` (item 70) and `eq:P08-vaLg` (item 71) are `Nonlinear.inner_Bw_BLw_eq_commutator`
and `Nonlinear.B_velocityMul_Lg_eq` in `Gevrey/Nonlinear/Algebraic/Steps.lean`, over the
coefficient-extensionality layer `Decomposition/Extensionality.lean` this file imports. Nothing in
*this* file is any part of them: item 67 is a differentiation identity on the Euclidean lift, and
its cylinder-element form is `velocityMul_transport_leibniz_elt`, which lives with item 71.

## The mathematics is three facts and no more

`L` is a first-order differential operator in `(z, v)` with coefficients `𝓕_{ε,j}` that are
*not differentiated*, so it is a derivation; `∂_{z_j} v^γ = 0` because the monomial does not
depend on `z`; and `∂_{v_j} v^γ = γ_j v^{γ − e_j}`. No estimate, no constant, no field property
beyond its type. The one-line consequence, isolated as
`shiftedVelocityDeriv_velocityMonomial_mul`, is

    𝒟ₜ(v^γ h)_j = v^γ (𝒟ₜh)_j + γ_j v^{γ − e_j} h,

and item 67 is that identity contracted against `𝓕_ε` and rearranged.

## Exactly `d` terms, all at `|β| = |α| − 1` (`rem:P08-moment-drop`, correction C8)

The sum runs over the `d` axes `j : Fin d` and each term carries `v^{γ − e_j}` and nothing else.
This is sharper than "a sum over all `β ≤ γ`" or "terms of several orders", and the sharpness is
load-bearing: it is what keeps `Ω_m` of `eq:P08-Omega` **linear** in `|α|` rather than
exponential, and `Ω_m` reaches `Csharp` through blueprint item 21. A coarser but still true form
would silently cost `thm:P08-main` its constant.

The tex writes the sum as `∑_{j : γ_j ≥ 1}`. Here it runs over all of `Fin d`, which is the *same
number*: at `γ_j = 0` the coefficient `(γ j : ℂ)` is `0` and multiplies away the junk value of the
truncated `ℕ` subtraction `γ − e_j = γ`. So there is **no case split**, exactly as in the
`CoordSobolev.leibniz_iteratedCoordDerivX_coord_smul` precedent (`eq:P07-leibniz`).
`velocityMul_transport_leibniz_filter` records the equality of the two spellings, so the fidelity
claim is proved rather than asserted.

## Carrier: `velocityMonomial` is reused through `toEuclid`, not respelled

`L` lives on the sup-normed phase space `Geometry.X d × Geometry.X d`
(`RegularizedVP.skewIntegrand`, built from `CoordSobolev.shiftedVelocityDeriv`), while
`Nonlinear.velocityMonomial` is defined on `EuclideanSpace ℝ (Fin d)`. The two carriers are the
same underlying `Fin d → ℝ` with different norms, and `v^γ` contains no norm, so the monomial
transfers through `CoordSobolev.toEuclid` with no analytic content:
`velocityMonomial_toEuclid` is a coordinate unfolding.

The monomial is therefore **reused**, not redefined. A third spelling of `v^γ` in this repository
(beside `CylinderFourier.wordMonomial` and `RegularizedVP.Carrier.vMonomial`) would add to the
drift surface the `velocityexpansion` page already records, and keeping `velocityMonomial` as the
head symbol is also what lets item 67 compose with items 32/34, whose statements are phrased in
it.

## Regularity: the hypothesis is essential

`shiftedVelocityDeriv` is **total and junk-tolerant** — `fderiv` is `0` off the differentiability
set — so `eq:P08-leibniz` is false without a regularity hypothesis, for the same reason
`Base/CoordSobolev/Leibniz.lean` works out: at `γ = e_j`, `d = 1`, `t = 0` and `h` nowhere
differentiable in `v`, the left side is `v_j · 0 = 0` while the right side is
`𝓕_j · (∂_{v_j}(v_j h)) − 𝓕_j h = 0 − 𝓕_j h = −𝓕_j h`. The source states the lemma "for every
`C^1` function `h`", and `velocityMul_transport_leibniz` takes exactly that: `ContDiff ℝ 1` of the
uncurried `h`. **The order is `1`, not `∞`**: nothing here iterates a derivative, so the ambient
machinery does not force the `ContDiff ℝ ∞` that `eq:P07-leibniz` needed.

`velocityMul_transport_leibniz_of_differentiable` is the same identity from separate
differentiability in each slot, which is what `Gevrey/Nonlinear/Cancellation.lean` supplies to
`lem:P08-drift` (items 56, 57); item 67's `C^1` form is a three-line corollary of it. That is one
level of wrapping, in the direction of the source's hypothesis.

## Two general-purpose helpers, and where they belong

`coordDerivX_coord_pow_mul` and `coordDerivX_velocityMonomial` are `coordDerivX` calculus with no
field, mode, Fourier or Landau-damping content — the same family as `Base/CoordSobolev/Leibniz.lean`
and as the pile the deferral register's `M-4-pile` already tracks. They are here because item 67 is
the only consumer and `Base/CoordSobolev.lean` is written to a promotion standard; they travel with
`M4`.
-/

namespace LandauDamping.Nonlinear

open Geometry CoordSobolev RegularizedVP
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The velocity monomial on the sup-normed carrier

`velocityMonomial` is defined on `EuclideanSpace ℝ (Fin d)`; these two lemmas move it to
`Geometry.X d` through `CoordSobolev.toEuclid` and are pure coordinate unfoldings — `toEuclid`
preserves coordinates by `rfl`, and `v^γ` contains no norm. -/

/-- `v^γ` read on the sup-normed carrier: the same product of coordinate powers. -/
theorem velocityMonomial_toEuclid (γ : Fin d → ℕ) (v : X d) :
    velocityMonomial γ (toEuclid d v) = ∏ i, ((v i : ℝ) : ℂ) ^ γ i := by
  simp only [velocityMonomial, toEuclid_apply_coord]

/-- The same identity as an equality of functions, which is the form the calculus lemmas below
rewrite with. -/
theorem velocityMonomial_toEuclid_eq (γ : Fin d → ℕ) :
    (fun v : X d => velocityMonomial γ (toEuclid d v))
      = fun v : X d => ∏ i, ((v i : ℝ) : ℂ) ^ γ i :=
  funext (velocityMonomial_toEuclid γ)

/-- `v ↦ v^γ` is smooth on `X d`: a finite product of powers of coordinate projections.
Regime: every `d` and every multi-index. -/
theorem contDiff_velocityMonomial_toEuclid (γ : Fin d → ℕ) :
    ContDiff ℝ ∞ (fun v : X d => velocityMonomial γ (toEuclid d v)) := by
  rw [velocityMonomial_toEuclid_eq]
  refine contDiff_prod fun i _ => ?_
  have h1 : ContDiff ℝ ∞ (fun v : X d => v i) :=
    (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).contDiff
  exact (Complex.ofRealCLM.contDiff.comp h1).pow (γ i)

theorem differentiable_velocityMonomial_toEuclid (γ : Fin d → ℕ) :
    Differentiable ℝ (fun v : X d => velocityMonomial γ (toEuclid d v)) :=
  (contDiff_velocityMonomial_toEuclid γ).differentiable (by simp)

/-! ## `∂_{v_j} v^γ = γ_j v^{γ − e_j}` -/

/-- **`∂_{v_j} v^γ = γ_j v^{γ − e_j}`**, with `e_j = Pi.single j 1` and pointwise **truncated**
`ℕ` subtraction on the multi-index.

At `γ_j = 0` the identity still holds and needs no case split: the coefficient `(γ j : ℂ)` is `0`
and multiplies away the junk value `v^{γ − e_j} = v^γ` that truncation produces. This is the
`CoordSobolev.leibniz_iteratedCoordDerivX_coord_smul` convention.

Regime: every `d`, multi-index `γ`, axis `j` and point `v`. General `coordDerivX` calculus with no
Landau-damping content (see the module docstring on `M-4-pile`). -/
theorem coordDerivX_velocityMonomial (γ : Fin d → ℕ) (j : Fin d) (v : X d) :
    coordDerivX j (fun w : X d => velocityMonomial γ (toEuclid d w)) v
      = (γ j : ℂ) * velocityMonomial (γ - Pi.single j 1) (toEuclid d v) := by
  classical
  -- Each factor `w ↦ (w i)^{γ i}` is a power of a continuous linear functional.
  have hlin : ∀ i : Fin d, HasFDerivAt (fun w : X d => ((w i : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ)) v := by
    intro i
    have h1 : HasFDerivAt (fun w : X d => w i) (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ) v :=
      (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).hasFDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp v h1
  have hfac : ∀ i : Fin d, HasFDerivAt (fun w : X d => ((w i : ℝ) : ℂ) ^ γ i)
      ((γ i • ((v i : ℝ) : ℂ) ^ (γ i - 1))
        • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ))) v :=
    fun i => (hlin i).pow (γ i)
  have hprod : HasFDerivAt (fun w : X d => ∏ i, ((w i : ℝ) : ℂ) ^ γ i)
      (∑ i : Fin d, (∏ l ∈ Finset.univ.erase i, ((v l : ℝ) : ℂ) ^ γ l)
        • ((γ i • ((v i : ℝ) : ℂ) ^ (γ i - 1))
            • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ)))) v :=
    HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => hfac i
  -- Only the `i = j` term of the Leibniz sum survives evaluation at `e_j`.
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin d)), i ≠ j →
      ((∏ l ∈ Finset.univ.erase i, ((v l : ℝ) : ℂ) ^ γ l)
        • ((γ i • ((v i : ℝ) : ℂ) ^ (γ i - 1))
            • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ))))
          (Pi.single j (1 : ℝ)) = 0 := by
    intro i _ hij
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
      Pi.single_eq_of_ne hij, Complex.ofReal_zero, smul_zero]
  have hjterm : ((∏ l ∈ Finset.univ.erase j, ((v l : ℝ) : ℂ) ^ γ l)
        • ((γ j • ((v j : ℝ) : ℂ) ^ (γ j - 1))
            • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : X d →L[ℝ] ℝ))))
          (Pi.single j (1 : ℝ))
      = (γ j : ℂ) * (((v j : ℝ) : ℂ) ^ (γ j - 1)
          * ∏ l ∈ Finset.univ.erase j, ((v l : ℝ) : ℂ) ^ γ l) := by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, Pi.single_eq_same,
      smul_eq_mul, nsmul_eq_mul, Complex.ofReal_one, mul_one]
    ring
  -- The target monomial, split at the axis `j`.
  have hsub_ne : ∀ l : Fin d, l ≠ j → (γ - Pi.single j 1 : Fin d → ℕ) l = γ l := by
    intro l hl
    simp only [Pi.sub_apply, Pi.single_eq_of_ne hl, Nat.sub_zero]
  have hsub_same : (γ - Pi.single j 1 : Fin d → ℕ) j = γ j - 1 := by
    simp only [Pi.sub_apply, Pi.single_eq_same]
  have hmono : velocityMonomial (γ - Pi.single j 1) (toEuclid d v)
      = ((v j : ℝ) : ℂ) ^ (γ j - 1) * ∏ l ∈ Finset.univ.erase j, ((v l : ℝ) : ℂ) ^ γ l := by
    have hrest : (∏ l ∈ Finset.univ.erase j, ((v l : ℝ) : ℂ) ^ γ l)
        = ∏ l ∈ Finset.univ.erase j, ((v l : ℝ) : ℂ) ^ (γ - Pi.single j 1 : Fin d → ℕ) l :=
      Finset.prod_congr rfl fun l hl => by rw [hsub_ne l (Finset.ne_of_mem_erase hl)]
    rw [velocityMonomial_toEuclid, hrest, ← hsub_same]
    exact (Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
      (fun l => ((v l : ℝ) : ℂ) ^ (γ - Pi.single j 1 : Fin d → ℕ) l) (Finset.mem_univ j)).symm
  calc coordDerivX j (fun w : X d => velocityMonomial γ (toEuclid d w)) v
      = (∑ i : Fin d, (∏ l ∈ Finset.univ.erase i, ((v l : ℝ) : ℂ) ^ γ l)
          • ((γ i • ((v i : ℝ) : ℂ) ^ (γ i - 1))
              • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ))))
            (Pi.single j (1 : ℝ)) := by
        rw [coordDerivX_def, velocityMonomial_toEuclid_eq, hprod.fderiv]
    _ = (γ j : ℂ) * (((v j : ℝ) : ℂ) ^ (γ j - 1)
          * ∏ l ∈ Finset.univ.erase j, ((v l : ℝ) : ℂ) ^ γ l) := by
        rw [ContinuousLinearMap.sum_apply]
        exact (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) hzero).trans hjterm
    _ = (γ j : ℂ) * velocityMonomial (γ - Pi.single j 1) (toEuclid d v) := by rw [hmono]

/-! ## One component of the shifted derivative -/

/-- **The derivation identity, one axis at a time.**  For `𝒟ₜ = ∇_v − t∇_z`,

    (𝒟ₜ(v^γ h))_j = v^γ (𝒟ₜh)_j + γ_j v^{γ − e_j} h.

Only the velocity half contributes the extra term: `∂_{z_j} v^γ = 0` because the monomial does not
depend on `z`, so in the `z`-slot the monomial is a *constant* multiplier and passes straight
through.

Regime: every `d`, `γ`, `t`, `(z, v)` and `j`; `h` differentiable in each slot separately, which is
the shape `Gevrey/Nonlinear/Cancellation.lean` uses for `lem:P08-drift`. The hypothesis is not
decoration — `shiftedVelocityDeriv` is junk-tolerant, so the identity is false without it. -/
theorem shiftedVelocityDeriv_velocityMonomial_mul (γ : Fin d → ℕ) (t : ℝ)
    {h : X d → X d → ℂ}
    (hv : ∀ z : X d, Differentiable ℝ (fun w : X d => h z w))
    (hz : ∀ v : X d, Differentiable ℝ (fun y : X d => h y v))
    (z v : X d) (j : Fin d) :
    shiftedVelocityDeriv t (fun z' v' => velocityMonomial γ (toEuclid d v') * h z' v') z v j
      = velocityMonomial γ (toEuclid d v) * shiftedVelocityDeriv t h z v j
        + (γ j : ℂ) * velocityMonomial (γ - Pi.single j 1) (toEuclid d v) * h z v := by
  have hM : HasFDerivAt (fun w : X d => velocityMonomial γ (toEuclid d w))
      (fderiv ℝ (fun w : X d => velocityMonomial γ (toEuclid d w)) v) v :=
    (differentiable_velocityMonomial_toEuclid γ v).hasFDerivAt
  have hH : HasFDerivAt (fun w : X d => h z w) (fderiv ℝ (fun w : X d => h z w) v) v :=
    (hv z v).hasFDerivAt
  -- Velocity slot: the genuine product rule, then `∂_{v_j} v^γ = γ_j v^{γ − e_j}`.
  have hvslot : coordDerivX j (fun w : X d => velocityMonomial γ (toEuclid d w) * h z w) v
      = velocityMonomial γ (toEuclid d v) * coordDerivX j (fun w : X d => h z w) v
        + (γ j : ℂ) * velocityMonomial (γ - Pi.single j 1) (toEuclid d v) * h z v := by
    have hmul : HasFDerivAt (fun w : X d => velocityMonomial γ (toEuclid d w) * h z w)
        (velocityMonomial γ (toEuclid d v) • fderiv ℝ (fun w : X d => h z w) v
          + h z v • fderiv ℝ (fun w : X d => velocityMonomial γ (toEuclid d w)) v) v :=
      hM.fun_mul hH
    have happ := DFunLike.congr_fun hmul.fderiv (Pi.single j (1 : ℝ))
    have hcd : coordDerivX j (fun w : X d => velocityMonomial γ (toEuclid d w) * h z w) v
        = velocityMonomial γ (toEuclid d v) * coordDerivX j (fun w : X d => h z w) v
          + h z v * coordDerivX j (fun w : X d => velocityMonomial γ (toEuclid d w)) v := by
      rw [coordDerivX_def, happ]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rfl
    rw [hcd, coordDerivX_velocityMonomial]
    ring
  -- Position slot: the monomial is a constant multiplier, so nothing extra appears.
  have hzslot : coordDerivX j (fun y : X d => velocityMonomial γ (toEuclid d v) * h y v) z
      = velocityMonomial γ (toEuclid d v) * coordDerivX j (fun y : X d => h y v) z :=
    congrFun (FieldTrace.coordDerivX_const_mul j (velocityMonomial γ (toEuclid d v)) (hz v)) z
  simp only [shiftedVelocityDeriv]
  rw [hvslot, hzslot]
  ring

/-! ## `eq:P08-leibniz` -/

/-- **`eq:P08-leibniz`, from slotwise differentiability.**  With `L = 𝓕_ε·𝒟ₜ` spelled as
`RegularizedVP.skewIntegrand`,

    v^γ (L h) = L (v^γ h) − ∑_{j} γ_j 𝓕_{ε,j} v^{γ − e_j} h.

**Exactly `d` terms, all at one order below `|γ|`** (`rem:P08-moment-drop`, correction C8): the sum
is over the `d` axes and each summand carries `v^{γ − e_j}` and nothing else. The `γ_j = 0` axes
contribute `0` numerically, with no case split.

`𝓕_ε` is **not differentiated** and enters only through its values, so no hypothesis on `F`
appears — that is `rem:P08-kinematics` read on this identity.

Regime: every `d`, `γ`, `t`, real coefficient field `F`, and `(z, v)`; `h` differentiable in each
slot separately. -/
theorem velocityMul_transport_leibniz_of_differentiable (γ : Fin d → ℕ) (t : ℝ)
    (F : X d → X d → (Fin d → ℝ)) {h : X d → X d → ℂ}
    (hv : ∀ z : X d, Differentiable ℝ (fun w : X d => h z w))
    (hz : ∀ v : X d, Differentiable ℝ (fun y : X d => h y v))
    (z v : X d) :
    velocityMonomial γ (toEuclid d v) * skewIntegrand t F h z v
      = skewIntegrand t F (fun z' v' => velocityMonomial γ (toEuclid d v') * h z' v') z v
        - ∑ j : Fin d, (γ j : ℂ) * ((F z v j : ℝ) : ℂ)
            * velocityMonomial (γ - Pi.single j 1) (toEuclid d v) * h z v := by
  have hstep : ∀ j : Fin d,
      velocityMonomial γ (toEuclid d v) * (((F z v j : ℝ) : ℂ) * shiftedVelocityDeriv t h z v j)
        = ((F z v j : ℝ) : ℂ)
            * shiftedVelocityDeriv t
                (fun z' v' => velocityMonomial γ (toEuclid d v') * h z' v') z v j
          - (γ j : ℂ) * ((F z v j : ℝ) : ℂ)
              * velocityMonomial (γ - Pi.single j 1) (toEuclid d v) * h z v := by
    intro j
    rw [shiftedVelocityDeriv_velocityMonomial_mul γ t hv hz z v j]
    ring
  calc velocityMonomial γ (toEuclid d v) * skewIntegrand t F h z v
      = ∑ j : Fin d, velocityMonomial γ (toEuclid d v)
          * (((F z v j : ℝ) : ℂ) * shiftedVelocityDeriv t h z v j) := by
        simp only [skewIntegrand, Finset.mul_sum]
    _ = ∑ j : Fin d, (((F z v j : ℝ) : ℂ)
          * shiftedVelocityDeriv t
              (fun z' v' => velocityMonomial γ (toEuclid d v') * h z' v') z v j
          - (γ j : ℂ) * ((F z v j : ℝ) : ℂ)
              * velocityMonomial (γ - Pi.single j 1) (toEuclid d v) * h z v) :=
        Finset.sum_congr rfl fun j _ => hstep j
    _ = skewIntegrand t F (fun z' v' => velocityMonomial γ (toEuclid d v') * h z' v') z v
          - ∑ j : Fin d, (γ j : ℂ) * ((F z v j : ℝ) : ℂ)
              * velocityMonomial (γ - Pi.single j 1) (toEuclid d v) * h z v := by
        rw [Finset.sum_sub_distrib]
        simp only [skewIntegrand]

/-- **`lem:P08-leibniz` / `eq:P08-leibniz`** at the source's own hypothesis, `h ∈ C^1`:

    v^γ (L h) = L (v^γ h) − ∑_j γ_j 𝓕_{ε,j} v^{γ − e_j} h,    L = ∑_j 𝓕_{ε,j}(∂_{v_j} − t∂_{z_j}).

Regime: every `d`, every multi-index `γ`, every `t ∈ ℝ` (no sign condition), every real
coefficient field `F` (no regularity — `L` does not differentiate it), every `(z, v)`, and every
`h` with `ContDiff ℝ 1` on the phase space. `ContDiff ℝ 1` is **the source's hypothesis and is
essential**: `shiftedVelocityDeriv` is total and junk-tolerant, so the identity is false for
general `h` (module docstring works the counterexample). The order is `1`, not `∞`.

The sum has **exactly `d` terms, all at `|γ| − 1`** (`rem:P08-moment-drop`, correction C8);
`velocityMul_transport_leibniz_filter` is the tex's `∑_{j : γ_j ≥ 1}` spelling of the same sum. -/
theorem velocityMul_transport_leibniz (γ : Fin d → ℕ) (t : ℝ)
    (F : X d → X d → (Fin d → ℝ)) {h : X d → X d → ℂ}
    (hh : ContDiff ℝ 1 (fun p : X d × X d => h p.1 p.2))
    (z v : X d) :
    velocityMonomial γ (toEuclid d v) * skewIntegrand t F h z v
      = skewIntegrand t F (fun z' v' => velocityMonomial γ (toEuclid d v') * h z' v') z v
        - ∑ j : Fin d, (γ j : ℂ) * ((F z v j : ℝ) : ℂ)
            * velocityMonomial (γ - Pi.single j 1) (toEuclid d v) * h z v := by
  have hd : Differentiable ℝ (fun p : X d × X d => h p.1 p.2) := hh.differentiable (by simp)
  have hv : ∀ z : X d, Differentiable ℝ (fun w : X d => h z w) := fun z =>
    hd.comp ((differentiable_const z).prodMk differentiable_id)
  have hz : ∀ v : X d, Differentiable ℝ (fun y : X d => h y v) := fun v =>
    hd.comp (differentiable_id.prodMk (differentiable_const v))
  exact velocityMul_transport_leibniz_of_differentiable γ t F hv hz z v

/-- The tex's own spelling of `eq:P08-leibniz`, with the sum restricted to `{j : γ_j ≥ 1}`.

This is the *same number* as `velocityMul_transport_leibniz`'s sum over all of `Fin d`: on the
complement `γ_j = 0`, so the coefficient `(γ j : ℂ)` is `0` and the summand vanishes regardless of
the junk value that truncated `ℕ` subtraction gives `v^{γ − e_j}`. Recorded so that the fidelity
claim "the two spellings agree" is proved rather than asserted. -/
theorem velocityMul_transport_leibniz_filter (γ : Fin d → ℕ) (t : ℝ)
    (F : X d → X d → (Fin d → ℝ)) {h : X d → X d → ℂ}
    (hh : ContDiff ℝ 1 (fun p : X d × X d => h p.1 p.2))
    (z v : X d) :
    velocityMonomial γ (toEuclid d v) * skewIntegrand t F h z v
      = skewIntegrand t F (fun z' v' => velocityMonomial γ (toEuclid d v') * h z' v') z v
        - ∑ j ∈ Finset.univ.filter (fun j : Fin d => 1 ≤ γ j), (γ j : ℂ) * ((F z v j : ℝ) : ℂ)
            * velocityMonomial (γ - Pi.single j 1) (toEuclid d v) * h z v := by
  classical
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin d => 1 ≤ γ j), (γ j : ℂ)
        * ((F z v j : ℝ) : ℂ) * velocityMonomial (γ - Pi.single j 1) (toEuclid d v) * h z v)
      = ∑ j : Fin d, (γ j : ℂ) * ((F z v j : ℝ) : ℂ)
          * velocityMonomial (γ - Pi.single j 1) (toEuclid d v) * h z v := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    have hγ : γ j = 0 := by
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.one_le_iff_ne_zero.mpr hne⟩)
    rw [hγ]
    simp
  rw [hsum]
  exact velocityMul_transport_leibniz γ t F hh z v

end

end LandauDamping.Nonlinear
