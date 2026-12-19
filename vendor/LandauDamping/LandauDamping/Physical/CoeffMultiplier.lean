import LandauDamping.Physical.Multiplier
import LandauDamping.Physical.Inversion

/-!
# The multiplier identities on the mixed analysis map

`LandauDamping/Physical/Multiplier.lean` lands the two Fourier-multiplier identities one variable
at a time — `boxCoeff (∂_{x_j} w) k = i k_j · boxCoeff w k` in position, and
`velocityAnalysis (∂_{v_j} g) ξ = i ξ_j · velocityAnalysis g ξ` in velocity — together with the
two `L¹` sup bounds.  This module lifts all four to the *mixed* map `Limit.physCoeff`, which is
the form the weighted pointwise envelope of the physical uniqueness argument is assembled from.

* `physCoeff_fderiv_velocity` — the **velocity** multiplier on `physCoeff`.  Cheap: the position
  integral is untouched, so the single-variable identity is applied at each frozen `x` and the
  resulting constant pulled out by `Limit.boxCoeff_const_mul`.
* `coordDerivX_velocityAnalysis` — **differentiation under the velocity integral**, the one
  genuine analytic step of the module.
* `physCoeff_coordDerivX` — the **position** multiplier on `physCoeff`, i.e. the previous item
  followed by `Limit.boxCoeff_coordDerivX`.
* `norm_physCoeff_le`, `norm_physMomentCoeff_le` — the `L¹` sup bound on the mixed map, in the
  joint measure `Limit.physProdMeasure d`, and its velocity-moment form.

## Why the analytic step needs the *full* Fréchet derivative

`CoordSobolev.coordDerivX j f x` is `fderiv ℝ f x (coordinateDirection j)`, and `fderiv` is the
junk value `0` where `f` is not differentiable.  So a statement about one coordinate derivative of
the parametric integral `y ↦ ∫ v, u y v e^{-i⟪ξ,v⟫} dv` is **not** a one-dimensional statement: it
presupposes that the integral is differentiable at `x` in every direction.  Consequently the
vehicle is Mathlib's `MeasureTheory.hasFDerivAt_integral_of_dominated_loc_of_bound` rather than its
`hasDerivAt` sibling, and the dominating hypothesis has to control the derivative in **every**
coordinate, not only in the differentiated one — the same helper adjustment
`CoordSobolev.coordDerivX_intervalIntegral` records for the same reason.  The price is one factor
`d` inside the proof (`CoordSobolev.fderiv_eq_sum_coordDerivX` plus
`CoordSobolev.norm_projSmulRight_le`), which never reaches the statement.

## Where the hypotheses come from

`physCoeff_coordDerivX` needs `Limit.boxCoeff_coordDerivX`'s package for
`w := fun y => velocityAnalysis (u y) ξ`: `w` continuous, `2π`-periodic, everywhere
differentiable, with continuous `j`-th coordinate derivative.  Differentiability is the analytic
step above; periodicity is a congruence of the velocity integral; the two continuity statements
are `MeasureTheory.continuous_of_dominated` applied once to `u` and once to `∂_{x_j} u`.  That is
what forces the two dominating functions `G₀` (for `u`) and `G` (for its coordinate derivatives)
and the fibrewise continuity `hdcont`.  A `C^K` competitor with `K` large meets all of them.

## Regime

Every `d`, every `j`, every `k`, every `ξ`.  Both sup bounds are Cauchy–Schwarz-free: the two
characters are unimodular, so the only surviving constant is `Limit.boxCoeffConst d = (2π)^{-d/2}`.

## Fidelity

Helpers throughout; no source label, hence no `alignment:` row.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The velocity multiplier on the mixed map -/

/-- **The velocity multiplier on `Limit.physCoeff`.**

    physCoeff (∂_{v_j} u) k ξ = i ξ_j · physCoeff u k ξ .

The position integral is untouched: `Limit.velocityAnalysis_fderiv_single` applies at each frozen
`x`, and the resulting constant leaves the box integral by `Limit.boxCoeff_const_mul`.

Regime: every `d`, `j`, `k`, `ξ`; the hypotheses are Mathlib's `Real.fourier_fderiv` package,
asked fibrewise in `x`. -/
theorem physCoeff_fderiv_velocity {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hint : ∀ x : X d, Integrable (u x) volume)
    (hdiff : ∀ x : X d, Differentiable ℝ (u x))
    (hint' : ∀ x : X d, Integrable (fderiv ℝ (u x)) volume)
    (j : Fin d) (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    physCoeff (fun x v => fderiv ℝ (u x) v (EuclideanSpace.single j (1 : ℝ))) k xi
      = Complex.I * ((xi j : ℝ) : ℂ) * physCoeff u k xi := by
  have hinner : (fun x : X d =>
        velocityAnalysis (fun v => fderiv ℝ (u x) v (EuclideanSpace.single j (1 : ℝ))) xi)
      = fun x : X d => Complex.I * ((xi j : ℝ) : ℂ) * velocityAnalysis (u x) xi := by
    funext x
    exact velocityAnalysis_fderiv_single (hint x) (hdiff x) (hint' x) j xi
  rw [physCoeff_apply, physCoeff_apply, hinner, boxCoeff_const_mul]

/-! ## Differentiation under the velocity integral -/

/-- The velocity character `v ↦ e^{-i⟪ξ,v⟫}` is continuous.  Together with
`Limit.norm_exp_neg_I_mul_ofReal` (its modulus is `1`) this is everything the two parametric
integrals of this module use about it. -/
theorem continuous_velocityChar (xi : EuclideanSpace ℝ (Fin d)) :
    Continuous fun v : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) := by
  refine Complex.continuous_exp.comp (Continuous.neg (continuous_const.mul ?_))
  exact Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)

/-- **The fibrewise Fréchet derivative is measurable in the velocity**, given measurability of the
`d` coordinate derivatives.  `CoordSobolev.fderiv_eq_sum_coordDerivX` writes it as a finite sum of
continuous-linear images of those scalars. -/
theorem aestronglyMeasurable_fderiv_fibre {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hdmeas : ∀ (i : Fin d) (x : X d), AEStronglyMeasurable
      (fun v => CoordSobolev.coordDerivX i (fun y : X d => u y v) x) volume)
    (x : X d) :
    AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ (fun z : X d => u z v) x)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  have heq : (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ (fun z : X d => u z v) x)
      = fun v : EuclideanSpace ℝ (Fin d) => ∑ i : Fin d,
          ContinuousLinearMap.smulRightL ℝ ℝ ℝ (X d) ℂ (ContinuousLinearMap.proj i)
            (CoordSobolev.coordDerivX i (fun z : X d => u z v) x) := by
    funext v
    exact CoordSobolev.fderiv_eq_sum_coordDerivX (fun z : X d => u z v) x
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (X d) ℂ
    (ContinuousLinearMap.proj i)).continuous.comp_aestronglyMeasurable (hdmeas i x)

/-- **The fibrewise Fréchet derivative is dominated by its `d` coordinate derivatives.**

On the sup-normed carrier `Geometry.X d` the Fréchet derivative is the sum of `d` rank-one
operators (`CoordSobolev.fderiv_eq_sum_coordDerivX`), each of operator norm at most the
corresponding coordinate derivative (`CoordSobolev.norm_projSmulRight_le`).  This is the only
place the dimensional factor `d` enters, and it never reaches a statement of this module. -/
theorem norm_fderiv_fibre_le {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbound : ∀ (i : Fin d) (x : X d) (v : EuclideanSpace ℝ (Fin d)),
      ‖CoordSobolev.coordDerivX i (fun y : X d => u y v) x‖ ≤ G v)
    (y : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun z : X d => u z v) y‖ ≤ (d : ℝ) * G v := by
  classical
  rw [CoordSobolev.fderiv_eq_sum_coordDerivX]
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ i : Fin d, ‖(ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight
        (CoordSobolev.coordDerivX i (fun z : X d => u z v) y)‖
      ≤ ∑ _i : Fin d, G v :=
        Finset.sum_le_sum fun i _ =>
          le_trans (CoordSobolev.norm_projSmulRight_le i _) (hbound i y v)
    _ = (d : ℝ) * G v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The candidate derivative's integrand `v ↦ e^{-i⟪ξ,v⟫} · D_x u(·, v)` is integrable: the
character is unimodular and the derivative is dominated by `d · G`. -/
theorem integrable_velocityChar_smul_fderiv {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hGint : Integrable G volume)
    (hdmeas : ∀ (i : Fin d) (x : X d), AEStronglyMeasurable
      (fun v => CoordSobolev.coordDerivX i (fun y : X d => u y v) x) volume)
    (hbound : ∀ (i : Fin d) (x : X d) (v : EuclideanSpace ℝ (Fin d)),
      ‖CoordSobolev.coordDerivX i (fun y : X d => u y v) x‖ ≤ G v)
    (x : X d) (xi : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) • fderiv ℝ (fun z : X d => u z v) x)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine Integrable.mono' (hGint.const_mul (d : ℝ))
    ((continuous_velocityChar xi).aestronglyMeasurable.smul
      (aestronglyMeasurable_fderiv_fibre hdmeas x))
    (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_smul, norm_exp_neg_I_mul_ofReal, one_mul]
  exact norm_fderiv_fibre_le hbound x v

/-- **The velocity integral is Fréchet differentiable in the position variable**, with the
derivative obtained by differentiating under the integral sign:

    D_x (∫ u(·, v) e^{-i⟪ξ,v⟫} dv) (x) = ∫ e^{-i⟪ξ,v⟫} · D_x u(·, v)(x) dv .

This is Mathlib's `hasFDerivAt_integral_of_dominated_of_fderiv_le` with the dominating function
`d · G`; the neighbourhood is all of `X d`, since the hypotheses hold at every base point.  Both
`coordDerivX_velocityAnalysis` and `physCoeff_coordDerivX` spend it — the latter for the *full*
differentiability that `Limit.boxCoeff_coordDerivX` asks for.

Regime: every `d`, `x`, `ξ`. -/
theorem hasFDerivAt_velocityAnalysis {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hGint : Integrable G volume)
    (hmeas : ∀ x : X d, AEStronglyMeasurable (u x) volume)
    (hint : ∀ x : X d, Integrable (u x) volume)
    (hdiff : ∀ (v : EuclideanSpace ℝ (Fin d)) (x : X d),
      DifferentiableAt ℝ (fun y : X d => u y v) x)
    (hdmeas : ∀ (i : Fin d) (x : X d), AEStronglyMeasurable
      (fun v => CoordSobolev.coordDerivX i (fun y : X d => u y v) x) volume)
    (hbound : ∀ (i : Fin d) (x : X d) (v : EuclideanSpace ℝ (Fin d)),
      ‖CoordSobolev.coordDerivX i (fun y : X d => u y v) x‖ ≤ G v)
    (x : X d) (xi : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : X d => velocityAnalysis (u y) xi)
      (∫ v : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) • fderiv ℝ (fun z : X d => u z v) x)
      x := by
  have hchr : Continuous fun v : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) := continuous_velocityChar xi
  have hF'bound : ∀ (y : X d) (v : EuclideanSpace ℝ (Fin d)),
      ‖Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) • fderiv ℝ (fun z : X d => u z v) y‖
        ≤ (d : ℝ) * G v := by
    intro y v
    rw [norm_smul, norm_exp_neg_I_mul_ofReal, one_mul]
    exact norm_fderiv_fibre_le hbound y v
  have hFint : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) =>
        u x v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine Integrable.mono' (hint x).norm ((hmeas x).mul hchr.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]
  simp only [velocityAnalysis_def]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (F := fun y : X d => fun v => u y v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))))
    (F' := fun y : X d => fun v =>
      Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) • fderiv ℝ (fun z : X d => u z v) y)
    (bound := fun v => (d : ℝ) * G v) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (hmeas y).mul hchr.aestronglyMeasurable) hFint
    ((continuous_velocityChar xi).aestronglyMeasurable.smul
      (aestronglyMeasurable_fderiv_fibre hdmeas x))
    (Filter.Eventually.of_forall fun v y _ => hF'bound y v) (hGint.const_mul (d : ℝ))
    ?_
  exact Filter.Eventually.of_forall fun v y _ => (hdiff v y).hasFDerivAt.mul_const _

/-- **Differentiation under the velocity integral.**

    ∂_{x_j} (∫ u(·, v) e^{-i⟪ξ,v⟫} dv) (x) = ∫ ∂_{x_j} u(x, v) e^{-i⟪ξ,v⟫} dv .

`hasFDerivAt_velocityAnalysis` read at the direction `coordinateDirection j`, with the evaluation
pulled through the Bochner integral by `ContinuousLinearMap.integral_apply`.

Regime: every `d`, `j`, `x`, `ξ`.  See the module docstring for why the domination hypotheses
quantify over every coordinate `i` and not only over `j`. -/
theorem coordDerivX_velocityAnalysis {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hGint : Integrable G volume)
    (hmeas : ∀ x : X d, AEStronglyMeasurable (u x) volume)
    (hint : ∀ x : X d, Integrable (u x) volume)
    (hdiff : ∀ (v : EuclideanSpace ℝ (Fin d)) (x : X d),
      DifferentiableAt ℝ (fun y : X d => u y v) x)
    (hdmeas : ∀ (i : Fin d) (x : X d), AEStronglyMeasurable
      (fun v => CoordSobolev.coordDerivX i (fun y : X d => u y v) x) volume)
    (hbound : ∀ (i : Fin d) (x : X d) (v : EuclideanSpace ℝ (Fin d)),
      ‖CoordSobolev.coordDerivX i (fun y : X d => u y v) x‖ ≤ G v)
    (j : Fin d) (x : X d) (xi : EuclideanSpace ℝ (Fin d)) :
    CoordSobolev.coordDerivX j (fun y : X d => velocityAnalysis (u y) xi) x
      = velocityAnalysis (fun v => CoordSobolev.coordDerivX j (fun y : X d => u y v) x) xi := by
  have hcd : CoordSobolev.coordDerivX j (fun y : X d => velocityAnalysis (u y) xi) x
      = fderiv ℝ (fun y : X d => velocityAnalysis (u y) xi) x (Pi.single j (1 : ℝ)) := rfl
  rw [hcd, (hasFDerivAt_velocityAnalysis hGint hmeas hint hdiff hdmeas hbound x xi).fderiv,
    ContinuousLinearMap.integral_apply
      (integrable_velocityChar_smul_fderiv hGint hdmeas hbound x xi),
    velocityAnalysis_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact mul_comm _ _

/-! ## The position multiplier on the mixed map -/

/-- **The position multiplier on `Limit.physCoeff`.**

    physCoeff (∂_{x_j} u) k ξ = i k_j · physCoeff u k ξ .

`coordDerivX_velocityAnalysis` moves the derivative outside the velocity integral, after which
`Limit.boxCoeff_coordDerivX` applies to `w := fun y => velocityAnalysis (u y) ξ`.  Supplying that
lemma's regularity package for `w` is what the continuity and domination hypotheses below are for
(module docstring).

Regime: every `d`, `j`, `k`, `ξ`. -/
theorem physCoeff_coordDerivX (j : Fin d) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {G G₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hGint : Integrable G volume)
    (hG₀int : Integrable G₀ volume)
    (hmeas : ∀ x : X d, AEStronglyMeasurable (u x) volume)
    (hbound₀ : ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)), ‖u x v‖ ≤ G₀ v)
    (hdiff : ∀ (v : EuclideanSpace ℝ (Fin d)) (x : X d),
      DifferentiableAt ℝ (fun y : X d => u y v) x)
    (hdmeas : ∀ (i : Fin d) (x : X d), AEStronglyMeasurable
      (fun v => CoordSobolev.coordDerivX i (fun y : X d => u y v) x) volume)
    (hbound : ∀ (i : Fin d) (x : X d) (v : EuclideanSpace ℝ (Fin d)),
      ‖CoordSobolev.coordDerivX i (fun y : X d => u y v) x‖ ≤ G v)
    (hdcont : ∀ v : EuclideanSpace ℝ (Fin d),
      Continuous fun y : X d => CoordSobolev.coordDerivX j (fun z : X d => u z v) y)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    physCoeff (fun x v => CoordSobolev.coordDerivX j (fun y : X d => u y v) x) k xi
      = Complex.I * ((k j : ℝ) : ℂ) * physCoeff u k xi := by
  classical
  have hchr : Continuous fun v : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) := continuous_velocityChar xi
  have hint : ∀ y : X d, Integrable (u y) (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun y =>
    Integrable.mono' hG₀int (hmeas y) (Filter.Eventually.of_forall fun v => hbound₀ y v)
  have hcont0 : ∀ v : EuclideanSpace ℝ (Fin d), Continuous fun y : X d => u y v := by
    intro v
    have hD : Differentiable ℝ fun y : X d => u y v := fun y => hdiff v y
    exact hD.continuous
  -- `Limit.boxCoeff_coordDerivX`'s package for `w := fun y => velocityAnalysis (u y) ξ`
  have hwcont : Continuous fun y : X d => velocityAnalysis (u y) xi := by
    have heq : (fun y : X d => velocityAnalysis (u y) xi)
        = fun y : X d => ∫ v : EuclideanSpace ℝ (Fin d),
            u y v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) := rfl
    rw [heq]
    refine continuous_of_dominated (fun y => (hmeas y).mul hchr.aestronglyMeasurable)
      (fun y => Filter.Eventually.of_forall fun v => ?_) hG₀int
      (Filter.Eventually.of_forall fun v => (hcont0 v).mul continuous_const)
    rw [norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]
    exact hbound₀ y v
  have hwdiff : ∀ y : X d, DifferentiableAt ℝ (fun z : X d => velocityAnalysis (u z) xi) y :=
    fun y =>
      (hasFDerivAt_velocityAnalysis hGint hmeas hint hdiff hdmeas hbound y xi).differentiableAt
  have hC2 : ∀ y : X d,
      CoordSobolev.coordDerivX j (fun z : X d => velocityAnalysis (u z) xi) y
        = velocityAnalysis (fun v => CoordSobolev.coordDerivX j (fun z : X d => u z v) y) xi :=
    fun y => coordDerivX_velocityAnalysis hGint hmeas hint hdiff hdmeas hbound j y xi
  have hwdcont : Continuous
      (CoordSobolev.coordDerivX j fun z : X d => velocityAnalysis (u z) xi) := by
    have heq : (CoordSobolev.coordDerivX j fun z : X d => velocityAnalysis (u z) xi)
        = fun y : X d => ∫ v : EuclideanSpace ℝ (Fin d),
            CoordSobolev.coordDerivX j (fun z : X d => u z v) y *
              Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) := by
      funext y
      exact hC2 y
    rw [heq]
    refine continuous_of_dominated (fun y => (hdmeas j y).mul hchr.aestronglyMeasurable)
      (fun y => Filter.Eventually.of_forall fun v => ?_) hGint
      (Filter.Eventually.of_forall fun v => (hdcont v).mul continuous_const)
    rw [norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]
    exact hbound j y v
  have hwper : PeriodicX2pi fun z : X d => velocityAnalysis (u z) xi := by
    intro n y
    simp only [velocityAnalysis_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [show u (y + twoPiShift n) v = u y v from hper v n y]
  have hlhs : physCoeff (fun y v => CoordSobolev.coordDerivX j (fun z : X d => u z v) y) k xi
      = boxCoeff (CoordSobolev.coordDerivX j fun z : X d => velocityAnalysis (u z) xi) k := by
    rw [physCoeff_apply]
    congr 1
    funext y
    exact (hC2 y).symm
  rw [hlhs, boxCoeff_coordDerivX j hwcont hwper hwdiff hwdcont k, physCoeff_apply]

/-! ## The `L¹` sup bound on the mixed map -/

/-- **The `L¹` sup bound on the mixed analysis map.**  Both characters are unimodular, so the only
constant that survives is `Limit.boxCoeffConst d = (2π)^{-d/2}`, and the iterated integral of `‖u‖`
is recognised as the joint integral against `Limit.physProdMeasure d` by Fubini.

Regime: every `d`, `k`, `ξ`; `u` jointly integrable on `Q_d × ℝ^d`. -/
theorem norm_physCoeff_le {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    ‖physCoeff u k xi‖ ≤ boxCoeffConst d * ∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d) := by
  have hbox : CylinderFourier.Internal.TorusBox.boxMeasure d
      = (volume : Measure (X d)).restrict
          (CylinderFourier.Internal.TorusBox.sourceBox d) := rfl
  have hprod : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
      ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) := hu
  have hinner : Integrable (fun x : X d => ∫ v : EuclideanSpace ℝ (Fin d), ‖u x v‖)
      (CylinderFourier.Internal.TorusBox.boxMeasure d) := hprod.integral_norm_prod_left
  have hmono : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        ‖velocityAnalysis (u x) xi‖)
      ≤ ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          ∫ v : EuclideanSpace ℝ (Fin d), ‖u x v‖ := by
    rw [← hbox]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _) hinner
      (Filter.Eventually.of_forall fun x => ?_)
    exact norm_velocityAnalysis_le (u x) xi
  have hfubini : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        ∫ v : EuclideanSpace ℝ (Fin d), ‖u x v‖)
      = ∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d) := by
    rw [← hbox, physProdMeasure_def]
    exact integral_integral (f := fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) => ‖u x v‖)
      hprod.norm
  calc ‖physCoeff u k xi‖
      = ‖boxCoeff (fun x : X d => velocityAnalysis (u x) xi) k‖ := by rw [physCoeff_apply]
    _ ≤ boxCoeffConst d *
          ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d, ‖velocityAnalysis (u x) xi‖ :=
        norm_boxCoeff_le _ k
    _ ≤ boxCoeffConst d * ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          ∫ v : EuclideanSpace ℝ (Fin d), ‖u x v‖ :=
        mul_le_mul_of_nonneg_left hmono (boxCoeffConst_nonneg d)
    _ = boxCoeffConst d * ∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d) := by rw [hfubini]

/-- **The `L¹` sup bound on the `α`-th moment's coefficient field.**  `physMomentCoeff u α` is
`physCoeff (v^α u)` by definition and `Limit.physMoment α u` is the joint function `v^α u`, so this
is the previous bound after one congruence.

Regime: every `d`, `α`, `k`, `ξ`; `v^α u` jointly integrable on `Q_d × ℝ^d`. -/
theorem norm_physMomentCoeff_le {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} {α : Fin d → ℕ}
    (hu : Integrable (physMoment α u) (physProdMeasure d))
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    ‖physMomentCoeff u α k xi‖
      ≤ boxCoeffConst d * ∫ p, ‖physMoment α u p‖ ∂(physProdMeasure d) :=
  norm_physCoeff_le (u := fun x v => CylinderFourier.velMonomial α v * u x v) hu k xi

end

end Limit

end LandauDamping
