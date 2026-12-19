import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Shear
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Restriction
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.EtaDeriv

/-!
# The torus Fourier coefficient of a translation-line derivative

`UnitAddTorus.mFourierCoeff (∂_{z_j} U) k = i k_j · UnitAddTorus.mFourierCoeff U k`, proved with
**no differentiability theory on the torus at all**.

## Why no torus derivative is needed

The identity above looks like it needs `fderiv` on `UnitAddTorus (Fin d)`, and neither
`AnalysisBase` nor Mathlib has one (Mathlib's own circle integration-by-parts lemmas,
`AddCircle.fourierCoeffOn_of_hasDeriv_right` and its two neighbours, are stated for
`f f' : ℝ → ℂ` on an interval, i.e. **on the periodic lift**, and all three require `n ≠ 0`).

It does not. What the identity actually needs is a derivative *along the translation
one-parameter subgroup*, which is a derivative of a function `ℝ → ℂ`:

    s ↦ UnitAddTorus.mFourierCoeff (fun x => U (x + torusShift (s • e_j))) k

is differentiated at `s = 0` in two ways.

* Through the **translation law** (`mFourierCoeff_translate_single`, itself
  `CylinderFourier.mFourierCoeff_comp_sub` plus `mFourier_torusShift`, both hypothesis-free) it is
  `s ↦ e^{i s k_j} · mFourierCoeff U k`, whose derivative at `0` is `i k_j · mFourierCoeff U k`.
* Through the **integral** (`hasDerivAt_mFourierCoeff_of_dominated`, the parametric-integral engine
  below) it is `mFourierCoeff DU k`, where `DU` is the line derivative.

`HasDerivAt.unique` closes it. No chart, no manifold instance, no torus `fderiv`, no integration by
parts and no boundary term: periodicity is already inside the quotient. There is also **no
`k j = 0` case split** — unlike Mathlib's interval lemmas, both sides are simply `0` there.

## The engine, and where the constant sits

`hasDerivAt_integral_torusMeasure` is Mathlib's
`MeasureTheory.hasDerivAt_integral_of_dominated_loc_of_deriv_le` specialized to `torusMeasure d`.
The specialization is worth a name because `torusMeasure d` is a **probability** measure
(`instIsProbabilityMeasureTorusMeasure`), so the abstract lemma's integrable dominating function
collapses to a plain uniform bound: the hypothesis is a single real constant `C`, and `C` is bound
**before** the integration variable `x` and before the parameter `s`, never `∀ x, ∃ C`.

`hasDerivAt_mFourierCoeff_family_of_dominated` wraps the engine once with the mode factor
`mFourier (-k) x`, which is parameter-independent and of norm `1`
(`CylinderFourier.norm_mFourier_apply`), so it changes neither the hypothesis nor the constant.
Both differentiation sites in this development — the position line here and the velocity line in
`Gevrey/Nonlinear/DtBridge.lean` — are that one wrapper applied to a different family, which is why
it is stated for a general family `W : ℝ → UnitAddTorus (Fin d) → ℂ`.

## The sign

The symbol produced here is `+i k_j`, and it is a genuine sign surface: the companion velocity leg
produces `+i η_j` and `Nonlinear.dtSymbol` subtracts them with the `t`. The `+` is forced by
`mFourierCoeff_translate_single`'s phase `exp (i s k_j)`, which is derived in a named `have` rather
than left to `simp`, and it is checked independently against `sympy` in
`_formalization/p08_dt_carrier_bridge.blueprint.md`'s `math-check:` line.

## Layer

Nothing here mentions a profile, a regularizer, a field or Landau damping: it is
`UnitAddTorus.mFourierCoeff` calculus, and it belongs in `AnalysisBase`'s
`HarmonicAnalysis/Cylinder/` beside `SourceNormalized/Shear.lean`, whose `mFourierCoeff_comp_sub`
it consumes. Promotion candidate, same batch as `PROM-P08-torusconv`.
-/

open MeasureTheory Metric Filter
open scoped ENNReal Topology CylinderFourier

namespace CylinderFourier

noncomputable section

variable {d : ℕ}

/-! ## The coordinate translation line of the torus -/

/-- `torusShift` is additive. Proved coordinatewise on the quotient, since `torusShift` is
`boxToTorus` of the coordinate vector and `boxToTorus` divides each coordinate by `2π`. -/
theorem torusShift_add (v w : EuclideanSpace ℝ (Fin d)) :
    torusShift (v + w) = torusShift v + torusShift w := by
  funext i
  change (((v + w) i / (2 * Real.pi) : ℝ) : UnitAddCircle)
      = ((v i / (2 * Real.pi) : ℝ) : UnitAddCircle) + ((w i / (2 * Real.pi) : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_add]
  congr 1
  have hco : (v + w) i = v i + w i := rfl
  rw [hco]
  ring

/-- `torusShift` is odd, from additivity and `torusShift_zero`. -/
theorem torusShift_neg (v : EuclideanSpace ℝ (Fin d)) :
    torusShift (-v) = -torusShift v := by
  have h : torusShift (-v) + torusShift v = 0 := by
    rw [← torusShift_add, neg_add_cancel, torusShift_zero]
  exact add_eq_zero_iff_eq_neg.mp h

/-- **D1.** Translating *forward* along the `j`-th coordinate line by `s` is translating
*backward* by `-s`, which is the shape `mFourierCoeff_comp_sub` consumes. -/
theorem torusShift_smul_single_neg (s : ℝ) (j : Fin d) :
    (fun x : UnitAddTorus (Fin d) =>
        x + torusShift (s • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))))
      = fun x : UnitAddTorus (Fin d) =>
        x - torusShift ((-s) • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))) := by
  funext x
  rw [neg_smul, torusShift_neg, sub_neg_eq_add]

/-- **D2.** The mode pullback of a backward coordinate shift, with **no `2π`**: the two sign flips
(the `-k` in the mode and the `-s` in the shift) cancel, leaving `e^{i s k_j}`.

This is `mFourierCoeff_slice_shear`'s `hphase` step at `v = s • e_j`. -/
theorem mFourier_neg_torusShift_single (k : Fin d → ℤ) (s : ℝ) (j : Fin d) :
    UnitAddTorus.mFourier (-k)
        (torusShift ((-s) • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))))
      = Complex.exp (Complex.I * ((s * (k j : ℝ) : ℝ) : ℂ)) := by
  rw [mFourier_torusShift, latticeToEuclidean_neg, inner_neg_left, real_inner_smul_right,
    inner_single_eq_apply, latticeToEuclidean_apply]
  push_cast
  ring_nf

/-- **D3. The translation law along a coordinate line.** For **every** `U` — no measurability, no
integrability, no differentiability — the `k`-th torus Fourier coefficient of `U` translated by
`s • e_j` is `e^{i s k_j}` times that of `U`.

This is `CylinderFourier.mFourierCoeff_comp_sub` (itself hypothesis-free) specialized to the
coordinate line, and it is the whole source of the `+i k_j` below. -/
theorem mFourierCoeff_translate_single (U : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℤ)
    (j : Fin d) (s : ℝ) :
    UnitAddTorus.mFourierCoeff
        (fun x => U (x + torusShift (s • (EuclideanSpace.single j (1 : ℝ) :
          EuclideanSpace ℝ (Fin d))))) k
      = Complex.exp (Complex.I * ((s * (k j : ℝ) : ℝ) : ℂ)) * UnitAddTorus.mFourierCoeff U k := by
  have hpt : ∀ x : UnitAddTorus (Fin d),
      x + torusShift (s • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)))
        = x - torusShift ((-s) •
          (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))) :=
    fun x => congrFun (torusShift_smul_single_neg (d := d) s j) x
  have hfun : (fun x : UnitAddTorus (Fin d) =>
      U (x + torusShift (s • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)))))
      = fun x : UnitAddTorus (Fin d) =>
        U (x - torusShift ((-s) •
          (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)))) := by
    funext x
    rw [hpt x]
  rw [hfun, mFourierCoeff_comp_sub U _ k, mFourier_neg_torusShift_single k s j]

/-- **D4. The `s`-derivative through the translation law**, at `s = 0`: the coefficient of the
translated function is `e^{i s k_j} · \hat U(k)`, so its derivative at `0` is
`i k_j · \hat U(k)`.

**This is the whole "differentiate the torus coefficient in position" half of the seam, and it
costs no differentiation theory.** Regime: every `U`, `k`, `j`; no hypothesis whatsoever. -/
theorem hasDerivAt_mFourierCoeff_translate_single (U : UnitAddTorus (Fin d) → ℂ)
    (k : Fin d → ℤ) (j : Fin d) :
    HasDerivAt
      (fun s : ℝ => UnitAddTorus.mFourierCoeff
        (fun x => U (x + torusShift (s • (EuclideanSpace.single j (1 : ℝ) :
          EuclideanSpace ℝ (Fin d))))) k)
      (Complex.I * ((k j : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff U k) 0 := by
  have hfun : (fun s : ℝ => UnitAddTorus.mFourierCoeff
      (fun x => U (x + torusShift (s • (EuclideanSpace.single j (1 : ℝ) :
        EuclideanSpace ℝ (Fin d))))) k)
      = fun s : ℝ =>
        Complex.exp (Complex.I * ((s * (k j : ℝ) : ℝ) : ℂ)) * UnitAddTorus.mFourierCoeff U k := by
    funext s
    exact mFourierCoeff_translate_single U k j s
  -- the phase is derived explicitly rather than left to `simp`: it is the sign surface
  have hbase : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
  have hlinfun : (fun s : ℝ => Complex.I * ((s * (k j : ℝ) : ℝ) : ℂ))
      = fun s : ℝ => (Complex.I * ((k j : ℝ) : ℂ)) * (s : ℂ) := by
    funext s
    push_cast
    ring
  have hlin : HasDerivAt (fun s : ℝ => Complex.I * ((s * (k j : ℝ) : ℝ) : ℂ))
      (Complex.I * ((k j : ℝ) : ℂ)) 0 := by
    rw [hlinfun]
    simpa using hbase.const_mul (Complex.I * ((k j : ℝ) : ℂ))
  have hexp := hlin.cexp
  have hzero : Complex.exp (Complex.I * (((0 : ℝ) * (k j : ℝ) : ℝ) : ℂ)) = 1 := by
    norm_num
  rw [hzero, one_mul] at hexp
  rw [hfun]
  exact hexp.mul_const (UnitAddTorus.mFourierCoeff U k)

/-! ## Integrability and additivity of `mFourierCoeff` on the probability torus -/

/-- On the mass-one torus a uniform bound gives integrability outright — the same reason the
engine's dominating function below is a constant. `C` is bound outside `x`. -/
theorem integrable_of_bound_torusMeasure {f : UnitAddTorus (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f (torusMeasure d)) (C : ℝ) (hbound : ∀ x, ‖f x‖ ≤ C) :
    Integrable f (torusMeasure d) :=
  Integrable.mono' (integrable_const C) hf (Filter.Eventually.of_forall hbound)

/-- **The uniform coefficient bound on the mass-one torus**: every Fourier coefficient of a
function is bounded by its `L¹` norm, `‖ĝ(k)‖ ≤ ∫ ‖g‖`.

The mass-one normalization of `torusMeasure` is what makes the constant `1`. There is **no
integrability hypothesis**: `norm_integral_le_integral_norm` holds for the Bochner integral
unconditionally, a non-integrable integral being `0`.

Regime: every `k`, every `g`. This is the `L¹` companion of
`enorm_mFourierCoeff_le_eLpNorm` (`Plancherel/CoeffIntegral.lean`).

Moved here from `Gevrey/Nonlinear/Interface/Convolution.lean` (gate G4-c-i of
`_formalization/p08_h1_synthesis_bridge.blueprint.md`), where it was misfiled: the statement
mentions no field, no profile and no Landau-damping object, and a `Base/` module needs it. The one
citation that changed in the move is `Background.norm_mFourier_apply` → the identical
`CylinderFourier.norm_mFourier_apply`, which is what this layer can reach. -/
theorem norm_mFourierCoeff_le (g : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℤ) :
    ‖UnitAddTorus.mFourierCoeff g k‖ ≤ ∫ x, ‖g x‖ ∂(torusMeasure d) := by
  rw [mFourierCoeff_eq_integral_torusMeasure]
  calc ‖∫ x, UnitAddTorus.mFourier (-k) x • g x ∂(torusMeasure d)‖
      ≤ ∫ x, ‖UnitAddTorus.mFourier (-k) x • g x‖ ∂(torusMeasure d) :=
        norm_integral_le_integral_norm _
    _ = ∫ x, ‖g x‖ ∂(torusMeasure d) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [smul_eq_mul, norm_mul, norm_mFourier_apply, one_mul]

/-- The integrand of `mFourierCoeff` is integrable as soon as the function is: the mode is
unimodular (`norm_mFourier_apply`). -/
theorem integrable_mFourier_smul_torusMeasure {f : UnitAddTorus (Fin d) → ℂ}
    (hf : Integrable f (torusMeasure d)) (k : Fin d → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier (-k) x • f x) (torusMeasure d) := by
  refine Integrable.mono' hf.norm
    ((UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.smul hf.1) ?_
  filter_upwards with x
  rw [norm_smul, norm_mFourier_apply, one_mul]

/-- `mFourierCoeff` is additive on integrable functions. The integrability hypotheses are not
decoration: `mFourierCoeff` is a Bochner integral, and the integral of a difference splits only
when both pieces are integrable. -/
theorem mFourierCoeff_sub {f g : UnitAddTorus (Fin d) → ℂ}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => f x - g x) k
      = UnitAddTorus.mFourierCoeff f k - UnitAddTorus.mFourierCoeff g k := by
  rw [mFourierCoeff_eq_integral_torusMeasure, mFourierCoeff_eq_integral_torusMeasure,
    mFourierCoeff_eq_integral_torusMeasure,
    ← integral_sub (integrable_mFourier_smul_torusMeasure hf k)
      (integrable_mFourier_smul_torusMeasure hg k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_sub]

/-! ## The parametric-integral engine over the (probability) torus measure -/

/-- **D5. Differentiation under the torus integral**, Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` specialized to `torusMeasure d`.

Because `torusMeasure d` is a **probability** measure, the abstract lemma's integrable dominating
function is a plain constant: the hypothesis is one real `C`, bound **outside** both the
integration variable `x` and the parameter `s`.

Regime: any radius `r > 0` around any `s₀`; the measurability hypothesis only on the ball, the
integrability hypothesis only at `s₀`. -/
theorem hasDerivAt_integral_torusMeasure {F F' : ℝ → UnitAddTorus (Fin d) → ℂ} {s₀ r : ℝ}
    (hr : 0 < r)
    (hmeas : ∀ s ∈ Metric.ball s₀ r, AEStronglyMeasurable (F s) (torusMeasure d))
    (hmeas' : AEStronglyMeasurable (F' s₀) (torusMeasure d))
    (C : ℝ)
    (hbound : ∀ᵐ x ∂(torusMeasure d), ∀ s ∈ Metric.ball s₀ r, ‖F' s x‖ ≤ C)
    (hdiff : ∀ᵐ x ∂(torusMeasure d), ∀ s ∈ Metric.ball s₀ r,
      HasDerivAt (fun σ => F σ x) (F' s x) s)
    (hint : Integrable (F s₀) (torusMeasure d)) :
    HasDerivAt (fun s => ∫ x, F s x ∂(torusMeasure d))
      (∫ x, F' s₀ x ∂(torusMeasure d)) s₀ := by
  have hs : Metric.ball s₀ r ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hr
  have hFmeas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (torusMeasure d) :=
    Filter.mem_of_superset hs hmeas
  have hCint : Integrable (fun _ : UnitAddTorus (Fin d) => C) (torusMeasure d) :=
    integrable_const C
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hFmeas hint hmeas'
    hbound hCint hdiff).2

/-- **D5a (the shared wrapper).** The engine with the mode factor `mFourier (-k) x` already in
place: the factor does not depend on the parameter and has norm `1`, so the domination constant is
unchanged.

Both differentiation sites of the bridge are this lemma at a different family `W`: the position
line (`hasDerivAt_mFourierCoeff_of_dominated`, `W s x = U (x + torusShift (s • e_j))`) and the
velocity line (`Nonlinear.hasDerivAt_fiberCoeff_of_dominated`, `W s x = G x (v₀ + s • e_j)`).
Stating it once for a general family is what keeps the mode-factor bookkeeping from being written
twice. -/
theorem hasDerivAt_mFourierCoeff_family_of_dominated
    {W W' : ℝ → UnitAddTorus (Fin d) → ℂ} {s₀ r : ℝ}
    (hr : 0 < r)
    (hmeas : ∀ s ∈ Metric.ball s₀ r, AEStronglyMeasurable (W s) (torusMeasure d))
    (hmeas' : AEStronglyMeasurable (W' s₀) (torusMeasure d))
    (C : ℝ)
    (hbound : ∀ᵐ x ∂(torusMeasure d), ∀ s ∈ Metric.ball s₀ r, ‖W' s x‖ ≤ C)
    (hdiff : ∀ᵐ x ∂(torusMeasure d), ∀ s ∈ Metric.ball s₀ r,
      HasDerivAt (fun σ => W σ x) (W' s x) s)
    (hint : Integrable (W s₀) (torusMeasure d)) (k : Fin d → ℤ) :
    HasDerivAt (fun s : ℝ => UnitAddTorus.mFourierCoeff (W s) k)
      (UnitAddTorus.mFourierCoeff (W' s₀) k) s₀ := by
  have hmode : AEStronglyMeasurable (fun x : UnitAddTorus (Fin d) =>
      UnitAddTorus.mFourier (-k) x) (torusMeasure d) :=
    (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
  have hL : (fun s : ℝ => UnitAddTorus.mFourierCoeff (W s) k)
      = fun s : ℝ => ∫ x, UnitAddTorus.mFourier (-k) x • W s x ∂(torusMeasure d) := by
    funext s
    exact mFourierCoeff_eq_integral_torusMeasure (W s) k
  rw [hL, mFourierCoeff_eq_integral_torusMeasure (W' s₀) k]
  refine hasDerivAt_integral_torusMeasure
    (F := fun s x => UnitAddTorus.mFourier (-k) x • W s x)
    (F' := fun s x => UnitAddTorus.mFourier (-k) x • W' s x) hr
    (fun s hs => hmode.smul (hmeas s hs)) (hmode.smul hmeas') C ?_ ?_ ?_
  · filter_upwards [hbound] with x hx
    intro s hs
    rw [norm_smul, norm_mFourier_apply, one_mul]
    exact hx s hs
  · filter_upwards [hdiff] with x hx
    intro s hs
    exact (hx s hs).const_smul (UnitAddTorus.mFourier (-k) x)
  · refine Integrable.mono' hint.norm
      (hmode.smul (hmeas s₀ (Metric.mem_ball_self hr))) ?_
    filter_upwards with x
    rw [norm_smul, norm_mFourier_apply, one_mul]

/-- **D6. The `s`-derivative through the integral.** If every translate of `U` along the `j`-th
coordinate line is measurable, if the line derivative of `U` is `DU` at every point of a ball of
radius `r > 0` for a.e. `x`, if `‖DU‖ ≤ C` with `C` bound **outside** `x`, and if `U` is integrable
on the (mass-one) torus, then

    d/ds |_{s=0} mFourierCoeff (U (· + torusShift (s • e_j))) k = mFourierCoeff DU k.

Hypotheses are the blueprint's (S1), (S2), (S3) verbatim, with `C` a parameter. Note that the
derivative at parameter `s` is `DU` read at the *translated* point, which is what a genuine line
derivative supplies and what makes a single `DU` (rather than an `s`-indexed family) the right
shape. -/
theorem hasDerivAt_mFourierCoeff_of_dominated (U DU : UnitAddTorus (Fin d) → ℂ)
    (k : Fin d → ℤ) (j : Fin d) {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ s : ℝ, AEStronglyMeasurable
      (fun x => U (x + torusShift (s • (EuclideanSpace.single j (1 : ℝ) :
        EuclideanSpace ℝ (Fin d))))) (torusMeasure d))
    (hmeas' : AEStronglyMeasurable DU (torusMeasure d))
    (C : ℝ) (hbound : ∀ x, ‖DU x‖ ≤ C)
    (hdiff : ∀ᵐ x ∂(torusMeasure d), ∀ s ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun σ : ℝ => U (x + torusShift (σ •
        (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)))))
        (DU (x + torusShift (s • (EuclideanSpace.single j (1 : ℝ) :
          EuclideanSpace ℝ (Fin d))))) s)
    (hint : Integrable U (torusMeasure d)) :
    HasDerivAt
      (fun s : ℝ => UnitAddTorus.mFourierCoeff
        (fun x => U (x + torusShift (s • (EuclideanSpace.single j (1 : ℝ) :
          EuclideanSpace ℝ (Fin d))))) k)
      (UnitAddTorus.mFourierCoeff DU k) 0 := by
  have hmain := hasDerivAt_mFourierCoeff_family_of_dominated
    (W := fun s x => U (x + torusShift (s •
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)))))
    (W' := fun s x => DU (x + torusShift (s •
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)))))
    (s₀ := 0) hr (fun s _ => hmeas s)
    (by simpa only [zero_smul, torusShift_zero, add_zero] using hmeas') C
    (Filter.Eventually.of_forall fun x s _ => hbound _) hdiff
    (by simpa only [zero_smul, torusShift_zero, add_zero] using hint) k
  simpa only [zero_smul, torusShift_zero, add_zero] using hmain

/-- **D7. `def:P08-field`, position half: the torus Fourier coefficient of a coordinate
derivative.**

    mFourierCoeff DU k = i k_j · mFourierCoeff U k,

where `DU` is the derivative of `U` along the `j`-th translation line, under the disclosed
regularity (S1)–(S3): measurability of the translates, existence of the line derivative on a ball
of radius `r > 0` for a.e. `x`, a uniform bound `C` on it (bound **outside** `x`), and
integrability of `U` on the (mass-one) torus.

**Regime: every `k`, including `k j = 0`** — both sides are then `0`, so unlike Mathlib's
`AddCircle.fourierCoeffOn_of_hasDerivAt` there is no `n ≠ 0` hypothesis and no case split. -/
theorem mFourierCoeff_lineDeriv (U DU : UnitAddTorus (Fin d) → ℂ)
    (k : Fin d → ℤ) (j : Fin d) {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ s : ℝ, AEStronglyMeasurable
      (fun x => U (x + torusShift (s • (EuclideanSpace.single j (1 : ℝ) :
        EuclideanSpace ℝ (Fin d))))) (torusMeasure d))
    (hmeas' : AEStronglyMeasurable DU (torusMeasure d))
    (C : ℝ) (hbound : ∀ x, ‖DU x‖ ≤ C)
    (hdiff : ∀ᵐ x ∂(torusMeasure d), ∀ s ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun σ : ℝ => U (x + torusShift (σ •
        (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)))))
        (DU (x + torusShift (s • (EuclideanSpace.single j (1 : ℝ) :
          EuclideanSpace ℝ (Fin d))))) s)
    (hint : Integrable U (torusMeasure d)) :
    UnitAddTorus.mFourierCoeff DU k
      = Complex.I * ((k j : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff U k :=
  (hasDerivAt_mFourierCoeff_of_dominated U DU k j hr hmeas hmeas' C hbound hdiff hint).unique
    (hasDerivAt_mFourierCoeff_translate_single U k j)

end

end CylinderFourier
