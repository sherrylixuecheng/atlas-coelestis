import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Shear
import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.FieldBound
import LandauDamping.Gevrey.Background.Tensor
import LandauDamping.Gevrey.Background.Calculus
import LandauDamping.Gevrey.Background.Equilibrium
import LandauDamping.Gevrey.Background.Field

/-!
# P07 slice 6, item 27 — `lem:P07-identity`, the transform of the background forcing

`IntakeTex/P07_energy_linear_background_pedantic.tex`, `lem:P07-identity` (`eq:P07-identity`,
line 711, and `eq:P07-identity-mod`):

`\widehat{v^α G}_k(η) = i^{|α|} Ê_ε(t,k) · Φ_α(η − t k)`,  `G(t,z,v) = E_ε(t, z+tv)·∇_v f⁰(v)`,

with `\widehat{v^αG}_0(η) = 0` and the modulus form
`|\widehat{v^αG}_k(η)| ≤ |Ê_ε(t,k)| |Φ_α(η−tk)|`.

## Gate G1-b: the primary conclusion is the equality

`weightedCoeffSq_background_le`'s hypothesis `ha` (slice 5) is the *inequality*
`eq:P07-identity-mod`. Per gate **G1-b** the equality `eq:P07-identity` is proved first and the
modulus form is derived from it here, so that `ha` is discharged from the *definition* of `G` rather
than assumed. `coeff_background_forcing_le` is `ha`'s shape verbatim.

## The dot product is bilinear, not Hermitian

The tex's `Ê·Φ` is `∑_j Ê_j Φ_j`. Mathlib's `⟪x, y⟫_ℂ = ∑_j conj(x_j) y_j` inserts a conjugation on
`Ê` and is therefore **not** `eq:P07-identity` literally, so every statement below uses the
bilinear form `∑ j, Ê j * Φ j` and the Cauchy–Schwarz bound is `norm_sum_mul_le`, proved here from
`norm_inner_le_norm` after conjugating the first slot. The blueprint's `⟪·,·⟫_ℂ` spelling of
gate G1-b has this defect; it does not affect the modulus, hence nothing downstream.

## The shear sign — verified, not assumed

`CylinderFourier.shearMap d t : (x, v) ↦ (x − t·v, v)`, so `G(z,v) = E(z+tv)·∇_vf⁰(v)` is the shear
at **`−t`** of the tensor product `H(z,v) = E(z)·∇_vf⁰(v)`, and
`affineShear d (−t) H k η : \widehat{S_{−t}H}_k(η) = Ĥ_k(η + (−t)·k) = Ĥ_k(η − t·k)`
delivers the `Φ_α(η − tk)` argument of `eq:P07-identity` on the nose, with no `2π`.
`coeFn_shear_neg_background` records the physical reading `(S_{−t}H)(x,v) = H(x + t v, v)`, i.e.
that the object whose coefficient is computed really is `E_ε(t, z+tv)·∇_vf⁰(v)`.

## Pointwise, not a.e.

The conclusion holds for **every** `(k, η)`, because every ingredient — `srcCoeffIntegral`
(`def:P07-fourier` verbatim), `mixedCoeff_tensor`, `affineShear` — is stated against the literal
integral rather than the `Lp`-based `srcCoeff`. This is *stronger* than the blueprint's approved
faithfulness row, which anticipated an a.e. statement; see `coeff_background_forcing` for the
divergence note.

## Hypotheses taken rather than proved

`ass:P07-f0`(F0a) and the Leibniz rule enter as explicit named hypotheses:

* `hEh : Summable (‖Ê(·)‖)` — the tex's `S_ε(t) < ∞`, supplied by `field_l1_le` under `ass:P07-W`
  and `2σ > d`.
* `hf0`, `hdiff`, `hf0'`, `hgrad`, `hgradmeas`, `hwint` — the `L¹`/differentiability side of
  `ass:P07-f0`(F0a), in the exact shape `lem:P07-calculus`(i) and (ii) consume (see
  `Gevrey/Background/Calculus.lean`'s disclosed weakenings).
* `hH` — the `L²` class of the *unsheared* tensor product together with its a.e. identification.
  Step 1 of the tex's proof produces it from `S_ε(t) < ∞` and (F0a); it is a hypothesis here
  because `torusSynthesis`'s joint measurability is a separate development (same reason as
  `mixedCoeff_tensor_toLp`'s `MemLp`). `shear` then supplies `S_{−t}H ∈ L²` as a *theorem*, being
  an isometry.
* **`hLeibniz`** — `eq:P07-leibniz`, the statement that `phiOf g α` **is** `∂^α_ξ(iξ\widehat{f^0})`
  in the word spelling of `lem:P07-calculus`(ii). This is the one genuinely unproved input, and it
  is a recorded divergence: `Base/CoordSobolev/Leibniz.lean`'s
  `leibniz_iteratedCoordDerivX_coord_smul` is stated over `Geometry.X d = Fin d → ℝ` with Mathlib's
  Pi **sup** norm, whereas the frequency variable here is `EuclideanSpace ℝ (Fin d)` (ℓ²), and
  `iteratedFDeriv` over the two norms are different objects. See `srcFourier_velocityWeightedGrad`.

## Main results

* `norm_sum_mul_le` — Cauchy–Schwarz for the bilinear `ℂ^d` dot product.
* `continuous_torusSynthesis`, `fieldOfCoeff_apply_eq_torusSynthesis`, `summable_norm_coord` — the
  scalar/vector bridge between `Tensor.lean`'s `torusSynthesis` and `Field.lean`'s `fieldOfCoeff`.
* `mFourierCoeff_sum_torusSynthesis_mul`, `mixedCoeff_tensor_sum` — item 26 contracted over
  `j : Fin d`, i.e. Steps 1–2 of `lem:P07-identity` for the **vector** field.
* `shearMap_neg_apply`, `coeFn_shear_neg`, `coeFn_shear_neg_background` — the shear at `−t`.
* `srcFourier_velocityWeightedGrad` — Step 3, `lem:P07-calculus`(i)+(ii) composed.
* **`coeff_background_forcing`** — `eq:P07-identity`; `coeff_background_forcing_zero` its `k = 0`
  clause; `norm_coeff_background_forcing_le` and `coeff_background_forcing_le` —
  `eq:P07-identity-mod`, the latter in `weightedCoeffSq_background_le`'s `ha` shape.
-/

namespace LandauDamping.Background

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier

variable {d : ℕ}

/-! ## Cauchy–Schwarz for the bilinear dot product on `ℂ^d` -/

/-- **Cauchy–Schwarz for the tex's `Ê·Φ`.** `‖∑_j x_j y_j‖ ≤ ‖x‖‖y‖` on `EuclideanSpace ℂ (Fin d)`.

Regime: every `d`, every `x, y`. The sum is the **bilinear** dot product, not Mathlib's
`⟪·,·⟫_ℂ` (which conjugates its first slot); the two have the same modulus, and the proof is to
conjugate `x` coordinatewise — an isometry of `EuclideanSpace ℂ (Fin d)` — and apply
`norm_inner_le_norm`. This is the last line of `lem:P07-identity`'s proof. -/
theorem norm_sum_mul_le (x y : EuclideanSpace ℂ (Fin d)) :
    ‖∑ j, x j * y j‖ ≤ ‖x‖ * ‖y‖ := by
  set x' : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun j => (starRingEnd ℂ) (x j)) with hx'
  have hx'app : ∀ j : Fin d, x' j = (starRingEnd ℂ) (x j) := fun _ => rfl
  have hinner : (inner ℂ x' y : ℂ) = ∑ j, x j * y j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.inner_apply, hx'app j, starRingEnd_self_apply]
    exact mul_comm _ _
  have hnorm : ‖x'‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => ?_)
    rw [hx'app j, RCLike.norm_conj]
  calc ‖∑ j, x j * y j‖ = ‖(inner ℂ x' y : ℂ)‖ := by rw [hinner]
    _ ≤ ‖x'‖ * ‖y‖ := norm_inner_le_norm x' y
    _ = ‖x‖ * ‖y‖ := by rw [hnorm]

/-! ## The scalar/vector bridge for the synthesized field -/

/-- **`lem:P07-field-l1`, last sentence, scalar leg.** The synthesized torus field of an absolutely
summable scalar family is continuous. Regime: `Summable (‖Ê(·)‖)` only. Weierstrass: every term has
modulus exactly `‖Ê(ℓ)‖`. This is what makes the finite sum inside
`mFourierCoeff_sum_torusSynthesis_mul` integrable term by term. -/
theorem continuous_torusSynthesis {Eh : (Fin d → ℤ) → ℂ} (hEh : Summable fun l => ‖Eh l‖) :
    Continuous (torusSynthesis Eh) := by
  refine continuous_tsum
    (fun l => (UnitAddTorus.mFourier l).continuous.mul continuous_const) hEh (fun l x => ?_)
  rw [norm_mul, norm_mFourier_apply, one_mul]

/-- Each coordinate family of an absolutely summable `ℂ^d`-valued family is absolutely summable:
`‖Ê(ℓ)_j‖ ≤ ‖Ê(ℓ)‖`. Regime: every `j`; the `ℓ²` norm dominates each coordinate. -/
theorem summable_norm_coord {Eh : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)}
    (hEh : Summable fun l => ‖Eh l‖) (j : Fin d) : Summable fun l => ‖Eh l j‖ :=
  hEh.of_nonneg_of_le (fun _ => norm_nonneg _) fun l => PiLp.norm_apply_le (Eh l) j

/-- **The scalar/vector bridge.** The `j`-th coordinate of `eq:P07-Efield`'s `ℂ^d`-valued synthesis
is the scalar synthesis of the `j`-th coordinate family:

`(∑_ℓ e_ℓ(x) Ê(ℓ))_j = ∑_ℓ e_ℓ(x) Ê(ℓ)_j`.

Regime: `Summable (‖Ê(·)‖)`, which is what licenses moving the coordinate projection — a continuous
linear map — inside the `tsum`. -/
theorem fieldOfCoeff_apply_eq_torusSynthesis
    {Eh : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)} (hEh : Summable fun l => ‖Eh l‖)
    (x : UnitAddTorus (Fin d)) (j : Fin d) :
    fieldOfCoeff Eh x j = torusSynthesis (fun l => Eh l j) x := by
  have hsum : Summable fun l : Fin d → ℤ => UnitAddTorus.mFourier l x • Eh l :=
    Summable.of_norm (hEh.congr fun l => (norm_mFourier_smul Eh l x).symm)
  have hmap := ContinuousLinearMap.map_tsum (EuclideanSpace.proj (𝕜 := ℂ) j) hsum
  rw [fieldOfCoeff, torusSynthesis]
  exact hmap.trans (tsum_congr fun _ => rfl)

/-! ## The velocity kernel `e^{-i⟪v,ξ⟫}` -/

/-- The source's velocity kernel has modulus `1` at every point. Regime: every `ξ`, `v`. -/
theorem norm_srcKernel (ξ v : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  norm_num

/-- The source's velocity kernel is continuous in `v`. Regime: every `ξ`. -/
theorem continuous_srcKernel (ξ : EuclideanSpace ℝ (Fin d)) :
    Continuous fun v : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) := by
  have hc : Continuous fun v : EuclideanSpace ℝ (Fin d) => (inner ℝ v ξ : ℝ) :=
    continuous_id.inner continuous_const
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp hc)).neg)

/-- `ψ ∈ L¹ ⟹ e^{-i⟪·,ξ⟫}ψ ∈ L¹`: the kernel is bounded by `1`. Regime: `Integrable ψ`, every
`ξ`. This is what lets the finite `j`-sum leave the `v`-integral in `mixedCoeff_tensor_sum`, and it
is the only place `ass:P07-f0`(F0a)'s `L¹` half is used in this module. -/
theorem integrable_srcKernel_mul {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : Integrable ψ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable fun v => Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) * ψ v :=
  hψ.bdd_mul (continuous_srcKernel ξ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => le_of_eq (norm_srcKernel ξ v))

/-! ## Steps 1–2 for the contracted (vector) field -/

/-- **Step 2 of `lem:P07-identity`, position leg, contracted.** The `k`-th torus coefficient of a
finite sum of tensor terms picks out the `k`-th coefficient of each position factor:

`mFourierCoeff (fun x => ∑_j (∑_ℓ e_ℓ(x) Ê_j(ℓ)) c_j) k = ∑_j Ê_j(k) c_j`.

Regime: `Summable (‖Ê_j(·)‖)` for each `j`, arbitrary `c : Fin n → ℂ`. Finite additivity of the
coefficient integral needs each summand integrable, which is `continuous_torusSynthesis` plus the
finiteness of `torusMeasure`; then `mFourierCoeff_torusSynthesis_mul` (item 26's position leg)
collapses each term. -/
theorem mFourierCoeff_sum_torusSynthesis_mul {n : ℕ} (Eh : Fin n → (Fin d → ℤ) → ℂ)
    (hEh : ∀ j, Summable fun l => ‖Eh j l‖) (c : Fin n → ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => ∑ j, torusSynthesis (Eh j) x * c j) k
      = ∑ j, Eh j k * c j := by
  have hcont : ∀ j : Fin n, Continuous fun x : UnitAddTorus (Fin d) =>
      UnitAddTorus.mFourier (-k) x • (torusSynthesis (Eh j) x * c j) := fun j =>
    (UnitAddTorus.mFourier (-k)).continuous.smul
      ((continuous_torusSynthesis (hEh j)).mul continuous_const)
  have hbdd : ∀ (j : Fin n) (x : UnitAddTorus (Fin d)),
      ‖UnitAddTorus.mFourier (-k) x • (torusSynthesis (Eh j) x * c j)‖
        ≤ (∑' l : Fin d → ℤ, ‖Eh j l‖) * ‖c j‖ := by
    intro j x
    rw [norm_smul, norm_mFourier_apply, one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_torusSynthesis_le (hEh j) x) (norm_nonneg _)
  have hint : ∀ j : Fin n, Integrable
      (fun x : UnitAddTorus (Fin d) =>
        UnitAddTorus.mFourier (-k) x • (torusSynthesis (Eh j) x * c j)) (torusMeasure d) :=
    fun j => Integrable.mono' (integrable_const ((∑' l : Fin d → ℤ, ‖Eh j l‖) * ‖c j‖))
      (hcont j).aestronglyMeasurable (Filter.Eventually.of_forall (hbdd j))
  have hptw : ∀ x : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-k) x • (∑ j, torusSynthesis (Eh j) x * c j)
        = ∑ j, UnitAddTorus.mFourier (-k) x • (torusSynthesis (Eh j) x * c j) :=
    fun _ => Finset.smul_sum
  rw [mFourierCoeff_eq_integral_torusMeasure,
    integral_congr_ae (Filter.Eventually.of_forall hptw),
    integral_finsetSum _ fun j _ => hint j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mFourierCoeff_eq_integral_torusMeasure]
  exact mFourierCoeff_torusSynthesis_mul (hEh j) k (c j)

/-- **Steps 1–2 of `lem:P07-identity`, minus the shear, for the contracted field.** Item 26
(`mixedCoeff_tensor`) is the scalar statement; this is the finite sum of `n` instances of it that
`eq:P07-identity`'s dot product `Ê·(v^α∇_vf⁰)` actually is:

`Ĥ(k, ξ) = ∑_j Ê_j(k) · \widehat{ψ_j}(ξ)`,  `H(x,v) = ∑_j (∑_ℓ e_ℓ(x)Ê_j(ℓ)) ψ_j(v)`,

pointwise in **every** `(k, ξ)`, with `\widehat{ψ_j} = srcFourier ψ_j` the source-convention
velocity transform (`def:P07-fourier`, no constant).

Regime: `Summable (‖Ê_j(·)‖)` for each `j` (the tex's `S_ε(t) < ∞`), `Integrable ψ_j` for each `j`
(the `L¹` half of `ass:P07-f0`(F0a) — needed here, unlike in the scalar `mixedCoeff_tensor`, only
because a *finite sum* has to leave the `v`-integral), and the a.e. tensor identification `hH`. -/
theorem mixedCoeff_tensor_sum {n : ℕ} (Eh : Fin n → (Fin d → ℤ) → ℂ)
    (hEh : ∀ j, Summable fun l => ‖Eh j l‖)
    (ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℂ) (hψ : ∀ j, Integrable (ψ j))
    (H : CylinderL2 d d)
    (hH : (H : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p => ∑ j, torusSynthesis (Eh j) p.1 * ψ j p.2)
    (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d H k ξ = ∑ j, Eh j k * srcFourier (ψ j) ξ := by
  have hslice := ae_slice_of_ae_cylinderMeasure (P := fun p : Cylinder d d =>
    (H : Cylinder d d → ℂ) p = ∑ j, torusSynthesis (Eh j) p.1 * ψ j p.2) hH
  have hco : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)))
          * UnitAddTorus.mFourierCoeff (fun x => (H : Cylinder d d → ℂ) (x, v)) k
        = ∑ j, Eh j k * (Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) * ψ j v) := by
    filter_upwards [hslice] with v hv
    rw [mFourierCoeff_congr_ae hv k,
      mFourierCoeff_sum_torusSynthesis_mul Eh hEh (fun j => ψ j v) k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [srcCoeffIntegral_apply, integral_congr_ae hco,
    integral_finsetSum _ fun j _ => (integrable_srcKernel_mul (hψ j) ξ).const_mul (Eh j k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [srcFourier_apply]
  exact integral_const_mul (Eh j k) _

/-! ## The shear at `−t` -/

/-- **The shear sign, made explicit.** `shearMap d (−t) (x, v) = (x + t·v, v)`: shearing by `−t` is
what turns the tensor product `H(z,v) = E(z)·∇_vf⁰(v)` into `eq:P07-G`'s
`G(z,v) = E(z+tv)·∇_vf⁰(v)`. Regime: every `t`, `p`. `torusShift` is the `2π`-normalized quotient
map, hence additive, so `torusShift ((−t)•v) = −torusShift (t•v)`. -/
theorem shearMap_neg_apply (t : ℝ) (p : Cylinder d d) :
    shearMap d (-t) p = (p.1 + torusShift (t • p.2), p.2) := by
  rw [shearMap_apply]
  congr 1
  have hneg : torusShift ((-t) • p.2) = -torusShift (t • p.2) := by
    rw [neg_smul]
    funext i
    change ((-(t • p.2) i / (2 * Real.pi) : ℝ) : UnitAddCircle)
      = -(((t • p.2) i / (2 * Real.pi) : ℝ) : UnitAddCircle)
    rw [neg_div, ← AddCircle.coe_neg]
  rw [hneg, sub_neg_eq_add]

/-- **The working surface of the shear at `−t`**: `(S_{−t}H)(x, v) = H(x + t·v, v)` a.e.
Regime: every `t`, every `H`. -/
theorem coeFn_shear_neg (t : ℝ) (H : CylinderL2 d d) :
    ((shear d (-t) H : CylinderL2 d d) : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => (H : Cylinder d d → ℂ) (p.1 + torusShift (t • p.2), p.2) :=
  (coeFn_shear d (-t) H).trans
    (Filter.Eventually.of_forall fun p => by simp only [shearMap_neg_apply])

/-- **`eq:P07-G` verbatim.** The object whose mixed coefficient `coeff_background_forcing`
computes really is the background forcing `G(t,z,v) = E_ε(t, z+tv)·∇_vf⁰(v)`: shearing the tensor
product by `−t` evaluates the field at `z + tv` and leaves the velocity factor alone.

Regime: any a.e. tensor identification `hH` of `H`; every `t`. This lemma is the non-vacuity
witness the blueprint's risk list asks for — it is what ties `coeff_background_forcing`'s left-hand
side to the *definition* of `G`. -/
theorem coeFn_shear_neg_background {n : ℕ} (t : ℝ)
    (Eh : Fin n → (Fin d → ℤ) → ℂ) (ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℂ)
    (H : CylinderL2 d d)
    (hH : (H : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p => ∑ j, torusSynthesis (Eh j) p.1 * ψ j p.2) :
    ((shear d (-t) H : CylinderL2 d d) : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => ∑ j, torusSynthesis (Eh j) (p.1 + torusShift (t • p.2)) * ψ j p.2 := by
  have htrans := (measurePreserving_shearMap d (-t)).quasiMeasurePreserving.ae_eq hH
  refine (coeFn_shear d (-t) H).trans (htrans.trans ?_)
  exact Filter.Eventually.of_forall fun p => by
    simp only [Function.comp_apply, shearMap_neg_apply]

/-! ## Step 3 — converting the velocity weight -/

/-- **The velocity-weighted gradient component** `v^α ∂_{v_j}f⁰`, with `v^α` in the *word* spelling
`∏_{i<N} v_{j_i}` of `lem:P07-calculus`(ii) (`calculus_deriv_fourier`). Every multi-index of total
degree `N` arises as a word's coordinate-multiplicity vector
(`calculus_deriv_fourier_multiIndex`), so this is `ass:P07-f0`'s `v^α∇_vf⁰` componentwise, with
`|α| = N`. Regime: every `N`, `jw`, `f0`, `j`. -/
noncomputable def velocityWeightedGrad {N : ℕ} (jw : Fin N → Fin d)
    (f0 : EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin d) : EuclideanSpace ℝ (Fin d) → ℂ :=
  fun v => (∏ i, ((v (jw i) : ℝ) : ℂ)) * fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ))

theorem velocityWeightedGrad_apply {N : ℕ} (jw : Fin N → Fin d)
    (f0 : EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    velocityWeightedGrad jw f0 j v
      = (∏ i, ((v (jw i) : ℝ) : ℂ)) * fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)) := rfl

/-- **Step 3 of `lem:P07-identity`.** `\widehat{v^α∇_vf⁰}_j = i^{|α|}Φ_{α,j}`:

`srcFourier (v^α ∂_{v_j}f⁰) ξ = i^N · Φ_α(ξ)_j`.

Regime: `f⁰` integrable, differentiable with integrable Fréchet derivative (`lem:P07-calculus`(i)'s
disclosed hypotheses); `hgrad`/`hgradmeas` the moment and measurability hypotheses of
`lem:P07-calculus`(ii); every `N`, word `jw`, `α`, `g`, `j`, `ξ`.

Proof, exactly the tex's: `lem:P07-calculus`(ii) in the form
`\widehat{v^βφ} = i^{|β|}∂^β_ξ\hatφ` (`calculus_fourier_velocityMonomial`) applied to
`φ = ∂_{v_j}f⁰`, then `lem:P07-calculus`(i) (`calculus_fourier_deriv`) to rewrite
`\widehat{∂_{v_j}f⁰}` as `iξ_j\widehat{f^0}`, then `hLeibniz`.

**`hLeibniz` is the divergence.** It asserts `eq:P07-leibniz`, i.e. that `phiOf g α` **is**
`∂^α_ξ(iξ\widehat{f^0})` read through `iteratedFDeriv ℝ N` on the word's directions. It is taken
rather than proved: the repo's Leibniz rule
(`Base/CoordSobolev/Leibniz.leibniz_iteratedCoordDerivX_coord_smul`) lives on
`Geometry.X d = Fin d → ℝ` with the **sup** norm, while the frequency variable here is
`EuclideanSpace ℝ (Fin d)` (ℓ²); the iterated Fréchet derivatives over the two norms are distinct
objects and bridging them is a separate development. Every consumer of `Φ_α` in slices 4–5 uses
only `phiOf`, so nothing downstream depends on this identification. -/
theorem srcFourier_velocityWeightedGrad {N : ℕ} (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf0 : Integrable f0) (hdiff : Differentiable ℝ f0) (hf0' : Integrable (fderiv ℝ f0))
    (jw : Fin N → Fin d) (α : Fin d → ℕ) (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (j : Fin d)
    (hgrad : ∀ n : ℕ, n ≤ N → Integrable fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ n * ‖fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ))‖)
    (hgradmeas : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hLeibniz : ∀ ξ : EuclideanSpace ℝ (Fin d),
      iteratedFDeriv ℝ N
          (fun ζ : EuclideanSpace ℝ (Fin d) => Complex.I * ((ζ j : ℝ) : ℂ) * srcFourier f0 ζ) ξ
          (fun i => EuclideanSpace.single (jw i) (1 : ℝ))
        = phiOf g α ξ j)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    srcFourier (velocityWeightedGrad jw f0 j) ξ = Complex.I ^ N * phiOf g α ξ j := by
  have hstep2 := calculus_fourier_velocityMonomial
    (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)))
    hgrad hgradmeas jw ξ
  have hstep1 : srcFourier
        (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)))
      = fun ζ : EuclideanSpace ℝ (Fin d) => Complex.I * ((ζ j : ℝ) : ℂ) * srcFourier f0 ζ :=
    funext fun ζ => calculus_fourier_deriv f0 hf0 hdiff hf0' j ζ
  have hunfold : velocityWeightedGrad jw f0 j
      = fun v : EuclideanSpace ℝ (Fin d) => (∏ i, ((v (jw i) : ℝ) : ℂ))
          * fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)) := rfl
  rw [hunfold, hstep2, hstep1, hLeibniz ξ]

/-! ## Item 27 — `eq:P07-identity` -/

/-- **`lem:P07-identity` / `eq:P07-identity`.** The mixed Fourier transform of the
velocity-weighted background forcing:

`\widehat{v^αG}_k(η) = i^{|α|} Ê_ε(t,k)·Φ_α(η − t·k)`,  `G(t,z,v) = E_ε(t, z+tv)·∇_vf⁰(v)`,

with `·` the **bilinear** dot product `∑_j Ê_j Φ_j` on `ℂ^d` (see the module docstring), `|α| = N`
the length of the word `jw`, and no convention constant anywhere.

`G` is `shear d (−t) H` for the unsheared tensor product `H` identified by `hH`; that this really
is `E_ε(t, z+tv)·∇_vf⁰(v)` is `coeFn_shear_neg_background`, and the sign is verified by
`shearMap_neg_apply`.

**The conclusion is pointwise, for every `k` and every `η`** — stronger than an a.e. statement —
because the left-hand side is `srcCoeffIntegral` (`def:P07-fourier` verbatim) rather than the
`Lp`-based `srcCoeff`, and both `mixedCoeff_tensor` and `affineShear` are pointwise. The
blueprint's approved faithfulness row anticipated the weaker a.e. form:
*stated a.e. on `coeffMeasure d d` rather than pointwise for every `(k,η)`, because `srcCoeff`'s
codomain is an `Lp` class and this repo has no pointwise mixed coefficient — exactly the gap
`DEC-2` records. `srcCoeffIntegral` is pointwise, and `coeFn_srcCoeff_eq_srcCoeffIntegral` bridges
the two a.e. under an integrability hypothesis, so the a.e. form is the strongest available and is
all items 17–21 consume.* The remaining divergence is `hLeibniz` (`eq:P07-leibniz` taken as a
hypothesis); see `srcFourier_velocityWeightedGrad`.

Regime: `hEh` is `S_ε(t) < ∞` (`field_l1_le`); `hf0`, `hdiff`, `hf0'`, `hgrad`, `hgradmeas`, `hwint`
are `ass:P07-f0`(F0a) in the shape `lem:P07-calculus`(i)/(ii) consume; `hH` is Step 1's `L²` class;
`hLeibniz` is `eq:P07-leibniz`. Every `t`, `k`, `η`, `N`, `jw`, `α`, `g`. -/
theorem coeff_background_forcing {N : ℕ} (t : ℝ)
    (Eh : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (hEh : Summable fun l => ‖Eh l‖)
    (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf0 : Integrable f0) (hdiff : Differentiable ℝ f0) (hf0' : Integrable (fderiv ℝ f0))
    (jw : Fin N → Fin d) (α : Fin d → ℕ) (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hgrad : ∀ (j : Fin d) (n : ℕ), n ≤ N → Integrable fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ n * ‖fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ))‖)
    (hgradmeas : ∀ j : Fin d, AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwint : ∀ j : Fin d, Integrable (velocityWeightedGrad jw f0 j))
    (hLeibniz : ∀ (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ N
          (fun ζ : EuclideanSpace ℝ (Fin d) => Complex.I * ((ζ j : ℝ) : ℂ) * srcFourier f0 ζ) ξ
          (fun i => EuclideanSpace.single (jw i) (1 : ℝ))
        = phiOf g α ξ j)
    (H : CylinderL2 d d)
    (hH : (H : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => ∑ j, fieldOfCoeff Eh p.1 j * velocityWeightedGrad jw f0 j p.2)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d (shear d (-t) H) k η
      = Complex.I ^ N * ∑ j, Eh k j * phiOf g α (η - t • latticeToEuclidean k) j := by
  have hH' : (H : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => ∑ j, torusSynthesis (fun l => Eh l j) p.1
        * velocityWeightedGrad jw f0 j p.2 := by
    refine hH.trans (Filter.Eventually.of_forall fun p => ?_)
    exact Finset.sum_congr rfl fun j _ => by
      rw [fieldOfCoeff_apply_eq_torusSynthesis hEh p.1 j]
  have hsub : η + (-t) • latticeToEuclidean k = η - t • latticeToEuclidean k := by
    rw [neg_smul, ← sub_eq_add_neg]
  rw [affineShear d (-t) H k η, hsub,
    mixedCoeff_tensor_sum (fun j l => Eh l j) (fun j => summable_norm_coord hEh j)
      (velocityWeightedGrad jw f0) hwint H hH' k (η - t • latticeToEuclidean k),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [srcFourier_velocityWeightedGrad f0 hf0 hdiff hf0' jw α g j (hgrad j) (hgradmeas j)
    (hLeibniz j) (η - t • latticeToEuclidean k)]
  ring

/-- **`lem:P07-identity`, the `k = 0` clause**: `\widehat{v^αG}_0(η) = 0` for every `η`.

Regime: `coeff_background_forcing`'s hypotheses plus `hE0 : Ê_ε(t, 0) = 0`, which for the physical
field symbol is automatic — `fieldSymbol W ρ = -i·ℓ·Ŵ(ℓ)ρ̂(ℓ)` carries the factor `ℓ = 0`, i.e.
`norm_fieldSymbol` at `latticeNorm_zero`. The tex derives it from `0 ∉ ℤ^d_*`; here it is the
vanishing of the coefficient itself. -/
theorem coeff_background_forcing_zero {N : ℕ} (t : ℝ)
    (Eh : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (hEh : Summable fun l => ‖Eh l‖)
    (hE0 : Eh (0 : Fin d → ℤ) = 0)
    (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf0 : Integrable f0) (hdiff : Differentiable ℝ f0) (hf0' : Integrable (fderiv ℝ f0))
    (jw : Fin N → Fin d) (α : Fin d → ℕ) (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hgrad : ∀ (j : Fin d) (n : ℕ), n ≤ N → Integrable fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ n * ‖fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ))‖)
    (hgradmeas : ∀ j : Fin d, AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwint : ∀ j : Fin d, Integrable (velocityWeightedGrad jw f0 j))
    (hLeibniz : ∀ (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ N
          (fun ζ : EuclideanSpace ℝ (Fin d) => Complex.I * ((ζ j : ℝ) : ℂ) * srcFourier f0 ζ) ξ
          (fun i => EuclideanSpace.single (jw i) (1 : ℝ))
        = phiOf g α ξ j)
    (H : CylinderL2 d d)
    (hH : (H : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => ∑ j, fieldOfCoeff Eh p.1 j * velocityWeightedGrad jw f0 j p.2)
    (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d (shear d (-t) H) (0 : Fin d → ℤ) η = 0 := by
  rw [coeff_background_forcing t Eh hEh f0 hf0 hdiff hf0' jw α g hgrad hgradmeas hwint hLeibniz
    H hH (0 : Fin d → ℤ) η]
  have hzero : ∀ j : Fin d, Eh (0 : Fin d → ℤ) j
      * phiOf g α (η - t • latticeToEuclidean (0 : Fin d → ℤ)) j = 0 := by
    intro j
    rw [hE0]
    change (0 : ℂ) * _ = 0
    rw [zero_mul]
  rw [Finset.sum_congr rfl fun j _ => hzero j, Finset.sum_const_zero, mul_zero]

/-- **`lem:P07-identity` / `eq:P07-identity-mod`.** The modulus form, derived from the equality by
Cauchy–Schwarz for the bilinear dot product (`norm_sum_mul_le`) and `|i^{|α|}| = 1`:

`|\widehat{v^αG}_k(η)| ≤ ‖Ê_ε(t,k)‖ · ‖Φ_α(η − t·k)‖`,

pointwise in every `(k, η)`. Regime: `coeff_background_forcing`'s. Gate **G1-b**: this is the
derived form, not the primary conclusion. -/
theorem norm_coeff_background_forcing_le {N : ℕ} (t : ℝ)
    (Eh : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (hEh : Summable fun l => ‖Eh l‖)
    (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf0 : Integrable f0) (hdiff : Differentiable ℝ f0) (hf0' : Integrable (fderiv ℝ f0))
    (jw : Fin N → Fin d) (α : Fin d → ℕ) (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hgrad : ∀ (j : Fin d) (n : ℕ), n ≤ N → Integrable fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ n * ‖fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ))‖)
    (hgradmeas : ∀ j : Fin d, AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwint : ∀ j : Fin d, Integrable (velocityWeightedGrad jw f0 j))
    (hLeibniz : ∀ (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ N
          (fun ζ : EuclideanSpace ℝ (Fin d) => Complex.I * ((ζ j : ℝ) : ℂ) * srcFourier f0 ζ) ξ
          (fun i => EuclideanSpace.single (jw i) (1 : ℝ))
        = phiOf g α ξ j)
    (H : CylinderL2 d d)
    (hH : (H : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => ∑ j, fieldOfCoeff Eh p.1 j * velocityWeightedGrad jw f0 j p.2)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    ‖srcCoeffIntegral d d (shear d (-t) H) k η‖
      ≤ ‖Eh k‖ * ‖phiOf g α (η - t • latticeToEuclidean k)‖ := by
  rw [coeff_background_forcing t Eh hEh f0 hf0 hdiff hf0' jw α g hgrad hgradmeas hwint hLeibniz
    H hH k η, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  exact norm_sum_mul_le (Eh k) (phiOf g α (η - t • latticeToEuclidean k))

/-- **Item 27's deliverable for slice 5**: `eq:P07-identity-mod` in the exact shape of
`weightedCoeffSq_background_le`'s hypothesis `ha`, with the physical field symbol
`Ê_ε = fieldSymbol W ρ` (`eq:P07-field`) and `Φ_α = phiOf g α`:

`∀ᵐ p ∂coeffMeasure d d, ‖a p‖ ≤ ‖Ê(p.1)‖ · ‖Φ_α(p.2 − t·p.1)‖`,
where `a p := \widehat{v^αG}_{p.1}(p.2)`.

This is what closes the blueprint's own non-vacuity risk: until this lemma, nothing proved that a
coefficient field satisfying `ha` arises from `E_ε(t, z+tv)·∇_vf⁰(v)`.

Regime: `coeff_background_forcing`'s hypotheses, with `Eh = fieldSymbol W ρ`. The a.e. quantifier
is *free*: `norm_coeff_background_forcing_le` holds pointwise, so `Filter.Eventually.of_forall`
supplies it — see the module docstring's "Pointwise, not a.e." -/
theorem coeff_background_forcing_le {N : ℕ} (t : ℝ) (W ρ : (Fin d → ℤ) → ℂ)
    (hEh : Summable fun l => ‖fieldSymbol W ρ l‖)
    (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf0 : Integrable f0) (hdiff : Differentiable ℝ f0) (hf0' : Integrable (fderiv ℝ f0))
    (jw : Fin N → Fin d) (α : Fin d → ℕ) (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hgrad : ∀ (j : Fin d) (n : ℕ), n ≤ N → Integrable fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ n * ‖fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ))‖)
    (hgradmeas : ∀ j : Fin d, AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwint : ∀ j : Fin d, Integrable (velocityWeightedGrad jw f0 j))
    (hLeibniz : ∀ (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ N
          (fun ζ : EuclideanSpace ℝ (Fin d) => Complex.I * ((ζ j : ℝ) : ℂ) * srcFourier f0 ζ) ξ
          (fun i => EuclideanSpace.single (jw i) (1 : ℝ))
        = phiOf g α ξ j)
    (H : CylinderL2 d d)
    (hH : (H : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => ∑ j, fieldOfCoeff (fieldSymbol W ρ) p.1 j * velocityWeightedGrad jw f0 j p.2) :
    ∀ᵐ p ∂(coeffMeasure d d),
      ‖srcCoeffIntegral d d (shear d (-t) H) p.1 p.2‖
        ≤ ‖fieldSymbol W ρ p.1‖ * ‖phiOf g α (p.2 - t • latticeToEuclidean p.1)‖ :=
  Filter.Eventually.of_forall fun p =>
    norm_coeff_background_forcing_le t (fieldSymbol W ρ) hEh f0 hf0 hdiff hf0' jw α g hgrad
      hgradmeas hwint hLeibniz H hH p.1 p.2

end LandauDamping.Background
