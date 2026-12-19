import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Coefficient

/-!
# P07 slice 6, item 26 — the mixed coefficient of a tensor product

Steps 1–2 of `lem:P07-identity`'s proof in
`IntakeTex/P07_energy_linear_background_pedantic.tex` (lines 726–777), **minus the shear**: if a
mixed field factorizes as `H(x, v) = E(x) ψ(v)` with the position factor synthesized from a
summable coefficient family, `E(z) = ∑_ℓ e^{iℓ·z} Ê(ℓ)`, then its mixed Fourier coefficient
factorizes,

`Ĥ(k, ξ) = Ê(k) · ∫ e^{-i⟪v,ξ⟫} ψ(v) dv`.

**Scalar factors.** `Ê` and `ψ` are `ℂ`-valued here. The tex's `lem:P07-identity` contracts a
`ℂ^d`-valued `Ê_ε(t, ℓ)` against a `ℂ^d`-valued `v^α∇_v f^0` with the Hermitian dot product; that
contraction is a finite sum of instances of the scalar statement below (`srcCoeffIntegral` is an
integral, hence additive in `H`), and it is assembled in the item that consumes this one, not
here.

The coefficient on the left is `CylinderFourier.srcCoeffIntegral d d`, which is the tex's own
`def:P07-fourier` on the nose: the `(2π)^{-d}` of `eq:P07-ft` is already inside
`UnitAddTorus.mFourierCoeff`, and the velocity kernel is `e^{-i⟪v,ξ⟫}` verbatim. So no convention
constant appears anywhere below.

## Regime

* `hEh : Summable (fun l => ‖Ê l‖)` — absolute summability of the position coefficients. This is
  the tex's `S_ε(t) < ∞`, and it is what makes the synthesis series converge absolutely and
  uniformly, hence what licenses the `∑_ℓ ↔ ∫∫` interchange of Step 2.
* The mixed field enters as an `L²` class `H : CylinderL2 d d` together with the a.e.
  identification `hH` of its canonical representative with the tensor product. **No integrability
  of `ψ` is required**: the identity is an equality of two Bochner integrals in `v`, obtained by
  pulling the *scalar* `Ê(k)` out, and `MeasureTheory.integral_const_mul` is unconditional. The
  tex's `ψ = v^α∇_v f^0 ∈ L¹ ∩ L²` hypothesis is therefore not needed for the factorization
  itself; it is needed only to produce the `L²` class `H`, which is exactly what `hH` (or
  `mixedCoeff_tensor_toLp`'s `MemLp` hypothesis) supplies.
* The conclusion is **pointwise in `(k, ξ)`**, for every `k` and every `ξ`, not merely a.e. That is
  possible only because `srcCoeffIntegral` is the *literal integral* rather than the `Lp`-based
  `srcCoeff`; a.e.-ness in the position slice is absorbed by the outer `v`-integral through
  `CylinderFourier.ae_slice_of_ae_cylinderMeasure`.

## Proof route

The tex argues by dominated convergence for the partial sums, dominated by `S_ε(t)|ψ|`, then Fubini
on each term, then torus orthogonality `(2π)^{-d}∫_{𝕋^d} e^{-i(k-ℓ)·z} dz = δ_{k,ℓ}`. Here:

* `integral_mFourier` is the orthogonality relation, in the mass-1 normalization where it reads
  `∫_{𝕋^d} e_ℓ = δ_{ℓ,0}` with **no** `(2π)^{-d}` (that factor is already inside the measure — see
  `AnalysisBase.HarmonicAnalysis.Cylinder.Type`'s `F0` divergence note);
* `mFourierCoeff_mFourier_mul` is the `δ_{ℓ,k}` step, at the level of `mFourierCoeff`, which *is*
  the normalized coefficient;
* `mFourierCoeff_torusSynthesis_mul` is the interchange, via
  `MeasureTheory.integral_tsum_of_summable_integral_norm` — the position torus carries a
  probability measure, so the dominating series is literally `∑_ℓ ‖Ê(ℓ)‖ ‖c‖`;
* `mixedCoeff_tensor` assembles, with the velocity integral untouched.

The shear (`affineShear`) and the velocity-weight conversion (`lem:P07-calculus`(ii)) are the other
two steps of `lem:P07-identity` and are **not** part of this item.

## Promotion status

Nothing below mentions a P0x object, `LDParameters`, or any Landau-damping quantity: this is
general harmonic analysis on `CylinderFourier`'s mixed carrier and is promotion-eligible to
`AnalysisBase.HarmonicAnalysis.Cylinder` (next to `SourceNormalized/Coefficient.lean`, whose
`srcCoeffIntegral` it computes). It lands in the paper layer because the cross-repo round trip is a
scheduled batch, not because it belongs here; see the deferral register's `M-batch`.
-/

namespace LandauDamping.Background

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier

variable {d : ℕ}

/-! ## The torus characters: pointwise modulus, and orthogonality against the constant -/

/-- Every torus character has modulus `1` **at every point** (not merely in sup norm, which is
Mathlib's `UnitAddTorus.mFourier_norm`). Regime: all `m` and all `x`; it is the finite product of
the unit-modulus circle characters `fourier (m i)`. -/
theorem norm_mFourier_apply (m : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier m x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

/-- **Torus orthogonality, mass-1 normalization.** The mean of a character over the unit torus is
`δ_{m,0}`:

`∫_{𝕋^d} e_m = if m = 0 then 1 else 0`,   `e_m := UnitAddTorus.mFourier m`.

Regime: all `m : Fin d → ℤ`, against `CylinderFourier.torusMeasure d`, which has total mass `1`.
This is the tex's `(2π)^{-d}∫_{Q_d} e^{-i(k-ℓ)·z}dz = δ_{k,ℓ}` (Step 2 of `lem:P07-identity`) with
the `(2π)^{-d}` already inside the measure. Proved from
`UnitAddTorus.orthonormal_mFourier`, i.e. from the same normalization that makes the cylinder
Plancherel constant `1`. -/
theorem integral_mFourier (m : Fin d → ℤ) :
    ∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier m x ∂(torusMeasure d)
      = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    have h1 : ∀ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier (0 : Fin d → ℤ) x = 1 := by
      intro x
      simp [UnitAddTorus.mFourier_zero]
    rw [if_pos rfl, integral_congr_ae (Filter.Eventually.of_forall h1)]
    simp
  · have h0 : (0 : Fin d → ℤ) ≠ m := fun hz => hm hz.symm
    have h := (UnitAddTorus.orthonormal_mFourier (d := Fin d)).2 h0
    simp only [ContinuousMap.inner_toLp] at h
    have hcongr : ∀ x : UnitAddTorus (Fin d),
        UnitAddTorus.mFourier m x
          = UnitAddTorus.mFourier m x
              * (starRingEnd ℂ) (UnitAddTorus.mFourier (0 : Fin d → ℤ) x) := by
      intro x
      simp [UnitAddTorus.mFourier_zero]
    rw [if_neg hm]
    calc ∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier m x ∂(torusMeasure d)
        = ∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier m x
            * (starRingEnd ℂ) (UnitAddTorus.mFourier (0 : Fin d → ℤ) x)
            ∂(torusMeasure d) :=
          integral_congr_ae (Filter.Eventually.of_forall hcongr)
      _ = 0 := h

/-- **The `δ_{ℓ,k}` step of `lem:P07-identity`, Step 2**, stated at the level of the normalized
coefficient: the `k`-th Fourier coefficient of a single mode times a constant picks out that mode.

Regime: all `l`, `k` and all `c : ℂ`. No integrability hypothesis — the integrand is continuous on
a compact probability space. -/
theorem mFourierCoeff_mFourier_mul (l k : Fin d → ℤ) (c : ℂ) :
    UnitAddTorus.mFourierCoeff (fun x => UnitAddTorus.mFourier l x * c) k
      = if l = k then c else 0 := by
  have hptw : ∀ x : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-k) x • (UnitAddTorus.mFourier l x * c)
        = UnitAddTorus.mFourier (-k + l) x * c := by
    intro x
    rw [smul_eq_mul, ← mul_assoc, ← UnitAddTorus.mFourier_add]
  have hfac : ∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k + l) x * c
        ∂(torusMeasure d)
      = (∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k + l) x ∂(torusMeasure d)) * c :=
    integral_mul_const c _
  rw [mFourierCoeff_eq_integral_torusMeasure,
    integral_congr_ae (Filter.Eventually.of_forall hptw), hfac, integral_mFourier]
  by_cases h : l = k
  · have h0 : -k + l = 0 := by rw [h]; exact neg_add_cancel k
    rw [if_pos h0, if_pos h, one_mul]
  · have h0 : ¬ (-k + l = 0) := fun hz => h (neg_add_eq_zero.mp hz).symm
    rw [if_neg h0, if_neg h, zero_mul]

/-! ## Fourier synthesis of a summable coefficient family -/

/-- **The synthesized torus field** `E = ∑_ℓ e_ℓ Ê(ℓ)`, where `e_ℓ = UnitAddTorus.mFourier l` —
the tex's `eq:P07-Efield`, reconstructing the position factor from its coefficient family. In the
box coordinate `z = 2πx` of `CylinderFourier.Internal.TorusBox` the mode `mFourier l x` is
`e^{iℓ·z}`, so this is the tex's `E_ε(t, z) = ∑_ℓ e^{iℓ·z} Ê_ε(t, ℓ)` verbatim.

Total: a `tsum` of a non-summable family is `0`, so no hypothesis appears in the definition; the
absolute-summability hypothesis `Summable (fun l => ‖Ê l‖)` (the tex's `S_ε(t) < ∞`) enters in
every lemma about it. -/
noncomputable def torusSynthesis (Eh : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑' l : Fin d → ℤ, UnitAddTorus.mFourier l x * Eh l

/-- **The tex's `|E_ε(t, z)| ≤ S_ε(t)`** (Step 1 of `lem:P07-identity`): the synthesized field is
bounded, uniformly in `x`, by the `ℓ¹` norm of its coefficients.

Regime: `Summable (fun l => ‖Ê l‖)` only; no smoothness or decay of `Ê` beyond that. -/
theorem norm_torusSynthesis_le {Eh : (Fin d → ℤ) → ℂ} (hEh : Summable fun l => ‖Eh l‖)
    (x : UnitAddTorus (Fin d)) :
    ‖torusSynthesis Eh x‖ ≤ ∑' l : Fin d → ℤ, ‖Eh l‖ := by
  have hnorm : ∀ l : Fin d → ℤ, ‖Eh l‖ = ‖UnitAddTorus.mFourier l x * Eh l‖ := by
    intro l
    rw [norm_mul, norm_mFourier_apply, one_mul]
  have hsum : Summable fun l : Fin d → ℤ => ‖UnitAddTorus.mFourier l x * Eh l‖ :=
    hEh.congr hnorm
  calc ‖torusSynthesis Eh x‖
      ≤ ∑' l : Fin d → ℤ, ‖UnitAddTorus.mFourier l x * Eh l‖ := norm_tsum_le_tsum_norm hsum
    _ = ∑' l : Fin d → ℤ, ‖Eh l‖ := tsum_congr fun l => (hnorm l).symm

/-- **Step 2 of `lem:P07-identity`, the position leg.** The `k`-th Fourier coefficient of the
synthesized field times a constant is `Ê(k)` times that constant:

`mFourierCoeff (fun x => (∑_ℓ e_ℓ(x) Ê(ℓ)) · c) k = Ê(k) · c`.

Regime: `Summable (fun l => ‖Ê l‖)` and arbitrary `c : ℂ`. This is the dominated-convergence
interchange of the tex's Step 2: on the mass-1 torus the dominating series is literally
`∑_ℓ ‖Ê(ℓ)‖‖c‖`, so `MeasureTheory.integral_tsum_of_summable_integral_norm` applies, and
`mFourierCoeff_mFourier_mul` then collapses the sum to the single term `ℓ = k`. -/
theorem mFourierCoeff_torusSynthesis_mul {Eh : (Fin d → ℤ) → ℂ}
    (hEh : Summable fun l => ‖Eh l‖) (k : Fin d → ℤ) (c : ℂ) :
    UnitAddTorus.mFourierCoeff (fun x => torusSynthesis Eh x * c) k = Eh k * c := by
  set F : (Fin d → ℤ) → UnitAddTorus (Fin d) → ℂ := fun l x =>
    UnitAddTorus.mFourier (-k) x * (UnitAddTorus.mFourier l x * (Eh l * c)) with hF
  have hnormF : ∀ (l : Fin d → ℤ) (x : UnitAddTorus (Fin d)), ‖F l x‖ = ‖Eh l‖ * ‖c‖ := by
    intro l x
    simp only [hF, norm_mul, norm_mFourier_apply, one_mul]
  have hcont : ∀ l : Fin d → ℤ, Continuous (F l) := by
    intro l
    simp only [hF]
    exact (UnitAddTorus.mFourier (-k)).continuous.mul
      ((UnitAddTorus.mFourier l).continuous.mul continuous_const)
  have hint : ∀ l : Fin d → ℤ, Integrable (F l) (torusMeasure d) := by
    intro l
    refine Integrable.mono' (integrable_const (‖Eh l‖ * ‖c‖))
      (hcont l).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    exact le_of_eq (hnormF l x)
  have hIeq : ∀ l : Fin d → ℤ, ∫ x, ‖F l x‖ ∂(torusMeasure d) = ‖Eh l‖ * ‖c‖ := by
    intro l
    rw [integral_congr_ae (Filter.Eventually.of_forall (hnormF l))]
    simp
  have hsum : Summable fun l : Fin d → ℤ => ∫ x, ‖F l x‖ ∂(torusMeasure d) :=
    (hEh.mul_right ‖c‖).congr fun l => (hIeq l).symm
  have hptw : ∀ x : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-k) x • (torusSynthesis Eh x * c)
        = ∑' l : Fin d → ℤ, F l x := by
    intro x
    simp only [hF, smul_eq_mul, torusSynthesis]
    rw [tsum_mul_left]
    congr 1
    rw [← tsum_mul_right]
    exact tsum_congr fun l => mul_assoc _ _ _
  calc UnitAddTorus.mFourierCoeff (fun x => torusSynthesis Eh x * c) k
      = ∫ x, ∑' l : Fin d → ℤ, F l x ∂(torusMeasure d) := by
        rw [mFourierCoeff_eq_integral_torusMeasure]
        exact integral_congr_ae (Filter.Eventually.of_forall hptw)
    _ = ∑' l : Fin d → ℤ, ∫ x, F l x ∂(torusMeasure d) :=
        (integral_tsum_of_summable_integral_norm hint hsum).symm
    _ = ∑' l : Fin d → ℤ, (if l = k then Eh l * c else 0) :=
        tsum_congr fun l => mFourierCoeff_mFourier_mul l k (Eh l * c)
    _ = Eh k * c := tsum_ite_eq k fun l => Eh l * c

/-! ## Item 26 — the mixed coefficient of a tensor product -/

/-- **Item 26 (helper; Steps 1–2 of `lem:P07-identity`, minus the shear).** The mixed
source-normalized coefficient of a tensor product factorizes: if the canonical representative of
`H : L²(𝕋^d × ℝ^d)` agrees a.e. with `(x, v) ↦ E(x) ψ(v)`, where `E = ∑_ℓ e^{iℓ·x} Ê(ℓ)` is
synthesized from an absolutely summable family, then for **every** `k` and **every** `ξ`

`Ĥ(k, ξ) = Ê(k) · ∫_{ℝ^d} e^{-i⟪v,ξ⟫} ψ(v) dv`.

Regime: `Summable (fun l => ‖Ê l‖)` (the tex's `S_ε(t) < ∞`) and the a.e. tensor identification
`hH`. **No integrability of `ψ` is assumed** — see the module docstring. The left-hand side is
`CylinderFourier.srcCoeffIntegral`, the *pointwise* coefficient, which is `def:P07-fourier`
verbatim; the right-hand velocity integral is the source-convention transform of `ψ`, i.e.
`CylinderFourier.fourier_apply_inv_twoPi_smul`'s right-hand side. -/
theorem mixedCoeff_tensor (Eh : (Fin d → ℤ) → ℂ) (hEh : Summable fun l => ‖Eh l‖)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (H : CylinderL2 d d)
    (hH : (H : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p => torusSynthesis Eh p.1 * ψ p.2)
    (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d H k ξ
      = Eh k * ∫ v : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) * ψ v := by
  have hslice : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ᵐ x ∂(torusMeasure d),
        (H : Cylinder d d → ℂ) (x, v) = torusSynthesis Eh x * ψ v :=
    ae_slice_of_ae_cylinderMeasure
      (P := fun p : Cylinder d d =>
        (H : Cylinder d d → ℂ) p = torusSynthesis Eh p.1 * ψ p.2) hH
  have hco : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)))
          * UnitAddTorus.mFourierCoeff (fun x => (H : Cylinder d d → ℂ) (x, v)) k
        = Eh k * (Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) * ψ v) := by
    filter_upwards [hslice] with v hv
    rw [mFourierCoeff_congr_ae hv k, mFourierCoeff_torusSynthesis_mul hEh k (ψ v)]
    ring
  have hfac : ∫ v : EuclideanSpace ℝ (Fin d),
        Eh k * (Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) * ψ v)
      = Eh k * ∫ v : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) * ψ v :=
    integral_const_mul (Eh k) _
  rw [srcCoeffIntegral_apply, integral_congr_ae hco, hfac]

/-- **Item 26, packaged for a producer of the tensor product.** Same statement as
`mixedCoeff_tensor`, with the `L²` class supplied by an `MemLp` hypothesis on the tensor product
itself rather than by an a.e. identification.

Regime: as `mixedCoeff_tensor`, plus `MemLp` of the tensor product. In the tex that membership is
Step 1, and it follows from `S_ε(t) < ∞` together with `⟨v⟩^m∇_v f^0 ∈ L¹ ∩ L²`
(`ass:P07-f0`(F0a)) and the finiteness of the torus measure; **it is taken as a hypothesis here**
rather than derived, because deriving it needs measurability of `torusSynthesis` (uniform
convergence of the synthesis series in `C(𝕋^d, ℂ)`), which is a separate development. -/
theorem mixedCoeff_tensor_toLp (Eh : (Fin d → ℤ) → ℂ) (hEh : Summable fun l => ‖Eh l‖)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (hmem : MemLp (fun p : Cylinder d d => torusSynthesis Eh p.1 * ψ p.2) 2
      (cylinderMeasure d d))
    (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d (hmem.toLp _) k ξ
      = Eh k * ∫ v : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) * ψ v :=
  mixedCoeff_tensor Eh hEh ψ (hmem.toLp _) hmem.coeFn_toLp k ξ

end LandauDamping.Background
