import AnalysisBase.HarmonicAnalysis.Cylinder.Type
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Count

/-!
# The two mixed `L²` spaces of the cylinder-Fourier foundation

Layer 2 of the canonical cylinder-Fourier foundation.  There are exactly **two** public `L²`
spaces, and both are ordinary Mathlib `Lp` spaces over a product measure:

* `CylinderFourier.CylinderL2 d n = Lp ℂ 2 (cylinderMeasure d n)` — the physical side,
  square-integrable functions of `(x, v) ∈ T^d × R^n`;
* `CylinderFourier.CoeffL2 d n = Lp ℂ 2 (coeffMeasure d n)` — the coefficient side,
  `ℓ²_k L²_η` on the dual lattice-times-velocity-frequency space
  `(Fin d → ℤ) × EuclideanSpace ℝ (Fin n)`, with `coeffMeasure d n = count ⊗ volume`.

Both are Hilbert spaces by the native Mathlib `L²` instances — no bespoke inner product, no
rescaled measure.  Keeping *both* sides `Lp`-over-a-product-measure is deliberate: it lets the
Plancherel isometry (blueprint item 13) be assembled by a single generic product-`L²` tensor
transport (`CylinderFourier.Internal.TensorTransport`) instead of a bespoke argument.

The frequency lattice type is `Fin d → ℤ`, matching the indexing of
`UnitAddTorus.mFourierBasis` (and definitionally equal to
`AnalysisBase.Geometry.PeriodicBox.LatticeVec d`).

## Main declarations

* `CylinderL2 d n` (item 7), `coeffMeasure d n` (item 8), `CoeffL2 d n` (item 9).
* `normSq_L2_eq_integral` — the squared `L²` norm as an integral of squared pointwise norms, for
  an arbitrary measure; not cylinder-specific (folded in from `Plancherel/Slice.lean`'s item
  14.15 per audit finding B1, so both consumers share one proof).
* `coeffL2_normSq_eq_tsum_integral` (item 10):
  `‖a‖² = ∑' k, ∫ η, ‖a (k, η)‖²` — the coefficient functional `𝓜(a)` of the source
  `.tex`, unpacked by Fubini for `count ⊗ volume`.
* `coeffL2_inner_eq_tsum_integral` — the inner-product companion.

The mass-1 vs `(2π)^d` normalization divergence is documented in
`AnalysisBase.HarmonicAnalysis.Cylinder.Type`; nothing in this file introduces a constant.
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ## Item 7 — the physical mixed `L²` space -/

/-- **The one public mixed `L²` space** on the cylinder: `L²(T^d × R^n)` for the reference
measure `cylinderMeasure d n`.  An `abbrev`, so the Hilbert-space structure is the native
Mathlib `L²` one. -/
noncomputable abbrev CylinderL2 (d n : ℕ) : Type :=
  Lp ℂ 2 (cylinderMeasure d n)

/-! ## Item 8 — the coefficient measure -/

/-- The dual (coefficient) index space: position frequencies on the lattice `Fin d → ℤ`,
velocity frequencies on `EuclideanSpace ℝ (Fin n)`. -/
abbrev CoeffIndex (d n : ℕ) : Type :=
  (Fin d → ℤ) × EuclideanSpace ℝ (Fin n)

/-- **The coefficient measure**: counting measure on the frequency lattice tensored with
Lebesgue measure on velocity frequency.  This is the measure for which the source `.tex`'s
coefficient functional `𝓜(a) = ∑ₖ ∫ |a(k, η)|² dη` is literally the `L²` norm. -/
noncomputable def coeffMeasure (d n : ℕ) : Measure (CoeffIndex d n) :=
  (Measure.count : Measure (Fin d → ℤ)).prod
    (volume : Measure (EuclideanSpace ℝ (Fin n)))

theorem coeffMeasure_eq_prod (d n : ℕ) :
    coeffMeasure d n
      = (Measure.count : Measure (Fin d → ℤ)).prod
          (volume : Measure (EuclideanSpace ℝ (Fin n))) := rfl

instance instSigmaFiniteCoeffMeasure (d n : ℕ) : SigmaFinite (coeffMeasure d n) := by
  rw [coeffMeasure_eq_prod]; infer_instance

/-- The coefficient measure of a lattice-point fibre rectangle: counting mass times Lebesgue
mass, with no normalization constant. -/
theorem coeffMeasure_prod (d n : ℕ) (s : Set (Fin d → ℤ))
    (t : Set (EuclideanSpace ℝ (Fin n))) :
    coeffMeasure d n (s ×ˢ t) = Measure.count s * volume t := by
  rw [coeffMeasure_eq_prod, Measure.prod_prod]

/-! ## Item 9 — the coefficient `L²` space -/

/-- **The one public coefficient space**, `ℓ²_k L²_η`, realized as an `Lp` space over the
product measure `count ⊗ volume`. -/
noncomputable abbrev CoeffL2 (d n : ℕ) : Type :=
  Lp ℂ 2 (coeffMeasure d n)

/-! ## Item 10 — Fubini unpacking of the coefficient norm -/

variable {d n : ℕ}

/-- **Fubini engine for `coeffMeasure`.** A Bochner integral against `count ⊗ volume` is a
lattice sum of velocity-frequency integrals.  This is the single measure-theoretic step
behind both the norm and the inner-product unpackings below; `count` contributes the weight
`count.real {k} = 1` at every lattice point, so no constant appears. -/
theorem integral_coeffMeasure_eq_tsum_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : CoeffIndex d n → E) (hF : Integrable F (coeffMeasure d n)) :
    ∫ p, F p ∂(coeffMeasure d n)
      = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n), F (k, η) := by
  have hprod : ∫ p, F p ∂(coeffMeasure d n)
      = ∫ k, (∫ η : EuclideanSpace ℝ (Fin n), F (k, η))
          ∂(Measure.count : Measure (Fin d → ℤ)) := by
    rw [coeffMeasure_eq_prod] at hF ⊢
    exact integral_prod F hF
  rw [hprod, integral_countable (μ := (Measure.count : Measure (Fin d → ℤ)))
    (by rw [coeffMeasure_eq_prod] at hF; exact hF.integral_prod_left)]
  simp only [count_real_singleton, one_smul]

/-- **Item 10 (inner-product form).** The coefficient inner product is the lattice sum of
velocity-frequency inner products. -/
theorem coeffL2_inner_eq_tsum_integral (a b : CoeffL2 d n) :
    ⟪a, b⟫_ℂ = ∑' k : Fin d → ℤ,
      ∫ η : EuclideanSpace ℝ (Fin n),
        (starRingEnd ℂ) ((a : CoeffIndex d n → ℂ) (k, η)) * (b : CoeffIndex d n → ℂ) (k, η) := by
  have hInt : Integrable
      (fun p => ⟪(a : CoeffIndex d n → ℂ) p, (b : CoeffIndex d n → ℂ) p⟫_ℂ)
      (coeffMeasure d n) := L2.integrable_inner a b
  calc ⟪a, b⟫_ℂ
      = ∫ p, ⟪(a : CoeffIndex d n → ℂ) p, (b : CoeffIndex d n → ℂ) p⟫_ℂ
          ∂(coeffMeasure d n) := L2.inner_def a b
    _ = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
          ⟪(a : CoeffIndex d n → ℂ) (k, η), (b : CoeffIndex d n → ℂ) (k, η)⟫_ℂ :=
        integral_coeffMeasure_eq_tsum_integral _ hInt
    _ = _ := by simp only [RCLike.inner_apply']

/-- **The squared `L²` norm as an integral of squared pointwise norms**, for an arbitrary
measure `μ` — not cylinder-specific.  Hoisted here (audit finding B1, items 14–17) from a
duplicate specialized to the velocity measure that used to live in
`Plancherel/Slice.lean:normSq_L2_eq_integral`; both `coeffL2_normSq_eq_tsum_integral` below and
`Plancherel.Slice.normSq_coeffSlice_eq_integral` now consume this one proof. -/
theorem normSq_L2_eq_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : Lp ℂ 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖(g : α → ℂ) x‖ ^ 2 ∂μ := by
  have hInt : Integrable (fun x => ⟪(g : α → ℂ) x, (g : α → ℂ) x⟫_ℂ) μ :=
    L2.integrable_inner g g
  have hae : (fun x => RCLike.re ⟪(g : α → ℂ) x, (g : α → ℂ) x⟫_ℂ)
      = fun x => ‖(g : α → ℂ) x‖ ^ 2 := by
    funext x; rw [inner_self_eq_norm_sq]
  calc ‖g‖ ^ 2
      = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq g).symm
    _ = RCLike.re (∫ x, ⟪(g : α → ℂ) x, (g : α → ℂ) x⟫_ℂ ∂μ) :=
        congrArg RCLike.re (L2.inner_def g g)
    _ = ∫ x, RCLike.re ⟪(g : α → ℂ) x, (g : α → ℂ) x⟫_ℂ ∂μ := (integral_re hInt).symm
    _ = ∫ x, ‖(g : α → ℂ) x‖ ^ 2 ∂μ := by rw [hae]

/-- **Item 10.** The coefficient `L²` norm *is* the source `.tex`'s coefficient functional
`𝓜(a) = ∑ₖ ∫ |a(k, η)|² dη`.  Constant `1`: `count` gives unit mass to each lattice point and
the velocity-frequency factor is plain Lebesgue measure. -/
theorem coeffL2_normSq_eq_tsum_integral (a : CoeffL2 d n) :
    ‖a‖ ^ 2 = ∑' k : Fin d → ℤ,
      ∫ η : EuclideanSpace ℝ (Fin n), ‖(a : CoeffIndex d n → ℂ) (k, η)‖ ^ 2 := by
  have hnsq : Integrable (fun p => ‖(a : CoeffIndex d n → ℂ) p‖ ^ 2) (coeffMeasure d n) := by
    have hInt : Integrable
        (fun p => ⟪(a : CoeffIndex d n → ℂ) p, (a : CoeffIndex d n → ℂ) p⟫_ℂ)
        (coeffMeasure d n) := L2.integrable_inner a a
    simpa only [inner_self_eq_norm_sq] using hInt.re
  rw [normSq_L2_eq_integral]
  exact integral_coeffMeasure_eq_tsum_integral _ hnsq

end CylinderFourier
