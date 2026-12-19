import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Pairing

/-!
# Coefficient extensionality on the cylinder

Two elements of `CylinderL2 d d` whose source-normalized coefficient slices agree a.e. at **every**
lattice mode are equal, and the same statement against a finite linear combination.

## Why the balanced case, and why extensionality is worth a module

The mechanism is the balanced source-normalized Plancherel identity
`plancherel_sourceNormalized_of_dim_eq`, whose dilation constant is `1` **exactly because
`n = d`**: applied to `A - B`, every mode contributes `∫ ‖srcCoeff (A - B) (k, ·)‖² = 0`, hence
`boxNorm d d (A - B) = 0`, hence `A = B` by `boxNorm_eq_zero_iff`. At `n ≠ d` the identity carries a
`(2π)`-power and the argument still runs, but this module states only the balanced case, which
is the one a consumer of the mixed transform on the balanced cylinder uses.

What it buys is worth naming, because it is structural rather than technical. A layer whose lemmas
conclude *coefficient* identities — one mode and one frequency at a time — must otherwise pair each
identity against a test element, which means exchanging a `∑'_k ∫_η` with a finite sum, i.e. Fubini
plus a summability side condition at every step. With extensionality each such identity becomes an
equation **between `CylinderL2 d d` elements**, and the pairings then come apart by
`inner_sub_left`, `inner_sum_right` and `inner_smul_left`, which is algebra. No `∫ ∑ = ∑ ∫` and
no summability hypothesis is incurred downstream as a consequence.

## The asymmetry in the hypotheses is deliberate

`srcCoeff_finset_sum` and `coeFn_finset_sum_smul` — the a.e. linearity of `srcCoeff` and of the `Lp`
representative over a finite combination — assume **nothing** of the summands. Both are a
`Finset.induction_on` over `srcCoeff_add`/`srcCoeff_smul` and `Lp.coeFn_add`/`Lp.coeFn_smul`,
all four of which are unconditional a.e. laws. So the two combination forms
`cylinderL2_ext_finset_sum_smul_ae` and `cylinderL2_ext_sub_finset_sum_smul_ae` carry no regularity
either: whatever regularity a caller needs is spent turning *its own* pointwise statement into an
a.e. one, never on the sum.

## Provenance

Commissioned by the Landau-damping repository, whose decomposition layer is stated entirely in
coefficient identities; promoted here unchanged under its register entry `PROM-P08-selfadjoint`.
Four further declarations of that entry's batch — the two `srcCoeffIntegral`-form extensionality
statements, the `B`-minus-a-combination form and the real-symbol multiplier self-adjointness —
stayed behind, because each hypothesizes that repository's `ProfileSliceRegular`, a bundle this
library does not have; see the register entry.

## Regime

Every `d`, `n` where stated; the extensionality statements need the balanced case `n = d`. Every
index type, every finite index set and every scalar family. No regularity whatever is assumed of any
element.
-/

open MeasureTheory
open scoped ComplexConjugate

namespace CylinderFourier

noncomputable section

variable {d n : ℕ}

/-! ## Coefficient extensionality -/

/-- **Coefficient extensionality on the cylinder, a.e. form.**  Two `L²` cylinder profiles whose
source-normalized coefficient slices agree `volume`-a.e. at **every** lattice mode are equal.

The proof is the balanced Plancherel identity `plancherel_sourceNormalized_of_dim_eq` (whose
dilation constant is `1` exactly because `n = d`) applied to the difference: each mode contributes
`∫ ‖srcCoeff (A - B) (k, ·)‖² = 0`, so `boxNorm d d (A - B) ^ 2 = 0` and `boxNorm_eq_zero_iff`
finishes.

Regime: every `d`; `n = d` is required (the balanced case), and no regularity whatever is assumed of
`A` or `B`.  General cylinder harmonic analysis with no Landau-damping content — a promotion
candidate, see the module docstring. -/
theorem cylinderL2_ext_of_srcCoeff_ae (A B : CylinderL2 d d)
    (h : ∀ k : Fin d → ℤ,
      (fun η : EuclideanSpace ℝ (Fin d) => srcCoeff d d A (k, η))
        =ᵐ[volume] fun η => srcCoeff d d B (k, η)) :
    A = B := by
  have hzero : ∀ k : Fin d → ℤ,
      (∫ η : EuclideanSpace ℝ (Fin d), ‖srcCoeff d d (A - B) (k, η)‖ ^ 2) = 0 := by
    intro k
    have hs := ae_slice_of_ae_coeffMeasure (srcCoeff_sub A B) k
    have hae : (fun η : EuclideanSpace ℝ (Fin d) => ‖srcCoeff d d (A - B) (k, η)‖ ^ 2)
        =ᵐ[volume] fun _ => (0 : ℝ) := by
      filter_upwards [hs, h k] with η h1 h2
      simp only [Pi.sub_apply] at h1
      rw [h1, h2, sub_self, norm_zero]
      norm_num
    rw [integral_congr_ae hae, integral_zero]
  have hpl := plancherel_sourceNormalized_of_dim_eq d (A - B)
  rw [tsum_congr hzero, tsum_zero] at hpl
  have hb : boxNorm d d (A - B) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hpl.symm
  exact sub_eq_zero.mp (boxNorm_eq_zero_iff.mp hb)

/-- **The source coefficient of a finite linear combination**, a.e. on `coeffMeasure d n`.

No regularity is assumed of any `G i` — that is the point.  It is why the finite `β`-sums of Steps 1
and 3 of `prop:P08-decomp` carry no hypotheses of their own: `srcCoeff` is additive and homogeneous
a.e. (`srcCoeff_add`, `srcCoeff_smul`) and a `Finset.induction_on` is all that is between those two
laws and a finite sum.

Regime: every `d`, `n`, every index type, every finite index set and every scalar family. -/
theorem srcCoeff_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (G : ι → CylinderL2 d n) :
    srcCoeff d n (∑ i ∈ s, c i • G i)
      =ᵐ[coeffMeasure d n] fun p => ∑ i ∈ s, c i * srcCoeff d n (G i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : ((0 : ℂ) • (0 : CylinderL2 d n)) = 0 := by simp
      have := srcCoeff_smul (d := d) (n := n) (0 : ℂ) 0
      rw [h0] at this
      filter_upwards [this] with p hp
      simpa using hp
  | insert a s ha ih =>
      have hadd := srcCoeff_add (c a • G a) (∑ i ∈ s, c i • G i)
      have hsmul := srcCoeff_smul (d := d) (n := n) (c a) (G a)
      rw [Finset.sum_insert ha]
      filter_upwards [hadd, hsmul, ih] with p hp1 hp2 hp3
      rw [hp1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp2 ⊢
      rw [hp2, hp3, Finset.sum_insert ha]

/-- **The representative of a finite linear combination**, a.e. on `cylinderMeasure d n`.  The
`Lp`-side twin of `srcCoeff_finset_sum`, and for the same reason: `Lp.coeFn_add` and `Lp.coeFn_smul`
are a.e. laws and a `Finset.induction_on` is all that separates them from a finite sum.

Regime: every `d`, `n`, every index type, every finite index set and every scalar family. -/
theorem coeFn_finset_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ) (G : ι → CylinderL2 d n) :
    ((∑ i ∈ s, c i • G i : CylinderL2 d n) : Cylinder d n → ℂ)
      =ᵐ[cylinderMeasure d n] fun p => ∑ i ∈ s, c i * (G i : Cylinder d n → ℂ) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (cylinderMeasure d n)] with p hp
      simpa using hp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • G a) (∑ i ∈ s, c i • G i),
        Lp.coeFn_smul (c a) (G a), ih] with p hp1 hp2 hp3
      rw [hp1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp2 ⊢
      rw [hp2, hp3, Finset.sum_insert ha]

/-- **Coefficient extensionality against a finite combination, a.e. form** — the hypothesis-free
primitive behind `cylinderL2_eq_finset_sum_smul`.

Regime: every `d`, every index type and finite index set, every scalar family. -/
theorem cylinderL2_ext_finset_sum_smul_ae {ι : Type*} (A : CylinderL2 d d) (s : Finset ι)
    (c : ι → ℂ) (G : ι → CylinderL2 d d)
    (h : ∀ k : Fin d → ℤ, (fun η : EuclideanSpace ℝ (Fin d) => srcCoeff d d A (k, η))
      =ᵐ[volume] fun η => ∑ i ∈ s, c i * srcCoeff d d (G i) (k, η)) :
    A = ∑ i ∈ s, c i • G i := by
  refine cylinderL2_ext_of_srcCoeff_ae A (∑ i ∈ s, c i • G i) fun k => ?_
  filter_upwards [h k, ae_slice_of_ae_coeffMeasure (srcCoeff_finset_sum s c G) k] with η h1 h2
  rw [h1, h2]

/-- **Coefficient extensionality against `B` minus a finite combination, a.e. form** — the
hypothesis-free primitive behind `cylinderL2_eq_sub_finset_sum_smul`.

Carries **no** regularity at all: the `srcCoeff` of a difference and of a finite combination are
reached by `srcCoeff_sub` and `srcCoeff_finset_sum`, both unconditional a.e. laws.

Regime: every `d`, every index type and finite index set, every scalar family. -/
theorem cylinderL2_ext_sub_finset_sum_smul_ae {ι : Type*} (A B : CylinderL2 d d) (s : Finset ι)
    (c : ι → ℂ) (G : ι → CylinderL2 d d)
    (h : ∀ k : Fin d → ℤ, (fun η : EuclideanSpace ℝ (Fin d) => srcCoeff d d A (k, η))
      =ᵐ[volume] fun η => srcCoeff d d B (k, η) - ∑ i ∈ s, c i * srcCoeff d d (G i) (k, η)) :
    A = B - ∑ i ∈ s, c i • G i := by
  refine cylinderL2_ext_of_srcCoeff_ae A (B - ∑ i ∈ s, c i • G i) fun k => ?_
  filter_upwards [h k, ae_slice_of_ae_coeffMeasure (srcCoeff_sub B (∑ i ∈ s, c i • G i)) k,
    ae_slice_of_ae_coeffMeasure (srcCoeff_finset_sum s c G) k] with η h1 h2 h3
  rw [h1, h2]
  simp only [Pi.sub_apply]
  rw [h3]
end

end CylinderFourier
