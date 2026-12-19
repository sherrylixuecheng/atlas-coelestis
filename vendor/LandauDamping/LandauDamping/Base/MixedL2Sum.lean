import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.FiberNorm

/-!
# Norm arithmetic for the mixed `ℓ²_k L²_η` norm -- quarantined promotion candidate

Three facts about `CylinderFourier.mixedL2` that the base library does not yet carry: a scalar
pulls out, the countable `ℓ²` Minkowski inequality, and the finite triangle inequality it gives.

## Why this file exists, and why it is here

`AnalysisBase`'s `Trilinear/FiberNorm.lean` defines `fiberL2` and `mixedL2` and proves
nonnegativity, the Bochner reconciliation, shift invariance and the two `CoeffL2` reuse
certificates -- but no *norm arithmetic*. P08's `lem:P08-vSeps-norm` needs the triangle inequality
over a finite sum of coefficient fields, which is the ℓ² Minkowski inequality in the lattice
variable together with `eLpNorm_add_le` in the velocity variable.

Nothing below mentions a lattice weight, a regularizer, a Fourier transform or Landau damping: it
is arithmetic of one norm on one function space, and it would read the same in any development
that has that norm. It sits under `LandauDamping/Base/` on the same footing as
`Base/CountableMinkowskiL2.lean` and `Base/MultiIndex.lean` -- quarantined here only to avoid
blocking a slice on a cross-repository edit -- and it is stated in namespace `CylinderFourier`
beside the definitions it is about, so promotion is a file move.

## The `toReal` discipline

`fiberL2` is `(eLpNorm …).toReal` and `mixedL2` is `√(∑' k, fiberL2 · k ^ 2)`, so **both** carry a
silent junk branch: a non-`L²` fiber reads `0` because `(⊤).toReal = 0`, and a non-summable family
of fibers reads `0` because a real `tsum` of a non-summable family is `0`. The triangle inequality
is therefore **false** without finiteness, and both lemmas below carry it -- the hypotheses on the
summands, and the conclusion on the sum, so that a consumer chaining several of them never has to
re-derive it. This is the same discipline `def:P08-mult`'s two forms already follow in
`Gevrey/Nonlinear/VelocityWeight.lean`.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace CylinderFourier

variable {d n : ℕ}

/-! ## Countable `ℓ²` Minkowski, in the square-root spelling -/

/-- **Countable `ℓ²` Minkowski**, said with `Real.sqrt` and natural squares rather than `rpow`:
for nonnegative square-summable families,

    √(∑' i, (a i + b i)²) ≤ √(∑' i, a i²) + √(∑' i, b i²),

together with the square-summability of `a + b` in **conclusion** position, since a real `tsum` of
a non-summable family is `0` and the inequality would otherwise be a true statement about a junk
value.

Mathlib's `Real.Lp_add_le_tsum_of_nonneg` at `p = 2` after two exponent conversions. -/
theorem summable_and_sqrt_tsum_sq_add_le {ι : Type*} (a b : ι → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable fun i => a i ^ 2) (hb : Summable fun i => b i ^ 2) :
    (Summable fun i => (a i + b i) ^ 2)
      ∧ Real.sqrt (∑' i, (a i + b i) ^ 2)
          ≤ Real.sqrt (∑' i, a i ^ 2) + Real.sqrt (∑' i, b i ^ 2) := by
  have hcast : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := by
    intro x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp : (1 : ℝ) ≤ 2 := by norm_num
  have ha' : Summable fun i => a i ^ (2 : ℝ) := by
    simpa only [hcast] using ha
  have hb' : Summable fun i => b i ^ (2 : ℝ) := by
    simpa only [hcast] using hb
  obtain ⟨hs, hle⟩ := Real.Lp_add_le_tsum_of_nonneg hp ha0 hb0 ha' hb'
  refine ⟨by simpa only [hcast] using hs, ?_⟩
  simp only [hcast] at hle
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hle
  exact hle

/-! ## A scalar pulls out of the mixed norm -/

/-- A complex constant scales one fiber `L²` norm by its modulus. Hypothesis-free: on a non-`L²`
fiber both sides are `0`. -/
theorem fiberL2_const_mul (c : ℂ) (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin d → ℤ) :
    fiberL2 (fun k η => c * F k η) k = ‖c‖ * fiberL2 F k := by
  have hfun : (fun η => c * F k η) = c • F k := by
    funext η
    rw [Pi.smul_apply, smul_eq_mul]
  have he : eLpNorm (fun η => c * F k η) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
      = ‖c‖ₑ * eLpNorm (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [hfun, eLpNorm_const_smul]
  have hcn : (‖c‖ₑ : ℝ≥0∞).toReal = ‖c‖ := by simp
  rw [fiberL2, fiberL2, he, ENNReal.toReal_mul, hcn]

/-- A complex constant scales the mixed `ℓ²_k L²_η` norm by its modulus. Hypothesis-free, by the
same junk-branch bookkeeping as `fiberL2_const_mul`. -/
theorem mixedL2_const_mul (c : ℂ) (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) :
    mixedL2 (fun k η => c * F k η) = ‖c‖ * mixedL2 F := by
  have hpt : ∀ k : Fin d → ℤ,
      fiberL2 (fun k η => c * F k η) k ^ 2 = ‖c‖ ^ 2 * fiberL2 F k ^ 2 := by
    intro k
    rw [fiberL2_const_mul c F k, mul_pow]
  rw [mixedL2, mixedL2, tsum_congr hpt, tsum_mul_left,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg c)]

/-! ## The triangle inequality -/

/-- **The mixed-norm triangle inequality, two summands**, with the `L²`-ness of each fiber of the
sum and the square-summability of the family in **conclusion** position.

The hypotheses are exactly the source's `u ∈ L²(𝕋^d × ℝ^d)` for each summand. They are not
removable: without them `mixedL2` reads `0` on the right through one of its two junk branches
while the left need not, so the inequality is false. -/
theorem memLp_summable_and_mixedL2_add_le
    (F G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (hF : ∀ k, MemLp (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hG : ∀ k, MemLp (G k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hFs : Summable fun k => fiberL2 F k ^ 2)
    (hGs : Summable fun k => fiberL2 G k ^ 2) :
    (∀ k, MemLp (fun η => F k η + G k η) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      ∧ (Summable fun k => fiberL2 (fun k η => F k η + G k η) k ^ 2)
      ∧ mixedL2 (fun k η => F k η + G k η) ≤ mixedL2 F + mixedL2 G := by
  have hmem : ∀ k, MemLp (fun η => F k η + G k η) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := fun k => (hF k).add (hG k)
  -- fibrewise triangle inequality, through `eLpNorm_add_le`
  have hfib : ∀ k, fiberL2 (fun k η => F k η + G k η) k ≤ fiberL2 F k + fiberL2 G k := by
    intro k
    have hle : eLpNorm (fun η => F k η + G k η) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n)))
        ≤ eLpNorm (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
          + eLpNorm (G k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      eLpNorm_add_le one_le_two
    have hne : eLpNorm (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
        + eLpNorm (G k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨(hF k).eLpNorm_ne_top, (hG k).eLpNorm_ne_top⟩
    calc fiberL2 (fun k η => F k η + G k η) k
        ≤ (eLpNorm (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
            + eLpNorm (G k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))).toReal :=
          ENNReal.toReal_mono hne hle
      _ = fiberL2 F k + fiberL2 G k := by
          rw [ENNReal.toReal_add (hF k).eLpNorm_ne_top (hG k).eLpNorm_ne_top, fiberL2, fiberL2]
  obtain ⟨hsumab, hMink⟩ := summable_and_sqrt_tsum_sq_add_le
    (fun k => fiberL2 F k) (fun k => fiberL2 G k)
    (fun k => fiberL2_nonneg F k) (fun k => fiberL2_nonneg G k) hFs hGs
  have hdom : ∀ k, fiberL2 (fun k η => F k η + G k η) k ^ 2
      ≤ (fiberL2 F k + fiberL2 G k) ^ 2 := by
    intro k
    exact pow_le_pow_left₀ (fiberL2_nonneg _ k) (hfib k) 2
  have hsum : Summable fun k => fiberL2 (fun k η => F k η + G k η) k ^ 2 :=
    hsumab.of_nonneg_of_le (fun k => sq_nonneg _) hdom
  refine ⟨hmem, hsum, ?_⟩
  calc mixedL2 (fun k η => F k η + G k η)
      = Real.sqrt (∑' k : Fin d → ℤ, fiberL2 (fun k η => F k η + G k η) k ^ 2) := rfl
    _ ≤ Real.sqrt (∑' k : Fin d → ℤ, (fiberL2 F k + fiberL2 G k) ^ 2) :=
        Real.sqrt_le_sqrt (hsum.tsum_le_tsum hdom hsumab)
    _ ≤ Real.sqrt (∑' k : Fin d → ℤ, fiberL2 F k ^ 2)
          + Real.sqrt (∑' k : Fin d → ℤ, fiberL2 G k ^ 2) := hMink
    _ = mixedL2 F + mixedL2 G := rfl

/-- **The mixed-norm triangle inequality over a `Finset`**, with the same two finiteness clauses
in conclusion position so it composes.

This is the form `lem:P08-vSeps-norm` consumes: `eq:P08-vSeps` writes a weighted coefficient field
as a `Finset.Iic`-indexed sum, and each summand is separately controlled. -/
theorem memLp_summable_and_mixedL2_sum_le {ι : Type*} (s : Finset ι)
    (F : ι → (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (hF : ∀ a ∈ s, ∀ k, MemLp (F a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hFs : ∀ a ∈ s, Summable fun k => fiberL2 (F a) k ^ 2) :
    (∀ k, MemLp (fun η => ∑ a ∈ s, F a k η) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      ∧ (Summable fun k => fiberL2 (fun k η => ∑ a ∈ s, F a k η) k ^ 2)
      ∧ mixedL2 (fun k η => ∑ a ∈ s, F a k η) ≤ ∑ a ∈ s, mixedL2 (F a) := by
  classical
  have hzfib : ∀ k : Fin d → ℤ,
      fiberL2 (fun (_ : Fin d → ℤ) (_ : EuclideanSpace ℝ (Fin n)) => (0 : ℂ)) k = 0 := by
    intro k
    rw [fiberL2]
    simp
  have hzmixed : mixedL2 (fun (_ : Fin d → ℤ) (_ : EuclideanSpace ℝ (Fin n)) => (0 : ℂ)) = 0 := by
    have hpt : ∀ k : Fin d → ℤ,
        fiberL2 (fun (_ : Fin d → ℤ) (_ : EuclideanSpace ℝ (Fin n)) => (0 : ℂ)) k ^ 2
          = (0 : ℝ) := by
      intro k
      rw [hzfib k]
      norm_num
    rw [mixedL2, tsum_congr hpt, tsum_zero, Real.sqrt_zero]
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun k => ?_, ?_, ?_⟩
    · simp only [Finset.sum_empty]
      exact MemLp.zero
    · have hzs : (fun k : Fin d → ℤ =>
          fiberL2 (fun (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) =>
            ∑ a ∈ (∅ : Finset ι), F a k η) k ^ 2) = fun _ => 0 := by
        funext k
        simp only [Finset.sum_empty]
        rw [hzfib k]
        ring
      rw [hzs]
      exact summable_zero
    · simp only [Finset.sum_empty]
      exact hzmixed.le
  | insert a s ha ih =>
    have hFa : ∀ k, MemLp (F a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      hF a (Finset.mem_insert_self a s)
    have hFsa : Summable fun k => fiberL2 (F a) k ^ 2 := hFs a (Finset.mem_insert_self a s)
    obtain ⟨hmemS, hsumS, hleS⟩ := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
      (fun b hb => hFs b (Finset.mem_insert_of_mem hb))
    have hrw : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)),
        (∑ b ∈ insert a s, F b k η) = F a k η + ∑ b ∈ s, F b k η := by
      intro k η
      rw [Finset.sum_insert ha]
    obtain ⟨h1, h2, h3⟩ := memLp_summable_and_mixedL2_add_le (F a)
      (fun k η => ∑ b ∈ s, F b k η) hFa hmemS hFsa hsumS
    have hfunk : ∀ k : Fin d → ℤ, (fun η => ∑ b ∈ insert a s, F b k η)
        = fun η => F a k η + ∑ b ∈ s, F b k η := by
      intro k
      funext η
      rw [hrw k η]
    have hfield : (fun (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) =>
        ∑ b ∈ insert a s, F b k η)
        = fun k η => F a k η + ∑ b ∈ s, F b k η := by
      funext k η
      rw [hrw k η]
    refine ⟨fun k => by rw [hfunk k]; exact h1 k, ?_, ?_⟩
    · rw [hfield]; exact h2
    · rw [hfield, Finset.sum_insert ha]
      linarith [h3, hleS]

end CylinderFourier
