import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# DF-18 · Harriman phases for an arbitrary, nonseparable density

Let `ν` be the probability measure `ρ/N` on any space, for instance `ℝ³`, and let `F` be a real
function whose distribution under `ν` is uniform on `(0,1]`; for a density on `ℝ³` take the
cumulative distribution of its first marginal. The phases `exp(2π i k F)`, `k ∈ ℤ`, are
orthonormal in `L²(ν)`. Equivalently the orbitals `√(ρ/N) exp(2π i k F)` are orthonormal for the
base measure, and any `N` of them have summed density `ρ`. No product structure of `ρ` is used,
in contrast to DF-31.

Proof sketch: push the overlap forward to `(0,1]` and integrate an exponential.
Not covered here: H¹ regularity and the kinetic bound, and the Slater determinant.
Catalogue id: DF-18. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open MeasureTheory Set

/-- The phase `exp(2π i k F(x))`. -/
noncomputable def cumulativePhase {X : Type*} (F : X → ℝ) (k : ℤ) (x : X) : ℂ :=
  Complex.exp (((2 * Real.pi * k * F x : ℝ) : ℂ) * Complex.I)

/-- Overlaps of the phases for a function with uniform distribution. -/
theorem cumulativePhase_overlap {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ)
    (hF : AEMeasurable F ν) (hUniform : ν.map F = volume.restrict (Ioc (0 : ℝ) 1)) (k l : ℤ) :
    (∫ x, star (cumulativePhase F k x) * cumulativePhase F l x ∂ν) = if k = l then 1 else 0 := by
  let c : ℂ := ((l - k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
  have hPoint : ∀ x, star (cumulativePhase F k x) * cumulativePhase F l x =
      Complex.exp (c * (F x : ℂ)) := by
    intro x
    simp only [cumulativePhase, c]
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hCont : Continuous (fun s : ℝ => Complex.exp (c * (s : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  calc (∫ x, star (cumulativePhase F k x) * cumulativePhase F l x ∂ν)
      = ∫ x, Complex.exp (c * (F x : ℂ)) ∂ν := integral_congr_ae (.of_forall hPoint)
    _ = ∫ s, Complex.exp (c * (s : ℂ)) ∂(ν.map F) :=
        (integral_map hF hCont.aestronglyMeasurable).symm
    _ = ∫ s in (0 : ℝ)..1, Complex.exp (c * (s : ℂ)) := by
        rw [hUniform, intervalIntegral.integral_of_le zero_le_one]
    _ = if k = l then 1 else 0 := by
        by_cases hkl : k = l
        · subst hkl
          simp [c]
        · have hInt : ((l - k : ℤ) : ℂ) ≠ 0 :=
            Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hkl))
          have hc : c ≠ 0 := mul_ne_zero hInt Complex.two_pi_I_ne_zero
          have hPeriod : Complex.exp c = 1 := Complex.exp_int_mul_two_pi_mul_I (l - k)
          rw [integral_exp_mul_complex hc, if_neg hkl]
          simp [hPeriod]

/-- Any finite set of phase orbitals built on `√(ρ/N)` has summed density `ρ`. -/
theorem cumulativePhase_density {X : Type*} (F : X → ℝ) (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (S : Finset ℤ) (hS : 0 < S.card) (x : X) :
    ∑ k ∈ S, ‖((Real.sqrt (ρ x / S.card) : ℝ) : ℂ) * cumulativePhase F k x‖ ^ 2 = ρ x := by
  have hCard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
  have hTerm : ∀ k ∈ S,
      ‖((Real.sqrt (ρ x / S.card) : ℝ) : ℂ) * cumulativePhase F k x‖ ^ 2 = ρ x / S.card := by
    intro k _
    unfold cumulativePhase
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (div_nonneg (hρ x) hCard.le)]
  rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul]
  field_simp

end Coelestis.DFT
