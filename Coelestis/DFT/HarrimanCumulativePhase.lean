import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# DF-18 · Harriman phase overlaps under a uniform pushforward

If a real-valued function `F` is almost everywhere measurable for `ν` and pushes `ν` forward to
Lebesgue measure restricted to `(0,1]`, the overlap integrals of the phases `exp(2π i k F)` under
`ν` equal the Kronecker delta. Taking `ν` to have density `ρ/N` relative to a base measure gives
the same overlaps for the orbitals `√(ρ/N) exp(2π i k F)` under the base measure. For a
pointwise nonnegative density `ρ` and any nonempty
finite set of `N` integer modes, the orbitals `√(ρ/N) exp(2π i k F)` have pointwise summed density
`ρ`. The density identity uses no separability assumption.

The overlap proof uses change of density, then pushes the integral forward to `(0,1]` and
integrates an exponential. The density proof uses the unit modulus of each phase.
The uniform pushforward is a hypothesis. H¹ regularity, the kinetic bound, and construction of
the Slater determinant are outside the scope of this module.
Catalogue id: DF-18. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open MeasureTheory Set

open scoped ENNReal

/-- The phase `exp(2π i k F(x))`. -/
noncomputable def cumulativePhase {X : Type*} (F : X → ℝ) (k : ℤ) (x : X) : ℂ :=
  Complex.exp (((2 * Real.pi * k * F x : ℝ) : ℂ) * Complex.I)

/-- Overlaps of the phases for a function with uniform distribution. -/
theorem cumulativePhase_overlap {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ)
    (hF : AEMeasurable F ν) (hUniform : ν.map F = volume.restrict (Ioc (0 : ℝ) 1)) (k l : ℤ) :
    (∫ x, star (cumulativePhase F k x) * cumulativePhase F l x ∂ν) = if k = l then 1 else 0 := by
  let c : ℂ := ((l - k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
  have hEq (r : ℝ) : star (cumulativePhase id k r) * cumulativePhase id l r =
      Complex.exp (c * r) := by
    dsimp [cumulativePhase, c, id]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hPull : (∫ x, star (cumulativePhase F k x) * cumulativePhase F l x ∂ν) =
      ∫ t in (0 : ℝ)..1, Complex.exp (c * t) := by
    simp_rw [show ∀ x, star (cumulativePhase F k x) * cumulativePhase F l x =
      Complex.exp (c * F x) from fun x => hEq (F x)]
    rw [← integral_map hF (show AEStronglyMeasurable (fun t : ℝ => Complex.exp (c * t)) (ν.map F)
      from (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable),
      hUniform, intervalIntegral.integral_of_le zero_le_one]
  rw [hPull]
  by_cases h : k = l
  · subst l
    norm_num [c]
  · rw [if_neg h]
    have hc : c ≠ 0 := mul_ne_zero
      (by exact_mod_cast sub_ne_zero.mpr (Ne.symm h))
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    rw [integral_exp_mul_complex hc]
    have hPeriod : Complex.exp c = 1 := Complex.exp_int_mul_two_pi_mul_I (l - k)
    simp [hPeriod]

/-- Square-root density weighting transfers the phase overlaps to the base measure. -/
theorem cumulativePhase_orbital_overlap {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F ρ : X → ℝ) (N : ℕ) (hN : 0 < N)
    (hρ : ∀ x, 0 ≤ ρ x) (hρMeas : AEMeasurable ρ μ)
    (hF : AEMeasurable F (μ.withDensity fun x => ENNReal.ofReal (ρ x / N)))
    (hUniform : (μ.withDensity fun x => ENNReal.ofReal (ρ x / N)).map F =
      volume.restrict (Ioc (0 : ℝ) 1)) (k l : ℤ) :
    (∫ x, star ((Real.sqrt (ρ x / N) : ℂ) * cumulativePhase F k x) *
      ((Real.sqrt (ρ x / N) : ℂ) * cumulativePhase F l x) ∂μ) =
      if k = l then 1 else 0 := by
  let weight (x : X) := (ρ x / N).toNNReal
  have hWeight : AEMeasurable weight μ :=
    continuous_real_toNNReal.measurable.comp_aemeasurable (hρMeas.div_const _)
  have hOverlap := cumulativePhase_overlap (μ.withDensity fun x => ENNReal.ofReal (ρ x / N))
    F hF hUniform k l
  change (∫ x, star (cumulativePhase F k x) * cumulativePhase F l x
    ∂μ.withDensity (fun x => (weight x : ℝ≥0∞))) = _ at hOverlap
  rw [integral_withDensity_eq_integral_smul₀ hWeight] at hOverlap
  calc
    _ = ∫ x, weight x • (star (cumulativePhase F k x) * cumulativePhase F l x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      have hn : 0 ≤ ρ x / (N : ℝ) := div_nonneg (hρ x) (Nat.cast_nonneg _)
      have hSq := Real.sq_sqrt hn
      have hCast : ((weight x : ℝ) : ℂ) = (ρ x / (N : ℝ) : ℝ) :=
        congrArg Complex.ofReal (Real.coe_toNNReal _ hn)
      rw [Complex.star_def, map_mul, Complex.conj_ofReal]
      change _ = ((weight x : ℝ) : ℂ) * _
      have hWeightSq : ((weight x : ℝ) : ℂ) = (Real.sqrt (ρ x / (N : ℝ)) : ℂ) ^ 2 := by
        rw [hCast, ← Complex.ofReal_pow, hSq]
      rw [hWeightSq]
      ring
    _ = _ := hOverlap

/-- Any finite set of phase orbitals built on `√(ρ/N)` has summed density `ρ`. -/
theorem cumulativePhase_density {X : Type*} (F : X → ℝ) (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (S : Finset ℤ) (hS : 0 < S.card) (x : X) :
    ∑ k ∈ S, ‖((Real.sqrt (ρ x / S.card) : ℝ) : ℂ) * cumulativePhase F k x‖ ^ 2 = ρ x := by
  have hCard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hTerm (k : ℤ) :
      ‖((Real.sqrt (ρ x / S.card) : ℝ) : ℂ) * cumulativePhase F k x‖ ^ 2 =
        ρ x / S.card := by
    rw [norm_mul, cumulativePhase, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (div_nonneg (hρ x) (Nat.cast_nonneg _))
  simp_rw [hTerm]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hCard]

end Coelestis.DFT
