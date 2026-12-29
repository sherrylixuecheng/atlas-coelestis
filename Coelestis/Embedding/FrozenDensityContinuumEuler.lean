import Coelestis.Embedding.FrozenDensityEuler
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# EM-08 · Frozen-density Euler equation on three-dimensional position space

An active density minimizes the total energy at fixed electron number with a frozen
environment. The search domain records representability separately from nonnegativity
and particle number. Its local stability under compact smooth relative variations is
an explicit premise. Along such variations the energy derivatives are represented by
locally integrable density–potential pairings.

Number-preserving relative variations are two-sided, including at densities which
vanish. Subtracting a fixed smooth test with nonzero density-weighted integral turns
any compact smooth test into a number-preserving one. The fundamental lemma of the
calculus of variations yields the Euler equation almost everywhere where the active
density is positive. The nonadditive kinetic and exchange–correlation derivatives
are differences between the total and active functional derivatives.

This density equation is conditional on the supplied differential and domain
regularity. It gives no orbital equation or derivative equality on the zero-density
region. Catalogue id: EM-08. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Embedding

open Filter MeasureTheory Set
open scoped Topology ContDiff

abbrev FrozenPosition := EuclideanSpace ℝ (Fin 3)

/-- Active densities in the supplied representability domain with number `N`. -/
def frozenContinuumAdmissible (representable : Set (FrozenPosition → ℝ)) (N : ℝ) :
    Set (FrozenPosition → ℝ) :=
  {a | a ∈ representable ∧ Integrable a ∧ (∀ᵐ x, 0 ≤ a x) ∧ (∫ x, a x) = N}

/-- The density derivative represented by `v` along relative smooth directions based on `a`. -/
def frozenRelativeFirstVariation (a : FrozenPosition → ℝ) (F : (FrozenPosition → ℝ) → ℝ)
    (ρ v : FrozenPosition → ℝ) : Prop :=
  ∀ φ : FrozenPosition → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∫ x, φ x * a x) = 0 →
    HasDerivAt (fun t : ℝ => F (ρ + t • (φ * a))) (∫ x, φ x * (a x * v x)) 0

/-- The frozen embedding potential is the environment classical field and the two nonadditive
functional derivatives. -/
def frozenContinuumEmbeddingPotential
    (vB hB kA kAB xcA xcAB : FrozenPosition → ℝ) : FrozenPosition → ℝ :=
  fun x => vB x + hB x + (kAB x - kA x) + (xcAB x - xcA x)

private theorem smooth_mul_integrable {f g : FrozenPosition → ℝ}
    (hf : LocallyIntegrable f volume) (hg : Continuous g) (hSupport : HasCompactSupport g) :
    Integrable (fun x => g x * f x) volume := by
  simpa only [smul_eq_mul] using
    (hf.integrable_smul_left_of_hasCompactSupport (𝕜 := ℝ) hg hSupport)

/-- An admissible smooth relative variation of zero particle number stays nonnegative,
integrable, and at the same fixed number near its base point. -/
theorem frozen_continuum_variation_eventually_admissible
    (representable : Set (FrozenPosition → ℝ)) (N : ℝ) (a φ : FrozenPosition → ℝ)
    (ha : a ∈ frozenContinuumAdmissible representable N)
    (hφ : ContDiff ℝ ∞ φ) (hCompact : HasCompactSupport φ) (hNumber : (∫ x, φ x * a x) = 0)
    (hRepresentable : ∀ᶠ t : ℝ in 𝓝 0, a + t • (φ * a) ∈ representable) :
    ∀ᶠ t : ℝ in 𝓝 0, a + t • (φ * a) ∈ frozenContinuumAdmissible representable N := by
  obtain ⟨C, hC⟩ := hCompact.exists_bound_of_continuous hφ.continuous
  obtain ⟨_, haInt, haNonneg, haNum⟩ := ha
  have hProdInt : Integrable (φ * a) volume :=
    smooth_mul_integrable haInt.locallyIntegrable hφ.continuous hCompact
  have hSmall : ∀ᶠ t : ℝ in 𝓝 0, |t| * C < 1 := by
    have hCont : ContinuousAt (fun t : ℝ => |t| * C) 0 :=
      (continuous_abs.mul continuous_const).continuousAt
    exact hCont.eventually_lt (continuousAt_const (y := (1 : ℝ)))
      (by simp only [abs_zero, zero_mul, zero_lt_one])
  filter_upwards [hRepresentable, hSmall] with t htRep ht
  have htInt : Integrable (t • (φ * a)) volume := hProdInt.smul t
  refine ⟨htRep, haInt.add htInt, ?_, ?_⟩
  · filter_upwards [haNonneg] with x hx
    have htφ : |t * φ x| < 1 := by
      rw [abs_mul]
      have hxC : |φ x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x
      exact (mul_le_mul_of_nonneg_left hxC (abs_nonneg t)).trans_lt ht
    change 0 ≤ a x + t * (φ x * a x)
    have hFactor : 0 ≤ 1 + t * φ x := by linarith only [neg_abs_le (t * φ x), htφ]
    calc
      0 ≤ (1 + t * φ x) * a x := mul_nonneg hFactor hx
      _ = a x + t * (φ x * a x) := by rw [add_mul, one_mul, mul_assoc]
  · have hInt : Integrable (fun x => t * (φ x * a x)) volume := hProdInt.const_mul t
    change (∫ x, a x + t * (φ x * a x)) = N
    rw [integral_add haInt hInt, integral_const_mul, haNum, hNumber, mul_zero, add_zero]

/-- The nonadditive derivative is the difference of represented derivatives. The two
functions are allowed to be restrictions of the same search to different particle numbers. -/
theorem frozen_continuum_nonadditive_first_variation
    (FA FAB : (FrozenPosition → ℝ) → ℝ) (frozen : ℝ)
    (a b vA vAB : FrozenPosition → ℝ)
    (hA : frozenRelativeFirstVariation a FA a vA)
    (hAB : frozenRelativeFirstVariation a FAB (a + b) vAB)
    (hIntA : LocallyIntegrable (fun x => a x * vA x) volume)
    (hIntAB : LocallyIntegrable (fun x => a x * vAB x) volume) :
    frozenRelativeFirstVariation a (fun z => FAB (z + b) - FA z - frozen) a (vAB - vA) := by
  intro φ hφ hCompact hNumber
  have hAInt : Integrable (fun x => φ x * (a x * vA x)) volume :=
    smooth_mul_integrable hIntA hφ.continuous hCompact
  have hABInt : Integrable (fun x => φ x * (a x * vAB x)) volume :=
    smooth_mul_integrable hIntAB hφ.continuous hCompact
  have hDeriv := ((hAB φ hφ hCompact hNumber).fun_sub
    (hA φ hφ hCompact hNumber)).sub_const frozen
  have hValue : (∫ x, φ x * (a x * (vAB - vA) x)) =
      (∫ x, φ x * (a x * vAB x)) - ∫ x, φ x * (a x * vA x) := by
    rw [← integral_sub hABInt hAInt]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [Pi.sub_apply, mul_sub]
  rw [hValue]
  simpa only [add_right_comm a _ b] using hDeriv

/-- The density-form Euler equation of frozen embedding holds almost everywhere in the
positive set of a fixed-number active minimizer. -/
theorem frozen_density_continuum_euler
    (representable : Set (FrozenPosition → ℝ)) (T XC C : (FrozenPosition → ℝ) → ℝ)
    (a b kA kAB xcA xcAB vA vB hA hB : FrozenPosition → ℝ) (N : ℝ)
    (ha : a ∈ frozenContinuumAdmissible representable N) (hN : 0 < N)
    (hRepresentable : ∀ φ : FrozenPosition → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x * a x) = 0 → ∀ᶠ t : ℝ in 𝓝 0, a + t • (φ * a) ∈ representable)
    (hMin : ∀ z ∈ frozenContinuumAdmissible representable N,
      T (a + b) + XC (a + b) + C (a + b) ≤ T (z + b) + XC (z + b) + C (z + b))
    (hKinetic : frozenRelativeFirstVariation a T (a + b) kAB)
    (hXC : frozenRelativeFirstVariation a XC (a + b) xcAB)
    (hClassical : frozenRelativeFirstVariation a C (a + b) (vA + vB + hA + hB))
    (hKineticInt : LocallyIntegrable (fun x => a x * kAB x) volume)
    (hXCInt : LocallyIntegrable (fun x => a x * xcAB x) volume)
    (hClassicalInt : LocallyIntegrable (fun x => a x * (vA + vB + hA + hB) x) volume) :
    ∃ μ : ℝ, ∀ᵐ x, 0 < a x →
      kA x + xcA x + vA x + hA x +
        frozenContinuumEmbeddingPotential vB hB kA kAB xcA xcAB x = μ := by
  let V : FrozenPosition → ℝ := kAB + xcAB + (vA + vB + hA + hB)
  have hV : LocallyIntegrable (fun x => a x * V x) volume := by
    have hEq : (fun x => a x * V x) =
        ((fun x => a x * kAB x) + (fun x => a x * xcAB x)) +
          (fun x => a x * (vA + vB + hA + hB) x) := by
      funext x
      simp only [V, Pi.add_apply, mul_add]
    rw [hEq]
    exact (hKineticInt.add hXCInt).add hClassicalInt
  have hEnergyStationary (φ : FrozenPosition → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hCompact : HasCompactSupport φ) (hNumber : (∫ x, φ x * a x) = 0) :
      (∫ x, φ x * (a x * V x)) = 0 := by
    let energy := fun z : FrozenPosition → ℝ => T (z + b) + XC (z + b) + C (z + b)
    have hAdmissible := frozen_continuum_variation_eventually_admissible
      representable N a φ ha hφ hCompact hNumber (hRepresentable φ hφ hCompact hNumber)
    have hLocal : IsLocalMin (fun t : ℝ => energy (a + t • (φ * a))) 0 := by
      filter_upwards [hAdmissible] with t ht
      simpa only [energy, zero_smul, add_zero] using hMin _ ht
    have hDerivative := ((hKinetic φ hφ hCompact hNumber).fun_add
      (hXC φ hφ hCompact hNumber)).fun_add (hClassical φ hφ hCompact hNumber)
    have hKTest := smooth_mul_integrable hKineticInt hφ.continuous hCompact
    have hXCTest := smooth_mul_integrable hXCInt hφ.continuous hCompact
    have hCTest := smooth_mul_integrable hClassicalInt hφ.continuous hCompact
    have hSplit : (∫ x, φ x * (a x * V x)) =
        (∫ x, φ x * (a x * kAB x)) + (∫ x, φ x * (a x * xcAB x)) +
          ∫ x, φ x * (a x * (vA + vB + hA + hB) x) := by
      have hKXTest : Integrable
          (fun x => φ x * (a x * kAB x) + φ x * (a x * xcAB x)) volume :=
        hKTest.add hXCTest
      rw [← integral_add hKTest hXCTest, ← integral_add hKXTest hCTest]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp only [V, Pi.add_apply, mul_add]
    rw [hSplit]
    have hLine : (fun t : ℝ => energy (a + t • (φ * a))) =
        (fun t : ℝ => T (a + b + t • (φ * a)) + XC (a + b + t • (φ * a)) +
          C (a + b + t • (φ * a))) := by
      funext t
      simp only [energy, add_right_comm a _ b]
    rw [hLine] at hLocal
    exact hLocal.hasDerivAt_eq_zero hDerivative
  have haInt : Integrable a := ha.2.1
  have hTest : ∃ χ : FrozenPosition → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∫ x, χ x * a x) ≠ 0 := by
    by_contra! h
    have haZero := ae_eq_zero_of_integral_contDiff_smul_eq_zero haInt.locallyIntegrable
      (fun g hg hCompact => h g hg hCompact)
    have hIntegral : (∫ x, a x) = 0 := by simpa using integral_congr_ae haZero
    exact hN.ne' (ha.2.2.2.symm.trans hIntegral)
  obtain ⟨χ, hχ, hχCompact, hχNum⟩ := hTest
  let μ : ℝ := (∫ x, χ x * (a x * V x)) / (∫ x, χ x * a x)
  have hPair (φ : FrozenPosition → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφCompact : HasCompactSupport φ) (f : FrozenPosition → ℝ)
      (hf : LocallyIntegrable f volume) (c : ℝ) :
      (∫ x, (φ - c • χ) x * f x) = (∫ x, φ x * f x) - c * (∫ x, χ x * f x) := by
    have hIφ := smooth_mul_integrable hf hφ.continuous hφCompact
    have hIχ := smooth_mul_integrable hf hχ.continuous hχCompact
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc]
    rw [integral_sub hIφ (hIχ.const_mul c), integral_const_mul]
  have hIdent := ae_eq_of_integral_contDiff_smul_eq hV (haInt.mul_const μ).locallyIntegrable
    (fun φ hφ hφCompact => by
      let c : ℝ := (∫ x, φ x * a x) / (∫ x, χ x * a x)
      let ψ := φ - c • χ
      have hc : c * (∫ x, χ x * a x) = ∫ x, φ x * a x := div_mul_cancel₀ _ hχNum
      have hψ : ContDiff ℝ ∞ ψ := hφ.sub (hχ.const_smul c)
      have hScaled : HasCompactSupport (c • χ) :=
        HasCompactSupport.of_support_subset_isCompact hχCompact
          ((Function.support_const_smul_subset c χ).trans (subset_tsupport χ))
      have hψCompact : HasCompactSupport ψ := hφCompact.sub hScaled
      have hψNum : (∫ x, ψ x * a x) = 0 := by
        rw [hPair φ hφ hφCompact a haInt.locallyIntegrable c, hc, sub_self]
      have hStat := hEnergyStationary ψ hψ hψCompact hψNum
      rw [hPair φ hφ hφCompact (fun x => a x * V x) hV c, sub_eq_zero] at hStat
      change (∫ x, φ x * (a x * V x)) = ∫ x, φ x * (a x * μ)
      have hFactor : (∫ x, φ x * (a x * μ)) = (∫ x, φ x * a x) * μ := by
        simp_rw [← mul_assoc, integral_mul_const]
      rw [hFactor, hStat]
      dsimp [c, μ]
      ring)
  refine ⟨μ, ?_⟩
  filter_upwards [hIdent] with x hx hPos
  have hCancel : V x = μ := mul_left_cancel₀ hPos.ne' hx
  calc
    _ = V x := by simp only [V, frozenContinuumEmbeddingPotential, Pi.add_apply]; ring
    _ = μ := hCancel

end Coelestis.Embedding
