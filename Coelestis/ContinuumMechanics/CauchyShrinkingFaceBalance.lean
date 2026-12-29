import Coelestis.ContinuumMechanics.CauchyTetrahedralTraction
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Shrinking-face limit for Cauchy's traction balance (FL-04)

Each reference face has a compact parameter space with normalized area
measure. At scale ε a point with reference displacement q is at x₀ + εq.
The average of continuous traction at a fixed normal therefore tends to
the traction at x₀. With the supplied homothetic area factors ε² aⱼ, a
residual force bounded by M ε³ vanishes after dividing by ε². This recovers
the force hypothesis used in the algebraic tetrahedron theorem.

The reference area factors and the order-three bound on the body and
inertial force enter explicitly. The geometric construction of the faces
and the angular-momentum argument are separate. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.ContinuumMechanics

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [OpensMeasurableSpace K]

theorem cauchy_shrinking_face_average (μ : Measure K) [IsProbabilityMeasure μ]
    (x₀ : Fin 3 → ℝ) (q : K → (Fin 3 → ℝ)) (hq : Continuous q)
    (T : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hT : Continuous T) :
    Tendsto (fun ε : ℝ => ∫ y, T (x₀ + ε • q y) ∂μ)
      (𝓝[>] 0) (𝓝 (T x₀)) := by
  let F (ε : ℝ) (y : K) := T (x₀ + ε • q y)
  have hF : Continuous (Function.uncurry F) :=
    hT.comp (continuous_const.add (continuous_fst.smul (hq.comp continuous_snd)))
  have h := continuous_parametric_integral_of_continuous (μ := μ) hF isCompact_univ
  simp only [setIntegral_univ] at h
  have h0 : (∫ y, F 0 y ∂μ) = T x₀ := by simp [F, integral_const]
  have hLim : Tendsto (fun ε : ℝ => ∫ y, F ε y ∂μ) (𝓝 0) (𝓝 (∫ y, F 0 y ∂μ)) :=
    h.continuousAt
  rw [h0] at hLim
  exact hLim.mono_left nhdsWithin_le_nhds

theorem cauchy_local_force_from_shrinking_faces {ι : Type*} [Fintype ι]
    (μ : Measure K) [IsProbabilityMeasure μ] (x₀ : Fin 3 → ℝ)
    (q : ι → K → (Fin 3 → ℝ)) (hq : ∀ j, Continuous (q j))
    (T : ι → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hT : ∀ j, Continuous (T j))
    (area : ι → ℝ) (body : ℝ → (Fin 3 → ℝ)) (M : ℝ)
    (hBody : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖body ε‖ ≤ M * ε ^ 3)
    (hBalance : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε ^ 2 • (∑ j, area j • (∫ y, T j (x₀ + ε • q j y) ∂μ)) + body ε = 0) :
    (∑ j, area j • T j x₀) = 0 := by
  let S (ε : ℝ) : Fin 3 → ℝ :=
    ∑ j, area j • (∫ y, T j (x₀ + ε • q j y) ∂μ)
  have hSum : Tendsto S (𝓝[>] 0) (𝓝 (∑ j, area j • T j x₀)) :=
    tendsto_finsetSum Finset.univ (fun j _ =>
      tendsto_const_nhds.smul (cauchy_shrinking_face_average μ x₀ (q j) (hq j) (T j) (hT j)))
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖S ε‖ ≤ M * ε := by
    filter_upwards [self_mem_nhdsWithin, hBody, hBalance] with ε (hε : 0 < ε) hb hbal
    have hEq : ε ^ 2 • S ε = -body ε := eq_neg_of_add_eq_zero_left hbal
    have hScaled : ε ^ 2 * ‖S ε‖ ≤ ε ^ 2 * (M * ε) := by
      calc
        ε ^ 2 * ‖S ε‖ = ‖ε ^ 2 • S ε‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        _ = ‖body ε‖ := by rw [hEq, norm_neg]
        _ ≤ ε ^ 2 * (M * ε) := hb.trans_eq (by ring)
    exact (mul_le_mul_iff_right₀ (pow_pos hε 2)).mp hScaled
  have hLinear : Tendsto (fun ε : ℝ => M * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun ε : ℝ => M * ε) (𝓝[>] 0) (𝓝 (M * 0)))
  exact tendsto_nhds_unique hSum (squeeze_zero_norm' hSmall hLinear)

theorem cauchy_local_tetrahedron_force
    (μ : Measure K) [IsProbabilityMeasure μ] (x₀ n : Fin 3 → ℝ)
    (q : Option (Fin 3) → K → (Fin 3 → ℝ)) (hq : ∀ j, Continuous (q j))
    (traction : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hTraction : ∀ n', Continuous (traction n'))
    (body : ℝ → (Fin 3 → ℝ)) (M : ℝ)
    (hBody : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖body ε‖ ≤ M * ε ^ 3)
    (hBalance : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε ^ 2 • ((∫ y, traction n (x₀ + ε • q none y) ∂μ) +
        ∑ i, |n i| • (∫ y,
          traction (if 0 ≤ n i then -cauchyAxis i else cauchyAxis i)
            (x₀ + ε • q (some i) y) ∂μ)) + body ε = 0) :
    traction n x₀ + ∑ i, |n i| •
      traction (if 0 ≤ n i then -cauchyAxis i else cauchyAxis i) x₀ = 0 := by
  let area : Option (Fin 3) → ℝ
    | none => 1
    | some i => |n i|
  let faceNormal : Option (Fin 3) → (Fin 3 → ℝ)
    | none => n
    | some i => if 0 ≤ n i then -cauchyAxis i else cauchyAxis i
  have h := cauchy_local_force_from_shrinking_faces μ x₀ q hq
    (fun j => traction (faceNormal j)) (fun j => hTraction (faceNormal j)) area body M hBody
    (by simpa only [Fintype.sum_option, area, faceNormal, one_smul] using hBalance)
  simpa only [Fintype.sum_option, area, faceNormal, one_smul] using h

end Coelestis.ContinuumMechanics
