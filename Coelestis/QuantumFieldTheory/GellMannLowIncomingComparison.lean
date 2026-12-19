import Mathlib

/-!
# QF-31 · Infinite incoming horizon of the adiabatic comparison

Time is parameterized by a nonnegative incoming horizon and the
generators carry the corresponding signs. The product of the physical
evolution and inverse comparison evolution has a norm limit as this
horizon tends to infinity if the commutator boundary term vanishes and
the differentiated remainder is integrable on the half-line. An
improper-integral identity gives a linear-in-switching-rate bound on
the limiting comparison error. These hypotheses concern supplied
propagators and commutator primitives. They leave open their
construction and bounds from an arbitrary gapped switching path.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Half-line integration by parts gives the incoming comparison limit
and its norm bound without a remainder growing with the horizon. -/
theorem gellMannLow_incoming_comparison {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (U Y H K X dX : ℝ → B) (ε : ℝ) (hε : 0 < ε)
    (hU : ∀ t ∈ Ici 0, HasDerivAt U ((ε⁻¹ • H t) * U t) t)
    (hY : ∀ t ∈ Ici 0, HasDerivAt Y (-(Y t * (ε⁻¹ • H t + K t))) t)
    (hX : ∀ t ∈ Ici 0, HasDerivAt X (dX t) t)
    (hComm : ∀ t ∈ Ici 0, H t * X t - X t * H t = K t)
    (hStart : Y 0 * U 0 = 1)
    (hInt : IntegrableOn (fun t => Y t * (dX t - K t * X t) * U t) (Ioi 0))
    (hEnd : Tendsto (fun t => Y t * X t * U t) atTop (𝓝 0)) :
    ∃ L : B, Tendsto (fun t => Y t * U t) atTop (𝓝 L) ∧
      ‖L - 1‖ ≤ ε * (‖Y 0 * X 0 * U 0‖ +
        ∫ t in Ioi (0 : ℝ), ‖Y t * (dX t - K t * X t) * U t‖) := by
  let F : ℝ → B := fun t => Y t * (dX t - K t * X t) * U t
  let Z : ℝ → B := fun t => Y t * X t * U t - ε⁻¹ • (Y t * U t)
  have hZ (t : ℝ) (ht : t ∈ Ici 0) : HasDerivAt Z (F t) t := by
    have h := (((hY t ht).mul (hX t ht)).mul (hU t ht)).sub
      (((hY t ht).mul (hU t ht)).const_smul ε⁻¹)
    convert h using 1
    have hscaled : (ε⁻¹ • H t) * X t - X t * (ε⁻¹ • H t) = ε⁻¹ • K t := by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hComm t ht]
    dsimp [F]
    have hphysical :
        -(Y t * (ε⁻¹ • H t + K t)) * U t + Y t * ((ε⁻¹ • H t) * U t) =
          -(Y t * K t * U t) := by noncomm_ring
    rw [hphysical, smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← hscaled]
    noncomm_ring
  have hDeriv (t : ℝ) (ht : t ∈ Ioi 0) : HasDerivAt Z (F t) t :=
    hZ t (mem_Ici.mpr (mem_Ioi.mp ht).le)
  have hLim : Tendsto Z atTop (𝓝 (limUnder atTop Z)) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hDeriv hInt
  have hFTC : (∫ t in Ioi (0 : ℝ), F t) = limUnder atTop Z - Z 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto
      (hZ 0 (by simp)).continuousAt.continuousWithinAt hDeriv hInt hLim
  have hCancel (x : B) : ε • (ε⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  refine ⟨ε • (-limUnder atTop Z), ?_, ?_⟩
  · have hComparison := (hEnd.sub hLim).const_smul ε
    rw [zero_sub] at hComparison
    apply hComparison.congr'
    filter_upwards with t
    dsimp [Z]
    rw [sub_sub_cancel, hCancel]
  · have hError : ε • (-limUnder atTop Z) - 1 =
        ε • (-(Y 0 * X 0 * U 0) - ∫ t in Ioi (0 : ℝ), F t) := by
      rw [hFTC]
      dsimp [Z]
      rw [hStart]
      simp only [smul_sub, smul_neg, hCancel]
      abel
    rw [hError, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    apply mul_le_mul_of_nonneg_left _ hε.le
    calc
      _ ≤ ‖-(Y 0 * X 0 * U 0)‖ + ‖∫ t in Ioi (0 : ℝ), F t‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_neg]
        change ‖Y 0 * X 0 * U 0‖ + ‖∫ t in Ioi (0 : ℝ), F t‖ ≤
          ‖Y 0 * X 0 * U 0‖ + ∫ t in Ioi (0 : ℝ), ‖F t‖
        exact add_le_add le_rfl (norm_integral_le_integral_norm F)

end Coelestis.QuantumFieldTheory
