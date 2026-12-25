import Coelestis.ParticlePhysics.AxialAnomalyFujikawa

/-!
# Tests for the Fujikawa form of the axial anomaly (PP-10)

Known answers of the two-dimensional chirality matrix and of the Levi-Civita symbols;
witnesses that the Seeley–DeWitt hypotheses of the `d = 2` and `d = 4` theorems can hold
(a kernel equal to its truncated expansion with zero remainder); a witness of the
two-dimensional consistency theorem with a non-integer flux change.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics Filter Topology MeasureTheory

/-- Known answer: `γ⁵` squares to the identity in two dimensions (trace `2`). -/
example : Matrix.trace (gammaFiveTwo * gammaFiveTwo) = 2 := by
  simp [gammaFiveTwo, gammaTwo, Matrix.trace_fin_two]
  norm_num

/-- Known answers of the Levi-Civita symbols: `ε^{01} = 1`, `ε^{10} = −1`, `ε^{0123} = −1`,
`ε^{1023} = 1`, and a repeated index gives `0`. -/
example : leviTwo 0 1 = 1 ∧ leviTwo 1 0 = -1 ∧ leviFour 0 1 2 3 = -1 ∧ leviFour 1 0 2 3 = 1 ∧
    leviFour 0 0 2 3 = 0 := by
  have h2 : Int.sign 2 = 1 := rfl
  have h3 : Int.sign 3 = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [leviTwo, leviFour, h2, h3]

/-- Witness for the two-dimensional chiral-trace limit: the kernel equal to its truncated
Seeley–DeWitt expansion (zero remainder) satisfies the hypotheses; the density for
`∂₀A₁ = 3` is `3e/π`. -/
example (e : ℝ) :
    Tendsto (fun s : ℝ => -2 * (Complex.I * ((4 * Real.pi * s : ℝ) : ℂ)⁻¹ *
      (Matrix.trace (gammaFiveTwo * 1) +
        (s : ℂ) * Matrix.trace (gammaFiveTwo * heatEndoTwo e
          (fieldOfGradient (temporalGradientTwo 3))) + (s : ℂ) * 0)))
      (𝓝[>] 0) (𝓝 (((e / Real.pi * 3 : ℝ) : ℂ))) := by
  rw [← (ward_densities_constant_fields e 3 0).1]
  exact chiralTrace_heatCoeffs_limit_two e _ _ (fun _ => 0) (fun s _ => rfl) tendsto_const_nhds

/-- Witness for the four-dimensional chiral-trace limit with parallel fields `E = 2`, `B = 1`:
the truncated expansion (zero remainder) satisfies the hypotheses. -/
example (e : ℝ) :
    Tendsto (fun s : ℝ => -2 * (Complex.I ^ 3 * ((4 * Real.pi * s : ℝ) : ℂ)⁻¹ ^ 2 *
      (chiralSpinTrace 1 +
        (s : ℂ) * chiralSpinTrace (heatEndoFour e (fieldTensor 0 0 2 (-1) 0 0)) +
        (s : ℂ) ^ 2 * chiralSpinTrace (heatCoeffTwo e (fieldTensor 0 0 2 (-1) 0 0)
          (fieldTensor 0 0 0 0 0 0) 0) + (s : ℂ) ^ 2 * 0)))
      (𝓝[>] 0) (𝓝 (wardDensityFour e (fieldTensor 0 0 2 (-1) 0 0))) :=
  chiralTrace_heatCoeffs_limit_four e 0 0 2 (-1) 0 0 0 0 0 0 0 0 0 _ (fun _ => 0) (fun _ _ => rfl)
    tendsto_const_nhds

private lemma fluxPhase_unit (A : ℝ) : fluxPhase 1 (2 * Real.pi) A = A := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold fluxPhase
  field_simp

private lemma gap_neg_half (n : ℤ) : (n : ℝ) ≠ -(1 / 2) := by
  intro h
  have h2 : ((2 * n : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h3 : 2 * n = -1 := by exact_mod_cast h2
  omega

private lemma gap_neg_seven_quarters (n : ℤ) : (n : ℝ) ≠ -(7 / 4) := by
  intro h
  have h2 : ((4 * n : ℤ) : ℝ) = -7 := by push_cast; linarith
  have h3 : 4 * n = -7 := by exact_mod_cast h2
  omega

/-- Witness for the two-dimensional consistency theorem: `E = 1`, `A(t) = −t` on
`[1/2, 7/4]`, `L = 2π`; the flux changes by a non-integer `5/4` quanta. -/
example : Tendsto (regAxialChange 1 (2 * Real.pi) (-(1 / 2)) (-(7 / 4))) (𝓝[>] 0)
    (𝓝 (∫ t in (1 / 2 : ℝ)..(7 / 4), 2 * Real.pi *
      (wardDensityTwo 1 (temporalGradientTwo ((fun _ : ℝ => (1 : ℝ)) t))).re)) :=
  fujikawa_matches_spectral_flow_two (by positivity) (fun t => -t) (fun _ => 1) (1 / 2) (7 / 4)
    (fun t => by simpa using hasDerivAt_neg t) intervalIntegrable_const
    (by rw [fluxPhase_unit]; norm_num; exact gap_neg_half)
    (by rw [fluxPhase_unit]; norm_num; exact gap_neg_seven_quarters)

end CoelestisTest.ParticlePhysics
