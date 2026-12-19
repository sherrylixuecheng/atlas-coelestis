import Mathlib
import Coelestis.Electromagnetism.RadiationFluxCancellation

/-!
# EL-46 · Outgoing Green representation and magnetic radiation bounds

For compactly supported integrable source components, the outgoing Helmholtz
Green representation gives uniform O(1/r) electric-field bounds. The
Silver–Müller residual with nonzero impedance then gives corresponding
magnetic bounds, which suffice for the reciprocity boundary-flux estimate.
The existence of this component Green representation for Maxwell data is an input.
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix
open scoped Topology

namespace Coelestis.Electromagnetism

/-- Outgoing scalar Helmholtz potential with the fixed factor 1/(4π) absorbed into the source. -/
noncomputable def outgoingGreenPotential {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    (μ : Measure V) (k : ℝ) (J : V → ℂ) (x : V) : ℂ :=
  ∫ y, (Complex.exp ((↑(k * ‖x - y‖) : ℂ) * Complex.I) / (↑‖x - y‖ : ℂ)) * J y ∂μ

/-- For radius r at least twice the source radius, r times the electric component
is bounded by twice the source's L¹ norm. -/
theorem outgoingGreen_scaled_bound {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    (μ : Measure V) (k : ℝ) (J : V → ℂ) (x : V) (a : ℝ)
    (hJ : Integrable J μ) (hSupport : ∀ y, a < ‖y‖ → J y = 0)
    (hx : 0 < ‖x‖) (hfar : 2 * a ≤ ‖x‖) :
    ‖x‖ * ‖outgoingGreenPotential μ k J x‖ ≤ 2 * ∫ y, ‖J y‖ ∂μ := by
  have hMajor : ‖outgoingGreenPotential μ k J x‖ ≤
      ∫ y, (2 / ‖x‖) * ‖J y‖ ∂μ := by
    apply norm_integral_le_of_norm_le (hJ.norm.const_mul _)
    filter_upwards with y
    by_cases hy : ‖y‖ ≤ a
    · have hDist : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
      have hDistPos : 0 < ‖x - y‖ := (by positivity : 0 < ‖x‖ / 2).trans_le hDist
      rw [norm_mul, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        1 / ‖x - y‖ ≤ 1 / (‖x‖ / 2) := one_div_le_one_div_of_le (by positivity) hDist
        _ = 2 / ‖x‖ := by field_simp
    · simp [hSupport y (lt_of_not_ge hy)]
  rw [integral_const_mul] at hMajor
  calc
    _ ≤ ‖x‖ * ((2 / ‖x‖) * ∫ y, ‖J y‖ ∂μ) :=
      mul_le_mul_of_nonneg_left hMajor (norm_nonneg _)
    _ = _ := by field_simp [hx.ne']

/-- The outgoing Maxwell residual and the bound on the scaled electric components
control the scaled magnetic components. All vectors in this statement are already
multiplied by the observation radius except the radial unit vector. -/
theorem magnetic_bound_of_outgoing_residual
    (n E H : Fin 3 → ℂ) (Z : ℂ) (CE ε : ℝ) (hZ : Z ≠ 0)
    (hn : ∀ j, ‖n j‖ ≤ 1) (hE : ∀ j, ‖E j‖ ≤ CE)
    (hResidual : ∀ j, ‖(n ⨯₃ E - Z • H) j‖ ≤ ε) (j : Fin 3) :
    ‖H j‖ ≤ (2 * CE + ε) / ‖Z‖ := by
  have hEntry (i k : Fin 3) : ‖n i * E k‖ ≤ CE := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hn i) (norm_nonneg _)).trans (by simpa using hE k)
  have hCross : ‖(n ⨯₃ E) j‖ ≤ 2 * CE := by
    fin_cases j <;> simp [cross_apply]
    · exact (norm_sub_le _ _).trans (by linarith [hEntry 1 2, hEntry 2 1])
    · exact (norm_sub_le _ _).trans (by linarith [hEntry 2 0, hEntry 0 2])
    · exact (norm_sub_le _ _).trans (by linarith [hEntry 0 1, hEntry 1 0])
  have hEq : Z * H j = (n ⨯₃ E) j - (n ⨯₃ E - Z • H) j := by
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  apply (le_div_iff₀ (norm_pos_iff.mpr hZ)).mpr
  rw [mul_comm, ← norm_mul, hEq]
  exact (norm_sub_le _ _).trans (add_le_add hCross (hResidual j))

/-- Outgoing electric bounds and the Silver–Müller residual imply vanishing of
the enclosing-sphere reciprocity flux. The source/flux equality is the
separate Maxwell divergence theorem input. -/
theorem reciprocity_source_eq_zero_of_outgoing_electric
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (n : S → Fin 3 → ℂ) (E₁ E₂ H₁ H₂ : ℝ → S → Fin 3 → ℂ)
    (Z : ℂ) (CE : ℝ) (ε : ℝ → ℝ) (source : ℂ)
    (hZ : Z ≠ 0) (hn : ∀ s j, ‖n s j‖ ≤ 1) (hε : Tendsto ε atTop (𝓝 0))
    (hOutgoing : ∀ᶠ r in atTop, ∀ s j,
      ‖E₁ r s j‖ ≤ CE ∧ ‖E₂ r s j‖ ≤ CE ∧
      ‖(n s ⨯₃ E₁ r s - Z • H₁ r s) j‖ ≤ ε r ∧
      ‖(n s ⨯₃ E₂ r s - Z • H₂ r s) j‖ ≤ ε r)
    (hBoundary : ∀ᶠ r in atTop, source =
      ∫ s, n s ⬝ᵥ (E₁ r s ⨯₃ H₂ r s - E₂ r s ⨯₃ H₁ r s) ∂μ) :
    source = 0 := by
  let R₁ (r : ℝ) (s : S) := n s ⨯₃ E₁ r s - Z • H₁ r s
  let R₂ (r : ℝ) (s : S) := n s ⨯₃ E₂ r s - Z • H₂ r s
  have hEventually : ∀ᶠ r in atTop, ε r < 1 := hε.eventually (gt_mem_nhds zero_lt_one)
  apply reciprocity_source_eq_zero_of_radiation_bounds μ H₁ H₂ R₁ R₂
    ((2 * CE + 1) / ‖Z‖) ε source hε
  · filter_upwards [hOutgoing, hEventually] with r hr hb
    intro s j
    have h1 := magnetic_bound_of_outgoing_residual (n s) (E₁ r s) (H₁ r s)
      Z CE (ε r) hZ (hn s) (fun i => (hr s i).1) (fun i => (hr s i).2.2.1) j
    have h2 := magnetic_bound_of_outgoing_residual (n s) (E₂ r s) (H₂ r s)
      Z CE (ε r) hZ (hn s) (fun i => (hr s i).2.1) (fun i => (hr s i).2.2.2) j
    have hBound : (2 * CE + ε r) / ‖Z‖ ≤ (2 * CE + 1) / ‖Z‖ :=
      div_le_div_of_nonneg_right (add_le_add_right hb.le _) (norm_nonneg _)
    exact ⟨h1.trans hBound, h2.trans hBound, (hr s j).2.2⟩
  · refine hBoundary.mono fun r hr => hr.trans ?_
    apply integral_congr_ae
    filter_upwards with s
    exact reciprocity_radiation_cancellation (n s) (E₁ r s) (H₁ r s) (E₂ r s) (H₂ r s) Z

end Coelestis.Electromagnetism
