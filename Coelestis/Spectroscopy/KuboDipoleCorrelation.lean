import Coelestis.Spectroscopy.KuboGaussianPhaseLimit

/-!
# SP-13 · Two-time correlation of a phase-modulated dipole

The unit-magnitude complex dipole rotates at a fixed carrier angular
frequency plus a real, pathwise locally integrable frequency fluctuation.
The two-time product cancels the phase accumulated before the observation
interval. For centered Gaussian modulation with exponential covariance,
apply the Gaussian quadrature result on the translated interval to
obtain the Hermitian Kubo lag correlation. The model here supplies a
dipole trace to weak-drive spectroscopy; it does not model backreaction
of the optical field on the fluctuating frequency.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology

namespace Coelestis.Spectroscopy

/-- Unit-amplitude dipole with angular carrier frequency `ω₀` and accumulated noise. -/
noncomputable def kuboPhaseDipole {Ω : Type*} (X : Ω → ℝ → ℝ) (ω₀ : ℝ)
    (ω : Ω) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ω₀ * t + ∫ u in (0 : ℝ)..t, X ω u : ℝ) : ℂ))

/-- The two-time product depends on the accumulated modulation between the two times. -/
theorem kubo_phase_dipole_product {Ω : Type*} (X : Ω → ℝ → ℝ) (ω₀ : ℝ)
    (hPath : ∀ ω a b, IntervalIntegrable (X ω) volume a b) (ω : Ω) (t s : ℝ) :
    kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) =
      Complex.exp (Complex.I * ((ω₀ * (t - s) + ∫ u in s..t, X ω u : ℝ) : ℂ)) := by
  unfold kuboPhaseDipole
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add, ← intervalIntegral.integral_interval_sub_left (hPath ω 0 t) (hPath ω 0 s)]
  push_cast
  ring_nf

/-- The Gaussian Kubo envelope is the two-time correlation of the phase-modulated dipole,
with the carrier phase retained and the envelope evaluated at the absolute lag. -/
theorem kubo_phase_dipole_correlation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ Δ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hPath : ∀ ω a b, IntervalIntegrable (X ω) volume a b)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hQuad : ∀ s ℓ : ℝ, 0 ≤ ℓ →
      ∃ (nodes : ℕ → Finset ℝ) (weights : ℕ → ℝ → ℝ) (M : Ω → ℝ),
        MemLp M 2 P ∧
        (∀ᵐ ω ∂P, ∀ n, ‖∑ u ∈ nodes n, weights n u * X ω (u + s)‖ ≤ ‖M ω‖) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n => ∑ u ∈ nodes n, weights n u * X ω (u + s))
          atTop (𝓝 (kuboRandomPhase (fun ω u => X ω (u + s)) ℓ ω))))
    (hFirst : ∀ s ℓ : ℝ, 0 ≤ ℓ → Integrable (fun p : Ω × ℝ => X p.1 (p.2 + s))
      (P.prod (volume.restrict (Icc 0 ℓ))))
    (hPair : ∀ s ℓ : ℝ, 0 ≤ ℓ →
      Integrable (fun p : Ω × (ℝ × ℝ) => X p.1 (p.2.1 + s) * X p.1 (p.2.2 + s))
        (P.prod ((volume.restrict (Icc 0 ℓ)).prod (volume.restrict (Icc 0 ℓ)))))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ))
    (t s : ℝ) :
    (∫ ω, kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) ∂P) =
      Complex.exp (Complex.I * (↑(ω₀ * (t - s)) : ℂ)) *
        (Real.exp (-(Δ ^ 2 * τ ^ 2 *
          (Real.exp (-|t - s| / τ) + |t - s| / τ - 1))) : ℂ) := by
  have hOrdered (t s : ℝ) (hst : s ≤ t) :
      (∫ ω, kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) ∂P) =
        Complex.exp (Complex.I * (↑(ω₀ * (t - s)) : ℂ)) *
          (Real.exp (-(Δ ^ 2 * τ ^ 2 *
            (Real.exp (-(t - s) / τ) + (t - s) / τ - 1))) : ℂ) := by
    have hLag : 0 ≤ t - s := sub_nonneg.mpr hst
    let Y : Ω → ℝ → ℝ := fun ω u => X ω (u + s)
    have hY : IsGaussianProcess (fun u ω => Y ω u) P :=
      hX.comp_right (fun u : ℝ => u + s)
    obtain ⟨nodes, weights, M, hM, hBound, hLimit⟩ := hQuad s (t - s) hLag
    have hYCov (u v : ℝ) :
        (∫ ω, Y ω u * Y ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ) := by
      simpa [Y, add_sub_add_right_eq_sub] using hCov (u + s) (v + s)
    have hDephasing := kubo_gaussian_process_dephasing P Y hY Δ hτ hLag
      nodes weights M hM hBound hLimit (hFirst s (t - s) hLag) (hPair s (t - s) hLag)
      (fun u => hCenter (u + s)) hYCov
    have hTranslate (ω : Ω) : (∫ u in s..t, X ω u) = kuboRandomPhase Y (t - s) ω := by
      unfold kuboRandomPhase
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLag]
      simp [Y, intervalIntegral.integral_comp_add_right]
    have hProduct (ω : Ω) :
        kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) =
          Complex.exp (Complex.I * (↑(ω₀ * (t - s)) : ℂ)) *
            Complex.exp (Complex.I * (kuboRandomPhase Y (t - s) ω : ℂ)) := by
      rw [kubo_phase_dipole_product X ω₀ hPath, hTranslate, Complex.ofReal_add, mul_add,
        Complex.exp_add]
    simp_rw [hProduct, integral_const_mul, hDephasing]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hOrdered t s hst
  · have hSwap (ω : Ω) :
        kuboPhaseDipole X ω₀ ω t * conj (kuboPhaseDipole X ω₀ ω s) =
          conj (kuboPhaseDipole X ω₀ ω s * conj (kuboPhaseDipole X ω₀ ω t)) := by
      rw [map_mul, Complex.conj_conj, mul_comm]
    have hCarrier :
        conj (Complex.exp (Complex.I * (↑(ω₀ * (s - t)) : ℂ))) =
          Complex.exp (Complex.I * (↑(ω₀ * (t - s)) : ℂ)) := by
      have hOpp : ω₀ * (s - t) = -(ω₀ * (t - s)) := by ring
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        hOpp, Complex.ofReal_neg, neg_mul_neg]
    simp_rw [hSwap]
    rw [integral_conj, hOrdered s t hts, map_mul, hCarrier, Complex.conj_ofReal]
    simp only [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]

end Coelestis.Spectroscopy
