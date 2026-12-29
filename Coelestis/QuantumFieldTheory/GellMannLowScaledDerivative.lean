import Coelestis.QuantumFieldTheory.GellMannLowUniformLimit

/-!
# Scaled derivative at the incoming endpoint (QF-85, QF-31)

For bounded operators on a complex Hilbert space, the incoming switching
identity at unit coupling gives the exact residual of the overlap-normalized
state by the quotient rule (Molinari, equations 13–15, with ħ = 1).
With nonzero overlap and uniform convergence on a right-hand coupling interval,
QF-31.1 makes the limiting residual zero. Continuity then gives scaled
derivative decay. This does not establish convergence from a spectral gap
or assert that the limiting eigenstate is the ground state.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The scaled derivative of the normalized state is exactly its eigenvalue residual. -/
theorem gellMannLow_scaled_derivative_eq_residual
    (H : E →L[ℂ] E) (Φ : E) (E₀ : ℂ) (ε : ℝ) (u : ℝ → E) (d : E)
    (hd : HasDerivAt u d 1) (hov : ⟪Φ, u 1⟫_ℂ ≠ 0)
    (hid : (Complex.I * (ε : ℂ)) • d = H (u 1) - E₀ • u 1) :
    let ψ := fun g => (⟪Φ, u g⟫_ℂ)⁻¹ • u g
    (Complex.I * (ε : ℂ)) • deriv ψ 1 =
      H (ψ 1) - ⟪Φ, H (ψ 1)⟫_ℂ • ψ 1 := by
  intro ψ
  have hovd : HasDerivAt (fun g => ⟪Φ, u g⟫_ℂ) ⟪Φ, d⟫_ℂ 1 := by
    simpa [Function.comp_def] using
      ((innerSL ℂ Φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 1 hd
  have hψd := (hovd.inv hov).smul hd
  change HasDerivAt ψ _ 1 at hψd
  rw [hψd.deriv]
  let a := ⟪Φ, u 1⟫_ℂ
  let c := Complex.I * (ε : ℂ)
  have hscalar : c * ⟪Φ, d⟫_ℂ = ⟪Φ, H (u 1)⟫_ℂ - E₀ * a := by
    rw [← inner_smul_right, hid, inner_sub_right, inner_smul_right]
  simp only [ψ, map_smul, inner_smul_right, smul_add, smul_smul, Pi.inv_apply]
  change (c * a⁻¹) • d + (c * _) • u 1 = _
  rw [mul_comm c, ← smul_smul, hid, smul_sub, smul_smul]
  rw [← mul_div_assoc, mul_neg, hscalar]
  match_scalars <;> field_simp [show a ≠ 0 from hov] <;> ring

/-- Uniform convergence on a one-sided interval implies scaled derivative decay at unit coupling. -/
theorem gellMannLow_scaled_derivative_of_uniform_limit [Nontrivial E]
    (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (Φ₀ : E) (E₀ : ℂ)
    (hΦ₀ : H₀ Φ₀ = E₀ • Φ₀)
    (U : ℝ → ℝ → ℝ → ℝ → E →L[ℂ] E)
    (hU : ∀ ε, 0 < ε → ∀ g, 0 < g → ∀ t₀ ≤ 0,
      IsForwardPropagator (switchedGenerator H₀ V ε g) t₀ 0 (fun t => U ε g t t₀))
    (S : ℝ → ℝ → E →L[ℂ] E)
    (hS : ∀ ε, 0 < ε → ∀ g, 0 < g → Tendsto (fun t₀ => U ε g 0 t₀) atBot (𝓝 (S ε g)))
    {δ : ℝ} (hδ : 0 < δ) (ψ : ℝ → E)
    (hOverlap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g ∈ Icc 1 (1 + δ), ⟪Φ₀, S ε g Φ₀⟫_ℂ ≠ 0)
    (hLimit : TendstoUniformlyOn (fun ε g => (⟪Φ₀, S ε g Φ₀⟫_ℂ)⁻¹ • S ε g Φ₀) ψ
      (𝓝[>] (0 : ℝ)) (Icc 1 (1 + δ))) :
    Tendsto (fun ε : ℝ => (Complex.I * (ε : ℂ)) •
      deriv (fun g => (⟪Φ₀, S ε g Φ₀⟫_ℂ)⁻¹ • S ε g Φ₀) 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hOne : (1 : ℝ) ∈ Icc 1 (1 + δ) := ⟨le_rfl, le_add_of_nonneg_right hδ.le⟩
  have hEigen := (gellMannLow_eigenvector_of_uniform_limit H₀ V hH₀ Φ₀ E₀ hΦ₀
    U hU S hS one_pos hδ ψ hOverlap hLimit).2.2
  simp only [Complex.ofReal_one, one_smul] at hEigen
  let nm := fun ε g => (⟪Φ₀, S ε g Φ₀⟫_ℂ)⁻¹ • S ε g Φ₀
  have hPoint : Tendsto (fun ε => nm ε 1) (𝓝[>] (0 : ℝ)) (𝓝 (ψ 1)) :=
    hLimit.tendsto_at hOne
  have hH := ((H₀ + V).continuous.tendsto _).comp hPoint
  have hRef : Tendsto (fun _ : ℝ => Φ₀) (𝓝[>] (0 : ℝ)) (𝓝 Φ₀) := tendsto_const_nhds
  have hResidual := hH.sub ((hRef.inner (𝕜 := ℂ) hH).smul hPoint)
  rw [← sub_eq_zero.mpr hEigen]
  apply hResidual.congr'
  filter_upwards [self_mem_nhdsWithin, hOverlap] with ε (hε : 0 < ε) hov
  obtain ⟨S', hS'lim, hS'd⟩ := gellMannLow_incoming_identity H₀ V hH₀ Φ₀ E₀ hΦ₀
    hε (U ε) (hU ε hε)
  have hSS : ∀ g, 0 < g → S' g = S ε g := fun g hg =>
    tendsto_nhds_unique (hS'lim g hg) (hS ε hε g hg)
  obtain ⟨d, hd, hid⟩ := hS'd 1 one_pos
  have hd' : HasDerivAt (fun g => S ε g Φ₀) d 1 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds one_pos] with g hg
    rw [hSS g hg]
  rw [hSS 1 one_pos] at hid
  exact (gellMannLow_scaled_derivative_eq_residual (H₀ + V) Φ₀ E₀ ε _
    d hd' (hov 1 hOne) (by simpa using hid)).symm

end Coelestis.QuantumFieldTheory
