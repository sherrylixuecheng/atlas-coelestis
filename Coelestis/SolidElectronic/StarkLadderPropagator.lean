import Coelestis.SolidElectronic.StarkLadderBasis
import CoelestisShared.StarkPhase

/-!
# BS-17 · Hilbert-space Bloch propagator

The ladder basis identifies the site Hilbert space with square-summable
ladder coefficients. Multiplying each coefficient by its unit dynamical
phase defines a unitary map; composing coefficient phases proves the
group law. At the Bloch period every coefficient has the same phase,
so the entire Hilbert-space vector recurs up to that global phase.
-/

set_option autoImplicit false
open scoped ENNReal

namespace Coelestis.SolidElectronic

/-- Site or ladder Hilbert space for a chain indexed by the integers. -/
noncomputable abbrev StarkL2 := lp (fun _ : ℤ => ℂ) 2

/-- Phase multiplication on square-summable ladder coefficients. -/
noncomputable def starkCoeffPhase (E₀ Δ hbar τ : ℝ) (c : StarkL2) : StarkL2 :=
  ⟨fun n => starkPhase E₀ Δ hbar n τ * c n, memℓp_gen (by
    have normPhase (n : ℤ) : ‖starkPhase E₀ Δ hbar n τ‖ = 1 :=
      CoelestisShared.StarkPhase.normEnergyPhase (starkEnergy E₀ Δ n) hbar τ
    simpa only [norm_mul, normPhase, one_mul] using
      (lp.memℓp c).summable (by norm_num))⟩

/-- The spectral phase evolution transferred back to site space. -/
noncomputable def starkHilbertEvolve (E₀ t Δ hbar τ : ℝ) (hΔ : Δ ≠ 0)
    (ψ : StarkL2) : StarkL2 :=
  let U := (starkHilbertBasis t Δ hΔ).repr
  U.symm (starkCoeffPhase E₀ Δ hbar τ (U ψ))

/-- Multiplication by the ladder phases preserves the coefficient norm. -/
theorem stark_coeff_phase_norm (E₀ Δ hbar τ : ℝ) (c : StarkL2) :
    ‖starkCoeffPhase E₀ Δ hbar τ c‖ = ‖c‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [starkCoeffPhase, norm_mul, starkPhase_norm, one_mul]

/-- Phase multiplication on the ladder coefficients composes by adding times. -/
lemma stark_coeff_phase_add (E₀ Δ hbar τ σ : ℝ) (c : StarkL2) :
    starkCoeffPhase E₀ Δ hbar (τ + σ) c =
      starkCoeffPhase E₀ Δ hbar τ (starkCoeffPhase E₀ Δ hbar σ c) := by
  apply Subtype.ext
  funext n
  change starkPhase E₀ Δ hbar n (τ + σ) * c n =
    starkPhase E₀ Δ hbar n τ * (starkPhase E₀ Δ hbar n σ * c n)
  rw [starkPhase_add, mul_assoc]

/-- Spectral time evolution preserves the norm of every site state. -/
theorem stark_hilbert_evolve_norm (E₀ t Δ hbar τ : ℝ) (hΔ : Δ ≠ 0) (ψ : StarkL2) :
    ‖starkHilbertEvolve E₀ t Δ hbar τ hΔ ψ‖ = ‖ψ‖ := by
  simp [starkHilbertEvolve, stark_coeff_phase_norm]

/-- Spectral time evolution is the identity at time zero. -/
theorem stark_hilbert_evolve_zero (E₀ t Δ hbar : ℝ) (hΔ : Δ ≠ 0) (ψ : StarkL2) :
    starkHilbertEvolve E₀ t Δ hbar 0 hΔ ψ = ψ := by
  have h (c : StarkL2) : starkCoeffPhase E₀ Δ hbar 0 c = c := by
    apply Subtype.ext
    funext n
    change starkPhase E₀ Δ hbar n 0 * c n = c n
    simp [starkPhase]
  simp [starkHilbertEvolve, h]

/-- The Hilbert-space evolutions compose by adding their times. -/
theorem stark_hilbert_evolve_add (E₀ t Δ hbar τ σ : ℝ) (hΔ : Δ ≠ 0) (ψ : StarkL2) :
    starkHilbertEvolve E₀ t Δ hbar (τ + σ) hΔ ψ =
      starkHilbertEvolve E₀ t Δ hbar τ hΔ (starkHilbertEvolve E₀ t Δ hbar σ hΔ ψ) := by
  simp [starkHilbertEvolve, stark_coeff_phase_add]

/-- The common Bloch-period phase applies to every square-summable
initial state. -/
theorem stark_hilbert_add_blochPeriod (E₀ t Δ hbar τ : ℝ) (hΔ : Δ ≠ 0)
    (hhbar : hbar ≠ 0) (ψ : StarkL2) :
    starkHilbertEvolve E₀ t Δ hbar (τ + blochPeriod hbar Δ) hΔ ψ =
      starkPhase E₀ Δ hbar 0 (blochPeriod hbar Δ) • starkHilbertEvolve E₀ t Δ hbar τ hΔ ψ := by
  let T := blochPeriod hbar Δ
  let z := starkPhase E₀ Δ hbar 0 T
  have h (c : StarkL2) :
      starkCoeffPhase E₀ Δ hbar (τ + T) c = z • starkCoeffPhase E₀ Δ hbar τ c := by
    apply Subtype.ext
    funext n
    change starkPhase E₀ Δ hbar n (τ + T) * c n =
      z * (starkPhase E₀ Δ hbar n τ * c n)
    rw [starkPhase_add, starkPhase_blochPeriod E₀ Δ hbar hΔ hhbar]
    dsimp [z, T]
    ring
  let U := (starkHilbertBasis t Δ hΔ).repr
  change U.symm (starkCoeffPhase E₀ Δ hbar (τ + T) (U ψ)) =
    z • U.symm (starkCoeffPhase E₀ Δ hbar τ (U ψ))
  rw [h, map_smul]

/-- Spectral evolution distributes over the sum of site vectors. -/
theorem stark_hilbert_evolve_add_state (E₀ t Δ hbar τ : ℝ) (hΔ : Δ ≠ 0)
    (ψ φ : StarkL2) :
    starkHilbertEvolve E₀ t Δ hbar τ hΔ (ψ + φ) =
      starkHilbertEvolve E₀ t Δ hbar τ hΔ ψ + starkHilbertEvolve E₀ t Δ hbar τ hΔ φ := by
  have h (c d : StarkL2) :
      starkCoeffPhase E₀ Δ hbar τ (c + d) =
        starkCoeffPhase E₀ Δ hbar τ c + starkCoeffPhase E₀ Δ hbar τ d := by
    apply Subtype.ext
    funext n
    change starkPhase E₀ Δ hbar n τ * (c n + d n) =
      starkPhase E₀ Δ hbar n τ * c n + starkPhase E₀ Δ hbar n τ * d n
    ring
  simp [starkHilbertEvolve, h]

/-- Spectral evolution commutes with multiplication by a scalar. -/
theorem stark_hilbert_evolve_smul (E₀ t Δ hbar τ : ℝ) (hΔ : Δ ≠ 0) (z : ℂ)
    (ψ : StarkL2) :
    starkHilbertEvolve E₀ t Δ hbar τ hΔ (z • ψ) =
      z • starkHilbertEvolve E₀ t Δ hbar τ hΔ ψ := by
  have h (c : StarkL2) :
      starkCoeffPhase E₀ Δ hbar τ (z • c) = z • starkCoeffPhase E₀ Δ hbar τ c := by
    apply Subtype.ext
    funext n
    change starkPhase E₀ Δ hbar n τ * (z * c n) =
      z * (starkPhase E₀ Δ hbar n τ * c n)
    ring
  simp [starkHilbertEvolve, h]

/-- The Hilbert evolution is a linear isometric equivalence at each time. -/
noncomputable def starkUnitary (E₀ t Δ hbar τ : ℝ) (hΔ : Δ ≠ 0) : StarkL2 ≃ₗᵢ[ℂ] StarkL2 where
  toFun := starkHilbertEvolve E₀ t Δ hbar τ hΔ
  invFun := starkHilbertEvolve E₀ t Δ hbar (-τ) hΔ
  left_inv := by
    intro ψ
    rw [← stark_hilbert_evolve_add, neg_add_cancel, stark_hilbert_evolve_zero]
  right_inv := by
    intro ψ
    rw [← stark_hilbert_evolve_add, add_neg_cancel, stark_hilbert_evolve_zero]
  map_add' := stark_hilbert_evolve_add_state E₀ t Δ hbar τ hΔ
  map_smul' := stark_hilbert_evolve_smul E₀ t Δ hbar τ hΔ
  norm_map' := stark_hilbert_evolve_norm E₀ t Δ hbar τ hΔ

end Coelestis.SolidElectronic
