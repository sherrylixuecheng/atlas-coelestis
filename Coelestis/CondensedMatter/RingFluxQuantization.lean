import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Flux quantization around a superconducting ring (CD-19)

The path is parametrized on [0,L]. The real phase lift θ has equal complex
phase at the endpoints. The zero-current law on the path is θ' = 2e A / ℏ,
where A is the tangential vector potential including the path parametrization.
Integrate the law and use the period of the complex exponential.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open MeasureTheory Set

/-- The circulation is an integer multiple of h/(2e), with h = 2πℏ. -/
theorem ring_flux_quantized (θ A : ℝ → ℝ) (L e hbar : ℝ)
    (hL : 0 ≤ L) (he : 0 < e) (hhbar : 0 < hbar)
    (hA : IntervalIntegrable A volume 0 L)
    (hcurrent : ∀ x ∈ Icc 0 L, HasDerivAt θ ((2 * e / hbar) * A x) x)
    (hphase : Complex.exp ((θ L : ℂ) * Complex.I) =
      Complex.exp ((θ 0 : ℂ) * Complex.I)) :
    ∃ n : ℤ, (∫ x in (0 : ℝ)..L, A x) = n * (2 * Real.pi * hbar / (2 * e)) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hphase
  have hwind : θ L = θ 0 + n * (2 * Real.pi) := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hcurrent x (by simpa [uIcc_of_le hL] using hx))
    (hA.const_mul (2 * e / hbar))
  rw [intervalIntegral.integral_const_mul] at hFTC
  refine ⟨n, ?_⟩
  apply (mul_right_inj' (show 2 * e / hbar ≠ 0 by positivity)).mp
  rw [hFTC, hwind]
  field_simp
  ring

/-! ### CD-19 restore (appended 2026-12-25, Claude Opus 5.5 medium): the loop law from j_s = 0

The contour `γ : ℝ → E` (parameter in `[0, L]`, velocity `deriv γ`) runs inside the
superconductor, in a real inner-product space `E` (physically `EuclideanSpace ℝ (Fin 3)`).
`G` is the phase-gradient field `∇θ` (single valued even where the phase is not), `A` the
vector potential, and the London supercurrent is `j_s = K (ℏ ∇θ − 2e A)` with a nonzero
prefactor `K = n_s q / m`. The real phase `θ(s)` along the contour is a lift with
`θ' = ⟪∇θ(γ s), γ'(s)⟫`. Vanishing of `j_s` on the contour gives the loop law
`θ' = (2e/ℏ) ⟪A(γ s), γ'(s)⟫`; `ring_flux_quantized` then quantizes the circulation
`∮ A · dl`. Identifying the circulation with the enclosed flux (Stokes) is not part of this.
-/

/-- Vanishing London supercurrent `K (ℏ∇θ − 2eA) = 0` on the contour quantizes the circulation
`∮ A · dl` in units of `h/(2e)`, with `h = 2πℏ`. -/
theorem ring_flux_quantized_of_zero_supercurrent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ → E) (G A : E → E) (θ : ℝ → ℝ) (K L e hbar : ℝ)
    (hK : K ≠ 0) (hL : 0 ≤ L) (he : 0 < e) (hhbar : 0 < hbar)
    (hlift : ∀ s ∈ Icc 0 L, HasDerivAt θ (inner ℝ (G (γ s)) (deriv γ s)) s)
    (hzero : ∀ s ∈ Icc 0 L, K • (hbar • G (γ s) - (2 * e) • A (γ s)) = 0)
    (hA : IntervalIntegrable (fun s => inner ℝ (A (γ s)) (deriv γ s)) volume 0 L)
    (hphase : Complex.exp ((θ L : ℂ) * Complex.I) =
      Complex.exp ((θ 0 : ℂ) * Complex.I)) :
    ∃ n : ℤ, (∫ s in (0 : ℝ)..L, inner ℝ (A (γ s)) (deriv γ s)) =
      n * (2 * Real.pi * hbar / (2 * e)) := by
  refine ring_flux_quantized θ (fun s => inner ℝ (A (γ s)) (deriv γ s)) L e hbar hL he hhbar
    hA (fun s hs => ?_) hphase
  have hv : hbar • G (γ s) - (2 * e) • A (γ s) = 0 :=
    (smul_eq_zero.mp (hzero s hs)).resolve_left hK
  have hG : G (γ s) = (2 * e / hbar) • A (γ s) := by
    have h1 : hbar • G (γ s) = (2 * e) • A (γ s) := sub_eq_zero.mp hv
    calc G (γ s) = hbar⁻¹ • (hbar • G (γ s)) := by
          rw [smul_smul, inv_mul_cancel₀ hhbar.ne', one_smul]
      _ = (2 * e / hbar) • A (γ s) := by rw [h1, smul_smul, div_eq_inv_mul]
  have h := hlift s hs
  rwa [hG, real_inner_smul_left] at h

end Coelestis.CondensedMatter
