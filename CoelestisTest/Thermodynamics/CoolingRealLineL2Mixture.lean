import Coelestis.Thermodynamics.CoolingRealLineL2Mixture
import CoelestisTest.Thermodynamics.CoolingRealLineWeight

set_option autoImplicit false
open Finset MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix FourierTransform
namespace Coelestis.Thermodynamics

/-! Round-16 tests. The indicator weight state `r14Psi = 1_{[0,1]}` is not a Schwartz function
(it is discontinuous), so rounds 14–15 covered it only through the floor. Its `L²` density is
`|𝓕 1_{[0,1]}|² = sinc²`; two known answers follow from the round-16 kernel: total mass one,
and the overlap of `1_{[0,1]}` with its translate by `2` (disjoint supports) is zero, so
`∫ |𝓕 1_{[0,1]}(ξ)|² e^{4πiξ} dξ = 0`. -/

/-- Known answer: `∫ |𝓕 1_{[0,1]}|² = 1`. -/
theorem r16_density_mass : ∫ ξ, moL2Density r14Psi ξ = 1 := by
  rw [mo_l2_density_integral, r14_psi_norm, one_pow]

/-- `⟨T_2 1_{[0,1]}, T_0 1_{[0,1]}⟩ = 0` (the supports `[2,3]` and `[0,1]` are disjoint). -/
theorem r16_shift_overlap : moRealCoeff r14Psi 0 2 = 0 := by
  rw [moRealCoeff]
  change inner ℂ (Lp.compMeasurePreserving (fun x : ℝ => x - 2)
      (measurePreserving_sub_right volume 2) r14Psi)
    (Lp.compMeasurePreserving (fun x : ℝ => x - 0)
      (measurePreserving_sub_right volume 0) r14Psi) = 0
  rw [r14Psi, Lp.indicatorConstLp_compMeasurePreserving,
    Lp.indicatorConstLp_compMeasurePreserving,
    L2.inner_indicatorConstLp_indicatorConstLp _ _ _ _ (1 : ℂ) (1 : ℂ)]
  have hempty : ((fun x : ℝ => x - 2) ⁻¹' Set.Icc 0 1) ∩
      ((fun x : ℝ => x - 0) ⁻¹' Set.Icc 0 1) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨h1, -⟩, -, h2⟩
    linarith
  rw [hempty]
  simp

/-- **Known answer for a non-Schwartz state**: `∫ |𝓕 1_{[0,1]}(ξ)|² e^{2πi·2ξ} dξ = 0`. -/
theorem r16_indicator_fourier_overlap :
    ∫ ξ, (moL2Density r14Psi ξ : ℂ) * moChi (2 * ξ) = 0 := by
  have h := mo_l2_coeff_fourier r14Psi 0 2
  rw [r16_shift_overlap, sub_zero] at h
  exact h.symm

/-- The mixture identity of round 16 on the non-Schwartz indicator state, for the identity
protocol (`D = {0}`, `V_0 = 1`): `∫ |𝓕 1_{[0,1]}|² · M dξ = M` entrywise. -/
theorem r16_identity_mixture (M : Matrix (Fin 2) (Fin 2) ℂ) (y y' : Fin 2) :
    ∫ ξ, (moL2Density r14Psi ξ : ℂ) *
      (moRealBlock ({0} : Finset ℝ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ξ * M *
        (moRealBlock ({0} : Finset ℝ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ξ)ᴴ) y y' =
      M y y' := by
  rw [← mo_real_mixture_l2, r14_identity_output]

end Coelestis.Thermodynamics
