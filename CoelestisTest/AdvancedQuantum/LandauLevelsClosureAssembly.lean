import Coelestis.AdvancedQuantum.LandauLevelsClosureAssembly

/-!
# Tests for `AdvancedQuantum.LandauLevelsClosureAssembly` (QA-19)

Cross-module checks through the assembly root.

* Non-vacuity: the torus hypotheses hold together, with flux quantum `N = 1` on the cell
  `Lx = 2πħ/(eB)`, `Ly = 1`.
* Consistency: the closed planar Landau Hamiltonian (`LandauClosureSpectrum`) and the self-adjoint
  torus Hamiltonian (`LandauTorusSelfAdjoint`) have the same spectrum.
* Known answers: the lowest level `ħω_c/2` lies in the planar spectrum, `0` does not, and at
  `E = 0` every tempered eigenfunctional of the Landau-gauge operator vanishes
  (`LandauModeSchwartzDensity`).
-/

set_option autoImplicit false

open MeasureTheory Set Complex
open scoped Real

namespace CoelestisTest.LandauLevelsClosureAssembly

open Coelestis.AdvancedQuantum QuantumMechanics.OneDimension Constants
open Hilbert6.Spectral.Unbounded (pmapSpectrum)

/-- Every Landau level is positive. -/
lemma landauLevel_pos {m e B : ℝ} (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) (n : ℕ) :
    0 < landauLevel m e B n := by
  unfold landauLevel cyclotronFrequency
  have hℏ : (0 : ℝ) < ℏ := ℏ.2
  positivity

/-- Witness: the integer-flux torus hypotheses hold together for `N = 1`. -/
example {e B : ℝ} (hCharge : 0 < e) (hField : 0 < B) :
    ∃ Lx Ly : ℝ, 0 < Lx ∧ 0 < Ly ∧ e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * (1 : ℕ) := by
  have hℏ : (0 : ℝ) < ℏ := ℏ.2
  refine ⟨2 * π * ℏ / (e * B), 1, by positivity, one_pos, ?_⟩
  rw [Nat.cast_one]
  field_simp

/-- Consistency: on every integer-flux torus there is a self-adjoint Landau Hamiltonian with the
same spectrum as the closed planar one. -/
example {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    ∃ H : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →ₗ.[ℂ]
        Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)),
      IsSelfAdjoint H ∧
        pmapSpectrum H = pmapSpectrum (landauSchwartzHamiltonian m e B).closure := by
  obtain ⟨-, -, H, hSA, -, -, -, hSpec, -⟩ :=
    landau_torus_selfAdjoint_hamiltonian hMass hCharge hField hLx hLy hFlux
  exact ⟨H, hSA, by rw [hSpec, landauSchwartzHamiltonian_closure_pmapSpectrum m e B hMass
    hCharge hField]⟩

/-- Known answer: the lowest level `ħω_c/2` is in the planar spectrum and `0` is not. -/
example {m e B : ℝ} (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) :
    (landauLevel m e B 0 : ℂ) ∈ pmapSpectrum (landauSchwartzHamiltonian m e B).closure ∧
      (0 : ℂ) ∉ pmapSpectrum (landauSchwartzHamiltonian m e B).closure := by
  rw [landauSchwartzHamiltonian_closure_pmapSpectrum m e B hMass hCharge hField]
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro ⟨n, hn⟩
  have h := landauLevel_pos hMass hCharge hField n
  have h0 : landauLevel m e B n = 0 := by
    exact_mod_cast (show ((landauLevel m e B n : ℝ) : ℂ) = 0 from hn)
  linarith

/-- Known answer: at `E = 0`, below the lowest Landau level, every tempered eigenfunctional of the
Landau-gauge operator vanishes. -/
example {m e B : ℝ} (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) (Q' : HarmonicOscillator)
    (T : SchwartzMap (ℝ × ℝ) ℂ →L[ℂ] ℂ)
    (hT : ∀ u v : SchwartzMap (ℝ × ℝ) ℂ,
      (∀ x y, magneticHamiltonian 0 m e B (fun x' y' => u (x', y')) x y = v (x, y)) →
        T v = 0 * T u) :
    T = 0 := by
  obtain ⟨S, -, -, hT0⟩ := landauGauge_temperedEigenfunction 0 m e B hMass hCharge hField Q'
  refine (hT0 T 0 hT).2 fun n hn => ?_
  have h := landauLevel_pos hMass hCharge hField n
  have h0 : landauLevel m e B n = 0 := by
    exact_mod_cast (show ((landauLevel m e B n : ℝ) : ℂ) = 0 from hn.symm)
  linarith

end CoelestisTest.LandauLevelsClosureAssembly
