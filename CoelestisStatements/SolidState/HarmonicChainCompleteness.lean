import CoelestisStatements.SolidState.HarmonicChain
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Matrix.Spectrum

/-!
# SS-29 · Bloch bases of finite periodic harmonic chains

Cells form `ZMod N` for `N > 0`. The nearest-neighbour dynamical operator is `-F/M`,
the negative of the restoring acceleration, with one or two displacements per cell.
The discrete Fourier transform carries these operators to the dispersion blocks of SS-30.
A cyclic translation acts after transformation by the corresponding unit-circle character.

The inverse transform gives the monatomic basis. For the diatomic basis, multiplication
by the positive square roots of the two masses conjugates each block to a Hermitian matrix.
The spectral theorem gives two independent vectors at each wave vector, including repeated
eigenvalues. Fourier inversion transports the block bases back to the displacements.

The phase is per cell (unit spacing), and displacements are complex amplitudes. The
physical interpretation uses positive masses. The block identities are algebraic and also
hold for totalized division at zero mass. This theory concerns finite periodic harmonic chains.
-/

namespace Coelestis.SolidState

open Matrix AddChar

variable {N : ℕ} [NeZero N]

/-- Phase per cell at the wave vector indexed by the residue `k`. -/
noncomputable def periodicChainPhase (k : ZMod N) : ℝ := 2 * Real.pi * k.val / N

theorem periodicChainCharacter_eq_blochWave (k : ZMod N) (n : ℤ) :
    ZMod.stdAddChar ((n : ZMod N) * k) = chainBlochWave (periodicChainPhase k) n := by
  sorry

/-- Minus the monatomic force divided by the mass, with neighbours taken modulo `N`. -/
noncomputable def monatomicPeriodicDyn (C M : ℝ) (u : ZMod N → ℂ) (n : ZMod N) : ℂ :=
  (C : ℂ) / M * (2 * u n - u (n + 1) - u (n - 1))

/-- Minus each diatomic force divided by its own mass, with neighbours taken modulo `N`. -/
noncomputable def diatomicPeriodicDyn (C M₁ M₂ : ℝ) (u : ZMod N → Fin 2 → ℂ)
    (n : ZMod N) : Fin 2 → ℂ :=
  ![(C : ℂ) / M₁ * (2 * u n 0 - u n 1 - u (n - 1) 1),
    (C : ℂ) / M₂ * (2 * u n 1 - u (n + 1) 0 - u n 0)]

theorem monatomic_periodic_fourier (C M : ℝ) (u : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (monatomicPeriodicDyn C M u) k =
      (monatomicOmegaSq C M (periodicChainPhase k) 1 : ℂ) * ZMod.dft u k := by
  sorry

theorem diatomic_periodic_fourier (C M₁ M₂ : ℝ) (u : ZMod N → Fin 2 → ℂ) (k : ZMod N) :
    ZMod.dft (diatomicPeriodicDyn C M₁ M₂ u) k =
      diatomicDynMatrix C M₁ M₂ (periodicChainPhase k) *ᵥ ZMod.dft u k := by
  sorry

theorem monatomic_periodic_bloch_basis (C M : ℝ) :
    ∃ b : Module.Basis (ZMod N) ℂ (ZMod N → ℂ),
      (∀ k, ZMod.dft (b k) = Pi.single k 1) ∧
      ∀ k, monatomicPeriodicDyn C M (b k) =
        (monatomicOmegaSq C M (periodicChainPhase k) 1 : ℂ) • b k := by
  sorry

theorem diatomic_periodic_bloch_basis (C M₁ M₂ : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂) :
    ∃ (b : Module.Basis (Σ _ : ZMod N, Fin 2) ℂ (ZMod N → Fin 2 → ℂ))
      (lam : (Σ _ : ZMod N, Fin 2) → ℂ),
      (∀ p, ∃ amplitude : Fin 2 → ℂ, ZMod.dft (b p) = Pi.single p.1 amplitude) ∧
      (∀ p, diatomicPeriodicDyn C M₁ M₂ (b p) = lam p • b p) ∧
      ∀ p, lam p = (acousticOmegaSq C M₁ M₂ (periodicChainPhase p.1) : ℂ) ∨
        lam p = (opticalOmegaSq C M₁ M₂ (periodicChainPhase p.1) : ℂ) := by
  sorry

end Coelestis.SolidState
