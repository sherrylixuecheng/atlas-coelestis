import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# PP-22 · Landau–Yang theorem: a massive spin-1 particle cannot decay into two photons (statement)

**Theory.** A massive particle of spin `J = 1` cannot decay into two real photons (Landau 1948;
Yang 1950). In the rest frame of the decaying particle the photons fly back to back with momenta
`k` and `-k`. The decay amplitude is linear in the spin-1 polarization vector `ε` and in the two
photon polarization vectors `ε₁, ε₂`, which are transverse (`k · ε₁ = k · ε₂ = 0`, real photons).
Rotation invariance, Bose symmetry of the two photons and transversality together force it to
vanish.

**Setting and conventions (tensor form).**
* Directions are real vectors `k : Fin 3 → ℝ` with `k ⬝ᵥ k = 1`; the first photon moves along
  `k`, the second along `-k`.
* Polarizations are complex vectors in `ℂ³`. The spin-1 particle at rest has the three
  polarizations of the vector representation of SO(3), which is the `J = 1` representation; every
  `ε ∈ ℂ³` is allowed.
* An amplitude `M : LyAmplitude` assigns to each direction `k` a complex trilinear form
  `M k ε ε₁ ε₂`. Physically the photon slots carry the outgoing polarizations `ε₁*, ε₂*`; since
  the rotations are real and `k` is real, conjugation commutes with everything below, so it is
  dropped.
* Rotation covariance (`LyRotationCovariant`): for every `R ∈ SO(3)`
  (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`), acting on `k` by `R *ᵥ k` and on complex vectors
  by the real matrix `R` (`lyRotate`),
  `M (R k) (R ε) (R ε₁) (R ε₂) = M k ε ε₁ ε₂`.
  This is the statement that the decay amplitude of a `J = 1` state into the two-photon state is a
  rotation-invariant scalar. Only proper rotations are used: no parity assumption is made, so
  both `J^P = 1⁻` and `1⁺` are covered.
* Bose symmetry (`LyBoseSymmetric`): exchanging the photons, `(k, ε₁) ↔ (-k, ε₂)`, gives
  `M (-k) ε ε₂ ε₁ = M k ε ε₁ ε₂`.
* Both hypotheses are required only for unit `k` and transverse photon polarizations, the only
  physically meaningful inputs.

**Results.**
* PP-22.1 (`landauYang_zAxis`): for `k = e_z`, invariance under the quarter turn about `z`
  (a rotation about the photon axis, i.e. helicity conservation), covariance under the half turn
  about `x` (which reverses the photon axis) and Bose symmetry already force
  `M e_z ε ε₁ ε₂ = 0` for all `ε` and all `ε₁, ε₂ ⊥ e_z`.
* PP-22.2 (`exists_rotation_to_ez`): every unit vector is carried to `e_z` by some proper
  rotation.
* PP-22.3 (`landauYang`): a rotation-covariant, Bose-symmetric amplitude vanishes for every unit
  `k`, every spin-1 polarization `ε` and all transverse `ε₁, ε₂ ⊥ k`.
* Supporting facts: the quarter turn and half turn lie in SO(3), and orthogonal matrices preserve
  transversality (`lyTransverse_rotate`).

**Not covered.** Higher odd spin `J ≥ 3` and Yang's parity selection rules for general `J`;
amplitudes that are not multilinear in the polarizations (here linearity is part of the setting);
off-shell or virtual photons (where transversality fails, see the tests), gluon final states with
colour, and the Lorentz-covariant form in a general frame (only the rest frame is used). The tests
show that the `J = 0` amplitudes `ε₁ · ε₂` and `k · (ε₁ × ε₂)` satisfy the corresponding
hypotheses and are nonzero, and that dropping Bose symmetry or transversality allows nonzero
`J = 1` amplitudes.

Catalogue propositions PP-22.1 to PP-22.3.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
-/

namespace Coelestis.ParticlePhysics

open Matrix

/-! ### Definitions -/

/-- Action of a real `3 × 3` matrix (a rotation) on a complex polarization vector. -/
def lyRotate (R : Matrix (Fin 3) (Fin 3) ℝ) (ε : Fin 3 → ℂ) : Fin 3 → ℂ :=
  R.map (Complex.ofRealHom : ℝ →+* ℂ) *ᵥ ε

/-- A complex polarization vector `ε` is transverse to the real direction `k`: `k · ε = 0`
(bilinear, no complex conjugation). -/
def LyTransverse (k : Fin 3 → ℝ) (ε : Fin 3 → ℂ) : Prop :=
  (fun i => (k i : ℂ)) ⬝ᵥ ε = 0

/-- A two-photon decay amplitude of a spin-1 particle at rest: for each direction `k` of the
first photon (the second photon moves along `-k`), a complex trilinear form
`M k ε ε₁ ε₂` in the spin-1 polarization `ε ∈ ℂ³` and the photon polarizations `ε₁, ε₂ ∈ ℂ³`. -/
abbrev LyAmplitude : Type :=
  (Fin 3 → ℝ) → (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ

/-- Rotation covariance: rotating the photon direction and all three polarization vectors by the
same proper rotation leaves the amplitude unchanged, for unit `k` and transverse photon
polarizations. -/
def LyRotationCovariant (M : LyAmplitude) : Prop :=
  ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ k : Fin 3 → ℝ, k ⬝ᵥ k = 1 →
    ∀ ε ε₁ ε₂ : Fin 3 → ℂ, LyTransverse k ε₁ → LyTransverse k ε₂ →
      M (R *ᵥ k) (lyRotate R ε) (lyRotate R ε₁) (lyRotate R ε₂) = M k ε ε₁ ε₂

/-- Bose symmetry: exchanging the two photons, `(k, ε₁) ↔ (-k, ε₂)`, leaves the amplitude
unchanged, for unit `k` and transverse photon polarizations. -/
def LyBoseSymmetric (M : LyAmplitude) : Prop :=
  ∀ k : Fin 3 → ℝ, k ⬝ᵥ k = 1 →
    ∀ ε ε₁ ε₂ : Fin 3 → ℂ, LyTransverse k ε₁ → LyTransverse k ε₂ →
      M (-k) ε ε₂ ε₁ = M k ε ε₁ ε₂

/-- The unit vector along `z`. -/
def lyEz : Fin 3 → ℝ := ![0, 0, 1]

/-- The rotation by `π/2` about the `z` axis: `e_x ↦ e_y`, `e_y ↦ -e_x`, `e_z ↦ e_z`. -/
def lyQuarterTurnZ : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- The rotation by `π` about the `x` axis: `e_x ↦ e_x`, `e_y ↦ -e_y`, `e_z ↦ -e_z`. -/
def lyHalfTurnX : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

/-! ### Statements -/

theorem lyQuarterTurnZ_mem : lyQuarterTurnZ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  sorry

theorem lyHalfTurnX_mem : lyHalfTurnX ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  sorry

/-- Proper and improper orthogonal real matrices preserve transversality. -/
theorem lyTransverse_rotate {R : Matrix (Fin 3) (Fin 3) ℝ} (hOrth : Rᵀ * R = 1)
    (k : Fin 3 → ℝ) (ε : Fin 3 → ℂ) :
    LyTransverse (R *ᵥ k) (lyRotate R ε) ↔ LyTransverse k ε := by
  sorry

/-- **PP-22.1.** For photons along `±e_z`, invariance under the quarter turn about `z`, covariance
under the half turn about `x` (which reverses `e_z`) and Bose symmetry force the amplitude to
vanish on transverse photon polarizations. -/
theorem landauYang_zAxis (M : LyAmplitude)
    (hTurn : ∀ ε ε₁ ε₂ : Fin 3 → ℂ, LyTransverse lyEz ε₁ → LyTransverse lyEz ε₂ →
      M lyEz (lyRotate lyQuarterTurnZ ε) (lyRotate lyQuarterTurnZ ε₁)
        (lyRotate lyQuarterTurnZ ε₂) = M lyEz ε ε₁ ε₂)
    (hFlip : ∀ ε ε₁ ε₂ : Fin 3 → ℂ, LyTransverse lyEz ε₁ → LyTransverse lyEz ε₂ →
      M (-lyEz) (lyRotate lyHalfTurnX ε) (lyRotate lyHalfTurnX ε₁)
        (lyRotate lyHalfTurnX ε₂) = M lyEz ε ε₁ ε₂)
    (hBose : ∀ ε ε₁ ε₂ : Fin 3 → ℂ, LyTransverse lyEz ε₁ → LyTransverse lyEz ε₂ →
      M (-lyEz) ε ε₂ ε₁ = M lyEz ε ε₁ ε₂)
    (ε ε₁ ε₂ : Fin 3 → ℂ) (hTrans₁ : LyTransverse lyEz ε₁) (hTrans₂ : LyTransverse lyEz ε₂) :
    M lyEz ε ε₁ ε₂ = 0 := by
  sorry

/-- **PP-22.2.** For every unit vector `k ∈ ℝ³` there is a proper rotation sending `k` to `e_z`. -/
theorem exists_rotation_to_ez (k : Fin 3 → ℝ) (hUnit : k ⬝ᵥ k = 1) :
    ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, R *ᵥ k = lyEz := by
  sorry

/-- **PP-22.3 (Landau–Yang).** A rotation-covariant, Bose-symmetric two-photon amplitude of a
spin-1 particle at rest vanishes for every unit photon direction `k`, every spin-1 polarization
`ε` and all transverse photon polarizations `ε₁, ε₂ ⊥ k`. -/
theorem landauYang (M : LyAmplitude) (hCov : LyRotationCovariant M)
    (hBose : LyBoseSymmetric M) (k : Fin 3 → ℝ) (hUnit : k ⬝ᵥ k = 1)
    (ε ε₁ ε₂ : Fin 3 → ℂ) (hTrans₁ : LyTransverse k ε₁) (hTrans₂ : LyTransverse k ε₂) :
    M k ε ε₁ ε₂ = 0 := by
  sorry

/-- Proof auxiliary · A quarter turn about the third axis fixes its axis vector. -/
theorem lyQuarterTurnZ_ez : lyQuarterTurnZ *ᵥ lyEz = lyEz := by
  sorry

/-- Proof auxiliary · Transversality to the third axis is equivalent to vanishing third component. -/
theorem lyTransverse_ez_iff (ε : Fin 3 → ℂ) : LyTransverse lyEz ε ↔ ε 2 = 0 := by
  sorry

theorem lyHalfTurnX_ez : lyHalfTurnX *ᵥ lyEz = -lyEz := by
  sorry

theorem lyEz_unit : lyEz ⬝ᵥ lyEz = 1 := by
  sorry

end Coelestis.ParticlePhysics
