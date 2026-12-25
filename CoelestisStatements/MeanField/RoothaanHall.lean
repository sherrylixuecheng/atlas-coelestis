import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# MF-03 · Finite-basis Roothaan–Hall equations

The columns of `C` give the occupied spatial orbitals of a closed shell in a finite
complex atomic-orbital basis. The overlap `S` is positive definite and `Cᴴ S C = 1`.
The Hermitian AO Fock matrix `F` is supplied at this density. The energy hypothesis is
the usual closed-shell differential `dE(C)[D] = 4 Re Tr(Dᴴ F C)` for every AO coefficient
direction `D`. MF-03.3–MF-03.5 below derive it for the closed-shell energy computed
from AO one- and two-electron integrals.

Stationarity means that this differential vanishes on the linearized orthonormality
constraint. Projecting the Euler residual onto the tangent space gives a unique
Hermitian occupied-space multiplier. The spectral theorem then gives a unitary
change of occupied orbitals to real diagonal orbital energies, preserving the AO
density and overlap normalization. The statements do not address SCF convergence,
a minimum, or virtual-orbital energies.
-/

namespace Coelestis.MeanField

open Matrix
open scoped ComplexOrder

variable {ao occ : Type*} [Fintype ao] [Fintype occ] [DecidableEq occ]

/-- First-order stationarity on the constraint `Cᴴ S C = 1`. -/
def roothaanHallStationary (E : Matrix ao occ ℂ → ℝ)
    (S : Matrix ao ao ℂ) (C : Matrix ao occ ℂ) : Prop :=
  ∀ D : Matrix ao occ ℂ, Cᴴ * S * D + Dᴴ * S * C = 0 →
    HasDerivAt (fun t : ℝ => E (C + t • D)) 0 0

/-- **MF-03.1.** Constrained stationarity is equivalent to the occupied Euler equation
with the Hermitian multiplier `Cᴴ F C`. -/
theorem roothaanHall_multipliers (E : Matrix ao occ ℂ → ℝ) (S F : Matrix ao ao ℂ)
    (C : Matrix ao occ ℂ) (hOverlap : S.PosDef) (hFock : F.IsHermitian)
    (hNormalize : Cᴴ * S * C = 1)
    (hDifferential : ∀ D : Matrix ao occ ℂ,
      HasDerivAt (fun t : ℝ => E (C + t • D)) (4 * ((Dᴴ * F * C).trace).re) 0) :
    (Cᴴ * F * C).IsHermitian ∧
      (roothaanHallStationary E S C ↔ F * C = S * C * (Cᴴ * F * C)) := by
  sorry

/-- **MF-03.2.** Constrained stationarity is equivalent to the generalized eigenproblem
after an occupied unitary rotation preserving the overlap normalization and AO density. -/
theorem roothaanHall_canonical (E : Matrix ao occ ℂ → ℝ) (S F : Matrix ao ao ℂ)
    (C : Matrix ao occ ℂ) (hOverlap : S.PosDef) (hFock : F.IsHermitian)
    (hNormalize : Cᴴ * S * C = 1)
    (hDifferential : ∀ D : Matrix ao occ ℂ,
      HasDerivAt (fun t : ℝ => E (C + t • D)) (4 * ((Dᴴ * F * C).trace).re) 0) :
    roothaanHallStationary E S C ↔
      ∃ (U : Matrix.unitaryGroup occ ℂ) (ε : occ → ℝ),
        let C' := C * (U : Matrix occ occ ℂ)
        C'ᴴ * S * C' = 1 ∧ C' * C'ᴴ = C * Cᴴ ∧
          F * C' = S * C' * Matrix.diagonal (fun i => (ε i : ℂ)) := by
  sorry

/-! ## MF-03.3–MF-03.5 · The closed-shell energy from AO integrals

Added by Claude Opus 5.5 medium (2026-12-25). The AO two-electron integrals are
`eri p q r s = (pq|rs)` with the pair symmetry `(pq|rs) = (rs|pq)` and the Hermitian
symmetry `conj (pq|rs) = (qp|sr)`. The closed-shell two-electron matrix is
`G(P)_pq = Σ_rs P_rs (2 (pq|sr) − (pr|sq))`, the Fock matrix is `F(P) = h + G(P)` and the
energy is `E(P) = Re Tr((h + F(P)) P)` at the AO density `P = C Cᴴ` (spin-summed density
`2 C Cᴴ`; the conventional factor is absorbed into the coefficients). Pair symmetry makes
`Tr(G(X) Y)` symmetric, so the first variation along `C + tD` is `2 Re Tr(F dP)` with
`dP = D Cᴴ + C Dᴴ`, which equals `4 Re Tr(Dᴴ F C)`. This derives the differential that
MF-03.1 and MF-03.2 assume, and the Roothaan–Hall equations follow self-consistently. -/

/-- Closed-shell two-electron matrix `G(P)_pq = Σ_rs P_rs (2 (pq|sr) − (pr|sq))`. -/
noncomputable def closedShellTwoElectron (eri : ao → ao → ao → ao → ℂ) (P : Matrix ao ao ℂ) :
    Matrix ao ao ℂ :=
  Matrix.of fun p q => ∑ r, ∑ s, P r s * (2 * eri p q s r - eri p r s q)

/-- Closed-shell AO Fock matrix `F(P) = h + G(P)`. -/
noncomputable def closedShellFock (h : Matrix ao ao ℂ) (eri : ao → ao → ao → ao → ℂ)
    (P : Matrix ao ao ℂ) : Matrix ao ao ℂ :=
  h + closedShellTwoElectron eri P

/-- Closed-shell energy `E(P) = Re Tr((h + F(P)) P)`. -/
noncomputable def closedShellEnergy (h : Matrix ao ao ℂ) (eri : ao → ao → ao → ao → ℂ)
    (P : Matrix ao ao ℂ) : ℝ :=
  (((h + closedShellFock h eri P) * P).trace).re

/-- **MF-03.3.** The first variation of the closed-shell energy along `C + tD` is
`4 Re Tr(Dᴴ F(C Cᴴ) C)`. -/
theorem closedShellEnergy_hasDerivAt (h : Matrix ao ao ℂ) (eri : ao → ao → ao → ao → ℂ)
    (hOneBody : h.IsHermitian) (hPair : ∀ p q r s, eri p q r s = eri r s p q)
    (hConj : ∀ p q r s, star (eri p q r s) = eri q p s r) (C D : Matrix ao occ ℂ) :
    HasDerivAt (fun t : ℝ => closedShellEnergy h eri ((C + t • D) * (C + t • D)ᴴ))
      (4 * ((Dᴴ * closedShellFock h eri (C * Cᴴ) * C).trace).re) 0 := by
  sorry

/-- **MF-03.4.** Closed-shell Roothaan–Hall equations with Hermitian multipliers, for the
energy and Fock matrix computed from the AO integrals. -/
theorem roothaanHall_closedShell_multipliers (S h : Matrix ao ao ℂ)
    (eri : ao → ao → ao → ao → ℂ) (C : Matrix ao occ ℂ) (hOverlap : S.PosDef)
    (hOneBody : h.IsHermitian) (hPair : ∀ p q r s, eri p q r s = eri r s p q)
    (hConj : ∀ p q r s, star (eri p q r s) = eri q p s r) (hNormalize : Cᴴ * S * C = 1) :
    (closedShellFock h eri (C * Cᴴ)).IsHermitian ∧
      (Cᴴ * closedShellFock h eri (C * Cᴴ) * C).IsHermitian ∧
      (roothaanHallStationary (fun C' => closedShellEnergy h eri (C' * C'ᴴ)) S C ↔
        closedShellFock h eri (C * Cᴴ) * C =
          S * C * (Cᴴ * closedShellFock h eri (C * Cᴴ) * C)) := by
  sorry

/-- **MF-03.5.** Self-consistent closed-shell Roothaan–Hall equations: constrained
stationarity of the energy computed from the AO integrals holds iff an occupied unitary
rotation gives orbitals with `F(C'C'ᴴ) C' = S C' ε`. -/
theorem roothaanHall_closedShell_canonical (S h : Matrix ao ao ℂ)
    (eri : ao → ao → ao → ao → ℂ) (C : Matrix ao occ ℂ) (hOverlap : S.PosDef)
    (hOneBody : h.IsHermitian) (hPair : ∀ p q r s, eri p q r s = eri r s p q)
    (hConj : ∀ p q r s, star (eri p q r s) = eri q p s r) (hNormalize : Cᴴ * S * C = 1) :
    roothaanHallStationary (fun C' => closedShellEnergy h eri (C' * C'ᴴ)) S C ↔
      ∃ (U : Matrix.unitaryGroup occ ℂ) (ε : occ → ℝ),
        let C' := C * (U : Matrix occ occ ℂ)
        C'ᴴ * S * C' = 1 ∧ C' * C'ᴴ = C * Cᴴ ∧
          closedShellFock h eri (C' * C'ᴴ) * C' =
            S * C' * Matrix.diagonal (fun i => (ε i : ℂ)) := by
  sorry

end Coelestis.MeanField
