import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-dimensional Dirac scattering in the Klein regime (QF-28)

Take units with ℏ = c = 1 and the two-component Dirac symbol
(p\sigma_x + m\sigma_z). The electrostatic potential is zero on the left
half-line and (V) on the right. Assume (0<m<E) and (V>E+m).
The on-shell problem uses an incident mode of unit amplitude, a reflected
mode and one transmitted mode chosen by positive current.

The dispersion relation supplies real nonzero momenta. For (E-V) < -m,
the positive-current transmitted channel has negative momentum.
Solving the two spinor matching equations yields the amplitudes, and
their Dirac fluxes give (R+T=1) and (T>0). The plane waves satisfy the stationary Dirac equation on each constant
potential region and their phases have unit norm.
Second quantization, vacuum pair creation and smooth potentials are
outside this setting.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

namespace KleinStep

/-- With the upper spinor component fixed to one, the lower component is
`s`. These are the two components of the Fourier-symbol eigenvector equation. -/
def OnShell (m e p s : ℝ) : Prop :=
  m + p * s = e ∧ p - m * s = e * s

/-- The Dirac current of the two spinor components in the sigma-x convention. -/
def current (upper lower : ℂ) : ℝ :=
  2 * (star upper * lower).re

/-- The plane-wave phase of real momentum `p` at position `x`. -/
noncomputable def phase (p x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (p : ℂ) * (x : ℂ))

/-- At the discontinuity the two phase factors are one. The first matching
equation equates upper components and the second equates lower components. -/
def Matches (a b : ℝ) (r t : ℂ) : Prop :=
  1 + r = t ∧ (a : ℂ) * (1 - r) = (b : ℂ) * t

end KleinStep

open KleinStep

/-- A supercritical step admits three on-shell channels with signed momenta
`p, -p, q`. The outgoing channel `q < 0` has positive current despite
having energy below `-m` relative to the right potential. -/
theorem klein_step_onShell_channels (m E V : ℝ)
    (hm : 0 < m) (hE : m < E) (hV : E + m < V) :
    ∃ p q a b : ℝ,
      0 < p ∧ q < 0 ∧ E - V < -m ∧ 0 < a ∧ 0 < b ∧
      OnShell m E p a ∧ OnShell m E (-p) (-a) ∧ OnShell m (E - V) q b := by
  sorry

/-- The upper and lower components of an on-shell wave solve the stationary
Dirac equation at energy `e` relative to the potential. The phase has unit norm. -/
theorem klein_step_stationary_mode (m e p s : ℝ) (h : OnShell m e p s)
    (A : ℂ) (x : ℝ) :
    ‖phase p x‖ = 1 ∧
    (m : ℂ) * (A * phase p x) -
        Complex.I * deriv (fun y => (s : ℂ) * (A * phase p y)) x =
      (e : ℂ) * (A * phase p x) ∧
    -Complex.I * deriv (fun y => A * phase p y) x -
        (m : ℂ) * ((s : ℂ) * (A * phase p x)) =
      (e : ℂ) * ((s : ℂ) * (A * phase p x)) := by
  sorry

/-- The spinor matching equations have a unique pair of amplitudes even
when complex amplitudes are allowed. Their boundary values are real. -/
theorem klein_step_matches_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (r t : ℂ) :
    Matches a b r t ↔
      r = (((a - b) / (a + b) : ℝ) : ℂ) ∧
      t = ((2 * a / (a + b) : ℝ) : ℂ) := by
  sorry

/-- Normalized outgoing fluxes for the matched spinors. Their exact
values are the reflection probability and positive transmission probability. -/
theorem klein_step_flux (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (r t : ℂ)
    (hMatch : Matches a b r t) :
    -current r (-(a : ℂ) * r) / current 1 (a : ℂ) =
        ((a - b) / (a + b)) ^ 2 ∧
    current t ((b : ℂ) * t) / current 1 (a : ℂ) =
        4 * a * b / (a + b) ^ 2 ∧
    -current r (-(a : ℂ) * r) / current 1 (a : ℂ) +
        current t ((b : ℂ) * t) / current 1 (a : ℂ) = 1 ∧
    0 < current t ((b : ℂ) * t) / current 1 (a : ℂ) := by
  sorry

end Coelestis.QuantumFieldTheory
