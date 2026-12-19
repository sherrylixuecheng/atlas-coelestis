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
  have onShell {e p : ℝ} (hd : p ^ 2 = e ^ 2 - m ^ 2) (hn : e + m ≠ 0) :
      OnShell m e p (p / (e + m)) := by
    unfold OnShell
    constructor
    · field_simp
      nlinarith
    · field_simp
      ring
  have hLeft : 0 < E ^ 2 - m ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hE) (show 0 < E + m by linarith)]
  have hRight : 0 < (E - V) ^ 2 - m ^ 2 := by
    nlinarith [mul_pos (show 0 < V - E - m by linarith)
      (show 0 < V - E + m by linarith)]
  let p := Real.sqrt (E ^ 2 - m ^ 2)
  let q := -Real.sqrt ((E - V) ^ 2 - m ^ 2)
  have hp : 0 < p := Real.sqrt_pos.2 hLeft
  have hq : q < 0 := neg_neg_of_pos (Real.sqrt_pos.2 hRight)
  have hpSq : p ^ 2 = E ^ 2 - m ^ 2 := Real.sq_sqrt hLeft.le
  have hqSq : q ^ 2 = (E - V) ^ 2 - m ^ 2 := by
    simpa [q] using Real.sq_sqrt hRight.le
  have hLeftDen : 0 < E + m := by linarith
  have hRightDen : E - V + m < 0 := by linarith
  refine ⟨p, q, p / (E + m), q / (E - V + m), hp, hq, by linarith,
    div_pos hp hLeftDen, div_pos_of_neg_of_neg hq hRightDen,
    onShell hpSq hLeftDen.ne', ?_, onShell hqSq hRightDen.ne⟩
  simpa [neg_div] using
    (onShell (p := -p) (by simpa using hpSq) hLeftDen.ne')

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
  have hLinear : HasDerivAt (fun y : ℝ => Complex.I * (p : ℂ) * (y : ℂ))
      (Complex.I * (p : ℂ)) x := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (p : ℂ))
  have hPhase : HasDerivAt (phase p) (phase p x * (Complex.I * (p : ℂ))) x := by
    have hComp := (Complex.hasDerivAt_exp (Complex.I * (p : ℂ) * (x : ℂ))).scomp
      x (h := fun y : ℝ => Complex.I * (p : ℂ) * (y : ℂ)) hLinear
    unfold phase
    simpa only [Function.comp_def, smul_eq_mul,
      mul_comm (Complex.I * (p : ℂ))] using hComp
  have hUpper := (hPhase.const_mul A).deriv
  have hLower := ((hPhase.const_mul A).const_mul (s : ℂ)).deriv
  have h₁ : (m : ℂ) + (p : ℂ) * (s : ℂ) = (e : ℂ) := by exact_mod_cast h.1
  have h₂ : (p : ℂ) - (m : ℂ) * (s : ℂ) = (e : ℂ) * (s : ℂ) := by
    exact_mod_cast h.2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [phase, mul_assoc, ← Complex.ofReal_mul] using
      Complex.norm_exp_I_mul_ofReal (p * x)
  · rw [hLower]
    linear_combination (A * phase p x) * h₁ -
      ((s : ℂ) * A * phase p x * (p : ℂ)) * Complex.I_sq
  · rw [hUpper]
    linear_combination (A * phase p x) * h₂ -
      (A * phase p x * (p : ℂ)) * Complex.I_sq

/-- The spinor matching equations have a unique pair of amplitudes even
when complex amplitudes are allowed. Their boundary values are real. -/
theorem klein_step_matches_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (r t : ℂ) :
    Matches a b r t ↔
      r = (((a - b) / (a + b) : ℝ) : ℂ) ∧
      t = ((2 * a / (a + b) : ℝ) : ℂ) := by
  have hRealDen : a + b ≠ 0 := (add_pos ha hb).ne'
  have hDen : (a : ℂ) + b ≠ 0 := by exact_mod_cast hRealDen
  push_cast
  unfold Matches
  constructor
  · rintro ⟨hUpper, hLower⟩
    have hr : r = ((a : ℂ) - b) / ((a : ℂ) + b) := by
      apply (eq_div_iff hDen).2
      linear_combination -hLower + (b : ℂ) * hUpper
    refine ⟨hr, ?_⟩
    rw [← hUpper, hr]
    field_simp
    ring
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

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
  obtain ⟨rfl, rfl⟩ := (klein_step_matches_iff a b ha hb r t).1 hMatch
  have hDen : a + b ≠ 0 := (add_pos ha hb).ne'
  have j (x y : ℝ) : current (x : ℂ) (y : ℂ) = 2 * (x * y) := by
    simp [current, ← Complex.ofReal_mul]
  have hIncident : current 1 (a : ℂ) = 2 * a := by
    simpa using j 1 a
  simp only [hIncident, ← Complex.ofReal_neg, ← Complex.ofReal_mul, j]
  have hReflection :
      -(2 * (((a - b) / (a + b)) * (-a * ((a - b) / (a + b))))) / (2 * a) =
        ((a - b) / (a + b)) ^ 2 := by
    field_simp
  have hTransmission :
      (2 * ((2 * a / (a + b)) * (b * (2 * a / (a + b))))) / (2 * a) =
        4 * a * b / (a + b) ^ 2 := by
    field_simp
    ring
  rw [hReflection, hTransmission]
  refine ⟨rfl, rfl, ?_, by positivity⟩
  field_simp
  ring

end Coelestis.QuantumFieldTheory
