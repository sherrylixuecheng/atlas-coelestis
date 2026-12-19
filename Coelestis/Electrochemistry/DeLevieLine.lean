import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# EC-28 · Complex de Levie impedance of a closed pore

The constant-coefficient pore model has series resistance `R`,
shunt admittance per length `Y`, and propagation constant `q` with
`q²=R Y`. For a pore of length `L` closed at its far end, the explicit
complex voltage and current profiles solve the transmission-line equations.
Their input ratio is `(R/q) coth(q L)` whenever the profile carries nonzero
input current. Taking `Y=i ω c` yields the capacitive de Levie form, and
the theorem uses any nonzero square root `q` away from poles.
-/
namespace Coelestis.Electrochemistry

open Complex

/-- Voltage for a closed transmission line with far-end amplitude `A`. -/
noncomputable def deLevieVoltage (A q L x : ℂ) : ℂ :=
  A * cosh (q * (L - x))

/-- Current for the same solution, directed into the pore. -/
noncomputable def deLevieCurrent (A q R L x : ℂ) : ℂ :=
  (A * q / R) * sinh (q * (L - x))

/-- Closed-end profiles satisfy both transmission equations and give the
complex input impedance. Real axial coordinates are included as complex
inputs; the profiles have analytic derivatives. -/
theorem deLevie_closed_end_impedance {A q R Y L : ℂ}
    (hA : A ≠ 0) (hq : q ≠ 0) (hR : R ≠ 0) (hqSq : q ^ 2 = R * Y)
    (hs : sinh (q * L) ≠ 0) :
    (∀ x, HasDerivAt (deLevieVoltage A q L) (-R * deLevieCurrent A q R L x) x ∧
      HasDerivAt (deLevieCurrent A q R L) (-Y * deLevieVoltage A q L x) x) ∧
    deLevieCurrent A q R L L = 0 ∧ deLevieCurrent A q R L 0 ≠ 0 ∧
    deLevieVoltage A q L 0 / deLevieCurrent A q R L 0 =
      (R / q) * (cosh (q * L) / sinh (q * L)) := by
  refine ⟨?_, by simp [deLevieCurrent], ?_, ?_⟩
  · intro x
    have hd : HasDerivAt (fun t : ℂ => q * (L - t)) (-q) x := by
      simpa using ((hasDerivAt_id' x).const_sub L).const_mul q
    constructor
    · convert hd.ccosh.const_mul A using 1
      · funext t
        rfl
      · unfold deLevieCurrent
        field_simp
    · convert hd.csinh.const_mul (A * q / R) using 1
      · funext t
        rfl
      · unfold deLevieVoltage
        have hCoeff : (A * q / R) * (-q) = -Y * A := by
          calc
            _ = -(A * q ^ 2 / R) := by ring
            _ = _ := by
              rw [hqSq]
              field_simp
        calc
          _ = (-Y * A) * cosh (q * (L - x)) := by ring
          _ = _ := by rw [← hCoeff]; ring
  · simp only [deLevieCurrent, sub_zero]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hA hq) hR) hs
  · simp only [deLevieCurrent, deLevieVoltage, sub_zero]
    field_simp

end Coelestis.Electrochemistry
