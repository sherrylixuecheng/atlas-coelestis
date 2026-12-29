import CoelestisStatements.Response.ClosedShellTDHFDrivenObservableResponse
import CoelestisStatements.Response.ClosedShellTDHFWorkBalance

/-!
# RS-09 · Quadratic energy absorption from a cyclic TDHF pulse

The actual finite closed-shell projector is driven by a varying one-body
matrix that returns to its stationary value at the end of the pulse.
With real symmetric ERIs and strict Casida stability, the electronic
energy change is quadratic in weak coupling, with a cubic remainder.
The coefficient is a nonnegative sum of squared resonant pulse
quadratures weighted by the closed-shell Casida strengths. This is a
finite-basis result for the electronic work along the actual solution.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set Coelestis.MeanField
open scoped Matrix MatrixOrder Matrix.Norms.Operator

namespace Coelestis.Response

variable {m o v : Type*}
variable [Fintype m]
variable [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Quadratic electronic absorption coefficient of a finite Casida pulse. -/
noncomputable def rpaPulseAbsorption (ν d : m → ℝ) (a : ℝ → ℝ) (T : ℝ) : ℝ :=
  2 * ∑ i, (d i) ^ 2 *
    ((∫ t in (0 : ℝ)..T, Real.cos (ν i * t) * a t) ^ 2 +
      (∫ t in (0 : ℝ)..T, Real.sin (ν i * t) * a t) ^ 2)

/-- A cyclic pulse deposits the Casida quadratic energy in the actual
global nonlinear closed-shell projector, up to a two-sided cubic error
in the coupling. -/
theorem closedShellTDHF_driven_pulse_absorption
    (h0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (e : o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (a da : ℝ → ℝ) (T : ℝ)
    (h0Herm : h0.IsHermitian) (hERI : IsRealERI g) (hV : V.IsSymm)
    (hDeriv : ∀ t, HasDerivAt a (da t) t) (hda : Continuous da)
    (hT : 0 ≤ T) (ha0 : a 0 = 0) (haT : a T = 0)
    (hCanon : closedShellFock h0 (fun p q r s => (g p q r s : ℂ))
      (fromBlocks (1 : Matrix o o ℂ) 0 0 0) = diagonal (fun i => (e i : ℂ)))
    (hS : (closedShellTDHFBlockA e g - closedShellTDHFBlockB g).PosDef)
    (hP : (closedShellTDHFBlockA e g + closedShellTDHFBlockB g).PosDef) :
    let P := (fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    let h (η t : ℝ) := h0 + η • closedShellTDHFEnvelopePerturbation V a t
    let G := fun p q r s => (g p q r s : ℂ)
    let J := CFC.sqrt (closedShellTDHFBlockA e g - closedShellTDHFBlockB g)
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix (v × o) (v × o) ℝ := hC.eigenvectorUnitary
    let ν i := Real.sqrt (hC.eigenvalues i)
    let d := Uᵀ *ᵥ (J *ᵥ voBlock V)
    let L := rpaPulseAbsorption ν d a T
    ∃ D : ℝ → ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
      (∀ η : ℝ, D η 0 = P ∧
        (∀ t, HasDerivAt (D η) (closedShellTDHFField (h η t) g (D η t)) t ∧
          (D η t).IsHermitian ∧ D η t * D η t = D η t) ∧
        (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ, D' 0 = P →
          (∀ t, HasDerivAt D' (closedShellTDHFField (h η t) g (D' t)) t) → D' = D η)) ∧
      0 ≤ L ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, |η| ≤ 1 →
        |closedShellEnergy h0 G (D η T) - closedShellEnergy h0 G P - η ^ 2 * L| ≤
          C * |η| ^ 3 := by
  sorry

end Coelestis.Response
