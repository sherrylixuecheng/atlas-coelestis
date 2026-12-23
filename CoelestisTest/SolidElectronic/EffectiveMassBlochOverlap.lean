import Coelestis.SolidElectronic.EffectiveMassBlochOverlap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open scoped InnerProductSpace

/-- A constant unit Bloch frame has exactly zero overlap error. -/
example (p q : ℝ) : ‖1 - ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ‖ ≤ 0 := by
  have h := norm_one_sub_blochOverlap_le (fun _ => (1 : ℂ))
    (fun _ => norm_one) (L := 0)
    (LipschitzWith.of_dist_le_mul (fun _ _ => by simp)) p q
  simpa using h

/-- A dispersing unit Bloch frame `u(p) = e^{ip}` on the fibre `ℂ`. -/
private noncomputable def phase (p : ℝ) : ℂ := Complex.exp (Complex.I * p)

private theorem norm_phase (p : ℝ) : ‖phase p‖ = 1 := by
  rw [phase, mul_comm]; exact Complex.norm_exp_ofReal_mul_I p

private theorem phase_lip : LipschitzWith 1 phase := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [dist_eq_norm, NNReal.coe_one, one_mul, Real.dist_eq]
  have h : phase p - phase q = phase q * (Complex.exp (Complex.I * ((p - q : ℝ) : ℂ)) - 1) := by
    rw [phase, phase, mul_sub, mul_one, ← Complex.exp_add]; push_cast; ring_nf
  rw [h, norm_mul, norm_phase, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := p - q)

private theorem inner_phase (a b : ℝ) :
    ⟪phase a, phase b⟫_ℂ = Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) := by
  rw [RCLike.inner_apply, phase, phase, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem conj_expI_mul :
    (starRingEnd ℂ) (Complex.exp Complex.I) * Complex.exp Complex.I = 1 := by
  rw [Complex.conj_mul']
  have h : ‖Complex.exp Complex.I‖ = 1 := by simpa using Complex.norm_exp_ofReal_mul_I 1
  rw [h]
  simp

private theorem expI_mul_conj :
    Complex.exp Complex.I * (starRingEnd ℂ) (Complex.exp Complex.I) = 1 := by
  rw [mul_comm]; exact conj_expI_mul

/-- BS-51.1 with a dispersing frame: `|1 − ⟪u(0), u(1)⟫| ≤ 1` for `u(p) = e^{ip}`, Lipschitz
constant `1`. -/
example : ‖1 - ⟪phase 0, phase 1⟫_ℂ‖ ≤ 1 := by
  simpa using norm_one_sub_blochOverlap_le phase norm_phase phase_lip 0 1

/-- BS-51.2 instantiated with a dispersing frame and an off-diagonal potential. Two momenta
`p = (0, 1)`, frame `u(p) = e^{ip}`, flat band `ε = 0`, constant potential `V ≡ 1`. The overlap
matrix is `[[1, e^{i}], [e^{-i}, 1]]`, whose eigenvector `f = (e^{i}, 1)` has energy `2`. The
quadratic envelope (here `0`) is exact (`R = 0`), so the bound is the overlap term `|p₀ − p₁| ‖f₁‖ = 1`,
while the left side `|1 − e^{i}|` is non-zero. -/
example := norm_effectiveMassBloch_residual_le (K := Fin 2) ![0, 1] (fun _ => 0) (fun _ => 1)
  ![phase 1, 1] phase norm_phase phase_lip 0 0 2 (fun _ => 0)
  (fun k => by
    fin_cases k <;>
      simp [envelopeAction, Fin.sum_univ_two, phase, conj_expI_mul, expI_mul_conj] <;> ring)
  (fun k => by simp [envelopeDispersion]) 0

end Coelestis.SolidElectronic
