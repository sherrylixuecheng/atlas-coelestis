import Coelestis.Response.GaugeOrigin

/-!
# Tests for RS-11 · Gauge-origin dependence and gauge-including atomic orbitals

1. **Known answers for the definitions**: for `B = ẑ` and origin `0`, `A(r) = ½ (−y, x, 0)`;
   moving the origin to `x̂` gives `χ(r) = −y/2` and `A_{x̂}(r) = ½ (−y, x − 1, 0)`; in atomic units
   (`ħ = 1`, `q = −1`) `giao` is London's `exp(−(i/2) (B × (R − O)) · r) φ(r)`.
2. **The hypotheses can hold together** (non-vacuity): a Gaussian is `C²` and RS-11.7 applies to
   it with `B = ẑ`; the eigenvalue hypothesis of RS-11.8 holds for `B = 0`, `V = 0`, the constant
   wavefunction and `E = 0` (an eigenfunction for `B ≠ 0` is not constructed); RS-11.14 applies to
   one GIAO with a Dirac measure, whose overlap is `1`.
3. **Toy illustration** of why a fixed finite basis gives origin-dependent results.
-/

namespace Coelestis.Response.GaugeOriginTest

open Coelestis.Response Space Matrix MeasureTheory ComplexConjugate

/-- The unit vector `ẑ`. -/
private noncomputable def zhat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

/-- Known answer: for `B = ẑ` and gauge origin `0`, `A(r) = ½ (−y, x, 0)`. -/
example (r : Space) :
    uniformFieldPotential zhat 0 r = WithLp.toLp 2 ![-(1/2) * r 1, (1/2) * r 0, 0] := by
  ext i
  fin_cases i <;> simp [uniformFieldPotential, zhat, cross_apply]

/-- Known answer: moving the origin from `0` to `x̂ = (1,0,0)` with `B = ẑ` gives
`χ(r) = −y/2`; indeed `A_{x̂}(r) = ½ (−y, x − 1, 0) = A_0(r) + (0, −½, 0)`. -/
example (r : Space) : originShiftGauge zhat 0 ⟨![1, 0, 0]⟩ r = -(1/2) * r 1 := by
  simp [originShiftGauge, zhat, cross_apply, dotProduct, Fin.sum_univ_three]

example (r : Space) :
    uniformFieldPotential zhat ⟨![1, 0, 0]⟩ r =
      WithLp.toLp 2 ![-(1/2) * r 1, (1/2) * (r 0 - 1), 0] := by
  ext i
  fin_cases i <;> simp [uniformFieldPotential, zhat, cross_apply]

/-- Known answer: for an electron in atomic units (`ħ = 1`, `q = −1`) the GIAO is London's
`exp(−(i/2) (B × (R − O)) · r) φ(r)`. -/
example (B : EuclideanSpace ℝ (Fin 3)) (O R : Space) (φ : Space → ℂ) (r : Space) :
    giao 1 (-1) B O R φ r =
      Complex.exp (-(Complex.I / 2) * (((B.ofLp ⨯₃ (R - O).val) ⬝ᵥ r.val : ℝ) : ℂ)) * φ r := by
  simp only [giao, gaugePhase, originShiftGauge]
  congr 2
  push_cast; ring

/-- A smooth, nowhere-zero wavefunction (a Gaussian) satisfies the `C²` hypotheses. -/
private lemma gaussian_contDiff : ContDiff ℝ 2 (fun r : Space => ((Real.exp (-‖r‖ ^ 2) : ℝ) : ℂ)) := by
  have h : ContDiff ℝ 2 (fun r : Space => Real.exp (-‖r‖ ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg
  exact Complex.ofRealCLM.contDiff.comp h

/-- Non-vacuity of RS-11.7 with a nonzero field and a nonzero wavefunction. -/
example (O O' : Space) :
    magneticHamiltonian 1 (-1) 1 (uniformFieldPotential zhat O') 0
        (fun r => gaugePhase 1 (-1) (originShiftGauge zhat O O') r *
          ((Real.exp (-‖r‖ ^ 2) : ℝ) : ℂ)) =
      fun r => gaugePhase 1 (-1) (originShiftGauge zhat O O') r *
        magneticHamiltonian 1 (-1) 1 (uniformFieldPotential zhat O) 0
          (fun r => ((Real.exp (-‖r‖ ^ 2) : ℝ) : ℂ)) r :=
  magneticHamiltonian_originShift one_ne_zero (-1) 1 zhat 0 O O' gaussian_contDiff

/-- The eigenvalue hypothesis of RS-11.8 can hold: with `B = 0` and `V = 0` the constant
wavefunction is an eigenfunction with `E = 0`. -/
private lemma const_eigen (O : Space) :
    magneticHamiltonian 1 (-1) 1 (uniformFieldPotential 0 O) 0 (fun _ => 1) =
      fun r => (0 : ℂ) * (fun _ : Space => (1 : ℂ)) r := by
  have hA : uniformFieldPotential 0 O = 0 := by
    funext r; simp [uniformFieldPotential]
  have hk : ∀ i, kineticMomentum 1 (-1) 0 i (fun _ => (1 : ℂ)) = 0 := by
    intro i; funext r; simp [kineticMomentum, Space.deriv_eq]
  have hk0 : ∀ i, kineticMomentum 1 (-1) 0 i 0 = 0 := by
    intro i; funext r; simp [kineticMomentum, Space.deriv_eq]
  funext r
  simp [magneticHamiltonian, hA, hk, hk0]

/-- RS-11.8 applied to that witness. -/
example (O O' : Space) :
    ∀ r, ‖gaugePhase 1 (-1) (originShiftGauge 0 O O') r * (fun _ : Space => (1 : ℂ)) r‖ = 1 := by
  intro r
  have := (originShift_eigenstate one_ne_zero (-1) 1 0 0 O O' contDiff_const 0
    (const_eigen O)).2 r
  simpa using this

/-- Non-vacuity and a known answer for RS-11.14: one GIAO built on the constant orbital `1` at the
origin, with a Dirac measure at the point `0`, has overlap `1` for every gauge origin. -/
example (O O' : Space) :
    giaoOverlap 1 (-1) zhat O' (fun _ : Fin 1 => 0) (fun _ _ => 1) (Measure.dirac 0) =
        giaoOverlap 1 (-1) zhat O (fun _ : Fin 1 => 0) (fun _ _ => 1) (Measure.dirac 0) ∧
      giaoOverlap 1 (-1) zhat O (fun _ : Fin 1 => 0) (fun _ _ => 1) (Measure.dirac 0) 0 0 = 1 := by
  refine ⟨(giaoMatrices_originShift one_ne_zero (-1) 1 zhat 0 _ (fun _ => contDiff_const) _ O
    O').1, ?_⟩
  simp only [giaoOverlap, conj_giao_mul_giao, integral_dirac]
  simp [gaugePhase, originShiftGauge]

/-! ### Toy illustration of finite-basis origin dependence

A gauge factor is a unitary multiplication operator `U`; replacing `H` by `U H U⋆` (a change of
gauge origin) leaves the spectrum unchanged but can change the Rayleigh quotient of a fixed trial
vector that is not mapped into its own span. Two-level toy model: `H = [[0, 1], [1, 0]]`,
`U = diag(1, −1)`, unnormalized trial vector `v = (1, 1)`: the numerators are
`⟨v|H|v⟩ = 2` and `⟨v|U H U⋆|v⟩ = −2`; both quotients divide by `⟨v|v⟩ = 2`, giving `1` and
`−1`. This only illustrates the mechanism; it is not a statement about a molecular basis. -/

example :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let v : Fin 2 → ℂ := ![1, 1]
    U * star U = 1 ∧ star v ⬝ᵥ (H *ᵥ v) = 2 ∧ star v ⬝ᵥ ((U * H * star U) *ᵥ v) = -2 := by
  intro H U v
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [H, v, dotProduct, Fin.sum_univ_two, mulVec]; norm_num
  · simp [H, U, v, dotProduct, Fin.sum_univ_two, mulVec, Matrix.mul_apply]; norm_num

end Coelestis.Response.GaugeOriginTest
