import Mathlib
import CoelestisStatements.ExcitedStates.LandauZener
import CoelestisStatements.QuantumFieldTheory.SchwingerVacuumDecay

/-!
# QF-25 · Reduction of a constant-field spinor mode to a linear sweep

On an invariant spinor block, the longitudinal Dirac matrix has eigenvalues
±1 and the transverse mass matrix exchanges its eigenvectors with coupling
equal to the transverse mass. The canonical longitudinal momentum offsets
the crossing time but leaves the sweep rate unchanged. We derive the
centered two-component equations, the scalar second-order equation, and
the resulting pair occupation given the Landau–Zener connection amplitude.
The full four-component Dirac realization and
the connection amplitude itself are separate steps.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Anticommutation produces the opposite longitudinal eigenvector and
identifies the coupling on the block from the squared transverse matrix. -/
theorem schwinger_clifford_mode_block
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A B : E →ₗ[ℂ] E) (v : E) (M : ℂ) (hM : M ≠ 0)
    (hPlus : A v = v) (hAnti : ∀ x, A (B x) = -B (A x))
    (hSquare : ∀ x, B (B x) = M ^ 2 • x) :
    let w := M⁻¹ • B v
    A w = -w ∧ B v = M • w ∧ B w = M • v := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [map_smul, hAnti, hPlus, smul_neg]
  · rw [smul_smul, mul_inv_cancel₀ hM, one_smul]
  · rw [map_smul, hSquare, smul_smul, pow_two, ← mul_assoc, inv_mul_cancel₀ hM, one_mul]

/-- Translation to the kinetic-momentum zero centers both mode equations. -/
theorem schwinger_centered_spinor_system (b k M : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ)
    (hu : ∀ s, HasDerivAt u (-Complex.I * ((↑(k + b * s) : ℂ) * u s + M * v s)) s)
    (hv : ∀ s, HasDerivAt v (-Complex.I * ((M : ℂ) * u s - ↑(k + b * s) * v s)) s)
    (t : ℝ) :
    HasDerivAt (fun s => u (s - k / b))
      (-Complex.I * ((↑(b * t) : ℂ) * u (t - k / b) + M * v (t - k / b))) t ∧
    HasDerivAt (fun s => v (s - k / b))
      (-Complex.I * ((M : ℂ) * u (t - k / b) - ↑(b * t) * v (t - k / b))) t := by
  have ht : k + b * (t - k / b) = b * t := by
    field_simp [hb.ne']
    <;> ring
  have hShift : HasDerivAt (fun s : ℝ => s - k / b) 1 t :=
    (hasDerivAt_id t).sub_const (k / b)
  have hU := (hu (t - k / b)).scomp t hShift
  have hV := (hv (t - k / b)).scomp t hShift
  constructor
  · simpa only [Function.comp_def, one_smul, ht] using hU
  · simpa only [Function.comp_def, one_smul, ht] using hV

/-- Eliminating the lower component gives the scalar Weber equation before
complex rescaling. The imaginary term comes from the slope of the sweep. -/
theorem schwinger_spinor_upper_second_derivative (b M : ℝ) (u v : ℝ → ℂ) (t : ℝ)
    (hu : HasDerivAt u (-Complex.I * ((↑(b * t) : ℂ) * u t + M * v t)) t)
    (hv : HasDerivAt v (-Complex.I * ((M : ℂ) * u t - ↑(b * t) * v t)) t) :
    HasDerivAt (fun s => -Complex.I * ((↑(b * s) : ℂ) * u s + M * v s))
      (-((↑(b * t) : ℂ) ^ 2 + (M : ℂ) ^ 2 + Complex.I * b) * u t) t := by
  have hLinear : HasDerivAt (fun s : ℝ => (↑(b * s) : ℂ)) (b : ℂ) t := by
    simpa using (((hasDerivAt_id t).const_mul b).ofReal_comp)
  convert (((hLinear.mul hu).add (hv.const_mul (M : ℂ))).const_mul (-Complex.I)) using 1
  let d : ℂ := ↑(b * t)
  change -((d ^ 2 + (M : ℂ) ^ 2 + Complex.I * b)) * u t =
    -Complex.I * (b * u t + d * (-Complex.I * (d * u t + M * v t)) +
      M * (-Complex.I * (M * u t - d * v t)))
  calc
    _ = -(Complex.I * b) * u t + (-1 : ℂ) * (d ^ 2 + (M : ℂ) ^ 2) * u t := by ring
    _ = -(Complex.I * b) * u t + Complex.I ^ 2 * (d ^ 2 + (M : ℂ) ^ 2) * u t := by
      rw [Complex.I_sq]
    _ = _ := by ring

/-- With the stated scattering connection, the uncentered Dirac mode has
the same asymptotic occupation as the centered linear sweep. -/
theorem schwinger_spinor_occupation_of_connection
    (b k m px py M : ℝ) (hb : 0 < b) (hM : M ^ 2 = m ^ 2 + px ^ 2 + py ^ 2)
    (u : ℝ → ℂ) (phase : ℝ → ℝ)
    (hConnection : Tendsto
      (fun t => Complex.exp (((-phase t : ℝ) : ℂ) * Complex.I) * u (t - k / b))
      atTop (𝓝 ((Real.exp (-Real.pi *
        Coelestis.ExcitedStates.landauZenerParameter 1 (2 * b) M) : ℝ) : ℂ))) :
    Tendsto (fun t => Complex.normSq (u t)) atTop
      (𝓝 (schwingerModeOccupation b m px py)) := by
  have hs : 0 < 2 * b := by positivity
  have hP := Coelestis.ExcitedStates.landauZener_survival_probability
    (show (0 : ℝ) < 1 by norm_num) hs.ne'
    (fun t => u (t - k / b)) phase hConnection
  have hShift : Tendsto (fun t : ℝ => t + k / b) atTop atTop :=
    tendsto_atTop_add_const_right atTop (k / b) tendsto_id
  have hExp : -2 * Real.pi * M ^ 2 / (1 * |2 * b|) =
      -Real.pi * (m ^ 2 + px ^ 2 + py ^ 2) / b := by
    rw [abs_of_pos hs, hM]
    field_simp [hb.ne']
    <;> ring
  simpa only [Function.comp_def, add_sub_cancel_right, hExp, schwingerModeOccupation]
    using hP.comp hShift

end Coelestis.QuantumFieldTheory
