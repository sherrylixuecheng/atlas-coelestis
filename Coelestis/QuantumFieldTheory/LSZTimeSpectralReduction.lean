import Coelestis.QuantumFieldTheory.LSZStrongSpectralReduction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# QF-07 · Time-domain source of the external spectral pole

A positive-time oscillatory spectral correlator damped at rate ε has an
amputated Laplace transform equal to the one-leg spectral shell integral.
The exponential damping makes the joint integrand integrable against an
integrable spectral weight. Combining
the transform with the shell limit identifies the positive-time residue of
a supplied spectral correlator, including continuous background. Deriving
such a spectral measure for interacting time-ordered correlators and
identifying the residue with scattering states remain separate.
-/

set_option autoImplicit false
open Filter MeasureTheory Set Hilbert6.Spectral
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- A damped plane wave integrated over positive time gives the shell multiplier. -/
theorem lsz_damped_plane_wave (m ε s : ℝ) (he : 0 < ε) :
    (ε : ℂ) * (∫ t : ℝ in Ioi 0,
      Complex.exp ((Complex.I * ((m : ℂ) - s) - ε) * t)) = lszShellKernel m ε s := by
  let a : ℂ := Complex.I * ((m : ℂ) - s) - ε
  let d : ℂ := (m : ℂ) + (ε : ℂ) * Complex.I - s
  have ha : a.re < 0 := by simpa [a, Complex.mul_re, Complex.sub_im, Complex.sub_re] using neg_neg_of_pos he
  have hd : a = Complex.I * d := by
    dsimp [a, d]
    linear_combination -(ε : ℂ) * Complex.I_sq
  have hne : a ≠ 0 := fun h => by simp [h] at ha
  have hdne : d ≠ 0 := fun h => hne (by simp [hd, h])
  change (ε : ℂ) * (∫ t : ℝ in Ioi 0, Complex.exp (a * t)) = (ε : ℂ) * Complex.I / d
  rw [integral_exp_mul_complex_Ioi ha]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [← mul_div_assoc]
  apply (div_eq_div_iff hne hdne).2
  rw [hd]
  linear_combination -(ε : ℂ) * d * Complex.I_sq

/-- Fubini and the damped plane-wave integral derive the pole representation
of a positive-time spectral correlator with an integrable switching kernel. -/
theorem lsz_time_amputation (μ : Measure ℝ) [SigmaFinite μ]
    (V : ℝ → ℂ) (hV : Measurable V) (hInt : Integrable V μ) (m ε : ℝ) (he : 0 < ε) :
    (ε : ℂ) * (∫ t : ℝ in Ioi 0, ∫ s, V s *
      Complex.exp ((Complex.I * ((m : ℂ) - s) - ε) * t) ∂μ) =
    ∫ s, V s * lszShellKernel m ε s ∂μ := by
  let f : ℝ × ℝ → ℂ := fun p => V p.2 *
    Complex.exp ((Complex.I * ((m : ℂ) - p.2) - ε) * p.1)
  have hDamp : Integrable (fun t : ℝ => Real.exp (-ε * t)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0
  have hm : Measurable f := by
    unfold f
    fun_prop
  have hint : Integrable f ((volume.restrict (Ioi 0)).prod μ) := by
    refine (hDamp.mul_prod hInt.norm).mono' hm.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp [f]
    rw [norm_mul, Complex.norm_exp]
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im, mul_comm]
  rw [integral_integral_swap hint, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [integral_const_mul, ← lsz_damped_plane_wave m ε s he]
  ring

/-- The positive-time correlator of a PVM vector has a residue equal to the
matrix element of the singleton mass projection. -/
theorem lsz_time_spectral_residue {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ProjectionValuedMeasure ℝ H) (m : ℝ) (v : H) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * (∫ t : ℝ in Ioi 0, ∫ s,
      Complex.exp ((Complex.I * ((m : ℂ) - s) - ε) * t) ∂(P.assoc v)))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪v, P {m} v⟫_ℂ) := by
  have hLimit := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (lsz_strong_spectral_shell P m v)
  apply hLimit.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε he
  have hb : lszShellKernel m ε ∈ BddMeasurable ℝ := by
    rw [mem_bddMeasurable]
    refine ⟨by unfold lszShellKernel; fun_prop, 1, fun s => ?_⟩
    have hn : |ε| ≤ ‖(m : ℂ) + (ε : ℂ) * Complex.I - s‖ := by
      simpa [Complex.mul_im] using
        Complex.abs_im_le_norm ((m : ℂ) + (ε : ℂ) * Complex.I - s)
    have hpos : 0 < ‖(m : ℂ) + (ε : ℂ) * Complex.I - s‖ :=
      (abs_pos.mpr (mem_Ioi.mp he).ne').trans_le hn
    simpa [lszShellKernel, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      (div_le_one hpos).mpr hn
  rw [P.inner_integral hb]
  simpa using (lsz_time_amputation (P.assoc v) (fun _ => 1) measurable_const
    (integrable_const _) m ε (mem_Ioi.mp he)).symm

end Coelestis.QuantumFieldTheory
