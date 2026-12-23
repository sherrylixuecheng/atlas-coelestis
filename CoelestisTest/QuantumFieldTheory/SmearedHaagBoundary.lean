import Coelestis.QuantumFieldTheory.SmearedHaagBoundary

/-! QF-97 · Tests for `haag_smeared_boundary_unique`.

Witness: the upper half-plane `U = {Im z > 0}`, the analytic representative `f z = z`,
a second representative `g` agreeing with `f` on `U` and vanishing elsewhere, the contour
`z_t(x) = x + i/(t+1)` approaching the real axis from above, smeared against `w = 1` and
the point mass at `x = 1`. Every hypothesis is discharged with the explicit limits.
Known answer: both smeared boundary values equal `1 = f(1)`. -/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

private def upperHalf : Set ℂ := {z | 0 < z.im}

private noncomputable def gCut (z : ℂ) : ℂ := if 0 < z.im then z else 0

private noncomputable def contour (t : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ) + Complex.I * ((1 / ((t : ℝ) + 1) : ℝ) : ℂ)

private lemma contour_mem (t : ℕ) (x : ℝ) : contour t x ∈ upperHalf := by
  show 0 < (contour t x).im
  simp only [contour, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
  positivity

private lemma eqOn_cut : Set.EqOn (fun z : ℂ => z) gCut upperHalf :=
  fun z hz => (if_pos hz).symm

private lemma smeared_f_limit :
    Tendsto (fun t => ∫ x, (fun _ : ℝ => (1 : ℂ)) x * (fun z : ℂ => z) (contour t x)
      ∂Measure.dirac (1 : ℝ)) atTop (𝓝 1) := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := (((Complex.continuous_ofReal.tendsto 0).comp h0).const_mul Complex.I).const_add
    (1 : ℂ)
  simp only [integral_dirac, one_mul, contour, Complex.ofReal_one]
  simpa [Function.comp_def] using h

private lemma smeared_g_limit :
    Tendsto (fun t => ∫ x, (fun _ : ℝ => (1 : ℂ)) x * gCut (contour t x)
      ∂Measure.dirac (1 : ℝ)) atTop (𝓝 1) := by
  have hfg (t : ℕ) : (∫ x, (fun _ : ℝ => (1 : ℂ)) x * gCut (contour t x)
      ∂Measure.dirac (1 : ℝ)) = ∫ x, (fun _ : ℝ => (1 : ℂ)) x * (fun z : ℂ => z) (contour t x)
      ∂Measure.dirac (1 : ℝ) := by
    simp only [integral_dirac]
    rw [← eqOn_cut (contour_mem t 1)]
  exact smeared_f_limit.congr fun t => (hfg t).symm

-- Every hypothesis discharged; the two smeared boundary values agree.
example : (1 : ℂ) = 1 :=
  haag_smeared_boundary_unique (Measure.dirac (1 : ℝ)) (atTop : Filter ℕ) upperHalf
    (fun z => z) gCut contour (fun _ => 1) 1 1 eqOn_cut
    (Eventually.of_forall fun t => ae_of_all _ fun x => contour_mem t x)
    smeared_f_limit smeared_g_limit

-- Known answer: any limit of the smeared `g` is the boundary value `f(1) = 1`.
example (b : ℂ) (hb : Tendsto (fun t => ∫ x, (fun _ : ℝ => (1 : ℂ)) x * gCut (contour t x)
      ∂Measure.dirac (1 : ℝ)) atTop (𝓝 b)) : b = 1 :=
  (haag_smeared_boundary_unique (Measure.dirac (1 : ℝ)) (atTop : Filter ℕ) upperHalf
    (fun z => z) gCut contour (fun _ => 1) 1 b eqOn_cut
    (Eventually.of_forall fun t => ae_of_all _ fun x => contour_mem t x)
    smeared_f_limit hb).symm

example (a b : ℂ) (ha : Tendsto (fun _ : ℕ => (2 : ℂ)) atTop (𝓝 a))
    (hb : Tendsto (fun _ : ℕ => (2 : ℂ)) atTop (𝓝 b)) : a = b := by
  refine haag_smeared_boundary_unique (Measure.dirac (0 : ℝ)) (atTop : Filter ℕ) Set.univ
    (fun _ => 2) (fun _ => 2) (fun _ _ => 0) (fun _ => 1) a b
    (by intro x hx; rfl) (by simp) ?_ ?_
  · simpa using ha
  · simpa using hb

end Coelestis.QuantumFieldTheory
