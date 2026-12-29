import Coelestis.Response.RosenfeldKuboResponse

/-! # RS-14 · Signed microscopic two-level response

A gap-two electric and magnetic dipole pair with imaginary transition product
i in one Cartesian channel has off-pole trace 2i/3 and normalized rotation
1/3 at probe frequency one. -/

set_option autoImplicit false

open Matrix Filter Coelestis.Response
open scoped Topology

namespace CoelestisTest.Response

private def e (i : Fin 2) : ℝ := if i = 0 then 0 else 2

private def electric : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def magnetic : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
private def μ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![electric, 0, 0]
private def m : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![magnetic, 0, 0]

private theorem hμ (a : Fin 3) : (μ a).IsHermitian := by
  fin_cases a
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [μ, electric, Matrix.conjTranspose_apply]
  · exact Matrix.isHermitian_zero
  · exact Matrix.isHermitian_zero

private theorem hm (a : Fin 3) : (m a).IsHermitian := by
  fin_cases a
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [m, magnetic, Matrix.conjTranspose_apply]
  · exact Matrix.isHermitian_zero
  · exact Matrix.isHermitian_zero

private theorem hoff (n : Fin 2) (hn : n ≠ 0) :
    e n - e 0 - 1 ≠ 0 ∧ e n - e 0 + 1 ≠ 0 := by
  fin_cases n <;> norm_num [e] at *

private theorem traceValue : mixedDipoleResponseTrace e μ m 0 1 = (2 / 3 : ℂ) * Complex.I := by
  have hErase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [mixedDipoleResponseTrace, hErase, Finset.sum_singleton]
  apply Complex.ext <;>
    norm_num [e, μ, m, electric, magnetic, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

example :
    Tendsto (fun η => rosenfeldDampedTrace e μ m 0 η 1) (𝓝[>] 0)
      (𝓝 ((2 / 3 : ℂ) * Complex.I)) ∧
    Tendsto (fun η => (1 / 2 : ℝ) * (rosenfeldDampedTrace e μ m 0 η 1).im)
      (𝓝[>] 0) (𝓝 (1 / 3 : ℝ)) := by
  have h := (rosenfeld_dampedTrace_tendsto_zero e μ m 0 1 hμ hm hoff).1
  rw [traceValue] at h
  refine ⟨h, ?_⟩
  have hValue : (1 / 2 : ℝ) * ((2 / 3 : ℂ) * Complex.I).im = 1 / 3 := by
    have hCast : ((2 / 3 : ℝ) : ℂ) = (2 / 3 : ℂ) := by
      simpa only [Complex.ofReal_ofNat] using Complex.ofReal_div 2 3
    rw [← hCast, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    norm_num
  have hScaled := (Complex.continuous_im.continuousAt.tendsto.comp h).const_mul (1 / 2 : ℝ)
  rwa [hValue] at hScaled

end CoelestisTest.Response
