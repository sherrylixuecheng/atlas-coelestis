import Coelestis.Response.RosenfeldKuboDispersion

/-! # RS-14 and SP-08 · Signed dispersion at positive-switch resonance

The gap-two transition with product i has probe frequency two and switch
rate one. The resulting damped trace is −18/17−4i/17; the imaginary and
real Cauchy principal values are −18π/17 and 4π/17, respectively. -/

set_option autoImplicit false

open Matrix Filter Coelestis.Response Coelestis.Spectroscopy
open scoped Topology

namespace CoelestisTest.Response

private def e (i : Fin 2) : ℝ := if i = 0 then 0 else 2
private def electric : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def magnetic : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
private def μ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![electric, 0, 0]
private def m : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![magnetic, 0, 0]

private theorem dampedValue : rosenfeldDampedTrace e μ m 0 1 2 =
    Complex.mk (-(18 / 17)) (-(4 / 17)) := by
  have hErase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [rosenfeldDampedTrace, hErase, Finset.sum_singleton]
  apply Complex.ext <;>
    norm_num [e, μ, m, electric, magnetic, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

example :
    let χ := rosenfeldDampedTrace e μ m 0 1
    Tendsto (fun p : ℝ × ℝ => (dispersionCutoff χ 2 p.1 p.2).im)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * (-(18 / 17)))) ∧
      Tendsto (fun p : ℝ × ℝ => (dispersionCutoff χ 2 p.1 p.2).re)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * (4 / 17))) := by
  have h := rosenfeld_dampedTrace_kramersKronig e μ m 0 1 one_pos 2
  dsimp only at h ⊢
  rw [dampedValue] at h
  simpa only [neg_mul, mul_neg, neg_neg] using h

end CoelestisTest.Response
