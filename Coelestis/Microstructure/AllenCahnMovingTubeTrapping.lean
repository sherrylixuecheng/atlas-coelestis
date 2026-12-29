import Coelestis.Microstructure.AllenCahnMovingDistanceBarrier
import Coelestis.Microstructure.AllenCahnMovingDomainComparison

/-!
# MK-14 · Local zero-set trapping in a moving Allen–Cahn tube

Let a classical Allen–Cahn solution be ordered between the shifted standing
waves on the initial slice and both lateral tube levels. The prescribed
distance is continuous, with classical derivatives, the eikonal identity and
an absolute heat-residual bound `M` in the strict tube. Parabolic comparison
propagates the two barriers through the final time. Every zero of the actual
solution in the tube then satisfies `|d(t,x)| ≤ η + M t`. The result supplies
one-sided confinement in signed-distance value on the given tube. It uses
supplied boundary ordering and distance regularity. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set InnerProductSpace
open scoped Laplacian

namespace Coelestis.Microstructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A classical solution with ordered initial and lateral values stays
between the shifted waves. Its zero set lies in the stated distance band. -/
theorem allenCahn_moving_tube_zero_trapping (d u : ℝ × E → ℝ) (T r R ε η M : ℝ)
    (hε : 0 < ε) (hd : Continuous d)
    (hBound : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |d (t, x)| ≤ r → ‖x‖ ≤ R)
    (hu : ContinuousOn u {p | p.1 ∈ Icc (0 : ℝ) T ∧ |d p| ≤ r})
    (hdTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      DifferentiableAt ℝ (fun s ↦ d (s, x)) t)
    (hdSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      ContDiffAt ℝ 2 (fun y ↦ d (t, y)) x)
    (huTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (huSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x)
    (hEikonal : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      ‖gradient (fun y ↦ d (t, y)) x‖ ^ 2 = 1)
    (hError : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      |deriv (fun s ↦ d (s, x)) t - (Δ (fun y ↦ d (t, y))) x| ≤ M)
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      allenCahnProfileResidual ε u (t, x) = 0)
    (hInitial : ∀ x, |d (0, x)| ≤ r →
      allenCahnWave ε (d (0, x) - η) ≤ u (0, x) ∧
        u (0, x) ≤ allenCahnWave ε (d (0, x) + η))
    (hLateral : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |d (t, x)| = r →
      allenCahnWave ε (d (t, x) - (η + M * t)) ≤ u (t, x) ∧
        u (t, x) ≤ allenCahnWave ε (d (t, x) + (η + M * t))) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |d (t, x)| ≤ r →
      allenCahnWave ε (d (t, x) - (η + M * t)) ≤ u (t, x) ∧
        u (t, x) ≤ allenCahnWave ε (d (t, x) + (η + M * t)) ∧
        (u (t, x) = 0 → |d (t, x)| ≤ η + M * t) := by
  let w := allenCahnWave ε
  let a (t : ℝ) := η + M * t
  let L (p : ℝ × E) := w (d p - a p.1)
  let U (p : ℝ × E) := w (d p + a p.1)
  let Q := {p : ℝ × E | p.1 ∈ Ioc (0 : ℝ) T ∧ |d p| < r}
  have hWave : ContDiff ℝ 2 w := by
    let width := Real.sqrt 2 * ε
    change ContDiff ℝ 2 (fun z : ℝ ↦ Real.tanh (z / width))
    have hLine : ContDiff ℝ 2 (fun z : ℝ ↦ z / width) := contDiff_id.div_const width
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.contDiff_sinh.comp hLine).div (Real.contDiff_cosh.comp hLine)
      (fun z ↦ (Real.cosh_pos (z / width)).ne')
  have hOffset : ContDiff ℝ 2 a := by unfold a; fun_prop
  have hLc : Continuous L :=
    hWave.continuous.comp (hd.sub (hOffset.continuous.comp continuous_fst))
  have hUc : Continuous U :=
    hWave.continuous.comp (hd.add (hOffset.continuous.comp continuous_fst))
  have hLt (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : E) (hx : |d (t, x)| < r) :
      DifferentiableAt ℝ (fun s ↦ L (s, x)) t :=
    (hWave.differentiable (by norm_num) _).comp t
      ((hdTime t ht x hx).sub (hOffset.differentiable (by norm_num) t))
  have hUt (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : E) (hx : |d (t, x)| < r) :
      DifferentiableAt ℝ (fun s ↦ U (s, x)) t :=
    (hWave.differentiable (by norm_num) _).comp t
      ((hdTime t ht x hx).add (hOffset.differentiable (by norm_num) t))
  have hLx (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : E) (hx : |d (t, x)| < r) :
      ContDiffAt ℝ 2 (fun y ↦ L (t, y)) x :=
    hWave.contDiffAt.comp x ((hdSpace t ht x hx).sub contDiffAt_const)
  have hUx (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : E) (hx : |d (t, x)| < r) :
      ContDiffAt ℝ 2 (fun y ↦ U (t, y)) x :=
    hWave.contDiffAt.comp x ((hdSpace t ht x hx).add contDiffAt_const)
  have hBarrier := allenCahn_moving_distance_barriers ε η M d Q hε
    (fun p hp ↦ hdTime p.1 hp.1 p.2 hp.2)
    (fun p hp ↦ hdSpace p.1 hp.1 p.2 hp.2)
    (fun p hp ↦ hEikonal p.1 hp.1 p.2 hp.2)
    (fun p hp ↦ hError p.1 hp.1 p.2 hp.2)
  have hResidual (f : ℝ × E → ℝ) (t : ℝ) (x : E) :
      allenCahnProfileResidual ε f (t, x) =
        deriv (fun s ↦ f (s, x)) t - (1 * (Δ (fun y ↦ f (t, y))) x +
          (1 / ε ^ 2) * (f (t, x) - f (t, x) ^ 3)) := by
    dsimp only [allenCahnProfileResidual]
    simp only [one_mul, div_eq_mul_inv]
    ring
  have hEquation (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : E) (hx : |d (t, x)| < r) :
      deriv (fun s ↦ u (s, x)) t = 1 * (Δ (fun y ↦ u (t, y))) x +
        (1 / ε ^ 2) * (u (t, x) - u (t, x) ^ 3) := by
    have h := hPDE t ht x hx
    rw [hResidual] at h
    exact sub_eq_zero.mp h
  have hReaction : 0 ≤ 1 / ε ^ 2 := by positivity
  have hLower := allenCahn_moving_tube_cubic_comparison d L u T r R 1 (1 / ε ^ 2)
    hd hBound zero_le_one hReaction hLc.continuousOn hu hLt huTime hLx huSpace
    (fun x hx ↦ by simpa only [L, w, a, mul_zero, add_zero] using (hInitial x hx).1)
    (fun t ht x hx ↦ (hLateral t ht x hx).1)
    (fun t ht x hx ↦ by
      have h := (hBarrier (t, x) ⟨ht, hx⟩).1
      change allenCahnProfileResidual ε L (t, x) ≤ 0 at h
      rw [hResidual] at h
      exact sub_nonpos.mp h)
    (fun t ht x hx ↦ (hEquation t ht x hx).ge)
  have hUpper := allenCahn_moving_tube_cubic_comparison d u U T r R 1 (1 / ε ^ 2)
    hd hBound zero_le_one hReaction hu hUc.continuousOn huTime hUt huSpace hUx
    (fun x hx ↦ by simpa only [U, w, a, mul_zero, add_zero] using (hInitial x hx).2)
    (fun t ht x hx ↦ (hLateral t ht x hx).2)
    (fun t ht x hx ↦ (hEquation t ht x hx).le)
    (fun t ht x hx ↦ by
      have h := (hBarrier (t, x) ⟨ht, hx⟩).2
      change 0 ≤ allenCahnProfileResidual ε U (t, x) at h
      rw [hResidual] at h
      exact sub_nonneg.mp h)
  have hMono : StrictMono w := strictMono_of_deriv_pos (allenCahnWave_deriv_pos hε)
  have hZero : w 0 = 0 := by simp [w, allenCahnWave]
  intro t ht x hx
  refine ⟨hLower t ht x hx, hUpper t ht x hx, ?_⟩
  intro hz
  have hL : w (d (t, x) - a t) ≤ w 0 := by
    simpa only [L, hz, hZero] using hLower t ht x hx
  have hU : w 0 ≤ w (d (t, x) + a t) := by
    simpa only [U, hz, hZero] using hUpper t ht x hx
  change |d (t, x)| ≤ a t
  exact abs_le.mpr
    ⟨by linarith only [hMono.le_iff_le.mp hU], by linarith only [hMono.le_iff_le.mp hL]⟩

end Coelestis.Microstructure
