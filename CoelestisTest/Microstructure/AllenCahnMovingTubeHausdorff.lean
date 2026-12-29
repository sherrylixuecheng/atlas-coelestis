import Coelestis.Microstructure.AllenCahnMovingTubeHausdorff

/-! An endpoint zero on a plane normal and the exact offset of a stationary Allen–Cahn wave. -/

set_option autoImplicit false

open Set InnerProductSpace
open scoped Laplacian

namespace CoelestisTest.Microstructure

open Coelestis.Microstructure

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- Only weak endpoint signs are available. The zero is exactly at the allowed offset.
example : ∃ s ∈ Icc (-1 : ℝ) 1, s = 1 ∧
    dist (0 : Plane) (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let d (x : Plane) := x 0
  let u (x : Plane) := d x - 1
  have hCoord (s : ℝ) : d ((0 : Plane) + s • e) = s := by
    simp [d, e, EuclideanSpace.basisFun_apply]
  have hCont : Continuous u := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub
    continuous_const
  obtain ⟨s, hs, hz, hDist⟩ := allenCahn_zero_on_normal_segment d u 0 e 1 1
    zero_le_one ((EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0)
    (fun s _ => hCoord s) hCont.continuousOn
    (by dsimp only [u]; rw [hCoord]; norm_num [allenCahnWave])
    (by dsimp only [u]; rw [hCoord]; norm_num [allenCahnWave])
  exact ⟨s, hs, sub_eq_zero.mp (by simpa only [u, hCoord] using hz), by simpa [e] using hDist⟩

private def signedDistance (p : ℝ × ℝ) : ℝ := p.2

private noncomputable def shiftedWave (p : ℝ × ℝ) : ℝ := allenCahnWave 1 (p.2 - 1)

private theorem smoothWave : ContDiff ℝ 2 (allenCahnWave 1) := by
  let w : ℝ := Real.sqrt 2 * 1
  have hLine : ContDiff ℝ 2 (fun x : ℝ => x / w) := contDiff_id.div_const w
  change ContDiff ℝ 2 (fun x : ℝ => Real.tanh (x / w))
  simp only [Real.tanh_eq_sinh_div_cosh]
  exact (Real.contDiff_sinh.comp hLine).div (Real.contDiff_cosh.comp hLine)
    (fun x => (Real.cosh_pos (x / w)).ne')

private theorem shiftedWave_pde (t x : ℝ) : allenCahnProfileResidual 1 shiftedWave (t, x) = 0 := by
  unfold shiftedWave
  have h := allenCahn_distance_profile_residual (E := ℝ) 1 (fun p => p.2 - 1) t x zero_lt_one
    (differentiableAt_const (x - 1)) (contDiffAt_id.sub contDiffAt_const)
  have hDeriv : deriv (fun y : ℝ => y - 1) = fun _ => (1 : ℝ) := by
    ext y
    exact ((hasDerivAt_id y).sub_const 1).deriv
  simpa [gradient_eq_deriv', laplacian_eq_iteratedDeriv_real,
    show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, hDeriv] using h

private theorem shiftedWave_zero (x : ℝ) : allenCahnWave 1 (x - 1) = 0 ↔ x = 1 := by
  have hMono := strictMono_of_deriv_pos (allenCahnWave_deriv_pos (ε := 1) zero_lt_one)
  have hZero : allenCahnWave 1 0 = 0 := by simp [allenCahnWave]
  rw [← hZero, hMono.injective.eq_iff, sub_eq_zero]

example : Metric.hausdorffDist {x : ℝ | |x| ≤ 2 ∧ shiftedWave (1, x) = 0} ({0} : Set ℝ) = 1 := by
  have hMono := strictMono_of_deriv_pos (allenCahnWave_deriv_pos (ε := 1) zero_lt_one)
  have hOrder (t x : ℝ) :
      allenCahnWave 1 (signedDistance (t, x) - 1) ≤ shiftedWave (t, x) ∧
        shiftedWave (t, x) ≤ allenCahnWave 1 (signedDistance (t, x) + 1) :=
    ⟨le_rfl, hMono.monotone (by dsimp [signedDistance]; linarith)⟩
  have hTimeCont : Continuous shiftedWave :=
    smoothWave.continuous.comp (continuous_snd.sub continuous_const)
  have hInterface : {y : ℝ | signedDistance (1, y) = 0} = {0} := by
    ext y
    rfl
  have hEikonal (x : ℝ) : ‖gradient (id : ℝ → ℝ) x‖ ^ 2 = 1 := by
    simp [gradient_eq_deriv']
  have hError (t x : ℝ) :
      |deriv (fun s ↦ signedDistance (s, x)) t - (Δ (fun y ↦ signedDistance (t, y))) x| ≤ 0 := by
    change |deriv (fun _ : ℝ => x) t - (Δ (id : ℝ → ℝ)) x| ≤ 0
    simp [laplacian_eq_iteratedDeriv_real, show (2 : ℕ) = 1 + 1 by decide,
      iteratedDeriv_succ]
  have h := allenCahn_moving_tube_zero_hausdorff signedDistance shiftedWave 1 2 2 1 1 0
    zero_lt_one continuous_snd
    (fun _ _ x hx => by simpa [signedDistance, Real.norm_eq_abs] using hx) hTimeCont.continuousOn
    (fun _ _ x _ => differentiableAt_const x) (fun _ _ _ _ => contDiffAt_id)
    (fun _ _ x _ => differentiableAt_const (shiftedWave (0, x)))
    (fun _ _ _ _ => smoothWave.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const))
    (fun _ _ x _ => hEikonal x) (fun t _ x _ => hError t x)
    (fun t _ x _ => shiftedWave_pde t x)
    (fun x _ => hOrder 0 x) (fun t _ x _ => by simpa using hOrder t x)
    1 (by norm_num) (by norm_num) (by norm_num)
    (by rw [hInterface]; exact ⟨0, rfl⟩)
    (fun x _ => by rw [hInterface, Metric.infDist_singleton]; simp [signedDistance])
    (fun y hy => by
      change y = 0 at hy
      subst y
      exact ⟨1, by norm_num, fun s _ => by simp [signedDistance]⟩)
  have hZ : {x : ℝ | |x| ≤ 2 ∧ shiftedWave (1, x) = 0} = {1} := by
    ext x
    simp only [mem_ofPred_eq, shiftedWave, shiftedWave_zero, mem_singleton_iff]
    exact ⟨And.right, fun hx => ⟨by rw [hx]; norm_num, hx⟩⟩
  have hUpper : Metric.hausdorffDist {x : ℝ | |x| ≤ 2 ∧ shiftedWave (1, x) = 0}
      ({0} : Set ℝ) ≤ 1 := by
    have hResult := h.2.2
    change Metric.hausdorffDist {x : ℝ | |x| ≤ 2 ∧ shiftedWave (1, x) = 0}
      {y : ℝ | signedDistance (1, y) = 0} ≤ 1 + 0 * 1 at hResult
    rwa [hInterface, zero_mul, add_zero] at hResult
  refine hUpper.antisymm ?_
  rw [hZ, Metric.hausdorffDist_singleton]
  norm_num [Real.dist_eq]

end CoelestisTest.Microstructure
