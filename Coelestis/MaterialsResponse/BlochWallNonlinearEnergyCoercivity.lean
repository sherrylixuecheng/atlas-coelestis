import Coelestis.MaterialsResponse.BlochWallCoercivity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import PDE.Analysis.MeasureTheory.LpNorm

/-!
# MR-22 · Nonlinear excess energy of a small compact Bloch-wall perturbation

For the actual translated one-dimensional Bloch wall with positive exchange
and anisotropy roots, consider a compact C¹ angle perturbation orthogonal
to the translation tangent. If its absolute amplitude is bounded by
δ < 2, the original exchange–anisotropy energy excess controls its squared
L² mass with coefficient κ²(1 − δ/2)². The energy excess is the exact
nonlinear Bogomolny defect. The estimate compares that defect with the
proved compact linear gap using the sine Taylor remainder.
-/

set_option autoImplicit false
open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Coelestis.MaterialsResponse

private lemma bloch_sine_remainder (a h : ℝ) :
    |Real.sin (a + h) - Real.sin a - h * Real.cos a| ≤ h ^ 2 / 2 := by
  let g (t : ℝ) := Real.sin (a + t * h) - Real.sin a - t * h * Real.cos a
  let q (t : ℝ) := (Real.cos (a + t * h) - Real.cos a) * h
  have hDeriv (t : ℝ) : HasDerivAt g (q t) t := by
    have hArg : HasDerivAt (fun s : ℝ => a + s * h) h t := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const h).const_add a
    have hLin : HasDerivAt (fun s : ℝ => s * h * Real.cos a) (h * Real.cos a) t := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const h).mul_const (Real.cos a)
    refine ((hArg.sin.sub_const (Real.sin a)).sub hLin).congr_deriv ?_
    dsimp only [q]
    ring
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hFTC : (∫ t in (0 : ℝ)..1, q t) = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)
      (hq.intervalIntegrable _ _)
  have hInt : (∫ t in (0 : ℝ)..1, q t) =
      Real.sin (a + h) - Real.sin a - h * Real.cos a := by
    rw [hFTC]
    simp [g]
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |q t| ≤ h ^ 2 * t := by
    calc
      |q t| ≤ |a + t * h - a| * |h| := by
        dsimp only [q]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _)
      _ = h ^ 2 * t := by
        rw [show a + t * h - a = t * h by ring, abs_mul, abs_of_nonneg ht.1]
        calc
          t * |h| * |h| = t * |h| ^ 2 := by ring
          _ = h ^ 2 * t := by rw [sq_abs, mul_comm]
  have hBound : Continuous (fun t : ℝ => h ^ 2 * t) := continuous_const.mul continuous_id
  calc
    _ = |∫ t in (0 : ℝ)..1, q t| := by rw [hInt]
    _ ≤ ∫ t in (0 : ℝ)..1, |q t| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, h ^ 2 * t :=
      intervalIntegral.integral_mono_on zero_le_one (hq.abs.intervalIntegrable _ _)
        (hBound.intervalIntegrable _ _) hPoint
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num <;> ring

private lemma bloch_compact_of_vanishes_off {f η : ℝ → ℝ} (hη : HasCompactSupport η)
    (hff : ∀ x ∉ tsupport η, f x = 0) : HasCompactSupport f := by
  apply hη.mono'
  intro x hx
  by_contra hout
  exact hx (hff x hout)

private lemma bloch_compact_interval_eventually {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    (fun R : ℝ => ∫ x in -R..R, f x) =ᶠ[atTop] fun _ => ∫ x, f x := by
  have hCompact : IsCompact (tsupport f) := hf
  obtain ⟨r, hr⟩ := hCompact.isBounded.subset_closedBall (0 : ℝ)
  filter_upwards [eventually_gt_atTop r] with R hR
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro x hx
  have hxBall := hr (subset_tsupport f hx)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hxBall
  exact ⟨by linarith [hxBall.1], hxBall.2.trans hR.le⟩

private noncomputable abbrev BlochNonlinearL2 := Lp ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)

private lemma bloch_nonlinear_L2_sq (f : ℝ → ℝ) (hf : MemLp f 2 (volume : Measure ℝ)) :
    ‖(hf.toLp f : BlochNonlinearL2)‖ ^ 2 = ∫ x, f x ^ 2 :=
  (Lp.norm_sq_eq_integral_sq _).trans
    (integral_congr_ae (hf.coeFn_toLp.mono fun _ hx => congrArg (fun t : ℝ => t ^ 2) hx))

private lemma bloch_nonlinear_defect_bound (η A N R : ℝ → ℝ) (κ δ : ℝ)
    (hκ : 0 < κ) (hδ0 : 0 ≤ δ) (hδ : δ < 2)
    (hη : MemLp η 2 (volume : Measure ℝ)) (hA : MemLp A 2 (volume : Measure ℝ))
    (hN : MemLp N 2 (volume : Measure ℝ)) (hR : MemLp R 2 (volume : Measure ℝ))
    (hLinear : κ ^ 2 * (∫ x, η x ^ 2) ≤ ∫ x, A x ^ 2)
    (hSum : ∀ x, A x = N x + R x)
    (hSmall : ∀ x, |R x| ≤ (κ * δ / 2) * |η x|) :
    κ ^ 2 * (1 - δ / 2) ^ 2 * (∫ x, η x ^ 2) ≤ ∫ x, N x ^ 2 := by
  let F : BlochNonlinearL2 := hη.toLp η
  let P : BlochNonlinearL2 := hA.toLp A
  let G : BlochNonlinearL2 := hN.toLp N
  let H : BlochNonlinearL2 := hR.toLp R
  let b : ℝ := κ * δ / 2
  let k : ℝ := κ * (1 - δ / 2)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hk : 0 ≤ k := mul_nonneg hκ.le (by linarith)
  have hF : ‖F‖ ^ 2 = ∫ x, η x ^ 2 := bloch_nonlinear_L2_sq η hη
  have hP : ‖P‖ ^ 2 = ∫ x, A x ^ 2 := bloch_nonlinear_L2_sq A hA
  have hG : ‖G‖ ^ 2 = ∫ x, N x ^ 2 := bloch_nonlinear_L2_sq N hN
  have hH : ‖H‖ ^ 2 = ∫ x, R x ^ 2 := bloch_nonlinear_L2_sq R hR
  have hPNH : P = G + H := by
    apply Lp.ext
    filter_upwards [hA.coeFn_toLp, hN.coeFn_toLp, hR.coeFn_toLp, Lp.coeFn_add G H]
      with x hAx hNx hRx hadd
    change P x = (G + H) x
    rw [hAx, hadd, Pi.add_apply, hNx, hRx, hSum x]
  have hLower : κ * ‖F‖ ≤ ‖P‖ := by
    apply (sq_le_sq₀ (mul_nonneg hκ.le (norm_nonneg _)) (norm_nonneg _)).1
    rw [mul_pow, hF, hP]
    exact hLinear
  have hSmallNorm : ‖H‖ ≤ b * ‖F‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).1
    rw [mul_pow, hH, hF, ← integral_const_mul]
    have hHi : Integrable (fun x => R x ^ 2) := hR.integrable_sq
    have hFi : Integrable (fun x => η x ^ 2) := hη.integrable_sq
    refine integral_mono hHi (hFi.const_mul _) fun x => ?_
    have h := (sq_le_sq₀ (abs_nonneg (R x)) (mul_nonneg hb (abs_nonneg (η x)))).2
      (hSmall x)
    simpa only [mul_pow, sq_abs] using h
  have hTriangle : ‖P‖ ≤ ‖G‖ + ‖H‖ := by
    rw [hPNH]
    exact norm_add_le G H
  have hkEq : k = κ - b := by dsimp only [k, b]; ring
  have hAbsorb : k * ‖F‖ ≤ ‖G‖ := by
    rw [hkEq, sub_mul]
    linarith only [hLower, hTriangle, hSmallNorm]
  have h := (sq_le_sq₀ (mul_nonneg hk (norm_nonneg _)) (norm_nonneg _)).2 hAbsorb
  rw [mul_pow, hF, hG] at h
  simpa only [k, mul_pow] using h

private lemma bloch_nonlinear_energy_identity (θ v η w : ℝ → ℝ) (α κ : ℝ)
    (hθ : ∀ x, HasDerivAt θ (v x) x) (hv : Continuous v)
    (hη : ∀ x, HasDerivAt η (w x) x) (hw : Continuous w) (hηs : HasCompactSupport η)
    (hFirst : ∀ x, α * v x = κ * Real.sin (θ x)) :
    let ψ := fun x => θ x + η x
    let E (φ φ' : ℝ → ℝ) := fun x => α ^ 2 * φ' x ^ 2 + κ ^ 2 * Real.sin (φ x) ^ 2
    let Δ := fun x => E ψ (fun y => v y + w y) x - E θ v x
    let N := fun x => α * w x - κ * (Real.sin (ψ x) - Real.sin (θ x))
    Continuous Δ ∧ HasCompactSupport Δ ∧
      (∫ x, Δ x) = ∫ x, N x ^ 2 := by
  intro ψ E Δ N
  let B (x : ℝ) := Real.cos (θ x) - Real.cos (ψ x)
  let C (x : ℝ) := Real.sin (ψ x) * (v x + w x) - Real.sin (θ x) * v x
  have hwallc : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hθ x).continuousAt
  have hηc : Continuous η := continuous_iff_continuousAt.mpr fun x => (hη x).continuousAt
  have hψc : Continuous ψ := hwallc.add hηc
  have hψ (x : ℝ) : HasDerivAt ψ (v x + w x) x := (hθ x).add (hη x)
  have hExit {x : ℝ} (hx : x ∉ tsupport η) : η x = 0 ∧ w x = 0 := by
    exact ⟨image_eq_zero_of_notMem_tsupport hx, (hη x).deriv.symm.trans (deriv_of_notMem_tsupport hx)⟩
  have hΔc : Continuous Δ := by dsimp only [Δ, E]; fun_prop
  have hΔs : HasCompactSupport Δ := by
    apply bloch_compact_of_vanishes_off hηs
    intro x hx
    obtain ⟨he, hd⟩ := hExit hx
    simp only [Δ, E, ψ, he, hd, add_zero, sub_self]
  have hNc : Continuous N := by dsimp only [N]; fun_prop
  have hNs : HasCompactSupport N := by
    apply bloch_compact_of_vanishes_off hηs
    intro x hx
    obtain ⟨he, hd⟩ := hExit hx
    simp only [N, ψ, he, hd, add_zero, sub_self, mul_zero]
  have hBc : Continuous B := by dsimp only [B]; fun_prop
  have hBs : HasCompactSupport B := by
    apply bloch_compact_of_vanishes_off hηs
    intro x hx
    simp only [B, ψ, (hExit hx).1, add_zero, sub_self]
  have hCc : Continuous C := by dsimp only [C]; fun_prop
  have hCs : HasCompactSupport C := by
    apply bloch_compact_of_vanishes_off hηs
    intro x hx
    obtain ⟨he, hd⟩ := hExit hx
    simp only [C, ψ, he, hd, add_zero, sub_self]
  have hC (x : ℝ) : HasDerivAt B (C x) x :=
    ((hθ x).cos.sub (hψ x).cos).congr_deriv (by dsimp only [C]; ring)
  have hC0 : (∫ x, C x) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hC
      (hCc.integrable_of_hasCompactSupport hCs) (hBc.integrable_of_hasCompactSupport hBs)
  have hNi : Integrable (fun x => N x ^ 2) := by
    apply (hNc.pow 2).integrable_of_hasCompactSupport
    change HasCompactSupport (N ^ 2)
    rw [pow_two]
    exact hNs.mul_right
  refine ⟨hΔc, hΔs, ?_⟩
  calc
    _ = ∫ x, N x ^ 2 + (2 * α * κ) * C x := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change Δ x = N x ^ 2 + (2 * α * κ) * C x
        dsimp only [Δ, E, N, C]
        linear_combination
          (2 * (α * w x - κ * Real.sin (ψ x) + κ * Real.sin (θ x))) * hFirst x
    _ = _ := by
      rw [integral_add hNi ((hCc.integrable_of_hasCompactSupport hCs).const_mul _),
        integral_const_mul, hC0, mul_zero, add_zero]

/-- Small compact perturbations orthogonal to translation have coercive actual energy excess. -/
theorem blochWall_nonlinear_energy_coercivity (η w : ℝ → ℝ) (α κ c δ : ℝ)
    (hα : 0 < α) (hκ : 0 < κ) (hδ0 : 0 ≤ δ) (hδ : δ < 2)
    (hη : ∀ x, HasDerivAt η (w x) x) (hw : Continuous w) (hηs : HasCompactSupport η)
    (hAmplitude : ∀ x, |η x| ≤ δ) :
    let θ := fun x : ℝ => 2 * Real.arctan (Real.exp (κ / α * (x - c)))
    let ψ := fun x => θ x + η x
    let E (φ φ' : ℝ → ℝ) := fun x => α ^ 2 * φ' x ^ 2 + κ ^ 2 * Real.sin (φ x) ^ 2
    let Δ := fun x => E ψ (fun y => deriv θ y + w y) x - E θ (deriv θ) x
    let N := fun x => α * w x - κ * (Real.sin (ψ x) - Real.sin (θ x))
    (∫ x, η x * deriv θ x = 0) →
      (∫ x, Δ x) = (∫ x, N x ^ 2) ∧
      Tendsto (fun R : ℝ => ∫ x in -R..R, E ψ (fun y => deriv θ y + w y) x)
        atTop (𝓝 (4 * α * κ + ∫ x, Δ x)) ∧
      κ ^ 2 * (1 - δ / 2) ^ 2 * (∫ x, η x ^ 2) ≤ ∫ x, Δ x := by
  intro θ ψ E Δ N hOrth
  let v := deriv θ
  let A (x : ℝ) := α * w x - κ * Real.cos (θ x) * η x
  let B (x : ℝ) := κ * (Real.sin (ψ x) - Real.sin (θ x) - Real.cos (θ x) * η x)
  have hWall := blochWall_minimizer α κ hα hκ
  have hd (x : ℝ) : HasDerivAt θ (κ / α * Real.sin (θ x)) x := by
    have h := hWall.2.2.1 (x - c)
    have hShift : HasDerivAt (fun t : ℝ => t - c) 1 x := (hasDerivAt_id x).sub_const c
    simpa only [θ, Function.comp_def, id_eq, mul_one] using h.comp x hShift
  have hθ (x : ℝ) : HasDerivAt θ (v x) x := (hd x).congr_deriv (hd x).deriv.symm
  have hFirst (x : ℝ) : α * v x = κ * Real.sin (θ x) := by
    change α * deriv θ x = _
    rw [(hd x).deriv]
    field_simp [hα.ne'] <;> ring
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hvc : Continuous v := by
    have hV : v = fun x => κ / α * Real.sin (θ x) := funext fun x => (hd x).deriv
    rw [hV]
    exact (Real.continuous_sin.comp hθc).const_mul _
  have hηc : Continuous η := continuous_iff_continuousAt.mpr fun x => (hη x).continuousAt
  have hψc : Continuous ψ := hθc.add hηc
  obtain ⟨hΔc, hΔs, hIdentity⟩ :=
    bloch_nonlinear_energy_identity θ v η w α κ hθ hvc hη hw hηs hFirst
  have hExit {x : ℝ} (hx : x ∉ tsupport η) : η x = 0 ∧ w x = 0 := by
    exact ⟨image_eq_zero_of_notMem_tsupport hx, (hη x).deriv.symm.trans (deriv_of_notMem_tsupport hx)⟩
  have hAc : Continuous A := by dsimp only [A]; fun_prop
  have hNc : Continuous N := by dsimp only [N]; fun_prop
  have hBc : Continuous B := by dsimp only [B]; fun_prop
  have hAs : HasCompactSupport A := by
    apply bloch_compact_of_vanishes_off hηs
    intro x hx
    obtain ⟨he, hd'⟩ := hExit hx
    simp only [A, he, hd', mul_zero, sub_self]
  have hNs : HasCompactSupport N := by
    apply bloch_compact_of_vanishes_off hηs
    intro x hx
    obtain ⟨he, hd'⟩ := hExit hx
    simp only [N, ψ, he, hd', add_zero, sub_self, mul_zero]
  have hBs : HasCompactSupport B := by
    apply bloch_compact_of_vanishes_off hηs
    intro x hx
    simp only [B, ψ, (hExit hx).1, add_zero, sub_self, mul_zero, sub_zero]
  have hLinear : κ ^ 2 * (∫ x, η x ^ 2) ≤ ∫ x, A x ^ 2 :=
    blochWall_coercive_orthogonal_compact θ η w α κ c hα hκ rfl hη hw hηs hOrth
  have hSmall (x : ℝ) : |B x| ≤ (κ * δ / 2) * |η x| := by
    have hSq : η x ^ 2 ≤ δ * |η x| := by
      calc
        η x ^ 2 = |η x| * |η x| := by rw [← pow_two, sq_abs]
        _ ≤ δ * |η x| := mul_le_mul_of_nonneg_right (hAmplitude x) (abs_nonneg _)
    calc
      |B x| ≤ κ * (η x ^ 2 / 2) := by
        dsimp only [B, ψ]
        rw [abs_mul, abs_of_pos hκ]
        apply mul_le_mul_of_nonneg_left _ hκ.le
        simpa only [mul_comm (Real.cos (θ x)) (η x)] using bloch_sine_remainder (θ x) (η x)
      _ ≤ (κ * δ / 2) * |η x| := by
        calc
          _ ≤ κ * ((δ * |η x|) / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSq (by norm_num)) hκ.le
          _ = _ := by ring
  have hNorm := bloch_nonlinear_defect_bound η A N B κ δ hκ hδ0 hδ
    (hηc.memLp_of_hasCompactSupport hηs) (hAc.memLp_of_hasCompactSupport hAs)
    (hNc.memLp_of_hasCompactSupport hNs) (hBc.memLp_of_hasCompactSupport hBs)
    hLinear (fun x => by dsimp only [A, N, B]; ring) hSmall
  have hShiftTop : Tendsto (fun x : ℝ => x - c) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right _ (-c) tendsto_id
  have hShiftBot : Tendsto (fun x : ℝ => x - c) atBot atBot := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right _ (-c) tendsto_id
  have hTop : Tendsto θ atTop (𝓝 Real.pi) := hWall.2.1.comp hShiftTop
  have hBot : Tendsto θ atBot (𝓝 0) := hWall.1.comp hShiftBot
  have hReference : Tendsto (fun R : ℝ => ∫ x in -R..R, E θ v x) atTop (𝓝 (4 * α * κ)) :=
    (blochWall_energy_eq_iff_first_order θ v α κ hθ hvc hBot hTop).2 hFirst
  have hLimit :
      Tendsto (fun R : ℝ => ∫ x in -R..R, E ψ (fun y => v y + w y) x)
        atTop (𝓝 (4 * α * κ + ∫ x, Δ x)) := by
    refine (hReference.add tendsto_const_nhds).congr' ?_
    filter_upwards [bloch_compact_interval_eventually hΔs] with R hD
    have hBasec : Continuous (E θ v) := by dsimp only [E]; fun_prop
    have hPc : Continuous (E ψ (fun y => v y + w y)) := by dsimp only [E]; fun_prop
    change (∫ x in -R..R, E θ v x) + (∫ x, Δ x) =
      ∫ x in -R..R, E ψ (fun y => v y + w y) x
    rw [← hD]
    change (∫ x in -R..R, E θ v x) +
      (∫ x in -R..R, E ψ (fun y => v y + w y) x - E θ v x) =
        ∫ x in -R..R, E ψ (fun y => v y + w y) x
    rw [intervalIntegral.integral_sub (hPc.intervalIntegrable _ _) (hBasec.intervalIntegrable _ _)]
    ring
  refine ⟨hIdentity, hLimit, ?_⟩
  rw [hIdentity]
  exact hNorm

end Coelestis.MaterialsResponse
