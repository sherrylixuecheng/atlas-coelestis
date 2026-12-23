import Coelestis.MaterialsResponse.WannierMott

/-!
# Tests for MR-10 · Wannier–Mott exciton

1. **The hypotheses can hold together** (the statements are not vacuous), for a model exciton with
   reduced mass `μ = mₑ/10`, dielectric constant `ε = 10` and `e = 1`:
   * MR-10.1: the `1s` state (`N = l = 0`, `P = 1`) satisfies the hypotheses and is nonzero at
     every point;
   * MR-10.2: physlib's `1s` reduced radial function `u(r) = (r/a_X) e^(-r/a_X)` with
     `E = E_1 < 0` satisfies every hypothesis (twice differentiable, radial equation, regular at
     `0`, square integrable, nonzero).
2. **Known answers**: for that exciton `E_1 = 10⁻³ · E_1(hydrogen)`, `a_X / a₀ = 100`, and the
   `n = 2` level is a quarter of the `n = 1` level.
-/

namespace Coelestis.MaterialsResponse.Test

open QuantumMechanics Constants Space Filter Topology MeasureTheory Set

/-- Test 1a: the `1s` state of the exciton satisfies the hypotheses of MR-10.1 and is nonzero. -/
example (x : Space 3) (hx : x ≠ 0) :
    -((ℏ : ℝ) ^ 2 / (2 * (1 / 10))) *
        Δ (PhyslibAlpha.Hydrogen.boundState (exciton (1 / 10) 1 10 (by norm_num)) 0 0
          fun _ => 1) x
        - 1 ^ 2 / (10 * ‖x‖) *
          PhyslibAlpha.Hydrogen.boundState (exciton (1 / 10) 1 10 (by norm_num)) 0 0
            (fun _ => 1) x =
      excitonLevel (1 / 10) 1 10 1 *
        PhyslibAlpha.Hydrogen.boundState (exciton (1 / 10) 1 10 (by norm_num)) 0 0
          (fun _ => 1) x ∧
    PhyslibAlpha.Hydrogen.boundState (exciton (1 / 10) 1 10 (by norm_num)) 0 0 (fun _ => 1) x
      ≠ 0 := by
  have h := (exciton_boundState_eigen (μ := 1 / 10) (e := 1) (ε := 10) (by norm_num)
    (by norm_num) one_ne_zero 0 0 (P := fun _ => 1) contDiff_const (fun y => by simp)
    (fun y => ?_) hx).1
  · refine ⟨by simpa using h, ?_⟩
    simp [PhyslibAlpha.Hydrogen.boundState, PhyslibAlpha.Hydrogen.radialFactor,
      PhyslibAlpha.Hydrogen.laguerreScaled, PhyslibAlpha.eval_laguerre,
      PhyslibAlpha.laguerreCoeff, Real.exp_ne_zero]
  · rw [laplacian_eq_sum_snd_deriv]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∂[i] (fun _ : Space 3 => (1 : ℝ)) = fun _ => 0 :=
      funext fun z => Space.deriv_const 1 i
    rw [this, Space.deriv_const]

/-- The model exciton as a physlib hydrogen atom. -/
private noncomputable abbrev Hx : HydrogenAtom 3 := exciton (1 / 10) 1 10 (by norm_num)

/-- The inverse exciton Bohr radius. -/
private noncomputable abbrev cx : ℝ := (PhyslibAlpha.Hydrogen.bohrRadius Hx)⁻¹

private theorem cx_pos : 0 < cx := by
  have : 0 < Hx.k := by change (0 : ℝ) < 1 ^ 2 / 10; norm_num
  exact inv_pos.mpr (PhyslibAlpha.Hydrogen.bohrRadius_pos Hx this)

/-- physlib's `1s` reduced radial function in physical units is `(r/a_X) e^(-r/a_X)`. -/
private theorem radialFun_one_zero :
    PhyslibAlpha.Hydrogen.radialFun Hx 1 0 = fun r => cx * r * Real.exp (-(cx * r)) := by
  funext r
  simp [PhyslibAlpha.Hydrogen.radialFun, PhyslibAlpha.Hydrogen.radialU,
    PhyslibAlpha.Hydrogen.radialPoly, PhyslibAlpha.eval_laguerre, PhyslibAlpha.laguerreCoeff]

/-- Test 1b: the hypotheses of MR-10.2 hold together for the `1s` radial function. -/
example : ∃ (E : ℝ) (u : ℝ → ℝ), E < 0 ∧
    (∀ r, 0 < r → DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r) ∧
    (∀ r, 0 < r → -((ℏ : ℝ) ^ 2 / (2 * (1 / 10))) * deriv (deriv u) r +
      ((ℏ : ℝ) ^ 2 * (((0 : ℕ) : ℝ) * ((0 : ℕ) + 1)) / (2 * (1 / 10) * r ^ 2) -
        1 ^ 2 / (10 * r)) * u r = E * u r) ∧
    Tendsto u (𝓝[>] 0) (𝓝 0) ∧ IntegrableOn (fun r => u r ^ 2) (Ioi 0) ∧
    ∃ r, 0 < r ∧ u r ≠ 0 := by
  have hk : 0 < Hx.k := by change (0 : ℝ) < 1 ^ 2 / 10; norm_num
  have hc := cx_pos
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun r : ℝ => cx * r * Real.exp (-(cx * r)) := by fun_prop
  refine ⟨Hx.energyLevel 0, PhyslibAlpha.Hydrogen.radialFun Hx 1 0,
    Hx.energyLevel_neg (by norm_num) hk.ne' 0, fun r _ => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [radialFun_one_zero]
    refine ⟨hsmooth.differentiable (by simp) r, ?_⟩
    have := hsmooth.iterate_deriv 1
    exact (this.differentiable (by simp)) r
  · have h := PhyslibAlpha.Hydrogen.radialFun_schrodinger Hx hk (show 0 < 1 by norm_num) hr.ne'
    change -((ℏ : ℝ) ^ 2 / (2 * (1 / 10))) * _ +
      ((ℏ : ℝ) ^ 2 * (((0 : ℕ) : ℝ) * ((0 : ℕ) + 1)) / (2 * (1 / 10) * r ^ 2) - 1 ^ 2 / 10 / r) *
        _ = _ at h
    rw [show (1 : ℝ) ^ 2 / (10 * r) = 1 ^ 2 / 10 / r by rw [div_div]]
    simpa using h
  · rw [radialFun_one_zero]
    have hcont : Continuous fun r : ℝ => cx * r * Real.exp (-(cx * r)) := hsmooth.continuous
    have := hcont.tendsto 0
    simp only [mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  · rw [radialFun_one_zero]
    have hG := Real.GammaIntegral_convergent (s := 3) (by norm_num)
    have hG' := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.exp (-x) * x ^ ((3 : ℝ) - 1)) 0 (by positivity : 0 < 2 * cx)).mpr
      (by rw [mul_zero]; exact hG)
    refine IntegrableOn.congr_fun (hG'.const_mul (1 / 4)) (fun r hr => ?_) measurableSet_Ioi
    simp only
    rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [show -(2 * cx * r) = -(cx * r) + -(cx * r) by ring, Real.exp_add]
    ring
  · refine ⟨1, one_pos, ?_⟩
    rw [radialFun_one_zero]
    simp only [mul_one]
    exact mul_ne_zero hc.ne' (Real.exp_ne_zero _)

/-- Test 2a (known answer): with `μ = mₑ/10`, `ε = 10`, the ground level is `10⁻³` of hydrogen's. -/
example : excitonLevel (1 / 10) 1 10 1 = (1 / 1000) * excitonLevel 1 1 1 1 := by
  rw [(excitonLevel_scaling (μ := 1 / 10) (e := 1) (ε := 10) (mₑ := 1) (by norm_num)
    (by norm_num) one_ne_zero one_pos).1 1]
  norm_num

/-- Test 2b (known answer): `a_X / a₀ = ε mₑ / μ = 100`. -/
example : excitonBohrRadius (1 / 10) 1 10 / bohrRadius₀ 1 1 = 100 := by
  rw [(wannierMott_ratio (μ := 1 / 10) (e := 1) (ε := 10) (mₑ := 1) (by norm_num)
    (by norm_num) one_ne_zero one_pos).1]
  norm_num

/-- Test 2c (known answer): `E_2 = E_1 / 4`. -/
example (μ e ε : ℝ) : excitonLevel μ e ε 2 = excitonLevel μ e ε 1 / 4 := by
  simp only [excitonLevel]
  push_cast
  ring

end Coelestis.MaterialsResponse.Test
