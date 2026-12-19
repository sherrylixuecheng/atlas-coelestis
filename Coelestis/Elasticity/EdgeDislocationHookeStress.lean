import Coelestis.Elasticity.EdgeDislocationDisplacementJump

/-!
# EA-20 · Hooke stress of the edge-dislocation displacement

Differentiate the charted Volterra displacement off the cut. Its
locally constant angle offset has zero gradient. Infinitesimal isotropic
plane strain gives the Cartesian edge stress with the classical prefactor,
including the out-of-plane normal stress. The displacement formula is the
input; core mechanics and existence of the displacement from boundary
conditions are outside this calculation.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Elasticity

private theorem edge_chart_gradients (b ν x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hν : ν ≠ 1) :
    let r := x ^ 2 + y ^ 2
    let M := b / (2 * Real.pi)
    deriv (fun s => edgeDisplacementX b ν s y) x =
        M * (-y / r + y * (y ^ 2 - x ^ 2) / (2 * (1 - ν) * r ^ 2)) ∧
    deriv (edgeDisplacementX b ν x) y =
        M * (x / r + x * (x ^ 2 - y ^ 2) / (2 * (1 - ν) * r ^ 2)) ∧
    deriv (fun s => edgeDisplacementY b ν s y) x =
        -M * ((1 - 2 * ν) * x / (2 * (1 - ν) * r) + x * y ^ 2 / ((1 - ν) * r ^ 2)) ∧
    deriv (edgeDisplacementY b ν x) y =
        -M * ((1 - 2 * ν) * y / (2 * (1 - ν) * r) - x ^ 2 * y / ((1 - ν) * r ^ 2)) := by
  let r := x ^ 2 + y ^ 2
  let M := b / (2 * Real.pi)
  have hr : r ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)).ne'
  have hv : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.symm
  have hs : 1 + (y / x) ^ 2 ≠ 0 := by positivity
  dsimp only [r] at hr
  have hR_x := ((hasDerivAt_id' x).pow 2).add_const (y ^ 2)
  have hR_y := ((hasDerivAt_id' y).pow 2).const_add (x ^ 2)
  have hdX : 2 * (1 - ν) * r ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hv) hr
  have hdY : 4 * (1 - ν) * r ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hv) hr
  have hfracX_x := ((hasDerivAt_id' x).mul_const y).div (hR_x.const_mul (2 * (1 - ν))) hdX
  have hfracX_y := ((hasDerivAt_id' y).const_mul x).div (hR_y.const_mul (2 * (1 - ν))) hdX
  have hfracY_x := (((hasDerivAt_id' x).pow 2).sub_const (y ^ 2)).div
    (hR_x.const_mul (4 * (1 - ν))) hdY
  have hfracY_y := (((hasDerivAt_id' y).pow 2).const_sub (x ^ 2)).div
    (hR_y.const_mul (4 * (1 - ν))) hdY
  have hArctan_x := (Real.hasDerivAt_arctan (y / x)).comp x
    ((hasDerivAt_const x y).div (hasDerivAt_id' x) hx)
  have hArctan_y := (Real.hasDerivAt_arctan (y / x)).comp y ((hasDerivAt_id' y).div_const x)
  let s : ℝ := if 0 ≤ y then Real.pi else -Real.pi
  have hloc : (edgeDisplacementX b ν x) =ᶠ[𝓝 y]
      fun t => M * (Real.arctan (t / x) + s + x * t / (2 * (1 - ν) * (x ^ 2 + t ^ 2))) := by
    rcases lt_or_gt_of_ne hy with hp | hp
    · filter_upwards [gt_mem_nhds hp] with t ht
      simp [edgeDisplacementX, s, M, not_le_of_gt hp, not_le_of_gt ht]
    · filter_upwards [lt_mem_nhds hp] with t ht
      simp [edgeDisplacementX, s, M, hp.le, ht.le]
  have hxX := (((hArctan_x.add_const s).add hfracX_x).const_mul M).deriv
  have hyX := (((hArctan_y.add_const s).add hfracX_y).const_mul M).deriv
  have hxY := ((((hR_x.log hr).const_mul ((1 - 2 * ν) / (4 * (1 - ν)))).add
    hfracY_x).const_mul (-M)).deriv
  have hyY := ((((hR_y.log hr).const_mul ((1 - 2 * ν) / (4 * (1 - ν)))).add
    hfracY_y).const_mul (-M)).deriv
  simp only [Pi.pow_apply, Pi.add_apply, Pi.div_apply, Function.comp_def, id_eq] at hxX hyX hxY hyY
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold edgeDisplacementX
    dsimp only [M, s] at hxX
    rw [hxX]
    dsimp [r, M]
    field_simp [hx, hr, hv, hs, Real.pi_ne_zero] <;> ring
  · rw [hloc.deriv_eq, hyX]
    dsimp [r, M]
    field_simp [hx, hr, hv, hs, Real.pi_ne_zero] <;> ring
  · simp only [edgeDisplacementY, neg_div]
    dsimp only [M] at hxY
    rw [hxY]
    dsimp [r, M]
    field_simp [hr, hv, Real.pi_ne_zero] <;> ring
  · change deriv (fun t => edgeDisplacementY b ν x t) y = _
    simp only [edgeDisplacementY, neg_div]
    dsimp only [M] at hyY
    rw [hyY]
    dsimp [r, M]
    field_simp [hr, hv, Real.pi_ne_zero] <;> ring

/-- Applying isotropic Hooke's law to the displacement gradient yields the
classical Cartesian normal and shear stresses in plane strain. -/
theorem edge_displacement_Hooke_stress (μ b ν x y : ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hν : ν < 1 / 2) :
    let εxx := deriv (fun s => edgeDisplacementX b ν s y) x
    let εyy := deriv (edgeDisplacementY b ν x) y
    let εxy := (deriv (edgeDisplacementX b ν x) y +
      deriv (fun s => edgeDisplacementY b ν s y) x) / 2
    let «λ» := 2 * μ * ν / (1 - 2 * ν)
    let C := μ * b / (2 * Real.pi * (1 - ν))
    let r := x ^ 2 + y ^ 2
    2 * μ * εxx + «λ» * (εxx + εyy) = -C * y * (3 * x ^ 2 + y ^ 2) / r ^ 2 ∧
    2 * μ * εyy + «λ» * (εxx + εyy) = C * y * (x ^ 2 - y ^ 2) / r ^ 2 ∧
    2 * μ * εxy = C * x * (x ^ 2 - y ^ 2) / r ^ 2 ∧
    «λ» * (εxx + εyy) = -2 * ν * C * y / r := by
  have hv : 1 - ν ≠ 0 := by linarith
  have hLam : 1 - 2 * ν ≠ 0 := by linarith
  have hr : x ^ 2 + y ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)).ne'
  obtain ⟨hxx, hxy, hyx, hyy⟩ := edge_chart_gradients b ν x y hx hy (by linarith)
  dsimp only at hxx hxy hyx hyy ⊢
  rw [hxx, hxy, hyx, hyy]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hv, hLam, hr, Real.pi_ne_zero] <;> ring

end Coelestis.Elasticity
