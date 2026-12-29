import Coelestis.Elasticity.EshelbyEllipsoidExteriorCoordinate
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# EA-14 · Smooth continuation of the exterior confocal coordinate at the interface

Near an interface point of a positive-semiaxis ellipsoid, the scalar
confocal equation has a smooth signed solution with value zero at the
interface. On the exterior this local solution agrees with the actual
nonnegative lower cutoff. The continuation can be used to study traces
of exterior differentiations of confocal volume potentials.
See Di Fratta, DOI 10.1098/rspa.2016.0197.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped ContDiff Topology

namespace Coelestis.Elasticity

/-- The actual exterior cutoff has a smooth signed continuation at every ellipsoid interface point. -/
theorem eshelby_ellipsoid_confocal_signed_extension (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 = 1) :
    ∃ ψ : (Fin 3 → ℝ) → ℝ, ContDiffAt ℝ ∞ ψ x ∧ ψ x = 0 ∧
      (∀ᶠ y in 𝓝 x, eshelbyConfocalLevel a y (ψ y) = 1) ∧
      (∀ᶠ y in 𝓝 x, 1 < eshelbyConfocalLevel a y 0 → ψ y = eshelbyExteriorConfocalParameter a y) := by
  let X := Fin 3 → ℝ
  let F (q : X × ℝ) := eshelbyConfocalLevel a q.1 q.2
  let B := ∑ i, x i ^ 2 / (a i ^ 2) ^ 2
  have hX : x ≠ 0 := by
    intro h
    norm_num [h, eshelbyConfocalLevel] at hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hX (funext h)
  have hB : 0 < B := by
    apply Finset.sum_pos'
    · intro j _
      exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact ⟨i, Finset.mem_univ i,
        div_pos (sq_pos_of_ne_zero hi) (sq_pos_of_pos (sq_pos_of_pos (ha i)))⟩
  have hF : ContDiffAt ℝ ∞ F (x, 0) := by
    unfold F eshelbyConfocalLevel
    apply ContDiffAt.sum
    intro j _
    have hp : ContDiffAt ℝ ∞ (fun q : X × ℝ => q.1 j) (x, 0) :=
      ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).comp contDiff_fst).contDiffAt
    have hs : ContDiffAt ℝ ∞ (fun q : X × ℝ => a j ^ 2 + q.2) (x, 0) :=
      contDiffAt_const.add contDiff_snd.contDiffAt
    exact (hp.pow 2).div hs (by simpa only [add_zero] using (sq_pos_of_pos (ha j)).ne')
  have hS (j : Fin 3) : HasDerivAt (fun t : ℝ => x j ^ 2 / (a j ^ 2 + t))
      (-(x j ^ 2 / (a j ^ 2) ^ 2)) 0 := by
    have hDen : HasDerivAt (fun t : ℝ => a j ^ 2 + t) 1 0 := (hasDerivAt_id' 0).const_add _
    have hD := ((hasDerivAt_const (0 : ℝ) (x j ^ 2)).fun_div hDen
      (by simpa only [add_zero] using (sq_pos_of_pos (ha j)).ne'))
    simpa only [zero_mul, mul_one, zero_sub, neg_div, add_zero] using hD
  have hT : HasDerivAt (fun t => F (x, t)) (-B) 0 := by
    rw [show -B = ∑ i, -(x i ^ 2 / (a i ^ 2) ^ 2) by simp [B]]
    exact HasDerivAt.fun_sum (fun j _ => hS j)
  let R := fderiv ℝ F (x, 0) ∘L ContinuousLinearMap.inr ℝ X ℝ
  have hR₁ : R 1 = -B := by
    have hPath : HasDerivAt (fun t : ℝ => (x, t)) ((0 : X), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id' 0)
    have hd := (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hPath
    exact hd.unique hT
  have hR : R = (-B) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro t
    calc
      R t = R (t • (1 : ℝ)) := by simp
      _ = (-B) * t := by rw [map_smul, hR₁, smul_eq_mul, mul_comm]
      _ = _ := rfl
  let G : ℝ →L[ℝ] ℝ := (-B)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hRG : R ∘L G = ContinuousLinearMap.id ℝ ℝ := by
    rw [hR]
    ext
    simp [G, smul_eq_mul, hB.ne']
  have hGR : G ∘L R = ContinuousLinearMap.id ℝ ℝ := by
    rw [hR]
    ext
    simp [G, smul_eq_mul, hB.ne']
  have hInv : R.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hRG hGR
  have hN : (∞ : ℕ∞ω) ≠ 0 := by simp
  let ψ := hF.implicitFunction hN hInv
  refine ⟨ψ, hF.contDiffAt_implicitFunction hN hInv,
    hF.implicitFunction_apply_self hN hInv, ?_, ?_⟩
  · filter_upwards [hF.eventually_apply_implicitFunction hN hInv] with y hy
    exact hy.trans hx
  · obtain ⟨hZero, hC⟩ := eshelby_confocal_parameter_continuousAt_of_level_le_one a x ha hx.le
    have hPair : Tendsto (fun y => (y, eshelbyExteriorConfocalParameter a y)) (𝓝 x) (𝓝 (x, (0 : ℝ))) := by
      simpa only [hZero, id_eq] using tendsto_id.prodMk_nhds hC
    filter_upwards [hPair.eventually (hF.eventually_apply_eq_iff_implicitFunction hN hInv)] with y hy hyEx
    obtain ⟨_, hRoot, _⟩ := eshelby_exterior_confocal_parameter_unique a y ha hyEx
    exact hy.mp (hRoot.trans hx.symm)

end Coelestis.Elasticity
