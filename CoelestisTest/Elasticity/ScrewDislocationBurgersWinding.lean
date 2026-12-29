import CoelestisStatements.Elasticity.ScrewDislocationBurgersWinding

/-!
# EA-05 · Reversed Burgers circuit

A clockwise unit circle never meets the screw core. Its topological
winding is −1, so its actual signed gradient circulation for b=1 is −1.
-/

namespace Coelestis.Elasticity

open Set unitInterval

example :
    screwBurgersCirculation 1
      (fun t : ℝ => Complex.exp (((-t * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) = -1 := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := mul_pos two_pos Real.pi_pos
  letI : Fact (0 < T) := ⟨hT⟩
  let z : ℝ → ℂ := fun t => Complex.exp (((-t * T : ℝ) : ℂ) * Complex.I)
  have hz : ContDiff ℝ 1 z := by
    change ContDiff ℝ 1 (fun t : ℝ => Complex.exp (((-t * T : ℝ) : ℂ) * Complex.I))
    apply ContDiff.cexp
    apply ContDiff.mul ?_ contDiff_const
    have hReal : ContDiff ℝ 1 (fun t : ℝ => -t * T) :=
      contDiff_id.neg.mul contDiff_const
    exact Complex.ofRealCLM.contDiff.comp hReal
  have hz0 : z 0 = 1 := by simp [z]
  have hz1 : z 1 = 1 := by
    have hExp : Complex.exp ((T : ℂ) * Complex.I) = 1 := by
      simpa only [T, Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
    change Complex.exp (((-(1 : ℝ) * T : ℝ) : ℂ) * Complex.I) = 1
    rw [neg_mul, one_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg, hExp, inv_one]
  let p : Path (0 : AddCircle T) 0 := AddCircle.zsmulLoop T 0 (-1)
  have hp : ScrewBurgersCircleRep z p := by
    intro t
    have hpApply : p t = ((-(t.val * T) : ℝ) : AddCircle T) := by
      change (-1 : ℤ) • ((t.val * T : ℝ) : AddCircle T) + ((0 : ℝ) : AddCircle T) = _
      rw [neg_one_zsmul, AddCircle.coe_zero, add_zero, AddCircle.coe_neg]
    have hnorm : ‖z t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [hpApply, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_self hT.ne', one_mul]
    change Complex.exp (((-(t.val * T) : ℝ) : ℂ) * Complex.I) =
      (z t / z 0) / (‖z t / z 0‖ : ℂ)
    rw [hz0, div_one, hnorm, Complex.ofReal_one, div_one]
    simp only [z, neg_mul]
  have hw : AddCircle.windingNumber (.of (.mk p)) = -1 :=
    AddCircle.windingNumber_zsmulLoop (p := T) 0 (-1)
  have h := (screw_burgers_circulation_winding 1 z hz (hz1.trans hz0.symm)
    (fun t _ => Complex.exp_ne_zero _)).2 p hp
  norm_num [hw] at h
  exact h

end Coelestis.Elasticity
