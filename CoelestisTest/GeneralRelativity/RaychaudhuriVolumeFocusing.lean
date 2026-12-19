import Coelestis.GeneralRelativity.RaychaudhuriVolumeFocusing

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Set

-- A one-dimensional transverse separation closes at unit time.
example : ∃ s ∈ Ioc (0 : ℝ) 1, (1 - s) = 0 := by
  let J : ℝ → ℝ := fun s => 1 - s
  let θ : ℝ → ℝ := fun s => -1 / (1 - s)
  have hθ0 : θ 0 = -1 := by norm_num [θ]
  have hTime : (1 : ℝ) / (-θ 0) = 1 := by rw [hθ0]; norm_num
  have hJ (s : ℝ) : HasDerivAt J (-1) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s) using 1 <;> first | rfl | norm_num
  have hDenom (s : ℝ) (hs : s ∈ Ico 0 (1 / (-θ 0))) : 1 - s ≠ 0 := by
    rw [hTime] at hs
    exact (sub_pos.mpr hs.2).ne'
  have result := raychaudhuri_volume_jacobian_vanishes J θ (fun s => -(θ s ^ 2)) 1
    (by norm_num) (by rw [hθ0]; norm_num) (by norm_num [J])
    (continuousOn_const.sub continuousOn_id)
    (fun s hs => sub_nonneg.mpr (by rw [hTime] at hs; exact hs.2))
    (fun s hs _ => by
      convert hJ s using 1
      dsimp [J, θ]
      field_simp [hDenom s hs])
    (fun s hs _ => by
      convert (hasDerivAt_const s (-1 : ℝ)).div (hJ s) (hDenom s hs) using 1
      dsimp [J, θ]
      field_simp [hDenom s hs]
      ring)
    (fun _ _ _ => by rw [div_one])
  simpa only [hTime, J] using result

end Coelestis.GeneralRelativity
