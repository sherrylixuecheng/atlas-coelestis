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

/-- Two transverse dimensions (`m = 2`) with initial expansion `θ₀ = −3`: the Raychaudhuri
equality profile `θ = −3/(1 − 3s/2)`, `J = (1 − 3s/2)²` focuses by `m/(−θ₀) = 2/3`.
The theorem, applied to this profile, gives a zero of the Jacobian in `(0, 2/3]`. -/
example : ∃ s ∈ Ioc (0 : ℝ) (2 / 3), (1 - 3 / 2 * s) ^ 2 = 0 := by
  let J : ℝ → ℝ := fun s => (1 - 3 / 2 * s) ^ 2
  let θ : ℝ → ℝ := fun s => -3 / (1 - 3 / 2 * s)
  let θ' : ℝ → ℝ := fun s => -(9 / 2) / (1 - 3 / 2 * s) ^ 2
  have hθ0 : θ 0 = -3 := by norm_num [θ]
  have hTime : (2 : ℝ) / (-θ 0) = 2 / 3 := by rw [hθ0]; norm_num
  have hLin (s : ℝ) : HasDerivAt (fun s : ℝ => 1 - 3 / 2 * s) (-(3 / 2)) s := by
    have h := ((hasDerivAt_id s).const_mul (3 / 2 : ℝ)).const_sub (1 : ℝ)
    simp only [id, mul_one] at h
    exact h
  have hDenom (s : ℝ) (hs : s ∈ Ico 0 (2 / (-θ 0))) : 1 - 3 / 2 * s ≠ 0 := by
    rw [hTime] at hs
    have h2 := hs.2
    exact (show 0 < 1 - 3 / 2 * s by linarith).ne'
  have hJcont : Continuous J := by fun_prop
  have result := raychaudhuri_volume_jacobian_vanishes J θ θ' 2 (by norm_num)
    (by rw [hθ0]; norm_num) (by norm_num [J]) hJcont.continuousOn
    (fun s _ => sq_nonneg _)
    (fun s hs _ => by
      have h := (hLin s).pow 2
      convert h using 1
      dsimp [J, θ]
      have hd := hDenom s hs
      field_simp)
    (fun s hs _ => by
      have h := (hasDerivAt_const s (-3 : ℝ)).div (hLin s) (hDenom s hs)
      convert h using 1
      dsimp [θ']
      ring)
    (fun s hs _ => by
      apply le_of_eq
      dsimp [θ, θ']
      have hd := hDenom s hs
      field_simp
      ring)
  simpa only [hTime, J] using result

end Coelestis.GeneralRelativity
