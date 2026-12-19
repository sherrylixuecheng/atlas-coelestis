import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Volume collapse from the Raychaudhuri inequality (GR-47)

For a continuous nonnegative transverse volume Jacobian along a congruence,
assume the evolution law J′ = θ J where the Jacobian is positive. A negative
initial expansion and the Raychaudhuri inequality θ′ ≤ −θ²/m force the
Jacobian to vanish by time m/|θ(0)|. The proof compares the volume root
J^(1/m) with its initial tangent. The scalar evolution law is a hypothesis;
construction of the geodesic congruence and global causal hypotheses lie outside
this result.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- The transverse volume vanishes no later than the focusing bound. -/
theorem raychaudhuri_volume_jacobian_vanishes
    (J θ θ' : ℝ → ℝ) (m : ℝ) (hm : 0 < m) (hInitial : θ 0 < 0)
    (hJInitial : 0 < J 0)
    (hContinuous : ContinuousOn J (Set.Icc 0 (m / (-θ 0))))
    (hNonnegative : ∀ s ∈ Set.Icc 0 (m / (-θ 0)), 0 ≤ J s)
    (hVolume : ∀ s ∈ Set.Ico 0 (m / (-θ 0)), 0 < J s →
      HasDerivAt J (θ s * J s) s)
    (hExpansion : ∀ s ∈ Set.Ico 0 (m / (-θ 0)), 0 < J s →
      HasDerivAt θ (θ' s) s)
    (hRaychaudhuri : ∀ s ∈ Set.Ico 0 (m / (-θ 0)), 0 < J s →
      θ' s ≤ -(θ s ^ 2) / m) :
    ∃ s ∈ Set.Ioc 0 (m / (-θ 0)), J s = 0 := by
  let T := m / (-θ 0)
  have hT : 0 < T := div_pos hm (neg_pos.mpr hInitial)
  by_contra! hNoZero
  have hPositive (s : ℝ) (hs : s ∈ Set.Icc 0 T) : 0 < J s := by
    rcases hs.1.eq_or_lt with hsZero | hsPos
    · simpa [← hsZero] using hJInitial
    · exact lt_of_le_of_ne (hNonnegative s hs) (Ne.symm (hNoZero s ⟨hsPos, hs.2⟩))
  let A (s : ℝ) := J s ^ (1 / m)
  let B (s : ℝ) := θ s / m * A s
  have hA (s : ℝ) (hs : s ∈ Set.Ico 0 T) : HasDerivAt A (B s) s := by
    have hPos := hPositive s ⟨hs.1, hs.2.le⟩
    have hCoeff : (1 / m * J s ^ (1 / m - 1)) * (θ s * J s) = B s := by
      dsimp [B, A]
      rw [Real.rpow_sub_one hPos.ne']
      field_simp
    rw [← hCoeff]
    exact (Real.hasDerivAt_rpow_const (p := 1 / m) (Or.inl hPos.ne')).comp s
      (hVolume s hs hPos)
  let D (s : ℝ) := (θ' s + θ s ^ 2 / m) * (A s / m)
  have hB (s : ℝ) (hs : s ∈ Set.Ico 0 T) : HasDerivAt B (D s) s := by
    have hPos := hPositive s ⟨hs.1, hs.2.le⟩
    convert ((hExpansion s hs hPos).div_const m).mul (hA s hs) using 1
    dsimp [D, B]
    ring
  have hAnti : AntitoneOn B (Set.Ico 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
      (fun s hs => (hB s hs).continuousAt.continuousWithinAt)
    · rw [interior_Ico]
      exact fun s hs => (hB s ⟨hs.1.le, hs.2⟩).hasDerivWithinAt
    · rw [interior_Ico]
      intro s hs
      have hθ := hRaychaudhuri s ⟨hs.1.le, hs.2⟩ (hPositive s ⟨hs.1.le, hs.2.le⟩)
      rw [neg_div] at hθ
      exact mul_nonpos_of_nonpos_of_nonneg ((le_neg_iff_add_nonpos_right).mp hθ)
        (div_nonneg (Real.rpow_nonneg (hNonnegative s ⟨hs.1.le, hs.2.le⟩) _) hm.le)
  have hAContinuous : ContinuousOn A (Set.Icc 0 T) :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / m)).comp_continuousOn hContinuous
  obtain ⟨s, hs, hSlope⟩ := exists_hasDerivAt_eq_slope A B hT hAContinuous
    (fun s hs => hA s ⟨hs.1.le, hs.2⟩)
  have hBound := hAnti ⟨le_rfl, hT⟩ ⟨hs.1.le, hs.2⟩ hs.1.le
  rw [hSlope, sub_zero, div_le_iff₀ hT] at hBound
  have hTangent : B 0 * T = -A 0 := by
    dsimp [B, T]
    field_simp [hInitial.ne]
  have hFinal := Real.rpow_pos_of_pos (hPositive T ⟨hT.le, le_rfl⟩) (1 / m)
  change 0 < A T at hFinal
  linarith

end Coelestis.GeneralRelativity
