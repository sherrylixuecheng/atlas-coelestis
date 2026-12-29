import Coelestis.Astrophysics.BondiMonatomicEndpoint
import Coelestis.Astrophysics.BondiPolytropicLambdaLimits
import Mathlib.Topology.Compactness.Compact

/-!
# AC-16 · Fixed-radius convergence to the monatomic Bondi branch

Use the fixed Bondi radius scale rather than the varying sonic radius.
Eliminating the speed by conservation of critical mass flux gives a density
equation continuous even at zero density in the monatomic limit. The
positive flux excludes zero as a cluster point; subsonicity selects the
unique monatomic root.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- The normalized density equation after elimination of the inward speed.
Here x = rc∞²/(GM), k = λ/x², and y = ρ/ρ∞. Its final inequality
expresses that the speed is at most the sound speed. -/
def IsBondiNormalizedExteriorDensity (x γ k y : ℝ) : Prop :=
  0 < y ∧
    k ^ 2 / 2 + y ^ (γ + 1) / (γ - 1) = (1 / (γ - 1) + 1 / x) * y ^ 2 ∧
    k ^ 2 ≤ y ^ (γ + 1)

private theorem endpoint_density_unique (x : ℝ) (hx : 0 < x) {y z : ℝ}
    (hy : IsBondiNormalizedExteriorDensity x (5 / 3) ((1 / 4) / x ^ 2) y)
    (hz : IsBondiNormalizedExteriorDensity x (5 / 3) ((1 / 4) / x ^ 2) z) : y = z := by
  let k : ℝ := (1 / 4) / x ^ 2
  have hk : 0 < k := div_pos (by norm_num) (pow_pos hx 2)
  have recover (u : ℝ) (hu : IsBondiNormalizedExteriorDensity x (5 / 3) k u) :
      ∃ t A : ℝ, IsBondiMonatomicSubsonicRoot x t ∧ 0 < A ∧
        A ^ 2 = 1 / (2 * x * t) ∧ u = A ^ 3 := by
    let A := u ^ (1 / 3 : ℝ)
    let t := Real.sqrt (k / A ^ 4)
    have hA : 0 < A := Real.rpow_pos_of_pos hu.1 _
    have ht : 0 < t := Real.sqrt_pos.2 (div_pos hk (pow_pos hA 4))
    have huA : u = A ^ 3 := by
      dsimp only [A]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]
      norm_num
    have hPow : u ^ (8 / 3 : ℝ) = A ^ 8 := by
      dsimp only [A]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]
      congr 1
      push_cast
      ring
    have hMass : A ^ 4 * t ^ 2 = k := by
      dsimp only [t]
      rw [Real.sq_sqrt (div_pos hk (pow_pos hA 4)).le, mul_div_cancel₀ _ (pow_ne_zero 4 hA.ne')]
    have hkSq : k = (1 / (2 * x)) ^ 2 := by
      dsimp only [k]
      field_simp [hx.ne']
      norm_num
    have hAT : A ^ 2 * t = 1 / (2 * x) := by
      apply (sq_eq_sq₀ (mul_nonneg (sq_nonneg A) ht.le) (by positivity)).1
      calc
        _ = A ^ 4 * t ^ 2 := by ring
        _ = _ := hMass.trans hkSq
    have hASq : A ^ 2 = 1 / (2 * x * t) := by
      apply (eq_div_iff (mul_pos (mul_pos two_pos hx) ht).ne').2
      calc
        _ = (A ^ 2 * t) * (2 * x) := by ring
        _ = _ := by rw [hAT, one_div_mul_cancel (mul_pos two_pos hx).ne']
    have hSub : t ^ 4 ≤ 1 := by
      apply (mul_le_mul_iff_of_pos_left (pow_pos hA 8)).1
      calc
        _ = (A ^ 4 * t ^ 2) ^ 2 := by ring
        _ = k ^ 2 := by rw [hMass]
        _ ≤ _ := by
          have h := hu.2.2
          rw [show (5 / 3 : ℝ) + 1 = 8 / 3 by norm_num, hPow] at h
          simpa using h
    have hEnergy : k ^ 2 / 2 + (3 / 2 : ℝ) * u ^ (8 / 3 : ℝ) =
        (3 / 2 + 1 / x) * u ^ 2 := by
      have h := hu.2.1
      norm_num at h ⊢
      linarith only [h]
    rw [hPow, huA, ← hMass] at hEnergy
    have hNorm : A ^ 2 * (t ^ 4 + 3) = 2 / x + 3 := by
      apply mul_left_cancel₀ (pow_ne_zero 6 hA.ne')
      linear_combination 2 * hEnergy
    have hRootEq : t ^ 4 + 3 = 4 * t * (1 + 3 * x / 2) := by
      rw [hASq] at hNorm
      field_simp [hx.ne', ht.ne'] at hNorm
      linear_combination hNorm
    have htOne : t < 1 := by
      have htLe : t ≤ 1 := by
        by_contra! h
        exact hSub.not_gt (by simpa using pow_lt_pow_left₀ h zero_le_one (by decide : 4 ≠ 0))
      refine lt_of_le_of_ne htLe ?_
      intro h
      rw [h] at hRootEq
      linarith
    exact ⟨t, A, ⟨⟨ht, htOne⟩, hRootEq⟩, hA, hASq, huA⟩
  obtain ⟨t, A, hT, hA, hASq, hY⟩ := recover y hy
  obtain ⟨s, B, hS, hB, hBSq, hZ⟩ := recover z hz
  have hTS := (bondi_monatomic_subsonic_root_unique x hx).unique hT hS
  have hAB : A = B := (sq_eq_sq₀ hA.le hB.le).1 (by rw [hASq, hBSq, hTS])
  rw [hY, hZ, hAB]

/-- At fixed positive normalized radius, the exterior densities converge
to the density of any positive monatomic subsonic solution of the critical
normalized equations. -/
theorem bondi_normalized_density_tendsto_monatomic (x : ℝ) (hx : 0 < x)
    (y : ℝ → ℝ) (y₀ : ℝ)
    (hExterior : ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ),
      IsBondiNormalizedExteriorDensity x γ (bondiPolytropicLambda γ / x ^ 2) (y γ))
    (hMonatomic : IsBondiNormalizedExteriorDensity x (5 / 3) ((1 / 4) / x ^ 2) y₀) :
    Tendsto y (𝓝[<] (5 / 3 : ℝ)) (𝓝 y₀) := by
  let l := 𝓝[<] (5 / 3 : ℝ)
  let k (γ : ℝ) := bondiPolytropicLambda γ / x ^ 2
  let k₀ : ℝ := (1 / 4) / x ^ 2
  have hId : Tendsto (fun γ : ℝ => γ) l (𝓝 (5 / 3 : ℝ)) := nhdsWithin_le_nhds
  have hK : Tendsto k l (𝓝 k₀) :=
    bondi_polytropic_lambda_tendsto_monatomic.div_const (x ^ 2)
  have hk₀ : 0 < k₀ := div_pos (by norm_num) (pow_pos hx 2)
  let B : ℝ := 1 + 1 / x
  have hB : 1 ≤ B := by dsimp only [B]; linarith [one_div_pos.2 hx]
  have hRange : ∀ᶠ γ in l, y γ ∈ Icc 0 (B ^ 2) := by
    filter_upwards [hExterior, hId.eventually (Ioi_mem_nhds (show (3 / 2 : ℝ) < 5 / 3 by norm_num)),
      self_mem_nhdsWithin (s := Iio (5 / 3 : ℝ))] with γ h hLow hHigh
    have hδ : 0 < γ - 1 := by linarith
    refine ⟨h.1.le, ?_⟩
    have hExp : (y γ) ^ (γ + 1) = (y γ) ^ (γ - 1) * (y γ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add h.1]
      congr 1
      push_cast
      ring
    have hUpper : y γ ^ (γ + 1) / (γ - 1) ≤ (1 / (γ - 1) + 1 / x) * y γ ^ 2 := by
      linarith only [h.2.1, sq_nonneg (k γ)]
    have hScaled := mul_le_mul_of_nonneg_right hUpper hδ.le
    rw [div_mul_cancel₀ _ hδ.ne', hExp] at hScaled
    have hPower : y γ ^ (γ - 1) ≤ 1 + (γ - 1) / x := by
      apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos h.1)).1
      calc
        _ ≤ ((1 / (γ - 1) + 1 / x) * y γ ^ 2) * (γ - 1) := hScaled
        _ = _ := by field_simp [hδ.ne', hx.ne']
    have hBound : y γ ^ (γ - 1) ≤ B := by
      have hg : γ - 1 ≤ 1 := by linarith [mem_Iio.mp hHigh]
      exact hPower.trans (add_le_add_right (div_le_div_of_nonneg_right hg hx.le) 1)
    by_cases hOne : y γ ≤ 1
    · exact hOne.trans (by nlinarith [hB])
    · have hSqrt : Real.sqrt (y γ) ≤ B := by
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hOne)
          (by linarith [hLow])).trans hBound
      have hSquare := (sq_le_sq₀ (Real.sqrt_nonneg _) (zero_le_one.trans hB)).2 hSqrt
      simpa [Real.sq_sqrt h.1.le] using hSquare
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hRange ?_
  intro z hz hCluster
  let l' := l ⊓ comap y (𝓝 z)
  have : NeBot l' := by
    apply inf_neBot_iff_frequently_right.2
    intro p hp
    obtain ⟨s, hs, hsp⟩ := mem_comap.mp hp
    exact (mapClusterPt_iff_frequently.mp hCluster s hs).mono hsp
  have hId' := hId.mono_left (show l' ≤ l from inf_le_left)
  have hK' := hK.mono_left (show l' ≤ l from inf_le_left)
  have hY : Tendsto y l' (𝓝 z) := tendsto_iff_comap.2 inf_le_right
  have hExp : Tendsto (fun γ : ℝ => γ + 1) l' (𝓝 (8 / 3 : ℝ)) := by
    simpa only [show (5 / 3 : ℝ) + 1 = 8 / 3 by norm_num] using hId'.add_const 1
  have hPower := hY.rpow hExp (Or.inr (by norm_num))
  have hMinus : Tendsto (fun γ : ℝ => γ - 1) l' (𝓝 (2 / 3 : ℝ)) := by
    simpa only [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num] using hId'.sub_const 1
  have hK2 := hK'.pow 2
  have hSub : k₀ ^ 2 ≤ z ^ (8 / 3 : ℝ) :=
    le_of_tendsto_of_tendsto hK2 hPower ((hExterior.filter_mono (show l' ≤ l from inf_le_left)).mono
      fun _ h => h.2.2)
  have hzPos : 0 < z := by
    refine lt_of_le_of_ne hz.1 ?_
    intro hz0
    rw [← hz0, Real.zero_rpow (by norm_num : (8 / 3 : ℝ) ≠ 0)] at hSub
    exact (sq_pos_of_pos hk₀).not_ge hSub
  have hLeft :=
    (hK2.div_const 2).add (hPower.div hMinus (by norm_num))
  have hRight :=
    (((tendsto_const_nhds (x := (1 : ℝ))).div hMinus (by norm_num)).add_const (1 / x)).mul
      (hY.pow 2)
  have hEq := tendsto_nhds_unique_of_eventuallyEq hLeft hRight
    ((hExterior.filter_mono (show l' ≤ l from inf_le_left)).mono fun _ h => h.2.1)
  apply endpoint_density_unique x hx _ hMonatomic
  refine ⟨hzPos, ?_, ?_⟩
  · norm_num at hEq ⊢
    exact hEq
  · norm_num
    exact hSub

end Coelestis.Astrophysics
