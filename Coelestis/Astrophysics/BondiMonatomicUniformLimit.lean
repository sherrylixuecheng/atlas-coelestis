import Coelestis.Astrophysics.BondiMonatomicPhysicalLimit
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# AC-16 · Uniform convergence to the monatomic Bondi fields

On any closed interval of positive radii, the selected critical polytropic
fields converge uniformly to the critical monatomic density and speed.
Subsonic Bernoulli roots are strictly ordered by density, and strict
subsonicity of the endpoint supplies local bounds uniform in radius.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

private noncomputable def exteriorEnergy (γ k y : ℝ) : ℝ :=
  k ^ 2 / (2 * y ^ 2) + y ^ (γ - 1) / (γ - 1)

private theorem exteriorEnergy_lt (γ k a b : ℝ) (hγ : 1 < γ)
    (ha : 0 < a) (hab : a < b) (hSub : k ^ 2 ≤ a ^ (γ + 1)) :
    exteriorEnergy γ k a < exteriorEnergy γ k b := by
  have hδ : 0 < γ - 1 := sub_pos.mpr hγ
  have hSmooth (z : ℝ) (hz : 0 < z) :
      HasDerivAt (exteriorEnergy γ k) ((z ^ (γ + 1) - k ^ 2) / z ^ 3) z := by
    have hK := (hasDerivAt_const z (k ^ 2 / 2)).div ((hasDerivAt_id z).pow 2)
      (pow_ne_zero 2 hz.ne')
    have hPressure := (Real.hasDerivAt_rpow_const (x := z) (p := γ - 1) (Or.inl hz.ne')).div_const
      (γ - 1)
    have hPow : z ^ (γ - 1 - 1) * z ^ (3 : ℕ) = z ^ (γ + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hz]
      congr 1
      push_cast
      ring
    have hFun : exteriorEnergy γ k =
        fun u => (k ^ 2 / 2) / u ^ 2 + u ^ (γ - 1) / (γ - 1) := by
      funext u
      rw [exteriorEnergy, div_div]
    rw [hFun]
    apply (hK.fun_add hPressure).congr_deriv
    simp [id_eq, hδ.ne']
    field_simp [hz.ne', hδ.ne']
    linear_combination hPow
  have hMono : StrictMonoOn (exteriorEnergy γ k) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    · intro z hz
      exact (hSmooth z (ha.trans_le hz.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro z hz
      have hPos : 0 < z := ha.trans hz.1
      rw [(hSmooth z hPos).deriv]
      exact div_pos (sub_pos.mpr (hSub.trans_lt
        (Real.rpow_lt_rpow ha.le hz.1 (by linarith)))) (pow_pos hPos 3)
  exact hMono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

private theorem exteriorEnergy_le (γ k a b : ℝ) (hγ : 1 < γ)
    (ha : 0 < a) (hab : a ≤ b) (hSub : k ^ 2 ≤ a ^ (γ + 1)) :
    exteriorEnergy γ k a ≤ exteriorEnergy γ k b := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
  · exact (exteriorEnergy_lt γ k a b hγ ha h hSub).le

private theorem normalized_state (p : BondiPhysicalParameters) (r γ lam d u : ℝ)
    (hr : 0 < r) (hγ : 1 < γ) (hd : 0 < d)
    (hFlux : 4 * Real.pi * r ^ 2 * d * u =
      4 * Real.pi * lam * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3)
    (hBern : u ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf d / (γ - 1) - p.G * p.M / r =
      p.c ^ 2 / (γ - 1))
    (hSub : u ^ 2 < bondiSoundSq γ p.c p.ρinf d) :
    let x := r * p.c ^ 2 / (p.G * p.M)
    let Y := d / p.ρinf
    let U := u / p.c
    let K := lam / x ^ 2
    U * Y = K ∧ exteriorEnergy γ K Y = 1 / (γ - 1) + 1 / x ∧ K ^ 2 < Y ^ (γ + 1) := by
  let x := r * p.c ^ 2 / (p.G * p.M)
  let Y := d / p.ρinf
  let U := u / p.c
  let K := lam / x ^ 2
  let scale := 4 * Real.pi * r ^ 2 * p.ρinf * p.c
  have hScale : 0 < scale := by dsimp [scale]; positivity [hr, p.hρinf, p.hc]
  have hY : 0 < Y := div_pos hd p.hρinf
  have hMass : U * Y = K := by
    apply mul_left_cancel₀ hScale.ne'
    calc
      _ = 4 * Real.pi * r ^ 2 * d * u := by
        dsimp only [scale, U, Y]
        field_simp [p.hρinf.ne', p.hc.ne']
      _ = _ := hFlux
      _ = _ := by
        dsimp only [scale, K, x]
        field_simp [p.hG.ne', p.hM.ne', p.hc.ne', hr.ne']
  have hVel : u = p.c * U := (mul_div_cancel₀ _ p.hc.ne').symm
  have hGrav : p.G * p.M / r = p.c ^ 2 / x := by
    dsimp only [x]
    field_simp [hr.ne', p.hG.ne', p.hM.ne', p.hc.ne']
  have hSound : bondiSoundSq γ p.c p.ρinf d = p.c ^ 2 * Y ^ (γ - 1) := rfl
  rw [hGrav, hSound, hVel] at hBern
  have hEnergy : U ^ 2 / 2 + Y ^ (γ - 1) / (γ - 1) = 1 / (γ - 1) + 1 / x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 p.hc.ne')
    linear_combination hBern
  have hSub' : U ^ 2 < Y ^ (γ - 1) := by
    rw [hVel, hSound, mul_pow] at hSub
    exact (mul_lt_mul_iff_of_pos_left (pow_pos p.hc 2)).1 hSub
  refine ⟨hMass, ?_, ?_⟩
  · change K ^ 2 / (2 * Y ^ 2) + Y ^ (γ - 1) / (γ - 1) = 1 / (γ - 1) + 1 / x
    rw [← hMass, mul_pow]
    calc
      _ = U ^ 2 / 2 + Y ^ (γ - 1) / (γ - 1) := by
        field_simp [hY.ne']
      _ = _ := hEnergy
  · have hPow : Y ^ (γ + 1) = Y ^ (γ - 1) * Y ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hY]
      congr 1
      push_cast
      ring
    change K ^ 2 < Y ^ (γ + 1)
    rw [← hMass, hPow, mul_pow]
    exact mul_lt_mul_of_pos_right hSub' (sq_pos_of_pos hY)

private theorem joint_fields (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (s : ℝ) (hs : 0 < s) :
    Tendsto (fun z : ℝ × ℝ => (ρ z.1 z.2, v z.1 z.2))
      (𝓝[<] (5 / 3 : ℝ) ×ˢ 𝓝 s) (𝓝 (ρ₀ s, v₀ s)) := by
  let l := 𝓝[<] (5 / 3 : ℝ) ×ˢ 𝓝 s
  let x (r : ℝ) := r * p.c ^ 2 / (p.G * p.M)
  let y (z : ℝ × ℝ) := ρ z.1 z.2 / p.ρinf
  let y₀ := ρ₀ s / p.ρinf
  let k (z : ℝ × ℝ) := bondiPolytropicLambda z.1 / x z.2 ^ 2
  let k₀ : ℝ := (1 / 4) / x s ^ 2
  let E (z : ℝ × ℝ) := 1 / (z.1 - 1) + 1 / x z.2
  let E₀ : ℝ := 1 / (5 / 3 - 1) + 1 / x s
  have hx : 0 < x s := div_pos (mul_pos hs (pow_pos p.hc 2)) (mul_pos p.hG p.hM)
  have hGamma : Tendsto (fun z : ℝ × ℝ => z.1) l (𝓝 (5 / 3 : ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hR : Tendsto (fun z : ℝ × ℝ => z.2) l (𝓝 s) := tendsto_snd
  have hX : Tendsto (fun z : ℝ × ℝ => x z.2) l (𝓝 (x s)) :=
    (hR.mul_const (p.c ^ 2)).div_const (p.G * p.M)
  have hK : Tendsto k l (𝓝 k₀) :=
    (bondi_polytropic_lambda_tendsto_monatomic.comp tendsto_fst).div (hX.pow 2)
      (pow_ne_zero 2 hx.ne')
  have hDiff := hGamma.sub_const 1
  have hE : Tendsto E l (𝓝 E₀) :=
    (tendsto_const_nhds.div hDiff (by norm_num)).add (tendsto_const_nhds.div hX hx.ne')
  have hB : ∀ᶠ z : ℝ × ℝ in l, 1 < z.1 ∧ z.1 < 5 / 3 := by
    filter_upwards [hGamma.eventually (Ioi_mem_nhds (show (1 : ℝ) < 5 / 3 by norm_num)),
      (show Tendsto (fun z : ℝ × ℝ => z.1) l (𝓝[<] (5 / 3 : ℝ)) from tendsto_fst).eventually
        (self_mem_nhdsWithin (s := Iio (5 / 3 : ℝ)))] with z hOne hTop
    exact ⟨hOne, hTop⟩
  have hRs : Tendsto (fun z : ℝ × ℝ => p.G * p.M * (5 - 3 * z.1) / (4 * p.c ^ 2))
      l (𝓝 0) := by
    simpa only [show (5 : ℝ) - 3 * (5 / 3) = 0 by norm_num, mul_zero, zero_div] using
      (((hGamma.const_mul 3).const_sub 5).const_mul (p.G * p.M)).div_const (4 * p.c ^ 2)
  have hData : ∀ᶠ z in l, 1 < z.1 ∧ 0 < y z ∧
      (v z.1 z.2 / p.c) * y z = k z ∧
      exteriorEnergy z.1 (k z) (y z) = E z ∧ (k z) ^ 2 < y z ^ (z.1 + 1) := by
    filter_upwards [hB, hR.eventually (Ioi_mem_nhds hs), hRs.eventually_lt hR hs] with z hz hr hrs
    obtain ⟨hPos, hFlux, hBern, _, _, hOuter⟩ := hFamily z.1 hz.1 hz.2
    have hSonic : p.G * p.M / (2 * (2 / (5 - 3 * z.1) * p.c ^ 2)) =
        p.G * p.M * (5 - 3 * z.1) / (4 * p.c ^ 2) := by
      field_simp [p.hc.ne', show 5 - 3 * z.1 ≠ 0 by linarith [hz.2]]
      ring
    have hSub : v z.1 z.2 ^ 2 < bondiSoundSq z.1 p.c p.ρinf (ρ z.1 z.2) := by
      apply hOuter
      rw [hSonic]
      exact hrs
    exact ⟨hz.1, div_pos (hPos z.2 hr).1 p.hρinf,
      normalized_state p z.2 z.1 (bondiPolytropicLambda z.1) (ρ z.1 z.2) (v z.1 z.2)
        hr hz.1 (hPos z.2 hr).1 (hFlux z.2 hr) (hBern z.2 hr) hSub⟩
  have hEndSub : v₀ s ^ 2 < bondiSoundSq (5 / 3) p.c p.ρinf (ρ₀ s) := by
    obtain ⟨d, u, hD, hU, hP, hF, hE, _, hS, _⟩ := bondi_monatomic_classical_global_solution p
    have hKnown : IsBondiMonatomicCriticalFlow p d u := ⟨hD, hU, hP, hF, hE⟩
    have hEq := bondi_monatomic_critical_positive_axis_unique p ρ₀ v₀ d u hEndpoint hKnown
    rw [hEq.1 (mem_Ioi.mpr hs), hEq.2 (mem_Ioi.mpr hs)]
    exact hS s hs
  obtain ⟨_, _, hEndPos, hEndFlux, hEndBern⟩ := hEndpoint
  have hy₀ : 0 < y₀ := div_pos (hEndPos s hs).1 p.hρinf
  obtain ⟨hEndMass, hEndEnergy, hEndIneq⟩ := normalized_state p s (5 / 3) (1 / 4)
    (ρ₀ s) (v₀ s) hs (by norm_num) (hEndPos s hs).1 (by
      convert hEndFlux s hs using 1
      ring) (by
      norm_num
      linear_combination hEndBern s hs) hEndSub
  change exteriorEnergy (5 / 3) k₀ y₀ = E₀ at hEndEnergy
  change k₀ ^ 2 < y₀ ^ ((5 / 3 : ℝ) + 1) at hEndIneq
  have hEnergyTendsto (q : ℝ) (hq : 0 < q) :
      Tendsto (fun z => exteriorEnergy z.1 (k z) q) l (𝓝 (exteriorEnergy (5 / 3) k₀ q)) := by
    unfold exteriorEnergy
    exact ((hK.pow 2).div_const (2 * q ^ 2)).add
      ((tendsto_const_nhds.rpow hDiff (Or.inl hq.ne')).div hDiff (by norm_num))
  have hy : Tendsto y l (𝓝 y₀) := by
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    have hPower : Tendsto (fun z : ℝ => z ^ ((5 / 3 : ℝ) + 1))
        (𝓝[<] y₀) (𝓝 (y₀ ^ ((5 / 3 : ℝ) + 1))) :=
      ((Real.continuousAt_rpow_const y₀ _ (Or.inl hy₀.ne')).tendsto).mono_left nhdsWithin_le_nhds
    have hLower : ∀ᶠ q : ℝ in 𝓝[<] y₀,
        y₀ - ε < q ∧ 0 < q ∧ q < y₀ ∧ k₀ ^ 2 < q ^ ((5 / 3 : ℝ) + 1) := by
      have hId : Tendsto (fun q : ℝ => q) (𝓝[<] y₀) (𝓝 y₀) := nhdsWithin_le_nhds
      filter_upwards [hId.eventually (Ioi_mem_nhds (sub_lt_self y₀ hε)),
        hId.eventually (Ioi_mem_nhds hy₀), self_mem_nhdsWithin (s := Iio y₀),
        hPower.eventually (Ioi_mem_nhds hEndIneq)] using fun _ h₁ h₂ h₃ h₄ => ⟨h₁, h₂, h₃, h₄⟩
    obtain ⟨lo, hloDist, hlo, hloLt, hloSub⟩ := hLower.exists
    let hi := y₀ + ε / 2
    have hhiLt : y₀ < hi := by dsimp [hi]; linarith
    have hhi : 0 < hi := hy₀.trans hhiLt
    have hloE : exteriorEnergy (5 / 3) k₀ lo < E₀ := by
      rw [← hEndEnergy]
      exact exteriorEnergy_lt _ _ _ _ (by norm_num) hlo hloLt hloSub.le
    have hhiE : E₀ < exteriorEnergy (5 / 3) k₀ hi := by
      rw [← hEndEnergy]
      exact exteriorEnergy_lt _ _ _ _ (by norm_num) hy₀ hhiLt hEndIneq.le
    have hloPow : Tendsto (fun z : ℝ × ℝ => lo ^ (z.1 + 1)) l
        (𝓝 (lo ^ ((5 / 3 : ℝ) + 1))) :=
      tendsto_const_nhds.rpow (hGamma.add_const 1) (Or.inl hlo.ne')
    filter_upwards [hData, (hEnergyTendsto lo hlo).eventually_lt hE hloE,
      hE.eventually_lt (hEnergyTendsto hi hhi) hhiE,
      (hK.pow 2).eventually_lt hloPow hloSub] with z hz hloE' hhiE' hloSub'
    have hloY : lo < y z := by
      by_contra! hLe
      have h := exteriorEnergy_le z.1 (k z) (y z) lo hz.1 hz.2.1 hLe hz.2.2.2.2.le
      rw [hz.2.2.2.1] at h
      exact (not_lt_of_ge h) hloE'
    have hhiY : y z < hi := by
      by_contra! hLe
      have hhiSub : k z ^ 2 ≤ hi ^ (z.1 + 1) := hloSub'.le.trans
        (Real.rpow_le_rpow hlo.le (hloLt.trans hhiLt).le (by linarith [hz.1]))
      have h := exteriorEnergy_le z.1 (k z) hi (y z) hz.1 hhi hLe hhiSub
      rw [hz.2.2.2.1] at h
      exact (not_lt_of_ge h) hhiE'
    rw [Real.dist_eq, abs_lt]
    dsimp only [hi] at hhiY
    constructor <;> linarith
  have hRho : Tendsto (fun z : ℝ × ℝ => ρ z.1 z.2) l (𝓝 (ρ₀ s)) := by
    simpa only [y, y₀, mul_div_cancel₀ _ p.hρinf.ne'] using hy.const_mul p.ρinf
  have hVel : Tendsto (fun z : ℝ × ℝ => v z.1 z.2) l (𝓝 (v₀ s)) := by
    have hEnd : p.c * (k₀ / y₀) = v₀ s := by
      change (v₀ s / p.c) * y₀ = k₀ at hEndMass
      rw [← hEndMass, mul_div_cancel_right₀ _ hy₀.ne', mul_div_cancel₀ _ p.hc.ne']
    rw [← hEnd]
    refine ((hK.div hy hy₀.ne').const_mul p.c).congr' ?_
    filter_upwards [hData] with z hz
    change p.c * (k z / y z) = v z.1 z.2
    rw [← hz.2.2.1, mul_div_cancel_right₀ _ hz.2.1.ne', mul_div_cancel₀ _ p.hc.ne']
  exact hRho.prodMk_nhds hVel

/-- The critical physical density and inward speed converge uniformly on
each closed interval bounded away from zero. -/
theorem bondi_physical_fields_uniformly_tendsto_monatomic (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (a b : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun γ r => (ρ γ r, v γ r)) (fun r => (ρ₀ r, v₀ r))
      (𝓝[<] (5 / 3 : ℝ)) (Icc a b) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
  apply TendstoLocallyUniformlyOn.mono (s := Ioi (0 : ℝ)) ?_
    (show Icc a b ⊆ Ioi (0 : ℝ) from fun _ hr => ha.trans_le hr.1)
  apply isOpen_Ioi.tendstoLocallyUniformlyOn_iff_forall_tendsto.2
  intro s hs
  have hFields := (hEndpoint.2.2.1 s hs).2.2
  have hCont : ContinuousAt (fun r => (ρ₀ r, v₀ r)) s :=
    hFields.1.continuousAt.prodMk hFields.2.continuousAt
  exact ((hCont.tendsto.comp tendsto_snd).prodMk_nhds
    (joint_fields p ρ v ρ₀ v₀ hFamily hEndpoint s hs)).mono_right (nhds_le_uniformity _)

end Coelestis.Astrophysics
