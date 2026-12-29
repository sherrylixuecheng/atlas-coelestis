import Coelestis.Astrophysics.BondiMonatomicUniformLimit

/-!
# AC-48 · Global radial estimates for the monatomic Bondi limit

For Newtonian spherical critical inflow, the density and inward speed
approach the common ambient state in the far field uniformly for
polytropic indices approaching 5/3 from below. Subsonicity and Bernoulli's
equation bound the density away from zero in the far field. The conserved
flux then bounds the speed by an inverse-square law, and Bernoulli's
equation traps the density near the ambient value.

The compact-interval convergence consequently extends to every positive
exterior half-line. At the singular origin, Bernoulli bounds both fields
after multiplication by powers slightly stronger than the natural inner
scales. Taking the weights to be one above radius one yields uniform
weighted convergence on the entire positive axis.
Catalogue id: AC-48 (child of AC-16). Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

private theorem normalized_bernoulli (p : BondiPhysicalParameters) (γ r d u : ℝ)
    (hγ : 1 < γ) (hr : 0 < r)
    (hBern : u ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf d / (γ - 1) - p.G * p.M / r =
      p.c ^ 2 / (γ - 1)) :
    (γ - 1) * (u / p.c) ^ 2 / 2 + (d / p.ρinf) ^ (γ - 1) =
      1 + (γ - 1) * (p.G * p.M / p.c ^ 2) / r := by
  unfold bondiSoundSq at hBern
  have hδ : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  field_simp [hδ, hr.ne', p.hc.ne'] at hBern ⊢
  linear_combination hBern

private theorem far_bounds (p : BondiPhysicalParameters) (γ r d u F : ℝ)
    (hγ : 3 / 2 ≤ γ) (hTop : γ ≤ 5 / 3)
    (hr : 0 < r) (hd : 0 < d) (hu : 0 < u)
    (hFlux : r ^ 2 * d * u ≤ F)
    (hBern : u ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf d / (γ - 1) - p.G * p.M / r =
      p.c ^ 2 / (γ - 1))
    (hSub : u ^ 2 < bondiSoundSq γ p.c p.ρinf d) :
    let A := p.G * p.M / p.c ^ 2
    let C := 4 * F / p.ρinf
    u ≤ C / r ^ 2 ∧
      1 - (C / r ^ 2 / p.c) ^ 2 ≤ Real.sqrt (d / p.ρinf) ∧
      Real.sqrt (d / p.ρinf) ≤ 1 + A / r := by
  let y := d / p.ρinf
  let w := u / p.c
  let A := p.G * p.M / p.c ^ 2
  let C := 4 * F / p.ρinf
  have hy : 0 < y := div_pos hd p.hρinf
  have hw : 0 < w := div_pos hu p.hc
  have hA : 0 < A := div_pos (mul_pos p.hG p.hM) (pow_pos p.hc 2)
  have hδ : 0 < γ - 1 := by linarith
  have hB : (γ - 1) * w ^ 2 / 2 + y ^ (γ - 1) = 1 + (γ - 1) * A / r :=
    normalized_bernoulli p γ r d u (by linarith) hr hBern
  have hSub' : w ^ 2 < y ^ (γ - 1) := by
    change (u / p.c) ^ 2 < y ^ (γ - 1)
    rw [div_pow, div_lt_iff₀ (pow_pos p.hc 2)]
    simpa only [bondiSoundSq, y, mul_comm] using hSub
  have hHalf : 1 / 2 < y ^ (γ - 1) := by
    have hGrav : 0 ≤ (γ - 1) * A / r := by positivity
    by_contra! hSmall
    have hK : (γ - 1) * w ^ 2 / 2 ≤ w ^ 2 / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show γ - 1 ≤ 1 by linarith) (sq_nonneg w)
    linarith
  have hRoot (h : y ≤ 1) : y ^ (γ - 1) ≤ Real.sqrt y := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hy h (by linarith)
  have hQuarter : 1 / 4 ≤ y := by
    by_contra! hy'
    have hS := hRoot (by linarith)
    have hSq := Real.sq_sqrt hy.le
    nlinarith
  have hdLow : p.ρinf / 4 ≤ d := by
    change 1 / 4 ≤ d / p.ρinf at hQuarter
    have h := (le_div_iff₀ p.hρinf).1 hQuarter
    linarith
  have huBound : u ≤ C / r ^ 2 := by
    dsimp only [C]
    rw [le_div_iff₀ (pow_pos hr 2), le_div_iff₀ p.hρinf]
    have h := mul_le_mul_of_nonneg_left hdLow (show 0 ≤ r ^ 2 * u by positivity)
    nlinarith
  have hwBound : w ≤ C / r ^ 2 / p.c := div_le_div_of_nonneg_right huBound p.hc.le
  have hLower : 1 - (C / r ^ 2 / p.c) ^ 2 ≤ Real.sqrt y := by
    by_cases h : y ≤ 1
    · have hW := pow_le_pow_left₀ hw.le hwBound 2
      have hK : (γ - 1) * w ^ 2 / 2 ≤ w ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ 3 - γ by linarith) (sq_nonneg w)]
      have hG : 0 ≤ (γ - 1) * A / r := by positivity
      linarith [hRoot h]
    · have hY : Real.sqrt 1 ≤ Real.sqrt y := Real.sqrt_le_sqrt (le_of_not_ge h)
      rw [Real.sqrt_one] at hY
      linarith [sq_nonneg (C / r ^ 2 / p.c)]
  have hUpper : Real.sqrt y ≤ 1 + A / r := by
    have hG : 0 ≤ A / r := by positivity
    by_cases h : y ≤ 1
    · have hY := Real.sqrt_le_sqrt h
      rw [Real.sqrt_one] at hY
      linarith
    · have hY : Real.sqrt y ≤ y ^ (γ - 1) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith)
      have hG' : (γ - 1) * A / r ≤ A / r := by
        rw [mul_div_assoc]
        nth_rw 2 [← one_mul (A / r)]
        exact mul_le_mul_of_nonneg_right (by linarith) hG
      have hK : 0 ≤ (γ - 1) * w ^ 2 / 2 := by positivity
      linarith
  exact ⟨huBound, hLower, hUpper⟩

private theorem ambient_of_bounds (p : BondiPhysicalParameters) (F ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, ∀ r ≥ R, ∀ γ d u : ℝ,
      3 / 2 ≤ γ → γ ≤ 5 / 3 → 0 < d → 0 < u → r ^ 2 * d * u ≤ F →
      u ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf d / (γ - 1) - p.G * p.M / r =
          p.c ^ 2 / (γ - 1) →
      u ^ 2 < bondiSoundSq γ p.c p.ρinf d →
      dist (d, u) (p.ρinf, 0) < ε := by
  let A := p.G * p.M / p.c ^ 2
  let C := 4 * F / p.ρinf
  have hInv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hC : Tendsto (fun r : ℝ => C / r ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using
      (hInv.pow 2).const_mul C
  have hLow : Tendsto (fun r : ℝ => 1 - (C / r ^ 2 / p.c) ^ 2) atTop (𝓝 1) := by
    simpa using ((hC.div_const p.c).pow 2).const_sub 1
  have hUp : Tendsto (fun r : ℝ => 1 + A / r) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using (hInv.const_mul A).const_add 1
  have hSquareBound (x : ℝ) (hx : |x - 1| < min (1 / 2) (ε / (4 * p.ρinf))) :
      |p.ρinf * x ^ 2 - p.ρinf| < ε := by
    have hX := (abs_lt.mp (hx.trans_le (min_le_left _ _)))
    have hX' := hx.trans_le (min_le_right _ _)
    have hFactor : |x + 1| ≤ 4 := by
      apply abs_le.mpr
      constructor <;> linarith [hX.1, hX.2]
    rw [show p.ρinf * x ^ 2 - p.ρinf = p.ρinf * ((x - 1) * (x + 1)) by ring,
      abs_mul, abs_of_pos p.hρinf, abs_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFactor (abs_nonneg _)) p.hρinf.le)
    have h := (lt_div_iff₀ (show 0 < 4 * p.ρinf by positivity [p.hρinf])).1 hX'
    linarith only [h, show p.ρinf * (|x - 1| * 4) = |x - 1| * (4 * p.ρinf) by ring]
  let η : ℝ := min (1 / 2) (ε / (4 * p.ρinf))
  have hη : 0 < η := lt_min (by norm_num) (by positivity [p.hρinf])
  have hEvent : ∀ᶠ r : ℝ in atTop, 0 < r ∧ C / r ^ 2 < ε ∧
      1 - η < 1 - (C / r ^ 2 / p.c) ^ 2 ∧ 1 + A / r < 1 + η := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hC.eventually (Iio_mem_nhds hε),
      hLow.eventually (Ioi_mem_nhds (sub_lt_self 1 hη)),
      hUp.eventually (Iio_mem_nhds (lt_add_of_pos_right 1 hη))] with r hr hv hl hh
    exact ⟨hr, hv, hl, hh⟩
  obtain ⟨R, hR⟩ := eventually_atTop.1 hEvent
  refine ⟨R, (hR R le_rfl).1, ?_⟩
  intro r hr γ d u hγ hTop hd hu hMass hBern hSub
  obtain ⟨hrPos, hv, hl, hh⟩ := hR r hr
  obtain ⟨hV, hL, hH⟩ := far_bounds p γ r d u F hγ hTop hrPos hd hu hMass hBern hSub
  have hd' := hSquareBound (Real.sqrt (d / p.ρinf)) (by
    apply abs_lt.mpr
    dsimp only [η] at hl hh
    change 1 - _ < _ at hl
    exact ⟨by linarith [hl.trans_le hL], by linarith [hH.trans_lt hh]⟩)
  rw [Real.sq_sqrt (div_nonneg hd.le p.hρinf.le), mul_div_cancel₀ _ p.hρinf.ne'] at hd'
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hu]
  exact ⟨hd', hV.trans_lt hv⟩

/-- At every prescribed tolerance, a common far-field radius works for
the monatomic endpoint and all sufficiently near-monatomic critical flows. -/
theorem bondi_physical_fields_uniform_far_field (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, (∀ r ≥ R, dist (ρ₀ r, v₀ r) (p.ρinf, 0) < ε) ∧
      ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ), ∀ r ≥ R, dist (ρ γ r, v γ r) (p.ρinf, 0) < ε := by
  let A := p.G * p.M / p.c ^ 2
  let F := p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3
  obtain ⟨R, hR, hAmbient⟩ := ambient_of_bounds p F ε hε
  have hEnd := hEndpoint.1.prodMk_nhds hEndpoint.2.1
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 hEnd ε hε
  refine ⟨max R (max S A), hR.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro r hr
    exact hS r ((le_max_left S A).trans ((le_max_right _ _).trans hr))
  have hGamma : Tendsto (fun γ : ℝ => γ) (𝓝[<] (5 / 3 : ℝ)) (𝓝 (5 / 3 : ℝ)) :=
    nhdsWithin_le_nhds
  filter_upwards [hGamma.eventually (Ioi_mem_nhds (by norm_num : (3 / 2 : ℝ) < 5 / 3)),
    self_mem_nhdsWithin (s := Iio (5 / 3 : ℝ)),
    bondi_polytropic_lambda_tendsto_monatomic.eventually (Iio_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1))]
    with γ hγ hTop hLambda
  have hγ₁ : 1 < γ := by linarith [show 3 / 2 < γ from hγ]
  obtain ⟨hPos, hFlux, hBern, _, _, hOuter⟩ := hFamily γ hγ₁ hTop
  intro r hr
  have hrR : R ≤ r := (le_max_left _ _).trans hr
  have hrPos : 0 < r := hR.trans_le hrR
  have hrA : A ≤ r := (le_max_right S A).trans ((le_max_right _ _).trans hr)
  have hSonic : p.G * p.M / (2 * (2 / (5 - 3 * γ) * p.c ^ 2)) =
      A * ((5 - 3 * γ) / 4) := by
    dsimp only [A]
    field_simp [p.hc.ne', show 5 - 3 * γ ≠ 0 by linarith [show γ < 5 / 3 from hTop]]
    ring
  have hSub : v γ r ^ 2 < bondiSoundSq γ p.c p.ρinf (ρ γ r) := by
    apply hOuter
    rw [hSonic]
    have hA : 0 < A := by dsimp [A]; positivity [p.hG, p.hM, p.hc]
    exact (mul_lt_of_lt_one_right hA (by linarith)).trans_le hrA
  have hMass : r ^ 2 * ρ γ r * v γ r ≤ F := by
    have hScale : 0 < 4 * Real.pi := by positivity [Real.pi_pos]
    apply le_of_mul_le_mul_left _ hScale
    have hF := hFlux r hrPos
    change 4 * Real.pi * r ^ 2 * ρ γ r * v γ r =
      4 * Real.pi * bondiPolytropicLambda γ * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3 at hF
    have hFp : 0 < F := by dsimp [F]; positivity [p.hG, p.hM, p.hρinf, p.hc]
    calc
      _ = (4 * Real.pi) * (bondiPolytropicLambda γ * F) := by rw [← mul_assoc, ← mul_assoc, hF]; dsimp only [F]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hFp.le hLambda.le) hScale.le
  exact hAmbient r hrR γ (ρ γ r) (v γ r) (le_of_lt hγ) (le_of_lt hTop)
    (hPos r hrPos).1 (hPos r hrPos).2 hMass (hBern r hrPos) hSub

/-- The unweighted fields converge uniformly on every exterior half-line
with strictly positive lower endpoint. -/
theorem bondi_physical_fields_uniform_exterior_limit (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (a : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun γ r => (ρ γ r, v γ r)) (fun r => (ρ₀ r, v₀ r))
      (𝓝[<] (5 / 3 : ℝ)) (Ici a) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨R, _, hEnd, hNear⟩ :=
    bondi_physical_fields_uniform_far_field p ρ v ρ₀ v₀ hFamily hEndpoint (ε / 2) (by positivity)
  have hCompact := Metric.tendstoUniformlyOn_iff.1
    (bondi_physical_fields_uniformly_tendsto_monatomic p ρ v ρ₀ v₀ hFamily hEndpoint a R ha) ε hε
  filter_upwards [hCompact, hNear] with γ hCompact hNear
  intro r hr
  by_cases h : R ≤ r
  · rw [dist_comm]
    exact (dist_triangle _ (p.ρinf, 0) _).trans_lt (by
      rw [dist_comm (p.ρinf, 0) (ρ₀ r, v₀ r)]
      linarith [hNear r h, hEnd r h])
  · exact hCompact r ⟨hr, le_of_not_ge h⟩


private theorem weighted_inner_bounds (p : BondiPhysicalParameters) (γ r d u s t σ : ℝ)
    (hγ : 3 / 2 ≤ γ) (hTop : γ ≤ 5 / 3) (hσ : 0 < σ) (hσγ : σ ≤ γ - 1)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hd : 0 < d) (hu : 0 < u)
    (hBern : u ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf d / (γ - 1) - p.G * p.M / r =
      p.c ^ 2 / (γ - 1)) :
    let D := 1 + p.G * p.M / p.c ^ 2
    let V := 2 * (2 * p.c ^ 2 + p.G * p.M)
    r ^ s * d ≤ p.ρinf * D ^ (1 / σ) * r ^ (s - 1 / σ) ∧
      r ^ t * u ≤ Real.sqrt V * r ^ (t - 1 / 2) := by
  let A := p.G * p.M / p.c ^ 2
  let D := 1 + A
  let V := 2 * (2 * p.c ^ 2 + p.G * p.M)
  let y := d / p.ρinf
  have hA : 0 < A := by dsimp [A]; positivity [p.hc, p.hG, p.hM]
  have hD : 0 < D := by dsimp [D]; positivity
  have hV : 0 < V := by dsimp [V]; positivity [p.hc, p.hG, p.hM]
  have hy : 0 < y := div_pos hd p.hρinf
  have hδ : 0 < γ - 1 := by linarith
  have hEnergy := normalized_bernoulli p γ r d u (show 1 < γ by linarith) hr hBern
  have hYBound : y ≤ (D / r) ^ (1 / σ) := by
    have hOne : 1 ≤ D / r := (le_div_iff₀ hr).2 (by dsimp [D]; linarith)
    by_cases hy₁ : 1 ≤ y
    · have hPow : y ^ σ ≤ y ^ (γ - 1) := Real.rpow_le_rpow_of_exponent_le hy₁ hσγ
      have hG : (γ - 1) * A / r ≤ A / r := by
        rw [mul_div_assoc]
        nth_rw 2 [← one_mul (A / r)]
        exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hA.le hr.le)
      have hK : 0 ≤ (γ - 1) * (u / p.c) ^ 2 / 2 := by positivity
      have hE : y ^ (γ - 1) ≤ 1 + A / r := by linarith
      have hR : 1 + A / r ≤ D / r := by
        apply (le_div_iff₀ hr).2
        rw [add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
        dsimp only [D]
        linarith
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hy.le σ) (hPow.trans (hE.trans hR))
        (show 0 ≤ 1 / σ by positivity)
      rw [← Real.rpow_mul hy.le, mul_one_div_cancel hσ.ne', Real.rpow_one] at h
      exact h
    · exact (le_of_not_ge hy₁).trans (Real.one_le_rpow hOne (by positivity))
  have hVBound : u ≤ Real.sqrt (V / r) := by
    apply Real.le_sqrt_of_sq_le
    have hC : p.c ^ 2 / (γ - 1) ≤ 2 * p.c ^ 2 := by
      apply (div_le_iff₀ hδ).2
      nlinarith [mul_nonneg (show 0 ≤ 2 * γ - 3 by linarith) (sq_nonneg p.c)]
    have hP : 0 ≤ bondiSoundSq γ p.c p.ρinf d / (γ - 1) := by
      unfold bondiSoundSq
      exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hy.le _)) hδ.le
    have hU : u ^ 2 / 2 ≤ 2 * p.c ^ 2 + p.G * p.M / r := by linarith
    apply (le_div_iff₀ hr).2
    have hUr := mul_le_mul_of_nonneg_right hU hr.le
    rw [add_mul, div_mul_cancel₀ _ hr.ne'] at hUr
    have hCr := mul_le_mul_of_nonneg_left hr₁ (show 0 ≤ 2 * p.c ^ 2 by positivity)
    dsimp only [V]
    linarith
  have hWeight (q k B : ℝ) (hB : 0 ≤ B) :
      r ^ q * (B / r) ^ k = B ^ k * r ^ (q - k) := by
    rw [Real.div_rpow hB hr.le, Real.rpow_sub hr]
    ring
  constructor
  · have hD' : d ≤ p.ρinf * (D / r) ^ (1 / σ) := by
      have h := mul_le_mul_of_nonneg_left hYBound p.hρinf.le
      simpa only [y, mul_div_cancel₀ _ p.hρinf.ne'] using h
    calc
      r ^ s * d ≤ r ^ s * (p.ρinf * (D / r) ^ (1 / σ)) :=
        mul_le_mul_of_nonneg_left hD' (Real.rpow_nonneg hr.le _)
      _ = p.ρinf * (r ^ s * (D / r) ^ (1 / σ)) := by ring
      _ = p.ρinf * D ^ (1 / σ) * r ^ (s - 1 / σ) := by rw [hWeight _ _ _ hD.le]; ring
  · rw [Real.sqrt_eq_rpow]
    calc
      r ^ t * u ≤ r ^ t * (V / r) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (by rwa [← Real.sqrt_eq_rpow]) (Real.rpow_nonneg hr.le _)
      _ = V ^ (1 / 2 : ℝ) * r ^ (t - 1 / 2) := hWeight _ _ _ hV.le

/-- The critical fields converge uniformly on all positive radii when
density and inward speed carry truncated powers strictly above 3/2 and 1/2. -/
theorem bondi_physical_fields_uniform_weighted_limit (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (s t : ℝ) (hs : 3 / 2 < s) (ht : 1 / 2 < t) :
    TendstoUniformlyOn
      (fun γ r => ((min r 1) ^ s * ρ γ r, (min r 1) ^ t * v γ r))
      (fun r => ((min r 1) ^ s * ρ₀ r, (min r 1) ^ t * v₀ r))
      (𝓝[<] (5 / 3 : ℝ)) (Ioi 0) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  let σ := (1 / s + 2 / 3) / 2
  have hsPos : 0 < s := by linarith
  have hsInv : 1 / s < 2 / 3 := by
    apply (div_lt_iff₀ hsPos).2
    linarith
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσEnd : σ < 2 / 3 := by dsimp [σ]; linarith
  have hExpD : 0 < s - 1 / σ := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hσ).2
    have h := (div_lt_iff₀ hsPos).1 (show 1 / s < σ by dsimp [σ]; linarith)
    simpa only [mul_comm] using h
  have hExpV : 0 < t - 1 / 2 := sub_pos.mpr ht
  let D := 1 + p.G * p.M / p.c ^ 2
  let V := 2 * (2 * p.c ^ 2 + p.G * p.M)
  have hRpow (m : ℝ) (hm : 0 < m) : Tendsto (fun r : ℝ => r ^ m) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hm.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) m (Or.inr hm.le)).tendsto
  have hDlim : Tendsto (fun r : ℝ => p.ρinf * D ^ (1 / σ) * r ^ (s - 1 / σ)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (hRpow _ hExpD).const_mul (p.ρinf * D ^ (1 / σ))
  have hVlim : Tendsto (fun r : ℝ => Real.sqrt V * r ^ (t - 1 / 2)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (hRpow _ hExpV).const_mul (Real.sqrt V)
  have hSmall : {r : ℝ | p.ρinf * D ^ (1 / σ) * r ^ (s - 1 / σ) < ε / 2 ∧
      Real.sqrt V * r ^ (t - 1 / 2) < ε / 2} ∈ 𝓝 (0 : ℝ) :=
    (hDlim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2))).and
      (hVlim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2)))
  obtain ⟨a, ha, haBall⟩ := Metric.mem_nhds_iff.1 hSmall
  let b := min a 1
  have hb : 0 < b := lt_min ha zero_lt_one
  have hNearZero (r γ d u : ℝ) (hr : 0 < r) (hrb : r < b)
      (hγ : 3 / 2 ≤ γ) (hTop : γ ≤ 5 / 3) (hσγ : σ ≤ γ - 1)
      (hd : 0 < d) (hu : 0 < u)
      (hBern : u ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf d / (γ - 1) - p.G * p.M / r =
        p.c ^ 2 / (γ - 1)) :
      dist ((min r 1) ^ s * d, (min r 1) ^ t * u) ((0 : ℝ), (0 : ℝ)) < ε / 2 := by
    have hr₁ : r ≤ 1 := hrb.le.trans (min_le_right _ _)
    have hA : r ∈ Metric.ball (0 : ℝ) a := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
      exact hrb.trans_le (min_le_left _ _)
    obtain ⟨hD, hV⟩ := haBall hA
    obtain ⟨hD', hV'⟩ := weighted_inner_bounds p γ r d u s t σ hγ hTop hσ hσγ hr hr₁ hd hu hBern
    rw [min_eq_left hr₁, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) hd.le),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) hu.le)]
    exact ⟨hD'.trans_lt hD, hV'.trans_lt hV⟩
  have hExterior := Metric.tendstoUniformlyOn_iff.1
    (bondi_physical_fields_uniform_exterior_limit p ρ v ρ₀ v₀ hFamily hEndpoint b hb) ε hε
  have hGamma : Tendsto (fun γ : ℝ => γ) (𝓝[<] (5 / 3 : ℝ)) (𝓝 (5 / 3 : ℝ)) :=
    nhdsWithin_le_nhds
  filter_upwards [hExterior, hGamma.eventually (Ioi_mem_nhds (by norm_num : (3 / 2 : ℝ) < 5 / 3)),
    hGamma.eventually (Ioi_mem_nhds (show σ + 1 < 5 / 3 by linarith)),
    self_mem_nhdsWithin (s := Iio (5 / 3 : ℝ))] with γ hExterior hγ hσγ hTop
  change 3 / 2 < γ at hγ
  change σ + 1 < γ at hσγ
  change γ < 5 / 3 at hTop
  intro r hr
  change 0 < r at hr
  by_cases hrb : b ≤ r
  · have hWeight (q : ℝ) (hq : 0 ≤ q) (x y : ℝ) :
        dist ((min r 1) ^ q * x) ((min r 1) ^ q * y) ≤ dist x y := by
      have hW : 0 ≤ min r 1 := le_min hr.le zero_le_one
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hW _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one hW (min_le_right _ _) hq)
    rw [Prod.dist_eq, max_lt_iff]
    have hAway := hExterior r hrb
    rw [Prod.dist_eq, max_lt_iff] at hAway
    exact ⟨(hWeight s hsPos.le _ _).trans_lt hAway.1,
      (hWeight t (by linarith) _ _).trans_lt hAway.2⟩
  · have hro := lt_of_not_ge hrb
    have hFlow := hFamily γ (by linarith) hTop
    have hp := hFlow.1 r hr
    have hEnd := hEndpoint.2.2.1 r hr
    have hEndBern : v₀ r ^ 2 / 2 + bondiSoundSq (5 / 3) p.c p.ρinf (ρ₀ r) / ((5 / 3 : ℝ) - 1) -
        p.G * p.M / r = p.c ^ 2 / ((5 / 3 : ℝ) - 1) := by
      norm_num
      linear_combination hEndpoint.2.2.2.2 r hr
    have hNear := hNearZero r γ (ρ γ r) (v γ r) hr hro hγ.le hTop.le
      (by linarith) hp.1 hp.2 (hFlow.2.2.1 r hr)
    have hNearEnd := hNearZero r (5 / 3) (ρ₀ r) (v₀ r) hr hro (by norm_num) le_rfl
      (by linarith) hEnd.1 hEnd.2.1 hEndBern
    exact (dist_triangle _ ((0 : ℝ), (0 : ℝ)) _).trans_lt (by
      rw [dist_comm ((0 : ℝ), (0 : ℝ))]
      linarith)

end Coelestis.Astrophysics
