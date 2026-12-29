import Coelestis.ClassicalMechanics.RutherfordAsymptoteOrientation

/-!
# CM-12 · Rutherford scattering from the motion: velocity asymptotes, impact parameter, cross section

**What changes against CM-12.3–CM-12.11.** CM-12.3 computes the deflection angle as the angle
`π − 2 arccos(1/e)` between the asymptotes of the hyperbola, and CM-12.11 shows that the position
direction `r(t)/|r(t)|` tends to the incoming asymptote `u₋` as `t → −∞` and to the outgoing one
`u₊` as `t → +∞`. The scattering angle of the experiment is the angle between the incoming and the
outgoing *velocity*, and the impact parameter is the distance of the centre from the incoming line
of motion. Here both are derived from Newton's equation, and the Rutherford relations of
CM-12.3, CM-12.4 and CM-12.7 are attached to them.

**Setting.** Mass `m > 0`, force constant `κ > 0`, a global solution of `m v̇ = κ r/|r|³`
(CM-01 `IsKeplerMotion m (−κ)`), energy `E > 0` and angular momentum `L ≠ 0`.

**Results.**
* CM-12.12: the velocity direction `v(t)/|v(t)|` tends to `−u₋` as `t → −∞` and to `u₊` as
  `t → +∞`; so the angle between the incoming and outgoing velocities is the angle
  `arccos((−u₋) · u₊)` of CM-12.11 (`repulsiveScatteringAngle`).
* CM-12.13: the distance `|r × v|/|v|` of the centre from the line of motion through `r(t)` with
  direction `v(t)` tends to `b = |L|/√(2 m E)` (`repulsiveImpactParameter`) as `t → ±∞`.
* CM-12.14: with this `θ` and `b`, `θ = π − 2 arccos(1/√(1 + (2Eb/κ)²))`, `0 < θ < π`,
  `tan(θ/2) = κ/(2Eb)`, `b = (κ/2E) cot(θ/2)`, and the cross section of the impact-parameter
  function `θ ↦ (κ/2E) cot(θ/2)` at `θ` is `(κ/(4E))²/sin⁴(θ/2)`.

**Proof sketch.** `r × v = L/m` is constant and `|v|² = 2(E − κ/|r|)/m → 2E/m`. The identity
`|r|² v = (r · v) r + (r × v) × r` gives `v/|v| = c r̂ + (|r||v|)⁻¹ (L/m) × r̂` with
`c = r · v/(|r||v|)`. The second term tends to zero. Lagrange's identity gives
`c² = 1 − (|L|/m)²/(|r||v|)² → 1`, and `d(r · v)/dt ≥ E/m` fixes the sign of `c` at `±∞`.
The eccentricity `|A|/(mκ) = √(1 + 2E|L|²/(mκ²))` (CM-12.8) equals `√(1 + (2Eb/κ)²)`.

Not covered: existence of trajectories, so the impact-parameter function is still the inverse of
the map `b ↦ θ` on `(0, π)` (CM-12.5) and is not obtained from a family of solutions; the
identification of `dσ/dΩ` with a particle count, which stays the definition of CM-12.7.

Catalogue id: CM-12. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix Filter Topology Set Real

/-- Impact parameter `b = |L|/√(2 m E)` of the repulsive Coulomb motion (force constant `κ`)
through the state `(x, y)`: the asymptotic distance of the centre from the line of motion. -/
noncomputable def repulsiveImpactParameter (m κ : ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  keplerNorm (keplerAngularMomentum m x y) / √(2 * m * keplerEnergy m (-κ) x y)

/-- Scattering angle of the repulsive Coulomb motion through `(x, y)`: the angle between the
incoming direction of motion `−u₋` and the outgoing direction `u₊`. -/
noncomputable def repulsiveScatteringAngle (m κ : ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  Real.arccos ((-repulsiveAsymptoteDirection m κ x y (-1)) ⬝ᵥ
    repulsiveAsymptoteDirection m κ x y 1)

/-- `|x|² y = (x · y) x + (x × y) × x`. -/
private theorem scattering_cross_decomp (x y : Fin 3 → ℝ) :
    (x ⬝ᵥ x) • y = (x ⬝ᵥ y) • x + (x ⨯₃ y) ⨯₃ x := by
  funext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- Lagrange identity `|x × y|² = |x|²|y|² − (x · y)²`. -/
private theorem scattering_lagrange (x y : Fin 3 → ℝ) :
    (x ⨯₃ y) ⬝ᵥ (x ⨯₃ y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2 := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three]
  simp
  ring

private theorem scattering_norm_smul (c : ℝ) (x : Fin 3 → ℝ) :
    keplerNorm (c • x) = |c| * keplerNorm x := by
  unfold keplerNorm
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem scattering_norm_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < keplerNorm x := by
  unfold keplerNorm
  apply Real.sqrt_pos.2
  rcases lt_or_eq_of_le (rutherford_dot_self_nonneg x) with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hx

/-- `r × v = L/m` along the motion. -/
private theorem scattering_cross_eq {m κ : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m (-κ) r v) (t : ℝ) :
    r t ⨯₃ v t = m⁻¹ • keplerAngularMomentum m (r 0) (v 0) := by
  have h := kepler_angularMomentum_const hK t
  rw [keplerAngularMomentum, LinearMap.map_smul] at h
  rw [← h, smul_smul, inv_mul_cancel₀ hm.ne', one_smul]

/-- Energy conservation solved for the speed: `|v|² = 2(E − κ/|r|)/m`. -/
private theorem scattering_speed_sq {m κ : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m (-κ) r v) (t : ℝ) :
    v t ⬝ᵥ v t = 2 * (keplerEnergy m (-κ) (r 0) (v 0) - κ / keplerNorm (r t)) / m := by
  have h := kepler_energy_const hm hK t
  simp only [keplerEnergy, neg_div, sub_neg_eq_add] at h
  rw [eq_div_iff hm.ne']
  simp only [keplerEnergy, neg_div, sub_neg_eq_add]
  linear_combination 2 * h

/-- The speed tends to `√(2E/m)` wherever `|r| → ∞`. -/
private theorem scattering_speed_tendsto {m κ : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m (-κ) r v) {l : Filter ℝ}
    (hl : Tendsto (fun t => keplerNorm (r t)) l atTop) :
    Tendsto (fun t => keplerNorm (v t)) l
      (𝓝 (√(2 * keplerEnergy m (-κ) (r 0) (v 0) / m))) := by
  set E := keplerEnergy m (-κ) (r 0) (v 0) with hEdef
  have hInv : Tendsto (fun t => κ / keplerNorm (r t)) l (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hl).const_mul κ
    rw [mul_zero] at h
    exact h.congr fun t => by simp [div_eq_mul_inv]
  have h1 : Tendsto (fun t => 2 * (E - κ / keplerNorm (r t)) / m) l (𝓝 (2 * (E - 0) / m)) :=
    ((tendsto_const_nhds.sub hInv).const_mul 2).div_const m
  rw [sub_zero] at h1
  refine h1.sqrt.congr fun t => ?_
  rw [← scattering_speed_sq hm hK t]
  rfl

/-- **Incoming and outgoing velocity directions (CM-12.12).** Along Newton's equation with the
repulsive Coulomb force `κ r/|r|³`, positive energy and nonzero angular momentum, the velocity
direction `v(t)/|v(t)|` tends to `−u₋` as `t → −∞` and to `u₊` as `t → +∞`, where `u₋`, `u₊`
are the incoming and outgoing asymptote directions of CM-12.11. -/
theorem repulsive_velocity_directions {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hE : 0 < keplerEnergy m (-κ) (r 0) (v 0))
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) :
    Tendsto (fun t => (keplerNorm (v t))⁻¹ • v t) atBot
        (𝓝 (-repulsiveAsymptoteDirection m κ (r 0) (v 0) (-1))) ∧
      Tendsto (fun t => (keplerNorm (v t))⁻¹ • v t) atTop
        (𝓝 (repulsiveAsymptoteDirection m κ (r 0) (v 0) 1)) := by
  set L := keplerAngularMomentum m (r 0) (v 0) with hLdef
  set E := keplerEnergy m (-κ) (r 0) (v 0) with hEdef
  obtain ⟨hDirBot, hDirTop, -⟩ := repulsive_asymptote_directions hm hκ hK hE hL
  obtain ⟨hRtop, hRbot, -, -⟩ := repulsive_escape_asymptote hm hκ hK hE
  have hrpos (t : ℝ) : 0 < keplerNorm (r t) := scattering_norm_pos (hK.ne_zero t)
  have hvne (t : ℝ) : v t ≠ 0 := by
    intro h0
    apply hL
    rw [hLdef, ← kepler_angularMomentum_const hK t, keplerAngularMomentum, h0]
    funext i
    fin_cases i <;> simp [cross_apply]
  have hvpos (t : ℝ) : 0 < keplerNorm (v t) := scattering_norm_pos (hvne t)
  have hs : 0 < √(2 * E / m) := Real.sqrt_pos.2 (by positivity)
  have hA {l : Filter ℝ} (hl : Tendsto (fun t => keplerNorm (r t)) l atTop) :
      Tendsto (fun t => (keplerNorm (r t) * keplerNorm (v t))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hl.atTop_mul_pos hs (scattering_speed_tendsto hm hK hl))
  -- the square of the radial cosine `c = r · v/(|r||v|)`
  have hcsq (t : ℝ) : ((r t ⬝ᵥ v t) / (keplerNorm (r t) * keplerNorm (v t))) ^ 2 =
      1 - (keplerNorm L / m) ^ 2 * (keplerNorm (r t) * keplerNorm (v t))⁻¹ ^ 2 := by
    have hlag := scattering_lagrange (r t) (v t)
    rw [scattering_cross_eq hm hK t, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← rutherford_keplerNorm_sq L, ← rutherford_keplerNorm_sq (r t),
      ← rutherford_keplerNorm_sq (v t)] at hlag
    have hg2 : (r t ⬝ᵥ v t) ^ 2 =
        (keplerNorm (r t) * keplerNorm (v t)) ^ 2 - (keplerNorm L / m) ^ 2 := by
      have h' : (keplerNorm L / m) ^ 2 = m⁻¹ * (m⁻¹ * keplerNorm L ^ 2) := by ring
      rw [h', mul_pow]
      linarith
    have hRV : 0 < keplerNorm (r t) * keplerNorm (v t) := mul_pos (hrpos t) (hvpos t)
    rw [div_pow, hg2, sub_div, div_self (by positivity), inv_pow, div_eq_mul_inv]
  have hC2 {l : Filter ℝ} (hl : Tendsto (fun t => keplerNorm (r t)) l atTop) :
      Tendsto (fun t => ((r t ⬝ᵥ v t) / (keplerNorm (r t) * keplerNorm (v t))) ^ 2) l (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((hA hl).pow 2).const_mul ((keplerNorm L / m) ^ 2))
    rw [show (1 : ℝ) - (keplerNorm L / m) ^ 2 * 0 ^ 2 = 1 by ring] at h
    exact h.congr fun t => (hcsq t).symm
  -- `d(r · v)/dt ≥ E/m`
  have hgd (s : ℝ) : HasDerivAt (fun u => r u ⬝ᵥ v u)
      (v s ⬝ᵥ v s + κ / (m * keplerNorm (r s))) s := by
    have h := rutherford_hasDerivAt_dot (hK.hasDerivAt_pos s) (hK.hasDerivAt_vel s)
    convert h using 1
    rw [dotProduct_smul, smul_eq_mul, ← rutherford_keplerNorm_sq (r s)]
    have := hrpos s
    field_simp
  have hgd' (s : ℝ) : E / m ≤ v s ⬝ᵥ v s + κ / (m * keplerNorm (r s)) := by
    have h1 := scattering_speed_sq hm hK s
    have h0 := rutherford_dot_self_nonneg (v s)
    rw [h1] at h0 ⊢
    have h2 : 0 ≤ 2 * (E - κ / keplerNorm (r s)) := by
      have := mul_nonneg h0 hm.le
      rwa [div_mul_cancel₀ _ hm.ne'] at this
    rw [show κ / (m * keplerNorm (r s)) = κ / keplerNorm (r s) / m by
      rw [div_div, mul_comm], ← add_div]
    gcongr
    linarith
  have hkMono : Monotone (fun s => r s ⬝ᵥ v s - E / m * s) :=
    monotone_of_hasDerivAt_nonneg
      (f' := fun s => v s ⬝ᵥ v s + κ / (m * keplerNorm (r s)) - E / m * 1)
      (fun s => (hgd s).sub ((hasDerivAt_id' s).const_mul (E / m)))
      (fun s => by have := hgd' s; simp only [Pi.zero_apply, mul_one]; linarith)
  have hc : 0 < E / m := div_pos hE hm
  have hgTop : ∀ᶠ t in atTop, 0 < r t ⬝ᵥ v t := by
    filter_upwards [eventually_gt_atTop (-(r 0 ⬝ᵥ v 0) / (E / m)), eventually_ge_atTop 0]
      with t ht ht0
    have hk := hkMono ht0
    simp only [mul_zero, sub_zero] at hk
    have h1 := mul_lt_mul_of_pos_left ht hc
    rw [mul_div_cancel₀ _ hc.ne'] at h1
    linarith
  have hgBot : ∀ᶠ t in atBot, r t ⬝ᵥ v t < 0 := by
    filter_upwards [eventually_lt_atBot (-(r 0 ⬝ᵥ v 0) / (E / m)), eventually_le_atBot 0]
      with t ht ht0
    have hk := hkMono ht0
    simp only [mul_zero, sub_zero] at hk
    have h1 := mul_lt_mul_of_pos_left ht hc
    rw [mul_div_cancel₀ _ hc.ne'] at h1
    linarith
  -- the radial cosine tends to `σ = ±1`
  have hCl {l : Filter ℝ} (σ : ℝ) (hσ : σ * σ = 1)
      (hl : Tendsto (fun t => keplerNorm (r t)) l atTop)
      (hsign : ∀ᶠ t in l, 0 < σ * (r t ⬝ᵥ v t)) :
      Tendsto (fun t => (r t ⬝ᵥ v t) / (keplerNorm (r t) * keplerNorm (v t))) l (𝓝 σ) := by
    have h := ((hC2 hl).sqrt).const_mul σ
    rw [Real.sqrt_one, mul_one] at h
    refine h.congr' ?_
    filter_upwards [hsign] with t ht
    set x := (r t ⬝ᵥ v t) / (keplerNorm (r t) * keplerNorm (v t)) with hx
    have hRV : 0 < keplerNorm (r t) * keplerNorm (v t) := mul_pos (hrpos t) (hvpos t)
    have hpos : 0 < σ * x := by
      rw [hx, mul_div_assoc']
      exact div_pos ht hRV
    have hσa : |σ| = 1 := by
      have h1 : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
      nlinarith [abs_nonneg σ]
    have habs : |x| = σ * x := by
      rw [← abs_of_pos hpos, abs_mul, hσa, one_mul]
    rw [Real.sqrt_sq_eq_abs, habs, ← mul_assoc, hσ, one_mul]
  -- decomposition of the velocity direction
  have hId (t : ℝ) : (keplerNorm (v t))⁻¹ • v t =
      ((r t ⬝ᵥ v t) / (keplerNorm (r t) * keplerNorm (v t))) • ((keplerNorm (r t))⁻¹ • r t) +
        (keplerNorm (r t) * keplerNorm (v t))⁻¹ •
          ((m⁻¹ • L) ⨯₃ ((keplerNorm (r t))⁻¹ • r t)) := by
    have hd := scattering_cross_decomp (r t) (v t)
    rw [scattering_cross_eq hm hK t, ← rutherford_keplerNorm_sq (r t)] at hd
    rw [LinearMap.map_smul]
    set q := (m⁻¹ • L) ⨯₃ r t
    have hR := hrpos t
    have hV := hvpos t
    funext i
    have hi := congrFun hd i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [show (keplerNorm (v t))⁻¹ * v t i =
        (keplerNorm (r t) ^ 2 * keplerNorm (v t))⁻¹ * (keplerNorm (r t) ^ 2 * v t i) by
      field_simp, hi]
    field_simp
  have hcont : Continuous (fun x : Fin 3 → ℝ => (m⁻¹ • L) ⨯₃ x) :=
    (crossProduct (m⁻¹ • L)).continuous_of_finiteDimensional
  have hVel {l : Filter ℝ} (σ : ℝ) (u : Fin 3 → ℝ) (hσ : σ * σ = 1)
      (hl : Tendsto (fun t => keplerNorm (r t)) l atTop)
      (hsign : ∀ᶠ t in l, 0 < σ * (r t ⬝ᵥ v t))
      (hDir : Tendsto (fun t => (keplerNorm (r t))⁻¹ • r t) l (𝓝 u)) :
      Tendsto (fun t => (keplerNorm (v t))⁻¹ • v t) l (𝓝 (σ • u)) := by
    have hP := (hcont.tendsto u).comp hDir
    have h := ((hCl σ hσ hl hsign).smul hDir).add ((hA hl).smul hP)
    rw [zero_smul, add_zero] at h
    exact h.congr fun t => (hId t).symm
  refine ⟨?_, ?_⟩
  · have h := hVel (-1) _ (by norm_num) hRbot (hgBot.mono fun t ht => by linarith) hDirBot
    rwa [neg_one_smul] at h
  · have h := hVel 1 _ (by norm_num) hRtop (hgTop.mono fun t ht => by linarith) hDirTop
    rwa [one_smul] at h

/-- **The impact parameter from the motion (CM-12.13).** Along Newton's equation with the
repulsive Coulomb force, positive energy and nonzero angular momentum, the distance `|r × v|/|v|`
of the centre from the line of motion tends to `b = |L|/√(2 m E) > 0` as `t → −∞` and as
`t → +∞`. -/
theorem repulsive_impactParameter_limit {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hE : 0 < keplerEnergy m (-κ) (r 0) (v 0))
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) :
    0 < repulsiveImpactParameter m κ (r 0) (v 0) ∧
      Tendsto (fun t => keplerNorm (r t ⨯₃ v t) / keplerNorm (v t)) atBot
        (𝓝 (repulsiveImpactParameter m κ (r 0) (v 0))) ∧
      Tendsto (fun t => keplerNorm (r t ⨯₃ v t) / keplerNorm (v t)) atTop
        (𝓝 (repulsiveImpactParameter m κ (r 0) (v 0))) := by
  set L := keplerAngularMomentum m (r 0) (v 0) with hLdef
  set E := keplerEnergy m (-κ) (r 0) (v 0) with hEdef
  obtain ⟨hRtop, hRbot, -, -⟩ := repulsive_escape_asymptote hm hκ hK hE
  have hℓ : 0 < keplerNorm L := scattering_norm_pos hL
  have hs : 0 < √(2 * E / m) := Real.sqrt_pos.2 (by positivity)
  have hb : repulsiveImpactParameter m κ (r 0) (v 0) = keplerNorm L / m / √(2 * E / m) := by
    unfold repulsiveImpactParameter
    rw [← hLdef, ← hEdef, show 2 * m * E = m ^ 2 * (2 * E / m) by
      field_simp,
      Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
    field_simp
  have hnum (t : ℝ) : keplerNorm (r t ⨯₃ v t) = keplerNorm L / m := by
    rw [scattering_cross_eq hm hK t, scattering_norm_smul, abs_of_pos (inv_pos.2 hm)]
    ring
  have hlim {l : Filter ℝ} (hl : Tendsto (fun t => keplerNorm (r t)) l atTop) :
      Tendsto (fun t => keplerNorm (r t ⨯₃ v t) / keplerNorm (v t)) l
        (𝓝 (repulsiveImpactParameter m κ (r 0) (v 0))) := by
    rw [hb]
    have h := (tendsto_const_nhds (x := keplerNorm L / m)).div
      (scattering_speed_tendsto hm hK hl) hs.ne'
    exact h.congr fun t => by rw [hnum t]; rfl
  refine ⟨?_, hlim hRbot, hlim hRtop⟩
  rw [hb]
  positivity

/-- **Rutherford scattering along the motion (CM-12.14).** Along Newton's equation with the
repulsive Coulomb force `κ r/|r|³`, positive energy `E` and nonzero angular momentum, let `θ` be
the angle between the incoming and outgoing velocity directions (CM-12.12) and `b` the impact
parameter (CM-12.13). Then `θ` is the deflection angle of the eccentricity `√(1 + (2Eb/κ)²)`,
`0 < θ < π`, `tan(θ/2) = κ/(2Eb)`, `b = (κ/2E) cot(θ/2)`, and the differential cross section of
the impact-parameter function `θ ↦ (κ/2E) cot(θ/2)` at `θ` is `(κ/(4E))²/sin⁴(θ/2)`. -/
theorem repulsive_rutherford_scattering {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hE : 0 < keplerEnergy m (-κ) (r 0) (v 0))
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) :
    repulsiveScatteringAngle m κ (r 0) (v 0) =
        deflectionAngle (√(1 + (2 * keplerEnergy m (-κ) (r 0) (v 0) *
          repulsiveImpactParameter m κ (r 0) (v 0) / κ) ^ 2)) ∧
      0 < repulsiveScatteringAngle m κ (r 0) (v 0) ∧
      repulsiveScatteringAngle m κ (r 0) (v 0) < π ∧
      tan (repulsiveScatteringAngle m κ (r 0) (v 0) / 2) =
        κ / (2 * keplerEnergy m (-κ) (r 0) (v 0) * repulsiveImpactParameter m κ (r 0) (v 0)) ∧
      impactParameter κ (keplerEnergy m (-κ) (r 0) (v 0))
          (repulsiveScatteringAngle m κ (r 0) (v 0)) =
        repulsiveImpactParameter m κ (r 0) (v 0) ∧
      differentialCrossSection (impactParameter κ (keplerEnergy m (-κ) (r 0) (v 0)))
          (repulsiveScatteringAngle m κ (r 0) (v 0)) =
        (κ / (4 * keplerEnergy m (-κ) (r 0) (v 0))) ^ 2 /
          sin (repulsiveScatteringAngle m κ (r 0) (v 0) / 2) ^ 4 := by
  set L := keplerAngularMomentum m (r 0) (v 0) with hLdef
  set E := keplerEnergy m (-κ) (r 0) (v 0) with hEdef
  set b := repulsiveImpactParameter m κ (r 0) (v 0) with hbdef
  obtain ⟨-, -, hθ⟩ := repulsive_asymptote_directions hm hκ hK hE hL
  have hθ' : repulsiveScatteringAngle m κ (r 0) (v 0) =
      deflectionAngle (keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)) / (m * κ)) := by
    unfold repulsiveScatteringAngle
    rw [neg_dotProduct]
    exact hθ
  have hb : 0 < b := (repulsive_impactParameter_limit hm hκ hK hE hL).1
  have hecc : keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)) / (m * κ) =
      √(1 + (2 * E * b / κ) ^ 2) := by
    rw [repulsive_eccentricity_of_state hm hκ (r 0) (v 0) (hK.ne_zero 0)]
    unfold coulombEccentricity
    congr 2
    have hsq : √(2 * m * E) ^ 2 = 2 * m * E := Real.sq_sqrt (by positivity)
    have hs0 : 0 < √(2 * m * E) := Real.sqrt_pos.2 (by positivity)
    have hexp : (2 * E * b / κ) ^ 2 = (2 * E) ^ 2 * keplerNorm L ^ 2 /
        (√(2 * m * E) ^ 2 * κ ^ 2) := by
      rw [hbdef, repulsiveImpactParameter, ← hLdef, ← hEdef]
      ring
    rw [← hLdef, ← hEdef, hexp, hsq]
    field_simp
  obtain ⟨h0, hπ, htan⟩ := tan_half_deflectionAngle κ E b hκ hE hb
  rw [hθ', hecc]
  exact ⟨rfl, h0, hπ, htan, impactParameter_deflectionAngle κ E b hκ hE hb,
    rutherford_crossSection κ E _ hκ hE h0 hπ⟩

end Coelestis.ClassicalMechanics
