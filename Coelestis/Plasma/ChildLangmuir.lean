import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# PL-01 · Child–Langmuir space-charge-limited current

**Theory.** In a planar vacuum diode whose cathode emits electrons freely, the space charge of
the electrons in the gap limits the current. The limiting current density is
`J = (4 ε₀ / 9) √(2e/m) V^{3/2} / d²` (Child 1911, Langmuir 1913), so `J ∝ V^{3/2} / d²`, and
the potential across the gap is `φ(x) = V (x/d)^{4/3}`.

**Setting (1D steady-state model).** Cathode at `x = 0`, anode at `x = d > 0` held at
potential `V > 0`. Electrons (charge `−e`, mass `m`) leave the cathode at rest and move in
steady state. `J > 0` is the magnitude of the current density, the same at every `x`
(charge continuity). With electron density `n(x)`, velocity `v(x)` and potential `φ(x)`:
* energy conservation, electrons starting at rest at `φ = 0`: `m v² / 2 = e φ`,
* current: `J = n e v`,
* Poisson: `φ'' = n e / ε₀`.
Eliminating `n` and `v` gives the **space-charge equation**
`φ''(x) = (J / ε₀) √(m / (2 e φ(x)))`, meaningful where `φ > 0`. This equation is taken as
the model (`SpaceChargeEq`); its derivation from the three relations above is not formalized.
Space-charge-limited emission means the field vanishes at the cathode: `φ(0) = 0` and
`φ'(0⁺) = 0` (stated as the limit of `φ'` from the right, since the model lives on `[0, d]`).
Derivatives are Mathlib's `deriv`.

**Results.**
* `clProfile_solves_iff`: the power law `V (x/d)^{4/3}` solves the space-charge equation on
  `(0, d]` iff `J` is the Child–Langmuir current `clCurrent`.
* `clProfile_boundary`: the power law meets the boundary conditions `φ(0) = 0`, `φ'(0) = 0`,
  `φ(d) = V`.
* `clCurrent_scaling`: `J(aV, bd) = a^{3/2} / b² · J(V, d)`, i.e. `J ∝ V^{3/2} / d²` with a
  prefactor depending only on `ε₀, e, m`.
* `space_charge_unique`: any solution on `(0, d)` that is continuous on `[0, d]`, positive on
  `(0, d]`, with `φ(0) = 0`, `φ'(0⁺) = 0`, `φ(d) = V`, is the power law, and then `J` is the
  Child–Langmuir current. So the space-charge-limited current is determined by `V` and `d`.

**Not covered.** Derivation of the space-charge equation from Poisson, continuity and energy
conservation; relativistic electrons; non-zero emission velocity; cylindrical and spherical
diodes; currents below the limit (non-zero cathode field); time dependence; multi-dimensional
edge effects.

**Proof sketch.** For the power law, `φ'' = (4V / 9d²) (x/d)^{-2/3}` and
`√(m / (2eφ)) = √(m/2e) / (√V (x/d)^{2/3})`, so the `x`-dependence cancels and the equation
reduces to `(4/9) V^{3/2} / d² = (J/ε₀) √(m/2e)`. For uniqueness write `K = (J/ε₀) √(m/2e)`, so
`φ'' = K / √φ`. The first integral `φ'² − 4K√φ` has zero derivative on `(0, d)` and tends to
`0` at the cathode, so `φ'² = 4K√φ`. This forces `K > 0` (else `φ` would be constant, contradicting
`φ(d) = V > 0`), hence `φ''> 0`, `φ'` increases from `0`, and `φ' = 2√K φ^{1/4}`. Then
`φ^{3/4} − (3/2)√K x` has zero derivative and vanishes at `0`, so by the mean value theorem
`φ^{3/4} = (3/2)√K x` on `[0, d]`; evaluating at `x = d` fixes `K`, hence `J`, and the profile.

Catalogue id: PL-01.
-/

namespace Coelestis.Plasma

open Set Filter Topology

/-- The **Child–Langmuir current density** `J = (4 ε₀ / 9) √(2e/m) V^{3/2} / d²`. -/
noncomputable def clCurrent (ε₀ e m V d : ℝ) : ℝ :=
  4 * ε₀ / 9 * Real.sqrt (2 * e / m) * V ^ (3 / 2 : ℝ) / d ^ 2

/-- The **Child–Langmuir potential profile** `φ(x) = V (x/d)^{4/3}`. -/
noncomputable def clProfile (V d : ℝ) (x : ℝ) : ℝ := V * (x / d) ^ (4 / 3 : ℝ)

/-- The **space-charge equation** at `x`: `φ''(x) = (J / ε₀) √(m / (2 e φ(x)))`. -/
def SpaceChargeEq (ε₀ e m J : ℝ) (φ : ℝ → ℝ) (x : ℝ) : Prop :=
  deriv (deriv φ) x = J / ε₀ * Real.sqrt (m / (2 * e * φ x))

/-- The derivative of the power-law profile, valid at every real `x` (the exponent `4/3 ≥ 1`). -/
theorem hasDerivAt_clProfile (V d x : ℝ) :
    HasDerivAt (clProfile V d) (V * (4 / 3) * (x / d) ^ (1 / 3 : ℝ) / d) x := by
  have h := ((hasDerivAt_id x).div_const d).rpow_const (p := (4 / 3 : ℝ))
    (Or.inr (by norm_num))
  have h2 := h.const_mul V
  simp only [id] at h2
  rw [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num] at h2
  have e : V * (4 / 3) * (x / d) ^ (1 / 3 : ℝ) / d = V * (1 / d * (4 / 3) * (x / d) ^ (1 / 3 : ℝ)) := by
    ring
  rw [e]
  exact h2

/-- The derivative function of the power-law profile. -/
theorem deriv_clProfile (V d : ℝ) :
    deriv (clProfile V d) = fun x => V * (4 / 3) * (x / d) ^ (1 / 3 : ℝ) / d :=
  funext fun x => (hasDerivAt_clProfile V d x).deriv

/-- The second derivative of the power-law profile at `x > 0`. -/
theorem deriv2_clProfile {V d x : ℝ} (hd : 0 < d) (hx : 0 < x) :
    deriv (deriv (clProfile V d)) x =
      V * (4 / 9) / d ^ 2 * ((x / d) ^ (2 / 3 : ℝ))⁻¹ := by
  rw [deriv_clProfile]
  have ht : 0 < x / d := div_pos hx hd
  have h := ((hasDerivAt_id x).div_const d).rpow_const (p := (1 / 3 : ℝ))
    (Or.inl ht.ne')
  have h2 := (h.const_mul (V * (4 / 3))).div_const d
  simp only [id] at h2
  rw [h2.deriv]
  have : (x / d) ^ ((1 / 3 : ℝ) - 1) = ((x / d) ^ (2 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg ht.le]; norm_num
  rw [this]
  field_simp
  ring

/-- At any single point `x > 0`, the power law satisfies the space-charge equation iff `J` is the
Child–Langmuir current. -/
theorem spaceCharge_clProfile_iff {ε₀ e m V d x : ℝ} (hε : 0 < ε₀) (he : 0 < e) (hm : 0 < m)
    (hV : 0 < V) (hd : 0 < d) (hx : 0 < x) (J : ℝ) :
    SpaceChargeEq ε₀ e m J (clProfile V d) x ↔ J = clCurrent ε₀ e m V d := by
  unfold SpaceChargeEq clCurrent
  rw [deriv2_clProfile hd hx]
  unfold clProfile
  have ht : 0 < x / d := div_pos hx hd
  set s := (x / d) ^ (2 / 3 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos ht _
  have h43 : (x / d) ^ (4 / 3 : ℝ) = s ^ 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  set w := Real.sqrt V with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 hV
  have hVw : V = w ^ 2 := (Real.sq_sqrt hV.le).symm
  have h32 : V ^ (3 / 2 : ℝ) = w ^ 3 := by
    rw [hw, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hV.le]; norm_num
  set q := Real.sqrt (m / (2 * e)) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hinv : Real.sqrt (2 * e / m) = q⁻¹ := by
    rw [hq, ← Real.sqrt_inv, inv_div]
  have hsq : Real.sqrt (m / (2 * e * (V * s ^ 2))) = q / (w * s) := by
    have : m / (2 * e * (V * s ^ 2)) = (m / (2 * e)) / (w * s) ^ 2 := by
      rw [hVw]; field_simp
    rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  rw [h43, hsq, hinv, h32, hVw]
  constructor
  · intro h
    field_simp at h ⊢
    nlinarith [h]
  · intro h
    rw [h]
    field_simp

/-- **Child–Langmuir law.** The power-law profile `V (x/d)^{4/3}` satisfies the space-charge
equation at every point of `(0, d]` exactly when `J = (4 ε₀ / 9) √(2e/m) V^{3/2} / d²`. -/
theorem clProfile_solves_iff {ε₀ e m V d : ℝ} (hε : 0 < ε₀) (he : 0 < e) (hm : 0 < m)
    (hV : 0 < V) (hd : 0 < d) (J : ℝ) :
    (∀ x ∈ Ioc 0 d, SpaceChargeEq ε₀ e m J (clProfile V d) x) ↔ J = clCurrent ε₀ e m V d := by
  constructor
  · intro h
    exact (spaceCharge_clProfile_iff hε he hm hV hd hd J).1 (h d ⟨hd, le_rfl⟩)
  · intro h x hx
    exact (spaceCharge_clProfile_iff hε he hm hV hd hx.1 J).2 h

/-- The power-law profile meets the boundary conditions of the space-charge-limited diode:
`φ(0) = 0`, zero field at the cathode `φ'(0) = 0`, and `φ(d) = V`. -/
theorem clProfile_boundary {V d : ℝ} (hd : 0 < d) :
    clProfile V d 0 = 0 ∧ HasDerivAt (clProfile V d) 0 0 ∧ clProfile V d d = V := by
  refine ⟨by simp [clProfile], ?_, by simp [clProfile, hd.ne']⟩
  have h := hasDerivAt_clProfile V d 0
  simpa using h

/-- **Scaling** `J ∝ V^{3/2} / d²`: multiplying the voltage by `a` and the gap by `b` multiplies
the Child–Langmuir current by `a^{3/2} / b²`. -/
theorem clCurrent_scaling (ε₀ e m : ℝ) {V d a b : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) :
    clCurrent ε₀ e m (a * V) (b * d) = a ^ (3 / 2 : ℝ) / b ^ 2 * clCurrent ε₀ e m V d := by
  unfold clCurrent
  rw [Real.mul_rpow ha hV]
  ring

/-- **Uniqueness.** A potential that solves the space-charge equation in the gap, is continuous
on `[0, d]`, positive on `(0, d]`, vanishes at the cathode with vanishing cathode field
`φ'(0⁺) = 0`, and equals `V` at the anode, is the power law `V (x/d)^{4/3}` on `[0, d]`, and
the current is the Child–Langmuir current. -/
theorem space_charge_unique {ε₀ e m V d J : ℝ} (hε : 0 < ε₀) (he : 0 < e) (hm : 0 < m)
    (hV : 0 < V) (hd : 0 < d) (φ : ℝ → ℝ)
    (hCont : ContinuousOn φ (Icc 0 d))
    (hDiff : ∀ x ∈ Ioo 0 d, DifferentiableAt ℝ φ x)
    (hDiff2 : ∀ x ∈ Ioo 0 d, DifferentiableAt ℝ (deriv φ) x)
    (hPos : ∀ x ∈ Ioc 0 d, 0 < φ x)
    (hEq : ∀ x ∈ Ioo 0 d, SpaceChargeEq ε₀ e m J φ x)
    (hCathode : φ 0 = 0)
    (hField : Tendsto (deriv φ) (𝓝[>] 0) (𝓝 0))
    (hAnode : φ d = V) :
    J = clCurrent ε₀ e m V d ∧ ∀ x ∈ Icc 0 d, φ x = clProfile V d x := by
  set q := Real.sqrt (m / (2 * e)) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  set K := J / ε₀ * q with hK
  have hPos' : ∀ x ∈ Ioo 0 d, 0 < φ x := fun x hx => hPos x ⟨hx.1, hx.2.le⟩
  have hsq : ∀ x ∈ Ioo 0 d, 0 < Real.sqrt (φ x) := fun x hx => Real.sqrt_pos.2 (hPos' x hx)
  -- the equation as `φ'' = K / √φ`
  have hODE : ∀ x ∈ Ioo 0 d, deriv (deriv φ) x = K / Real.sqrt (φ x) := by
    intro x hx
    rw [hEq x hx, hK, show m / (2 * e * φ x) = (m / (2 * e)) / φ x by
      field_simp, Real.sqrt_div' _ (hPos' x hx).le]
    ring
  -- first integral `φ'² − 4 K √φ` is constant on `(0, d)`
  set E : ℝ → ℝ := fun y => deriv φ y ^ 2 - 4 * K * Real.sqrt (φ y) with hEdef
  have hEder : ∀ x ∈ Ioo 0 d, HasDerivAt E 0 x := by
    intro x hx
    have h1 := (hDiff2 x hx).hasDerivAt.pow 2
    have h2 := ((hDiff x hx).hasDerivAt.sqrt (hPos' x hx).ne').const_mul (4 * K)
    have h3 := h1.sub h2
    rw [hODE x hx] at h3
    convert h3 using 1
    have := (hsq x hx).ne'
    field_simp
    ring
  have hEconst : ∀ x ∈ Ioo 0 d, E x = E (d / 2) := fun x hx =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hEder y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hEder y hy).deriv) hx ⟨by positivity, by linarith⟩
  have hφlim : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have h := ((hCont 0 ⟨le_rfl, hd.le⟩).mono Ioo_subset_Icc_self).tendsto
    rwa [nhdsWithin_Ioo_eq_nhdsGT hd, hCathode] at h
  have hElim : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have h := (hField.pow 2).sub
      (((Real.continuous_sqrt.tendsto 0).comp hφlim).const_mul (4 * K))
    simpa using h
  have hE0 : E (d / 2) = 0 := by
    have h : Tendsto E (𝓝[>] 0) (𝓝 (E (d / 2))) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hd)
        (fun y hy => (hEconst y hy).symm))
    exact tendsto_nhds_unique h hElim
  have hFirst : ∀ x ∈ Ioo 0 d, deriv φ x ^ 2 = 4 * K * Real.sqrt (φ x) := by
    intro x hx
    have := hEconst x hx
    rw [hE0] at this
    simp only [hEdef] at this
    linarith
  -- `K > 0`
  have hmid : d / 2 ∈ Ioo 0 d := ⟨by positivity, by linarith⟩
  have hKnn : 0 ≤ K := by
    have h := hFirst _ hmid
    have h' := hsq _ hmid
    nlinarith [sq_nonneg (deriv φ (d / 2))]
  have hK0 : 0 < K := by
    rcases hKnn.lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope φ hd hCont
        (fun y hy => (hDiff y hy).differentiableWithinAt)
      have h0 := hFirst c hc
      rw [← h] at h0
      have : deriv φ c = 0 := by nlinarith [sq_nonneg (deriv φ c)]
      rw [this, hAnode, hCathode, sub_zero, sub_zero] at hcd
      have : V / d > 0 := by positivity
      linarith
  -- `φ' ≥ 0` on `(0, d)`
  have hMono : StrictMonoOn (deriv φ) (Ioo 0 d) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 d)
      (fun y hy => (hDiff2 y hy).continuousAt.continuousWithinAt)
    intro y hy
    rw [interior_Ioo] at hy
    rw [hODE y hy]
    exact div_pos hK0 (hsq y hy)
  have hφ'nn : ∀ x ∈ Ioo 0 d, 0 ≤ deriv φ x := by
    intro x hx
    apply le_of_tendsto hField
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact (hMono ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2).le
  -- `G = φ^{3/4} − (3/2) √K x` has zero derivative on `(0, d)`
  set G : ℝ → ℝ := fun y => φ y ^ (3 / 4 : ℝ) - 3 / 2 * Real.sqrt K * y with hGdef
  have hGder : ∀ x ∈ Ioo 0 d, HasDerivAt G 0 x := by
    intro x hx
    have hφx := hPos' x hx
    have h1 := (hDiff x hx).hasDerivAt.rpow_const (p := (3 / 4 : ℝ)) (Or.inl hφx.ne')
    have h2 := ((hasDerivAt_id x).const_mul (3 / 2 * Real.sqrt K))
    have h3 := h1.sub h2
    have h4 : HasDerivAt G _ x := h3
    convert h4 using 1
    set a := φ x ^ (1 / 4 : ℝ) with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos hφx _
    have hφa : φ x = a ^ 4 := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hφx.le]; norm_num
    have hpow : φ x ^ ((3 / 4 : ℝ) - 1) = a⁻¹ := by
      rw [ha, ← Real.rpow_neg hφx.le]; norm_num
    have hsqrt : Real.sqrt (φ x) = a ^ 2 := by
      rw [hφa, show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hd' : deriv φ x = 2 * Real.sqrt K * a := by
      have hsK := Real.sq_sqrt hK0.le
      have h := hFirst x hx
      rw [hsqrt] at h
      have hnn : 0 ≤ 2 * Real.sqrt K * a := by positivity
      have : deriv φ x ^ 2 = (2 * Real.sqrt K * a) ^ 2 := by rw [h]; ring_nf; rw [hsK]; ring
      exact (pow_left_inj₀ (hφ'nn x hx) hnn (by norm_num)).1 this
    rw [hpow, hd']
    field_simp
    ring
  have hGcont : ContinuousOn G (Icc 0 d) :=
    (hCont.rpow_const (fun _ _ => Or.inr (by norm_num))).sub
      (continuousOn_const.mul continuousOn_id)
  have hG0 : G 0 = 0 := by simp [hGdef, hCathode]
  have hGzero : ∀ x ∈ Icc 0 d, G x = 0 := by
    intro x hx
    rcases hx.1.lt_or_eq with hx0 | hx0
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope G hx0
        (hGcont.mono (Icc_subset_Icc le_rfl hx.2))
        (fun y hy => (hGder y ⟨hy.1, hy.2.trans_le hx.2⟩).differentiableAt.differentiableWithinAt)
      rw [(hGder c ⟨hc.1, hc.2.trans_le hx.2⟩).deriv, hG0, sub_zero] at hcd
      have : x - 0 ≠ 0 := by linarith
      field_simp at hcd
      linarith
    · rw [← hx0, hG0]
  -- read off `√K` at the anode
  have hGd := hGzero d ⟨hd.le, le_rfl⟩
  simp only [hGdef, hAnode] at hGd
  have hsK : Real.sqrt K = 2 / 3 * V ^ (3 / 4 : ℝ) / d := by
    field_simp; linarith
  have hKval : K = 4 / 9 * V ^ (3 / 2 : ℝ) / d ^ 2 := by
    have h32 : (V ^ (3 / 4 : ℝ)) ^ 2 = V ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hV.le]; norm_num
    rw [← Real.sq_sqrt hK0.le, hsK, div_pow, mul_pow, h32]
    norm_num
  constructor
  · unfold clCurrent
    have hinv : Real.sqrt (2 * e / m) = q⁻¹ := by
      rw [hq, ← Real.sqrt_inv, inv_div]
    rw [hinv]
    have hJ : J = K * ε₀ / q := by rw [hK]; field_simp
    rw [hJ, hKval]
    field_simp
  · intro x hx
    have hGx := hGzero x hx
    simp only [hGdef] at hGx
    have hφnn : 0 ≤ φ x := by
      rcases hx.1.lt_or_eq with hx0 | hx0
      · exact (hPos x ⟨hx0, hx.2⟩).le
      · rw [← hx0, hCathode]
    have h34 : φ x ^ (3 / 4 : ℝ) = V ^ (3 / 4 : ℝ) * (x / d) := by
      rw [hsK] at hGx; field_simp at hGx ⊢; linarith
    unfold clProfile
    have hxd : 0 ≤ x / d := div_nonneg hx.1 hd.le
    rw [show φ x = (φ x ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) by
      rw [← Real.rpow_mul hφnn]; norm_num, h34,
      Real.mul_rpow (by positivity) hxd, ← Real.rpow_mul hV.le]
    norm_num

end Coelestis.Plasma
