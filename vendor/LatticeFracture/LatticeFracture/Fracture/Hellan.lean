/-
# Hellan's one-dimensional model of dynamic fracture

A bar occupies the line.  The part `x ≥ a(t)` is bonded to a rigid substrate (`u = 0`);
the part `x < a(t)` has been debonded and is free.  Before the crack starts (tip at `x = 0`)
the free part is held in static equilibrium with uniform strain `ε₀`.  When the tip runs
with constant speed `v`, an unloading wave travels back into the free part with the wave
speed `c`; between the wave front `x = -c t` and the tip `x = v t` the strain has the
uniform value `ε_t = ε₀ c / (c + v)` and the material moves with velocity `-v ε_t`.

Everything about this field is proved here from its definition:

* it vanishes on the bonded part and is continuous,
* its strain and particle velocity in each region,
* it is a superposition of a right-going and a left-going wave (d'Alembert form),
* the jump conditions hold at the unloading front,
* the rate at which mechanical energy disappears from the bar equals `G v`, with `G` the
  energy release rate at the tip,
* the crack speed selected by `G = Γ`.

The file is generic in the material: it only uses that the stress–strain law is affine
with slope `ρ c²` between the tip state and the far state.  The harmonic and the
biharmonic cases are instances (`Harmonic.lean`, `Biharmonic.lean`).
-/
import LatticeFracture.Continuum.Wave

namespace LatticeFracture

open Filter Topology

/-- Strain just behind a crack tip running at speed `v`, for far-field strain `ε₀`. -/
noncomputable def tipStrain (ε₀ c v : ℝ) : ℝ := ε₀ * c / (c + v)

/-- The displacement field of Hellan's solution. -/
noncomputable def hellanField (ε₀ c v : ℝ) (x t : ℝ) : ℝ :=
  if x ≤ -(c * t) then ε₀ * x
  else if x ≤ v * t then tipStrain ε₀ c v * (x - v * t)
  else 0

section Field

variable {ε₀ c v x t : ℝ}

/-- The relation that fixes the tip strain: continuity of the displacement at the
unloading front. -/
theorem tipStrain_spec (hcv : c + v ≠ 0) :
    c * (ε₀ - tipStrain ε₀ c v) = tipStrain ε₀ c v * v := by
  unfold tipStrain
  field_ring

theorem tipStrain_mul (hcv : c + v ≠ 0) : tipStrain ε₀ c v * (c + v) = ε₀ * c := by
  unfold tipStrain
  field_ring

theorem hellanField_far (h : x ≤ -(c * t)) : hellanField ε₀ c v x t = ε₀ * x := by
  unfold hellanField
  simp only [h, ↓reduceIte]

theorem hellanField_mid (h₁ : -(c * t) < x) (h₂ : x ≤ v * t) :
    hellanField ε₀ c v x t = tipStrain ε₀ c v * (x - v * t) := by
  unfold hellanField
  simp only [not_le.mpr h₁, h₂, ↓reduceIte]

theorem hellanField_ahead (h₁ : -(c * t) < x) (h₂ : v * t < x) :
    hellanField ε₀ c v x t = 0 := by
  unfold hellanField
  simp only [not_le.mpr h₁, not_le.mpr h₂, ↓reduceIte]

/-- **Boundary condition**: the bonded part of the bar does not move. -/
theorem hellanField_bonded (hc : 0 < c) (hv : 0 ≤ v) (ht : 0 ≤ t) (hx : v * t ≤ x) :
    hellanField ε₀ c v x t = 0 := by
  have h1 : 0 ≤ c * t := mul_nonneg hc.le ht
  have h2 : 0 ≤ v * t := mul_nonneg hv ht
  unfold hellanField
  split_ifs with ha hb
  · have hx0 : x = 0 := by linarith
    rw [hx0, mul_zero]
  · have hxv : x = v * t := le_antisymm hb hx
    rw [hxv, sub_self, mul_zero]
  · rfl

/-- The displacement is continuous along the bar (no gap opens at the unloading front or
at the tip). -/
theorem hellanField_continuous (hcv : 0 < c + v) (ht : 0 ≤ t) (ε₀ : ℝ) :
    Continuous fun x => hellanField ε₀ c v x t := by
  unfold hellanField
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    intro x hx
    rw [hx, sub_self, mul_zero]
  · intro x hx
    have hx' : x = -(c * t) := hx
    subst hx'
    have hs := tipStrain_mul (ε₀ := ε₀) hcv.ne'
    have h : -(c * t) ≤ v * t := by nlinarith [mul_nonneg hcv.le ht]
    simp only [h, ↓reduceIte]
    linear_combination t * hs

/-- **d'Alembert form.**  On the free part of the bar the field is the sum of a wave
`f(x - c t)` travelling to the right and a wave `g(x + c t)` travelling to the left, with
`f(ξ) = ε₀ ξ / 2` and `g(η) = ε₀ η / 2 + (ε_t - ε₀) max(η, 0)`. -/
theorem hellanField_eq_dAlembert (hcv : c + v ≠ 0) (hx : x ≤ v * t) :
    hellanField ε₀ c v x t
      = ε₀ / 2 * (x - c * t)
        + (ε₀ / 2 * (x + c * t) + (tipStrain ε₀ c v - ε₀) * max (x + c * t) 0) := by
  by_cases h : x ≤ -(c * t)
  · rw [hellanField_far h, max_eq_right (by linarith)]
    ring
  · have h' : -(c * t) < x := not_le.mp h
    rw [hellanField_mid h' hx, max_eq_left (by linarith)]
    have hs := tipStrain_spec (ε₀ := ε₀) hcv
    linear_combination t * hs

/-! ### Strain and particle velocity in each region -/

/-- Far region (not yet reached by the unloading wave): strain `ε₀`. -/
theorem hellanField_far_strain (h : x < -(c * t)) :
    HasDerivAt (fun y => hellanField ε₀ c v y t) ε₀ x := by
  have hd : HasDerivAt (fun y : ℝ => ε₀ * y) ε₀ x := by
    have h := (hasDerivAt_id x).const_mul ε₀
    exact h.congr_deriv (by ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h] with y hy
  exact hellanField_far (le_of_lt hy)

/-- Far region: the material is at rest. -/
theorem hellanField_far_velocity (h : x < -(c * t)) :
    HasDerivAt (fun s => hellanField ε₀ c v x s) 0 t := by
  have hd : HasDerivAt (fun _ : ℝ => ε₀ * x) 0 t := hasDerivAt_const t _
  refine hd.congr_of_eventuallyEq ?_
  have hcont : Continuous fun s : ℝ => -(c * s) := by fun_prop
  filter_upwards [(hcont.tendsto t).eventually_const_lt h] with s hs
  exact hellanField_far (le_of_lt hs)

/-- Between the unloading front and the tip: strain `ε_t`. -/
theorem hellanField_mid_strain (h₁ : -(c * t) < x) (h₂ : x < v * t) :
    HasDerivAt (fun y => hellanField ε₀ c v y t) (tipStrain ε₀ c v) x := by
  have hd : HasDerivAt (fun y : ℝ => tipStrain ε₀ c v * (y - v * t)) (tipStrain ε₀ c v) x := by
    have h := ((hasDerivAt_id x).sub_const (v * t)).const_mul (tipStrain ε₀ c v)
    exact h.congr_deriv (by ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h₁ h₂] with y hy
  exact hellanField_mid hy.1 (le_of_lt hy.2)

/-- Between the unloading front and the tip: particle velocity `-v ε_t`. -/
theorem hellanField_mid_velocity (h₁ : -(c * t) < x) (h₂ : x < v * t) :
    HasDerivAt (fun s => hellanField ε₀ c v x s) (-(v * tipStrain ε₀ c v)) t := by
  have hd : HasDerivAt (fun s : ℝ => tipStrain ε₀ c v * (x - v * s))
      (-(v * tipStrain ε₀ c v)) t := by
    have h := (((hasDerivAt_id t).const_mul v).const_sub x).const_mul (tipStrain ε₀ c v)
    exact h.congr_deriv (by ring)
  refine hd.congr_of_eventuallyEq ?_
  have hc1 : Continuous fun s : ℝ => -(c * s) := by fun_prop
  have hc2 : Continuous fun s : ℝ => v * s := by fun_prop
  filter_upwards [(hc1.tendsto t).eventually_lt_const h₁,
    (hc2.tendsto t).eventually_const_lt h₂] with s hs1 hs2
  exact hellanField_mid hs1 (le_of_lt hs2)

/-- The tip state satisfies the kinematic and momentum jump conditions at the unloading
front (velocity `-c`), for any stress law that is affine with slope `ρ c²` between the
two states. -/
theorem hellan_jumpConditions {ρ : ℝ} {σ : ℝ → ℝ} (hcv : c + v ≠ 0)
    (hσ : σ ε₀ - σ (tipStrain ε₀ c v) = ρ * c ^ 2 * (ε₀ - tipStrain ε₀ c v)) :
    JumpConditions ρ σ (-c) ε₀ 0 (tipStrain ε₀ c v) (-(v * tipStrain ε₀ c v)) := by
  have hs := tipStrain_spec (ε₀ := ε₀) hcv
  constructor
  · linear_combination hs
  · linear_combination (-1 : ℝ) * hσ + (-ρ * c) * hs

end Field

/-! ### Energy balance -/

/-- Mechanical energy (strain energy plus kinetic energy) stored in the window `[-L, tip]`
of the bar at time `t`, for `0 ≤ t ≤ L / c`: the far segment `[-L, -c t]` has strain `ε₀`
and is at rest; the segment `[-c t, v t]` has strain `ε_t` and velocity `-v ε_t`.  The
bonded part carries no energy, and no work is done at `x = -L` because the material there
is still at rest. -/
noncomputable def windowEnergy (ρ : ℝ) (W : ℝ → ℝ) (ε₀ c v L t : ℝ) : ℝ :=
  W ε₀ * (L - c * t)
    + (W (tipStrain ε₀ c v) + ρ / 2 * (v * tipStrain ε₀ c v) ^ 2) * ((c + v) * t)

/-- **Energy balance.**  The mechanical energy of the bar decreases at the rate `G v`,
where `G` is the energy release rate at the tip: exactly the energy `G` per unit crack
advance leaves the mechanical field at the crack tip.  The hypotheses say that the
stress–strain law is affine with slope `ρ c²` between the tip state and the far state. -/
theorem windowEnergy_hasDerivAt {ρ c v ε₀ : ℝ} {W σ : ℝ → ℝ} (hcv : c + v ≠ 0)
    (hσ : σ ε₀ - σ (tipStrain ε₀ c v) = ρ * c ^ 2 * (ε₀ - tipStrain ε₀ c v))
    (hW : W ε₀ - W (tipStrain ε₀ c v)
      = (σ ε₀ + σ (tipStrain ε₀ c v)) / 2 * (ε₀ - tipStrain ε₀ c v)) (L t : ℝ) :
    HasDerivAt (fun s => windowEnergy ρ W ε₀ c v L s)
      (-(tipEnergyRelease ρ W σ v (tipStrain ε₀ c v) * v)) t := by
  have h1 : HasDerivAt (fun s : ℝ => L - c * s) (-c) t := by
    have h := ((hasDerivAt_id t).const_mul c).const_sub L
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => (c + v) * s) (c + v) t := by
    have h := (hasDerivAt_id t).const_mul (c + v)
    exact h.congr_deriv (by ring)
  have h3 := (h1.const_mul (W ε₀)).add
    (h2.const_mul (W (tipStrain ε₀ c v) + ρ / 2 * (v * tipStrain ε₀ c v) ^ 2))
  refine h3.congr_deriv ?_
  have hs := tipStrain_spec (ε₀ := ε₀) hcv
  unfold tipEnergyRelease
  generalize tipStrain ε₀ c v = εt at hσ hW hs ⊢
  linear_combination (-c) * hW + (-c * (ε₀ - εt) / 2) * hσ
    + (-σ εt - ρ * c / 2 * (c * (ε₀ - εt) + εt * v)) * hs

/-- Energy release rate at the tip for a material that is affine near the tip state:
`σ(ε_t) = E ε_t - s₀`, `W(ε_t) = E ε_t²/2 - s₀ ε_t + w₀`, with `E = ρ c²`:
`G(v) = (E ε₀² / 2) (c - v)/(c + v) - w₀`. -/
theorem tipEnergyRelease_affine {ρ c v ε₀ E s₀ w₀ : ℝ} {W σ : ℝ → ℝ}
    (hcv : c + v ≠ 0) (hE : E = ρ * c ^ 2)
    (hσ : σ (tipStrain ε₀ c v) = E * tipStrain ε₀ c v - s₀)
    (hW : W (tipStrain ε₀ c v) = E / 2 * tipStrain ε₀ c v ^ 2 - s₀ * tipStrain ε₀ c v + w₀) :
    tipEnergyRelease ρ W σ v (tipStrain ε₀ c v)
      = E / 2 * ε₀ ^ 2 * (c - v) / (c + v) - w₀ := by
  unfold tipEnergyRelease
  rw [hσ, hW, hE]
  unfold tipStrain
  field_ring

/-! ### The crack speed selected by `G = Γ` -/

/-- **Crack speed equation.**  For `G(v) = G₀ (c - v)/(c + v)`, a speed `0 ≤ v < c` with
`G(v) = Γ` exists if and only if `Γ ≤ G₀`, and then it is unique:
`v = c (G₀ - Γ)/(G₀ + Γ)`. -/
theorem speed_eq_iff {c G₀ Γ v : ℝ} (hc : 0 < c) (hG : 0 < G₀) (hΓ : 0 < Γ) :
    (0 ≤ v ∧ v < c ∧ G₀ * (c - v) / (c + v) = Γ)
      ↔ (Γ ≤ G₀ ∧ v = c * (G₀ - Γ) / (G₀ + Γ)) := by
  have hs : 0 < G₀ + Γ := by linarith
  constructor
  · rintro ⟨hv0, _, h⟩
    have hcv : 0 < c + v := by linarith
    rw [div_eq_iff hcv.ne'] at h
    have hle : Γ ≤ G₀ := by
      by_contra hlt
      have hlt' : G₀ < Γ := not_le.mp hlt
      nlinarith [mul_pos hc (sub_pos.mpr hlt'), mul_nonneg hG.le hv0, mul_nonneg hΓ.le hv0]
    refine ⟨hle, ?_⟩
    rw [eq_div_iff hs.ne']
    linarith
  · rintro ⟨hle, rfl⟩
    refine ⟨div_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hle)) hs.le, ?_, ?_⟩
    · rw [div_lt_iff₀ hs]
      nlinarith [mul_pos hc hΓ]
    · have e1 : c - c * (G₀ - Γ) / (G₀ + Γ) = 2 * c * Γ / (G₀ + Γ) := by field_ring
      have e2 : c + c * (G₀ - Γ) / (G₀ + Γ) = 2 * c * G₀ / (G₀ + Γ) := by field_ring
      rw [e1, e2]
      field_ring

/-- The selected speed is increasing in the driving force `G₀`. -/
theorem speed_strictMono {c Γ G₀ G₁ : ℝ} (hc : 0 < c) (hΓ : 0 < Γ) (h0 : 0 < G₀)
    (h : G₀ < G₁) : c * (G₀ - Γ) / (G₀ + Γ) < c * (G₁ - Γ) / (G₁ + Γ) := by
  have hs0 : 0 < G₀ + Γ := by linarith
  have hs1 : 0 < G₁ + Γ := by linarith
  rw [div_lt_div_iff₀ hs0 hs1]
  nlinarith [mul_pos hc hΓ, mul_pos (mul_pos hc hΓ) (sub_pos.mpr h)]

/-- The selected speed tends to the wave speed as the driving force grows without bound. -/
theorem tendsto_speed_atTop {c Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun G₀ : ℝ => c * (G₀ - Γ) / (G₀ + Γ)) atTop (𝓝 c) := by
  have h1 : Tendsto (fun G₀ : ℝ => G₀ + Γ) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h2 : Tendsto (fun G₀ : ℝ => 2 * Γ * c / (G₀ + Γ)) atTop (𝓝 0) :=
    h1.const_div_atTop _
  have h3 : Tendsto (fun G₀ : ℝ => c - 2 * Γ * c / (G₀ + Γ)) atTop (𝓝 (c - 0)) :=
    tendsto_const_nhds.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with G₀ hG
  have : G₀ + Γ ≠ 0 := by linarith
  field_ring

end LatticeFracture
