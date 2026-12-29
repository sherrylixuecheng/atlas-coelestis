import Mathlib

/-!
# QF-20 · Mass-shell disintegration of a boost–null-rotation invariant measure in 3+1 dimensions

Version: momentum space of 3+1 dimensional Minkowski spacetime, signature (+,−,−,−),
momenta written `(E, p_x, p_y, p_z)`. On the open half-space `p⁺ = E + p_z > 0` use the
coordinates `(m², s, q)` with `m² = E² − |p|²`, `s = log p⁺` and `q = (p_x, p_y)`. The boosts
along `z` and the null rotations fixing the null direction `(1,0,0,1)` form a two-step solvable
subgroup of the proper orthochronous Lorentz group that fixes `m²` and acts simply transitively
on `(s, q) ∈ ℝ³` by `(s, q) ↦ (s + t, q + eˢ a)`. Lebesgue measure `ds d²q` is invariant (it is
the invariant shell measure `d³p / E` written in light-cone coordinates) and, by uniqueness of
Haar measure for this group, every invariant measure that is finite on compact mass windows
times compact light-cone windows is `ρ(dm²) ⊗ ds d²q` for a unique mass-squared measure `ρ`.

This covers the timelike (`m² > 0`) and the null (`m² = 0`, `p⁺ > 0`) shells at once.
Rotation invariance about the `x`-axis removes the remaining null ray `p⁺ = 0` of the closed
forward cone except for the origin. On each shell `m² ≥ 0` the measure `ds d²q` is `d³p / E` with
`E = √(m² + |p|²)`. Together, for a locally finite measure carried by the closed forward cone, with no
atom at the origin (after vacuum subtraction, QF-149) and invariant under these Lorentz
transformations, `μ = ∫ ρ(dm²) d³p / E_m` with `ρ` supported on `[0, ∞)`. This is the textbook
spectral form up to the conventional factor `1/2`.

Not covered: the derivation of the spectral measure, its Lorentz invariance and its spectrum
support from a Wightman two-point distribution, the temperedness of `ρ`, and the Fourier pairing
with the free two-point functions.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

/-- The boost–null-rotation group element `g = (t, a)` acting on light-cone coordinates
`x = (s, q)`: `(s, q) ↦ (s + t, q + eˢ a)`. -/
noncomputable def klLightConeAct (g x : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (x.1 + g.1, (x.2.1 + Real.exp x.1 * g.2.1, x.2.2 + Real.exp x.1 * g.2.2))

/-- The same action on `(m², s, q)`, fixing the invariant mass squared. -/
noncomputable def klMassLightConeAct (g : ℝ × (ℝ × ℝ)) (z : ℝ × (ℝ × (ℝ × ℝ))) :
    ℝ × (ℝ × (ℝ × ℝ)) :=
  (z.1, klLightConeAct g z.2)

/-- Minkowski square `E² − p_x² − p_y² − p_z²` of a momentum `(E, p_x, p_y, p_z)`. -/
def klMinkowskiSq (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 - p.2.1 ^ 2 - p.2.2.1 ^ 2 - p.2.2.2 ^ 2

/-- The momentum `(E, p_x, p_y, p_z)` with mass squared `m²`, `p⁺ = eˢ` and `p_⊥ = q`;
here `p⁻ = (m² + |q|²) e⁻ˢ`, `E = (p⁺ + p⁻)/2` and `p_z = (p⁺ − p⁻)/2`. -/
noncomputable def klLightConeMomentum (z : ℝ × (ℝ × (ℝ × ℝ))) : ℝ × ℝ × ℝ × ℝ :=
  ((Real.exp z.2.1 + (z.1 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2) * Real.exp (-z.2.1)) / 2,
    z.2.2.1, z.2.2.2,
    (Real.exp z.2.1 - (z.1 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2) * Real.exp (-z.2.1)) / 2)

/-- Mass-squared and light-cone coordinates `(m², log p⁺, p_⊥)` of a momentum. -/
noncomputable def klLightConeCoord (p : ℝ × ℝ × ℝ × ℝ) : ℝ × (ℝ × (ℝ × ℝ)) :=
  (klMinkowskiSq p, Real.log (p.1 + p.2.2.2), (p.2.1, p.2.2.1))

/-- The Lorentz transformation of `g = (t, a)` on momenta: a null rotation by `a` fixing the
direction `(1,0,0,1)` followed by a boost of rapidity `t` along `z`. In light-cone components
`p⁺ ↦ eᵗ p⁺`, `p_⊥ ↦ p_⊥ + a p⁺`, `p⁻ ↦ e⁻ᵗ (p⁻ + 2 a·p_⊥ + |a|² p⁺)`. -/
noncomputable def klNullRotationBoost (g : ℝ × (ℝ × ℝ)) (p : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  ((Real.exp g.1 * (p.1 + p.2.2.2) + Real.exp (-g.1) * ((p.1 - p.2.2.2) +
      2 * (g.2.1 * p.2.1 + g.2.2 * p.2.2.1) + (g.2.1 ^ 2 + g.2.2 ^ 2) * (p.1 + p.2.2.2))) / 2,
    p.2.1 + g.2.1 * (p.1 + p.2.2.2), p.2.2.1 + g.2.2 * (p.1 + p.2.2.2),
    (Real.exp g.1 * (p.1 + p.2.2.2) - Real.exp (-g.1) * ((p.1 - p.2.2.2) +
      2 * (g.2.1 * p.2.1 + g.2.2 * p.2.2.1) + (g.2.1 ^ 2 + g.2.2 ^ 2) * (p.1 + p.2.2.2))) / 2)

/-- Rotation by the angle `θ` about the `x`-axis, acting on `(p_y, p_z)`. -/
noncomputable def klRotYZ (θ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2.1 * Real.cos θ - p.2.2.2 * Real.sin θ,
    p.2.2.1 * Real.sin θ + p.2.2.2 * Real.cos θ)

/-- The closed forward cone `E ≥ |p|`. -/
def klForwardCone : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 ≤ p.1 ^ 2}

/-- The longitudinal momentum `p_z = (eˢ − c e⁻ˢ)/2` along a shell fibre with
`c = m² + |p_⊥|²`. -/
noncomputable def klShellZ (c s : ℝ) : ℝ :=
  (Real.exp s - c * Real.exp (-s)) / 2

/-- The spatial momentum `(p_x, p_y, p_z)` on the shell of mass squared `m2` at light-cone
coordinates `x = (s, q)`. -/
noncomputable def klShellSpatial (m2 : ℝ) (x : ℝ × (ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  (x.2.1, x.2.2, klShellZ (m2 + x.2.1 ^ 2 + x.2.2 ^ 2) x.1)

/-! Proof-only group structure on the light-cone coordinates. -/

/-- Light-cone coordinates `(s, q)` with the boost–null-rotation group law. -/
private def KLLightCone : Type := ℝ × (ℝ × ℝ)

private theorem kl_light_cone_act_assoc (a b c : ℝ × (ℝ × ℝ)) :
    klLightConeAct (klLightConeAct a b) c = klLightConeAct a (klLightConeAct b c) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [klLightConeAct, Real.exp_add] <;> ring

noncomputable instance klLightConeGroup : Group KLLightCone where
  mul g x := klLightConeAct g x
  mul_assoc a b c := kl_light_cone_act_assoc a b c
  one := ((0 : ℝ), ((0 : ℝ), (0 : ℝ)))
  one_mul x := by
    change klLightConeAct ((0 : ℝ), ((0 : ℝ), (0 : ℝ))) (x : ℝ × (ℝ × ℝ)) = x
    simp [klLightConeAct]
    rfl
  mul_one g := by
    change klLightConeAct (g : ℝ × (ℝ × ℝ)) ((0 : ℝ), ((0 : ℝ), (0 : ℝ))) = g
    simp [klLightConeAct]
    rfl
  inv g := ((-(g : ℝ × (ℝ × ℝ)).1),
    (-(Real.exp (-(g : ℝ × (ℝ × ℝ)).1) * (g : ℝ × (ℝ × ℝ)).2.1),
      -(Real.exp (-(g : ℝ × (ℝ × ℝ)).1) * (g : ℝ × (ℝ × ℝ)).2.2)))
  inv_mul_cancel g := by
    change klLightConeAct ((-(g : ℝ × (ℝ × ℝ)).1),
      (-(Real.exp (-(g : ℝ × (ℝ × ℝ)).1) * (g : ℝ × (ℝ × ℝ)).2.1),
        -(Real.exp (-(g : ℝ × (ℝ × ℝ)).1) * (g : ℝ × (ℝ × ℝ)).2.2))) g =
      ((0 : ℝ), ((0 : ℝ), (0 : ℝ)))
    have he : Real.exp (g : ℝ × (ℝ × ℝ)).1 * Real.exp (-(g : ℝ × (ℝ × ℝ)).1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [klLightConeAct]
    · ring
    · linear_combination (-(g : ℝ × (ℝ × ℝ)).2.1) * he
    · linear_combination (-(g : ℝ × (ℝ × ℝ)).2.2) * he

instance klLightConeTopology : TopologicalSpace KLLightCone :=
  inferInstanceAs (TopologicalSpace (ℝ × (ℝ × ℝ)))

instance klLightConeMeasurable : MeasurableSpace KLLightCone :=
  inferInstanceAs (MeasurableSpace (ℝ × (ℝ × ℝ)))

instance klLightConeBorel : BorelSpace KLLightCone :=
  inferInstanceAs (BorelSpace (ℝ × (ℝ × ℝ)))

instance klLightConeT2 : T2Space KLLightCone :=
  inferInstanceAs (T2Space (ℝ × (ℝ × ℝ)))

instance klLightConeLocallyCompact : LocallyCompactSpace KLLightCone :=
  inferInstanceAs (LocallyCompactSpace (ℝ × (ℝ × ℝ)))

instance klLightConeSecondCountable : SecondCountableTopology KLLightCone :=
  inferInstanceAs (SecondCountableTopology (ℝ × (ℝ × ℝ)))

noncomputable instance klLightConeMeasureSpace : MeasureSpace KLLightCone :=
  inferInstanceAs (MeasureSpace (ℝ × (ℝ × ℝ)))

private theorem kl_light_cone_act_continuous :
    Continuous (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) => klLightConeAct p.1 p.2) := by
  unfold klLightConeAct
  fun_prop

instance klLightConeTopologicalGroup : IsTopologicalGroup KLLightCone where
  continuous_mul := kl_light_cone_act_continuous
  continuous_inv := by
    change Continuous (fun g : ℝ × (ℝ × ℝ) => ((-g.1),
      (-(Real.exp (-g.1) * g.2.1), -(Real.exp (-g.1) * g.2.2))))
    fun_prop

/-- Lebesgue measure `ds d²q` is invariant under the boost–null-rotation action. -/
theorem kl_light_cone_volume_preserving (g : ℝ × (ℝ × ℝ)) :
    MeasurePreserving (klLightConeAct g) volume volume := by
  have hT : MeasurePreserving (fun s : ℝ => s + g.1) volume volume :=
    measurePreserving_add_right volume g.1
  have hsk := hT.skew_product (μc := (volume : Measure (ℝ × ℝ))) (μd := volume)
    (g := fun s q => q + (Real.exp s * g.2.1, Real.exp s * g.2.2))
    (by unfold Function.uncurry; fun_prop)
    (Filter.Eventually.of_forall fun s => map_add_right_eq_self volume _)
  rw [← Measure.volume_eq_prod] at hsk
  exact hsk

instance klLightConeVolumeHaar : (volume : Measure KLLightCone).IsHaarMeasure where
  lt_top_of_isCompact :=
    (inferInstance : IsFiniteMeasureOnCompacts (volume : Measure (ℝ × (ℝ × ℝ)))).lt_top_of_isCompact
  map_mul_left_eq_self g := (kl_light_cone_volume_preserving g).map_eq
  open_pos :=
    (inferInstance : Measure.IsOpenPosMeasure (volume : Measure (ℝ × (ℝ × ℝ)))).open_pos

/-- Haar uniqueness for the boost–null-rotation group, on the plain coordinate type. -/
private theorem kl_light_cone_haar_unique (η : Measure (ℝ × (ℝ × ℝ)))
    (hη : ∀ K : Set (ℝ × (ℝ × ℝ)), IsCompact K → η K < ∞)
    (hInv : ∀ g, η.map (klLightConeAct g) = η) :
    ∃ c : NNReal, η = c • volume := by
  let η' : Measure KLLightCone := η
  have : IsFiniteMeasureOnCompacts η' := ⟨fun {K} hK => hη K hK⟩
  have : Measure.IsMulLeftInvariant η' := ⟨fun g => hInv g⟩
  exact ⟨_, Measure.isMulLeftInvariant_eq_smul η' volume⟩

/-! Algebraic identities of the coordinates and the Lorentz action. -/

/-- The momentum built from `(m², s, q)` has Minkowski square `m²`. -/
theorem kl_light_cone_momentum_mass_sq (z : ℝ × (ℝ × (ℝ × ℝ))) :
    klMinkowskiSq (klLightConeMomentum z) = z.1 := by
  have he : Real.exp z.2.1 * Real.exp (-z.2.1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [klMinkowskiSq, klLightConeMomentum]
  linear_combination (z.1 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2) * he

/-- Its light-cone component `E + p_z` is `eˢ`, hence positive. -/
theorem kl_light_cone_momentum_plus (z : ℝ × (ℝ × (ℝ × ℝ))) :
    (klLightConeMomentum z).1 + (klLightConeMomentum z).2.2.2 = Real.exp z.2.1 := by
  simp only [klLightConeMomentum]
  ring

/-- Coordinates of the momentum recover `(m², s, q)`. -/
theorem kl_light_cone_coord_momentum (z : ℝ × (ℝ × (ℝ × ℝ))) :
    klLightConeCoord (klLightConeMomentum z) = z := by
  refine Prod.ext (kl_light_cone_momentum_mass_sq z) (Prod.ext ?_ rfl)
  change Real.log ((klLightConeMomentum z).1 + (klLightConeMomentum z).2.2.2) = z.2.1
  rw [kl_light_cone_momentum_plus, Real.log_exp]

/-- On `E + p_z > 0` the momentum is recovered from its coordinates. -/
theorem kl_light_cone_momentum_coord (p : ℝ × ℝ × ℝ × ℝ) (hPlus : 0 < p.1 + p.2.2.2) :
    klLightConeMomentum (klLightConeCoord p) = p := by
  have he : Real.exp (-Real.log (p.1 + p.2.2.2)) * (p.1 + p.2.2.2) = 1 := by
    rw [Real.exp_neg, Real.exp_log hPlus, inv_mul_cancel₀ hPlus.ne']
  have hm : (klMinkowskiSq p + p.2.1 ^ 2 + p.2.2.1 ^ 2) *
      Real.exp (-Real.log (p.1 + p.2.2.2)) = p.1 - p.2.2.2 := by
    simp only [klMinkowskiSq]
    linear_combination (p.1 - p.2.2.2) * he
  simp only [klLightConeMomentum, klLightConeCoord, Real.exp_log hPlus, hm]
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_)) <;> dsimp only <;> ring

/-- The transformation preserves the Minkowski square. -/
theorem kl_null_rotation_boost_minkowski (g : ℝ × (ℝ × ℝ)) (p : ℝ × ℝ × ℝ × ℝ) :
    klMinkowskiSq (klNullRotationBoost g p) = klMinkowskiSq p := by
  have he : Real.exp g.1 * Real.exp (-g.1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [klMinkowskiSq, klNullRotationBoost]
  linear_combination (p.1 + p.2.2.2) * ((p.1 - p.2.2.2) +
      2 * (g.2.1 * p.2.1 + g.2.2 * p.2.2.1) + (g.2.1 ^ 2 + g.2.2 ^ 2) * (p.1 + p.2.2.2)) * he

/-- The coordinate action is the Lorentz transformation of the momentum. -/
theorem kl_light_cone_act_momentum (g : ℝ × (ℝ × ℝ)) (z : ℝ × (ℝ × (ℝ × ℝ))) :
    klLightConeMomentum (klMassLightConeAct g z) = klNullRotationBoost g (klLightConeMomentum z) := by
  have he : Real.exp z.2.1 * Real.exp (-z.2.1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [klLightConeMomentum, klMassLightConeAct, klLightConeAct, klNullRotationBoost,
    Real.exp_add, neg_add, Real.exp_add]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
  · linear_combination (Real.exp (-g.1) / 2) * (2 * (g.2.1 * z.2.2.1 + g.2.2 * z.2.2.2) +
      (g.2.1 ^ 2 + g.2.2 ^ 2) * Real.exp z.2.1) * he
  · ring
  · ring
  · linear_combination (-(Real.exp (-g.1)) / 2) * (2 * (g.2.1 * z.2.2.1 + g.2.2 * z.2.2.2) +
      (g.2.1 ^ 2 + g.2.2 ^ 2) * Real.exp z.2.1) * he

/-! The factorization. -/

/-- **Invariant mass-shell disintegration.** A measure on `(m², s, q)` invariant under the
boost–null-rotation group and finite on compact mass windows times compact light-cone windows
is the product of a unique mass-squared measure with Lebesgue measure `ds d²q`. -/
theorem kl_light_cone_factorization (ν : Measure (ℝ × (ℝ × (ℝ × ℝ))))
    (hInv : ∀ g, ν.map (klMassLightConeAct g) = ν)
    (hFinite : ∀ M : Set ℝ, IsCompact M → ∀ K : Set (ℝ × (ℝ × ℝ)), IsCompact K →
      ν (M ×ˢ K) < ∞) :
    ∃! ρ : Measure ℝ, ν = ρ.prod volume := by
  let W : Set (ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
  have hW : MeasurableSet W := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hWc : IsCompact W := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hv : (volume : Measure (ℝ × (ℝ × ℝ))) W = 1 := by
    simp only [W, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, mul_one]
  let ρ : Measure ℝ := (ν.restrict (univ ×ˢ W)).map Prod.fst
  have hρ (S : Set ℝ) (hS : MeasurableSet S) : ρ S = ν (S ×ˢ W) := by
    unfold ρ
    rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS)]
    congr 1
    ext z
    simp
  have hrect (S : Set ℝ) (hS : MeasurableSet S) (T : Set (ℝ × (ℝ × ℝ))) (hT : MeasurableSet T) :
      ((ν.restrict (S ×ˢ univ)).map Prod.snd) T = ν (S ×ˢ T) := by
    rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply (measurable_snd hT)]
    congr 1
    ext z
    simp [and_comm]
  have hAct (g : ℝ × (ℝ × ℝ)) : Measurable (klMassLightConeAct g) := by
    unfold klMassLightConeAct klLightConeAct
    fun_prop
  -- Bounded mass windows: Haar uniqueness on each window.
  have hBdd (S : Set ℝ) (hS : MeasurableSet S) (n : ℕ) (hSn : S ⊆ Icc (-(n : ℝ)) n)
      (T : Set (ℝ × (ℝ × ℝ))) (hT : MeasurableSet T) : ν (S ×ˢ T) = ρ S * volume T := by
    let η : Measure (ℝ × (ℝ × ℝ)) := (ν.restrict (S ×ˢ univ)).map Prod.snd
    have hηK (K : Set (ℝ × (ℝ × ℝ))) (hK : IsCompact K) : η K < ∞ := by
      change ((ν.restrict (S ×ˢ univ)).map Prod.snd) K < ∞
      rw [hrect S hS K hK.measurableSet]
      exact (measure_mono (prod_mono hSn subset_rfl)).trans_lt (hFinite _ isCompact_Icc K hK)
    have hηInv (g : ℝ × (ℝ × ℝ)) : η.map (klLightConeAct g) = η := by
      have hg : Measurable (klLightConeAct g) := (kl_light_cone_volume_preserving g).measurable
      ext A hA
      change ((ν.restrict (S ×ˢ univ)).map Prod.snd).map (klLightConeAct g) A =
        ((ν.restrict (S ×ˢ univ)).map Prod.snd) A
      rw [Measure.map_apply hg hA, hrect S hS _ (hg hA), hrect S hS A hA]
      have hh : (ν.map (klMassLightConeAct g)) (S ×ˢ A) = ν (S ×ˢ A) := by rw [hInv g]
      rw [Measure.map_apply (hAct g) (hS.prod hA)] at hh
      exact hh
    obtain ⟨c, hc⟩ := kl_light_cone_haar_unique η hηK hηInv
    have hw : η W = c * volume W := by rw [hc, Measure.coe_nnreal_smul_apply]
    change ((ν.restrict (S ×ˢ univ)).map Prod.snd) W = _ at hw
    rw [hrect S hS W hW, hv, mul_one, ← hρ S hS] at hw
    have hT' : η T = c * volume T := by rw [hc, Measure.coe_nnreal_smul_apply]
    change ((ν.restrict (S ×ˢ univ)).map Prod.snd) T = _ at hT'
    rw [hrect S hS T hT, ← hw] at hT'
    exact hT'
  -- All mass sets by monotone exhaustion.
  have hAll (S : Set ℝ) (hS : MeasurableSet S) (T : Set (ℝ × (ℝ × ℝ))) (hT : MeasurableSet T) :
      ν (S ×ˢ T) = ρ S * volume T := by
    let Sn : ℕ → Set ℝ := fun n => S ∩ Icc (-(n : ℝ)) n
    have hmono : Monotone Sn := by
      intro m n hmn
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact inter_subset_inter_right _ (Icc_subset_Icc (by linarith) hmn')
    have hU : ⋃ n, Sn n = S := by
      ext x
      simp only [Sn, mem_iUnion, mem_inter_iff, mem_Icc]
      constructor
      · rintro ⟨n, hx, -⟩
        exact hx
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_ge |x|
        exact ⟨n, hx, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have hmonoT : Monotone (fun n => Sn n ×ˢ T) := fun m n hmn => prod_mono (hmono hmn) subset_rfl
    have hUT : ⋃ n, Sn n ×ˢ T = S ×ˢ T := by rw [← iUnion_prod_const, hU]
    rw [← hUT, hmonoT.measure_iUnion, ← hU, hmono.measure_iUnion, ENNReal.iSup_mul]
    refine iSup_congr fun n => ?_
    exact hBdd (Sn n) (hS.inter measurableSet_Icc) n inter_subset_right T hT
  have : IsFiniteMeasureOnCompacts ρ :=
    ⟨fun {K} hK => by
      rw [hρ K hK.measurableSet]
      exact hFinite K hK W hWc⟩
  have hprod : ν = ρ.prod volume := by
    symm
    apply Measure.prod_eq
    intro S T hS hT
    exact hAll S hS T hT
  refine ⟨ρ, hprod, ?_⟩
  intro σ hσ
  ext S hS
  have hσS : ν (S ×ˢ W) = σ S := by
    have := congrArg (fun μ : Measure (ℝ × (ℝ × (ℝ × ℝ))) => μ (S ×ˢ W)) hσ
    rw [this, Measure.prod_prod, hv, mul_one]
  rw [← hσS, hρ S hS]

/-- **Momentum-space form.** A positive measure on momentum space carried by `E + p_z > 0`,
invariant under the boosts along `z` and the null rotations, and finite on compact windows of
`(m², log p⁺, p_⊥)`, is the image of `ρ(dm²) ⊗ ds d²q` under the shell parametrization for a
unique mass-squared measure `ρ`. -/
theorem kl_light_cone_momentum_factorization (μ : Measure (ℝ × ℝ × ℝ × ℝ))
    (hPlus : μ {p | p.1 + p.2.2.2 ≤ 0} = 0)
    (hInv : ∀ g, μ.map (klNullRotationBoost g) = μ)
    (hFinite : ∀ M : Set ℝ, IsCompact M → ∀ K : Set (ℝ × (ℝ × ℝ)), IsCompact K →
      μ.map klLightConeCoord (M ×ˢ K) < ∞) :
    ∃! ρ : Measure ℝ, μ = (ρ.prod volume).map klLightConeMomentum := by
  have hCoord : Measurable klLightConeCoord := by
    unfold klLightConeCoord klMinkowskiSq
    fun_prop
  have hMom : Measurable klLightConeMomentum := by
    unfold klLightConeMomentum
    fun_prop
  have hLor (g : ℝ × (ℝ × ℝ)) : Measurable (klNullRotationBoost g) := by
    unfold klNullRotationBoost
    fun_prop
  have hAct (g : ℝ × (ℝ × ℝ)) : Measurable (klMassLightConeAct g) := by
    unfold klMassLightConeAct klLightConeAct
    fun_prop
  have hae : ∀ᵐ p ∂μ, 0 < p.1 + p.2.2.2 := by
    rw [ae_iff]
    simpa only [not_lt] using hPlus
  have hBack : μ = (μ.map klLightConeCoord).map klLightConeMomentum := by
    rw [Measure.map_map hMom hCoord]
    conv_lhs => rw [← Measure.map_id (μ := μ)]
    exact Measure.map_congr (hae.mono fun p hp => (kl_light_cone_momentum_coord p hp).symm)
  have hInvCoord (g : ℝ × (ℝ × ℝ)) :
      (μ.map klLightConeCoord).map (klMassLightConeAct g) = μ.map klLightConeCoord := by
    have hInt : ∀ᵐ p ∂μ, klMassLightConeAct g (klLightConeCoord p) =
        klLightConeCoord (klNullRotationBoost g p) := by
      refine hae.mono fun p hp => ?_
      calc klMassLightConeAct g (klLightConeCoord p)
          = klLightConeCoord (klLightConeMomentum
              (klMassLightConeAct g (klLightConeCoord p))) :=
            (kl_light_cone_coord_momentum _).symm
        _ = klLightConeCoord (klNullRotationBoost g p) := by
            rw [kl_light_cone_act_momentum, kl_light_cone_momentum_coord p hp]
    calc (μ.map klLightConeCoord).map (klMassLightConeAct g)
        = μ.map (klMassLightConeAct g ∘ klLightConeCoord) := Measure.map_map (hAct g) hCoord
      _ = μ.map (klLightConeCoord ∘ klNullRotationBoost g) := Measure.map_congr hInt
      _ = (μ.map (klNullRotationBoost g)).map klLightConeCoord :=
          (Measure.map_map hCoord (hLor g)).symm
      _ = μ.map klLightConeCoord := by rw [hInv g]
  obtain ⟨ρ, hρ, hUniq⟩ := kl_light_cone_factorization (μ.map klLightConeCoord) hInvCoord hFinite
  refine ⟨ρ, by rw [hBack, hρ], fun σ hσ => hUniq σ ?_⟩
  have hσ' : μ = (σ.prod volume).map klLightConeMomentum := hσ
  show μ.map klLightConeCoord = σ.prod volume
  rw [hσ', Measure.map_map hCoord hMom]
  conv_rhs => rw [← Measure.map_id (μ := σ.prod volume)]
  congr 1
  funext z
  exact kl_light_cone_coord_momentum z

/-! ## Null ray, shell change of variables and the textbook form (QF-20.3–QF-20.5) -/

/-- Proof-only: the segment `{(λ, 0, 0, −λ) : 0 < λ ≤ L}` of the backward-pointing null ray. -/
private def klRayPiece (L : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.2.1 = 0 ∧ p.2.2.1 = 0 ∧ p.2.2.2 = -p.1 ∧ 0 < p.1 ∧ p.1 ≤ L}

private theorem kl_rot_measurable (θ : ℝ) : Measurable (klRotYZ θ) := by
  unfold klRotYZ
  fun_prop

private theorem kl_ray_piece_measurable (L : ℝ) : MeasurableSet (klRayPiece L) := by
  have h : klRayPiece L = {p : ℝ × ℝ × ℝ × ℝ | p.2.1 = 0} ∩ ({p | p.2.2.1 = 0} ∩
      ({p | p.2.2.2 = -p.1} ∩ ({p | 0 < p.1} ∩ {p | p.1 ≤ L}))) := by
    ext p
    simp [klRayPiece]
  rw [h]
  refine (measurableSet_eq_fun (f := fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) (g := fun _ => (0 : ℝ))
    (by fun_prop) (by fun_prop)).inter ((measurableSet_eq_fun
    (f := fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) (g := fun _ => (0 : ℝ)) (by fun_prop)
    (by fun_prop)).inter ((measurableSet_eq_fun (f := fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2)
    (g := fun p => -p.1) (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (f := fun _ : ℝ × ℝ × ℝ × ℝ => (0 : ℝ)) (g := fun p => p.1)
    (by fun_prop) (by fun_prop)).inter (measurableSet_le (f := fun p : ℝ × ℝ × ℝ × ℝ => p.1)
    (g := fun _ => L) (by fun_prop) (by fun_prop)))))

private theorem kl_rot_ray_mem {θ L : ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (h : klRotYZ θ p ∈ klRayPiece L) :
    p.2.1 = 0 ∧ p.2.2.1 = -p.1 * Real.sin θ ∧ p.2.2.2 = -p.1 * Real.cos θ ∧
      0 < p.1 ∧ p.1 ≤ L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [klRotYZ] at h1 h2 h3 h4 h5
  have hsc := Real.sin_sq_add_cos_sq θ
  refine ⟨h1, ?_, ?_, h4, h5⟩
  · linear_combination Real.cos θ * h2 + Real.sin θ * h3 - p.2.2.1 * hsc
  · linear_combination (-Real.sin θ) * h2 + Real.cos θ * h3 - p.2.2.2 * hsc

/-- Countably many disjoint rotated copies of a ray segment fit in one compact ball. -/
private theorem kl_ray_piece_null (μ : Measure (ℝ × ℝ × ℝ × ℝ)) [IsFiniteMeasureOnCompacts μ]
    (hRot : ∀ θ, μ.map (klRotYZ θ) = μ) (L : ℝ) : μ (klRayPiece L) = 0 := by
  let θ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let B : ℕ → Set (ℝ × ℝ × ℝ × ℝ) := fun n => klRotYZ (θ n) ⁻¹' klRayPiece L
  have hBm (n : ℕ) : MeasurableSet (B n) := (kl_rot_measurable _) (kl_ray_piece_measurable L)
  have hB (n : ℕ) : μ (B n) = μ (klRayPiece L) := by
    have hh : (μ.map (klRotYZ (θ n))) (klRayPiece L) = μ (klRayPiece L) := by rw [hRot]
    rwa [Measure.map_apply (kl_rot_measurable _) (kl_ray_piece_measurable L)] at hh
  have hθ (n : ℕ) : θ n ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hpos : 0 < θ n := by positivity
    have hle : θ n ≤ 1 := by
      simp only [θ]
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    constructor <;> linarith [Real.pi_gt_three]
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro n m hnm
    refine Set.disjoint_left.mpr fun p hn hm => hnm ?_
    obtain ⟨-, hyn, -, hpos, -⟩ := kl_rot_ray_mem hn
    obtain ⟨-, hym, -, -, -⟩ := kl_rot_ray_mem hm
    have hs : Real.sin (θ n) = Real.sin (θ m) := by
      have hprod : p.1 * (Real.sin (θ n) - Real.sin (θ m)) = 0 := by
        linear_combination hyn - hym
      rcases mul_eq_zero.mp hprod with h | h
      · linarith
      · linarith
    have hnm' := Real.injOn_sin (hθ n) (hθ m) hs
    have h2 : ((n : ℝ) + 1)⁻¹ = ((m : ℝ) + 1)⁻¹ := by simpa [θ, one_div] using hnm'
    have h3 : (n : ℝ) = m := add_right_cancel (inv_inj.mp h2)
    exact_mod_cast h3
  have hsub : (⋃ n, B n) ⊆ Metric.closedBall (0 : ℝ × ℝ × ℝ × ℝ) L := by
    intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    obtain ⟨hx, hy, hz, hpos, hL⟩ := kl_rot_ray_mem hn
    have hs : |(-p.1 * Real.sin (θ n))| ≤ L := by
      rw [abs_mul, abs_neg, abs_of_pos hpos]
      exact (mul_le_of_le_one_right hpos.le (Real.abs_sin_le_one _)).trans hL
    have hc : |(-p.1 * Real.cos (θ n))| ≤ L := by
      rw [abs_mul, abs_neg, abs_of_pos hpos]
      exact (mul_le_of_le_one_right hpos.le (Real.abs_cos_le_one _)).trans hL
    rw [mem_closedBall_zero_iff]
    simp only [Prod.norm_def, Real.norm_eq_abs, hx, hy, hz, abs_zero, max_le_iff]
    exact ⟨by rw [abs_of_pos hpos]; exact hL, by linarith, hs, hc⟩
  have hfin : μ (Metric.closedBall (0 : ℝ × ℝ × ℝ × ℝ) L) < ∞ :=
    (isCompact_closedBall _ _).measure_lt_top
  have hU : μ (⋃ n, B n) = ∑' _ : ℕ, μ (klRayPiece L) := by
    rw [measure_iUnion hdisj hBm]
    exact tsum_congr hB
  by_contra hne
  have htop : ∑' _ : ℕ, μ (klRayPiece L) = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero hne
  have hlt := (measure_mono hsub).trans_lt hfin
  rw [hU, htop] at hlt
  exact lt_irrefl _ hlt

/-- A point of the closed forward cone with `E + p_z ≤ 0` lies on the ray `(λ, 0, 0, −λ)`. -/
private theorem kl_cone_minus_ray (p : ℝ × ℝ × ℝ × ℝ) (hC : p ∈ klForwardCone)
    (hP : p.1 + p.2.2.2 ≤ 0) : p.2.1 = 0 ∧ p.2.2.1 = 0 ∧ p.2.2.2 = -p.1 := by
  obtain ⟨hE, hN⟩ := hC
  have hz : p.2.2.2 ≤ -p.1 := by linarith
  have hz2 : p.1 ^ 2 ≤ p.2.2.2 ^ 2 := by nlinarith
  have hx1 : p.2.1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg p.2.2.1]) (sq_nonneg _)
  have hx2 : p.2.2.1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg p.2.1]) (sq_nonneg _)
  refine ⟨pow_eq_zero_iff two_ne_zero |>.mp hx1, pow_eq_zero_iff two_ne_zero |>.mp hx2, ?_⟩
  refine le_antisymm hz ?_
  nlinarith

/-- **Null ray.** For a locally finite measure carried by the closed forward cone and invariant
under the rotations about the `x`-axis, the half-space `E + p_z ≤ 0` carries only the atom at
the origin. -/
theorem kl_null_ray_eq_vacuum (μ : Measure (ℝ × ℝ × ℝ × ℝ)) [IsFiniteMeasureOnCompacts μ]
    (hRot : ∀ θ, μ.map (klRotYZ θ) = μ) (hCone : μ klForwardConeᶜ = 0) :
    μ {p | p.1 + p.2.2.2 ≤ 0} = μ {0} := by
  apply le_antisymm
  · have hsub : {p : ℝ × ℝ × ℝ × ℝ | p.1 + p.2.2.2 ≤ 0} ⊆
        klForwardConeᶜ ∪ ({0} ∪ ⋃ n : ℕ, klRayPiece n) := by
      intro p hp
      by_cases hC : p ∈ klForwardCone
      · right
        obtain ⟨hx, hy, hz⟩ := kl_cone_minus_ray p hC hp
        by_cases h0 : p.1 = 0
        · left
          exact Prod.ext h0 (Prod.ext hx (Prod.ext hy (by rw [hz, h0, neg_zero]; rfl)))
        · right
          obtain ⟨n, hn⟩ := exists_nat_ge p.1
          refine mem_iUnion.mpr ⟨n, ?_⟩
          show p ∈ klRayPiece n
          unfold klRayPiece
          exact ⟨hx, hy, hz, lt_of_le_of_ne hC.1 (Ne.symm h0), hn⟩
      · left
        exact hC
    calc μ _ ≤ μ (klForwardConeᶜ ∪ ({0} ∪ ⋃ n : ℕ, klRayPiece n)) := measure_mono hsub
      _ ≤ μ klForwardConeᶜ + μ ({0} ∪ ⋃ n : ℕ, klRayPiece n) := measure_union_le _ _
      _ ≤ μ klForwardConeᶜ + (μ {0} + μ (⋃ n : ℕ, klRayPiece n)) := by
          gcongr
          exact measure_union_le _ _
      _ ≤ μ klForwardConeᶜ + (μ {0} + ∑' n : ℕ, μ (klRayPiece n)) := by
          gcongr
          exact measure_iUnion_le _
      _ = μ {0} := by simp [hCone, kl_ray_piece_null μ hRot]
  · refine measure_mono fun p hp => ?_
    rw [mem_singleton_iff.mp hp]
    simp

/-- Local finiteness on momentum space gives the light-cone finiteness hypothesis. -/
private theorem kl_coord_finite (μ : Measure (ℝ × ℝ × ℝ × ℝ)) [IsFiniteMeasureOnCompacts μ]
    (hPlus : μ {p | p.1 + p.2.2.2 ≤ 0} = 0) (M : Set ℝ) (hM : IsCompact M)
    (K : Set (ℝ × (ℝ × ℝ))) (hK : IsCompact K) : μ.map klLightConeCoord (M ×ˢ K) < ∞ := by
  have hCoord : Measurable klLightConeCoord := by
    unfold klLightConeCoord klMinkowskiSq
    fun_prop
  have hMom : Continuous klLightConeMomentum := by
    unfold klLightConeMomentum
    fun_prop
  rw [Measure.map_apply hCoord (hM.prod hK).measurableSet]
  have hsub : klLightConeCoord ⁻¹' (M ×ˢ K) ⊆
      klLightConeMomentum '' (M ×ˢ K) ∪ {p | p.1 + p.2.2.2 ≤ 0} := by
    intro p hp
    by_cases h : 0 < p.1 + p.2.2.2
    · exact Or.inl ⟨_, hp, kl_light_cone_momentum_coord p h⟩
    · exact Or.inr (not_lt.mp h)
  calc μ _ ≤ μ (klLightConeMomentum '' (M ×ˢ K) ∪ {p | p.1 + p.2.2.2 ≤ 0}) := measure_mono hsub
    _ ≤ μ (klLightConeMomentum '' (M ×ˢ K)) + μ {p | p.1 + p.2.2.2 ≤ 0} := measure_union_le _ _
    _ < ∞ := by
        rw [hPlus, add_zero]
        exact ((hM.prod hK).image hMom).measure_lt_top

private theorem kl_shell_z_deriv (c s : ℝ) :
    HasDerivAt (klShellZ c) ((Real.exp s + c * Real.exp (-s)) / 2) s := by
  have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  have h := ((Real.hasDerivAt_exp s).sub (h2.const_mul c)).div_const 2
  unfold klShellZ
  convert h using 1
  ring

/-- One-dimensional fibre: `ds = dp_z / E` on a shell fibre with `c = m² + |p_⊥|² > 0`. -/
private theorem kl_shell_z_lintegral (c : ℝ) (hc : 0 < c) (F : ℝ → ℝ≥0∞) :
    ∫⁻ s, F (klShellZ c s) = ∫⁻ p, ENNReal.ofReal (1 / Real.sqrt (c + p ^ 2)) * F p := by
  have hD : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (klShellZ c)
      ((Real.exp x + c * Real.exp (-x)) / 2) univ x :=
    fun x _ => (kl_shell_z_deriv c x).hasDerivWithinAt
  have hInj : InjOn (klShellZ c) univ := by
    intro s _ t _ hst
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := Real.exp_lt_exp.mpr h
      have h2 := Real.exp_lt_exp.mpr (neg_lt_neg h)
      unfold klShellZ at hst
      nlinarith
    · have h1 := Real.exp_lt_exp.mpr h
      have h2 := Real.exp_lt_exp.mpr (neg_lt_neg h)
      unfold klShellZ at hst
      nlinarith
  have hImg : klShellZ c '' univ = univ := by
    refine eq_univ_of_forall fun p => ⟨Real.log (p + Real.sqrt (p ^ 2 + c)), mem_univ _, ?_⟩
    have hr := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p ^ 2 + c)
    have hr0 := Real.sqrt_nonneg (p ^ 2 + c)
    have hpos : 0 < p + Real.sqrt (p ^ 2 + c) := by nlinarith
    unfold klShellZ
    rw [Real.exp_neg, Real.exp_log hpos]
    field_simp
    linear_combination hr
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hD hInj
    (fun p => ENNReal.ofReal (1 / Real.sqrt (c + p ^ 2)) * F p)
  rw [hImg, setLIntegral_univ, setLIntegral_univ] at h
  rw [h]
  refine lintegral_congr fun s => ?_
  have he : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE : 0 < (Real.exp s + c * Real.exp (-s)) / 2 := by positivity
  have hsq : c + klShellZ c s ^ 2 = ((Real.exp s + c * Real.exp (-s)) / 2) ^ 2 := by
    unfold klShellZ
    linear_combination (-c) * he
  rw [hsq, Real.sqrt_sq hE.le, abs_of_pos hE, ← mul_assoc, ← ENNReal.ofReal_mul hE.le,
    mul_one_div_cancel hE.ne', ENNReal.ofReal_one, one_mul]

/-- **Shell change of variables.** On the shell of mass squared `m2 ≥ 0` the light-cone
measure `ds d²q` is the invariant measure `d³p / E`, `E = √(m2 + |p|²)`. -/
theorem kl_shell_spatial_lintegral (m2 : ℝ) (hm : 0 ≤ m2) (F : ℝ × ℝ × ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ x, F (klShellSpatial m2 x) =
      ∫⁻ q : ℝ × ℝ, ∫⁻ pz : ℝ,
        ENNReal.ofReal (1 / Real.sqrt (m2 + q.1 ^ 2 + q.2 ^ 2 + pz ^ 2)) * F (q.1, q.2, pz) := by
  have hS : Measurable (klShellSpatial m2) := by
    unfold klShellSpatial klShellZ
    fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod_symm' (fun x => F (klShellSpatial m2 x)) (hF.comp hS)]
  apply lintegral_congr_ae
  have hq : ∀ᵐ q : ℝ × ℝ ∂volume, q ≠ 0 := by
    rw [ae_iff]
    have hset : {q : ℝ × ℝ | ¬q ≠ 0} = {0} := by
      ext q
      simp
    rw [hset]
    exact measure_singleton 0
  filter_upwards [hq] with q hq0
  have hc : 0 < m2 + q.1 ^ 2 + q.2 ^ 2 := by
    have hor : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
      by_contra h
      exact hq0 (Prod.ext (by by_contra h1; exact h (Or.inl h1))
        (by by_contra h2; exact h (Or.inr h2)))
    rcases hor with h | h
    · have := lt_of_le_of_ne (sq_nonneg q.1) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg q.2]
    · have := lt_of_le_of_ne (sq_nonneg q.2) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg q.1]
  exact kl_shell_z_lintegral _ hc (fun pz => F (q.1, q.2, pz))

private theorem kl_momentum_shell (m2 : ℝ) (hm : 0 ≤ m2) (x : ℝ × (ℝ × ℝ)) :
    klLightConeMomentum (m2, x) =
      (Real.sqrt (m2 + (klShellSpatial m2 x).1 ^ 2 + (klShellSpatial m2 x).2.1 ^ 2 +
        (klShellSpatial m2 x).2.2 ^ 2), klShellSpatial m2 x) := by
  have he : Real.exp x.1 * Real.exp (-x.1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE : 0 ≤ (Real.exp x.1 + (m2 + x.2.1 ^ 2 + x.2.2 ^ 2) * Real.exp (-x.1)) / 2 := by
    positivity
  have hsq : m2 + (klShellSpatial m2 x).1 ^ 2 + (klShellSpatial m2 x).2.1 ^ 2 +
      (klShellSpatial m2 x).2.2 ^ 2 =
      ((Real.exp x.1 + (m2 + x.2.1 ^ 2 + x.2.2 ^ 2) * Real.exp (-x.1)) / 2) ^ 2 := by
    simp only [klShellSpatial, klShellZ]
    linear_combination (-(m2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * he
  rw [hsq, Real.sqrt_sq hE]
  rfl

/-- **Källén–Lehmann spectral measure, textbook form.** A locally finite measure on momentum
space carried by the closed forward cone, with no atom at the origin, invariant under the boosts
along `z`, the null rotations and the rotations about the `x`-axis, is a superposition of the
invariant shell measures: `μ = ∫ ρ(dm²) d³p / E_m(p)` for a mass-squared measure `ρ` on
`[0, ∞)`. (The textbook `d³p / (2E)` differs by the factor 2, absorbed into `ρ`.) -/
theorem kl_spectral_shell_representation (μ : Measure (ℝ × ℝ × ℝ × ℝ))
    [IsFiniteMeasureOnCompacts μ] (hCone : μ klForwardConeᶜ = 0) (hVac : μ {0} = 0)
    (hInv : ∀ g, μ.map (klNullRotationBoost g) = μ) (hRot : ∀ θ, μ.map (klRotYZ θ) = μ) :
    ∃ ρ : Measure ℝ, ρ (Iio 0) = 0 ∧ μ = (ρ.prod volume).map klLightConeMomentum ∧
      ∀ F : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞, Measurable F →
        ∫⁻ p, F p ∂μ = ∫⁻ m2, (∫⁻ q : ℝ × ℝ, ∫⁻ pz : ℝ,
          ENNReal.ofReal (1 / Real.sqrt (m2 + q.1 ^ 2 + q.2 ^ 2 + pz ^ 2)) *
            F (Real.sqrt (m2 + q.1 ^ 2 + q.2 ^ 2 + pz ^ 2), q.1, q.2, pz)) ∂ρ := by
  have hPlus : μ {p | p.1 + p.2.2.2 ≤ 0} = 0 := by
    rw [kl_null_ray_eq_vacuum μ hRot hCone, hVac]
  obtain ⟨ρ, hρ, -⟩ := kl_light_cone_momentum_factorization μ hPlus hInv (kl_coord_finite μ hPlus)
  have hMom : Measurable klLightConeMomentum := by
    unfold klLightConeMomentum
    fun_prop
  have hCm : MeasurableSet klForwardConeᶜ := by
    have h : klForwardCone = {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1} ∩
        {p | p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 ≤ p.1 ^ 2} := by
      ext p
      simp [klForwardCone]
    rw [h]
    exact ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).measurableSet.compl
  have hNeg : ρ (Iio 0) = 0 := by
    let W : Set (ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
    have hv : (volume : Measure (ℝ × (ℝ × ℝ))) W = 1 := by
      simp only [W, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, mul_one]
    have hsub : Iio (0 : ℝ) ×ˢ W ⊆ klLightConeMomentum ⁻¹' klForwardConeᶜ := by
      intro z hz hC
      have hm := kl_light_cone_momentum_mass_sq z
      have hz1 : z.1 < 0 := hz.1
      obtain ⟨-, hN⟩ := hC
      simp only [klMinkowskiSq] at hm
      linarith
    have h0 : (ρ.prod volume) (Iio 0 ×ˢ W) = 0 := by
      refine le_antisymm ?_ (by simp)
      calc (ρ.prod volume) (Iio 0 ×ˢ W)
          ≤ (ρ.prod volume) (klLightConeMomentum ⁻¹' klForwardConeᶜ) := measure_mono hsub
        _ = ((ρ.prod volume).map klLightConeMomentum) klForwardConeᶜ :=
            (Measure.map_apply hMom hCm).symm
        _ = 0 := by rw [← hρ, hCone]
    rwa [Measure.prod_prod, hv, mul_one] at h0
  refine ⟨ρ, hNeg, hρ, fun F hF => ?_⟩
  rw [hρ, lintegral_map hF hMom, lintegral_prod (fun z => F (klLightConeMomentum z)) (hF.comp hMom).aemeasurable]
  apply lintegral_congr_ae
  have hae : ∀ᵐ m2 ∂ρ, 0 ≤ m2 := by
    rw [ae_iff]
    have hset : {m2 : ℝ | ¬0 ≤ m2} = Iio 0 := by
      ext m2
      simp
    rw [hset]
    exact hNeg
  filter_upwards [hae] with m2 hm
  have hG : Measurable fun v : ℝ × ℝ × ℝ =>
      F (Real.sqrt (m2 + v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2), v) :=
    hF.comp (Continuous.measurable (by fun_prop))
  have hfun : (fun x => F (klLightConeMomentum (m2, x))) = fun x =>
      (fun v : ℝ × ℝ × ℝ => F (Real.sqrt (m2 + v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2), v))
        (klShellSpatial m2 x) := by
    funext x
    rw [kl_momentum_shell m2 hm x]
  change ∫⁻ x, F (klLightConeMomentum (m2, x)) = _
  rw [hfun, kl_shell_spatial_lintegral m2 hm _ hG]

end Coelestis.QuantumFieldTheory
