import Coelestis.QuantumFieldTheory.KallenLehmannLightCone

/-! # QF-20 · A unit-mass shell and concrete light-cone momenta

The product of the unit mass-squared atom with Lebesgue measure `ds d²q` satisfies the
invariance and local finiteness hypotheses, and the factorization returns exactly that atom.
The shell parametrization sends `(m², s, q) = (1, 0, 0)` to the rest momentum `(1, 0, 0, 0)`,
and the identity group element fixes every momentum. -/

set_option autoImplicit false
open MeasureTheory Set Coelestis.QuantumFieldTheory
open scoped ENNReal

private noncomputable def unitShell : Measure (ℝ × (ℝ × (ℝ × ℝ))) :=
  (Measure.dirac (1 : ℝ)).prod volume

private theorem unitShell_invariant (g : ℝ × (ℝ × ℝ)) :
    unitShell.map (klMassLightConeAct g) = unitShell := by
  have hc : klMassLightConeAct g = Prod.map id (klLightConeAct g) := rfl
  unfold unitShell
  rw [hc, ← Measure.map_prod_map _ _ measurable_id (kl_light_cone_volume_preserving g).measurable,
    Measure.map_id, (kl_light_cone_volume_preserving g).map_eq]

private theorem unitShell_finite (M : Set ℝ) (_hM : IsCompact M) (K : Set (ℝ × (ℝ × ℝ)))
    (hK : IsCompact K) : unitShell (M ×ˢ K) < ∞ := by
  unfold unitShell
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (prob_le_one.trans_lt ENNReal.one_lt_top) hK.measure_lt_top

/-- Non-vacuity: the hypotheses hold for the unit shell, and the mass measure is `δ₁`. -/
example : ∃! ρ : Measure ℝ, unitShell = ρ.prod volume :=
  kl_light_cone_factorization unitShell unitShell_invariant unitShell_finite

example (ρ : Measure ℝ) (hρ : unitShell = ρ.prod volume) : ρ = Measure.dirac 1 := by
  obtain ⟨σ, -, hσ⟩ := kl_light_cone_factorization unitShell unitShell_invariant unitShell_finite
  exact (hσ ρ hρ).trans (hσ _ rfl).symm

/-- Known answer: unit mass at `s = 0`, `q = 0` is the rest momentum. -/
example : klLightConeMomentum (1, 0, (0, 0)) = (1, 0, 0, 0) := by
  simp [klLightConeMomentum]

/-- Known answer: the rest momentum has Minkowski square one. -/
example : klMinkowskiSq (1, 0, 0, 0) = 1 := by
  norm_num [klMinkowskiSq]

/-- Known answer: the identity element acts trivially on momenta. -/
example (p : ℝ × ℝ × ℝ × ℝ) : klNullRotationBoost (0, (0, 0)) p = p := by
  simp only [klNullRotationBoost, Real.exp_zero, neg_zero]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> ring

private theorem klRotYZ_measurable' (θ : ℝ) : Measurable (klRotYZ θ) := by
  unfold klRotYZ
  fun_prop

/-- Non-vacuity and known answer for the null-ray theorem: the vacuum atom `δ₀` is rotation
invariant and carried by the forward cone, and the half-space `E + p_z ≤ 0` has `δ₀`-measure 1,
exactly the atom at the origin. -/
example : (Measure.dirac (0 : ℝ × ℝ × ℝ × ℝ)) {p | p.1 + p.2.2.2 ≤ 0} = 1 := by
  have hRot (θ : ℝ) : (Measure.dirac (0 : ℝ × ℝ × ℝ × ℝ)).map (klRotYZ θ) = Measure.dirac 0 := by
    rw [Measure.map_dirac' (klRotYZ_measurable' θ)]
    congr 1
    simp [klRotYZ]
  have hCone : (Measure.dirac (0 : ℝ × ℝ × ℝ × ℝ)) klForwardConeᶜ = 0 := by
    rw [Measure.dirac_apply]
    simp [klForwardCone]
  rw [kl_null_ray_eq_vacuum _ hRot hCone, Measure.dirac_apply]
  simp

/-- Known answer: the rotation by `0` is the identity. -/
example (p : ℝ × ℝ × ℝ × ℝ) : klRotYZ 0 p = p := by
  simp [klRotYZ]

/-- Known answer: on the unit shell, `s = 0` and `q = 0` give zero spatial momentum. -/
example : klShellSpatial 1 (0, (0, 0)) = (0, 0, 0) := by
  simp [klShellSpatial, klShellZ]
