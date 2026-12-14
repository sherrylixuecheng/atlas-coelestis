import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# EA-12 · Frank–Read source: critical stress from line tension (proof)

Proofs of the statements in `CoelestisStatements/Elasticity/FrankRead.lean`, under the same
names. Catalogue id EA-12.

**Proof sketch.** Pins at `(∓L/2, 0)`. If a circle of radius `R` with centre `c` passes through
both pins, the triangle inequality gives `L ≤ 2R`; conversely the centre `(0, √(R² − L²/4))`
works whenever `R ≥ L/2`. The force balance `τ b R = T` fixes `R = T/(τ b)`, and for `τ, b, L > 0`
the inequality `L/2 ≤ T/(τ b)` is `τ ≤ 2T/(bL)` after clearing positive denominators. The bow
height satisfies `h (R + √(R² − L²/4)) = L²/4`, so `h = (L²/4)/(R + √(R² − L²/4))` decreases
strictly in `R`; `R = T/(τ b)` decreases strictly in `τ`, hence `h` increases strictly in `τ` up to
`τ_c`, where `R = L/2` and `h = L/2` (semicircle).
-/

namespace Coelestis.Elasticity

/-- Left pinning point `(−L/2, 0)` of the source segment in the slip plane. -/
noncomputable def leftPin (L : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[-(L / 2), 0]

/-- Right pinning point `(L/2, 0)` of the source segment in the slip plane. -/
noncomputable def rightPin (L : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[L / 2, 0]

/-- Centre `(0, √(R² − L²/4))` of a circle of radius `R` through both pins (for `R ≥ L/2`). -/
noncomputable def arcCentre (R L : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, Real.sqrt (R ^ 2 - (L / 2) ^ 2)]

/-- Bow height (sagitta) `h = R − √(R² − L²/4)` of the minor circular arc of radius `R` on the
chord of length `L` between the pins. -/
noncomputable def sagitta (R L : ℝ) : ℝ := R - Real.sqrt (R ^ 2 - (L / 2) ^ 2)

/-- Apex `(0, −h)` of the bowed minor arc, a distance `h` (the sagitta) below the chord. -/
noncomputable def bowApex (R L : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[0, -sagitta R L]

/-- Equilibrium radius `R = T/(τ b)` of a dislocation segment with line tension `T` under the
resolved shear stress `τ` (Burgers vector magnitude `b`). -/
noncomputable def bowRadius (T τ b : ℝ) : ℝ := T / (τ * b)

/-- Frank–Read critical stress `τ_c = 2T/(bL)` for a source of length `L`. -/
noncomputable def criticalStress (T b L : ℝ) : ℝ := 2 * T / (b * L)

/-- Standard estimate `T ≈ μ b² / 2` of the dislocation line tension (shear modulus `μ`). -/
noncomputable def lineTensionEstimate (μ b : ℝ) : ℝ := μ * b ^ 2 / 2

/-- An equilibrium bowed configuration of the pinned segment: a circular arc of radius `R > 0` with
centre `c` through both pins, whose line-tension restoring force balances the glide force,
`τ b R = T` (the model input). -/
def IsEquilibriumArc (T τ b L R : ℝ) (c : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < R ∧ dist c (leftPin L) = R ∧ dist c (rightPin L) = R ∧ τ * b * R = T

private theorem dist_sq_two (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem dist_eq_of_sq {x y : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R)
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = R ^ 2) : dist x y = R := by
  rw [← dist_sq_two] at h
  exact (sq_eq_sq₀ dist_nonneg hR).1 h

/-- The pins are a distance `L` apart. -/
theorem dist_leftPin_rightPin {L : ℝ} (hL : 0 ≤ L) : dist (leftPin L) (rightPin L) = L := by
  have h := dist_sq_two (leftPin L) (rightPin L)
  have h2 : dist (leftPin L) (rightPin L) ^ 2 = L ^ 2 := by
    rw [h]; simp [leftPin, rightPin]; ring
  exact (sq_eq_sq₀ dist_nonneg hL).1 h2

/-- The circle of radius `R ≥ L/2` about `arcCentre R L` passes through the left pin. -/
theorem dist_arcCentre_leftPin {R L : ℝ} (hL : 0 ≤ L) (hRL : L / 2 ≤ R) :
    dist (arcCentre R L) (leftPin L) = R := by
  have hR : 0 ≤ R := by linarith
  apply dist_eq_of_sq hR
  have hs : Real.sqrt (R ^ 2 - (L / 2) ^ 2) ^ 2 = R ^ 2 - (L / 2) ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  simp [arcCentre, leftPin]
  nlinarith [hs]

/-- The circle of radius `R ≥ L/2` about `arcCentre R L` passes through the right pin. -/
theorem dist_arcCentre_rightPin {R L : ℝ} (hL : 0 ≤ L) (hRL : L / 2 ≤ R) :
    dist (arcCentre R L) (rightPin L) = R := by
  have hR : 0 ≤ R := by linarith
  apply dist_eq_of_sq hR
  have hs : Real.sqrt (R ^ 2 - (L / 2) ^ 2) ^ 2 = R ^ 2 - (L / 2) ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  simp [arcCentre, rightPin]
  nlinarith [hs]

/-- The bow apex `(0, −h)` lies on the same circle, so `h` is the height of the arc above the
chord. -/
theorem dist_arcCentre_bowApex {R L : ℝ} (hR : 0 ≤ R) :
    dist (arcCentre R L) (bowApex R L) = R := by
  apply dist_eq_of_sq hR
  simp [arcCentre, bowApex, sagitta]

/-- **Chord geometry.** A circle of radius `R` passes through two pins a distance `L` apart iff
`R ≥ L/2` (equality: the semicircle). -/
theorem exists_arc_through_pins_iff {R L : ℝ} (hL : 0 ≤ L) :
    (∃ c : EuclideanSpace ℝ (Fin 2), dist c (leftPin L) = R ∧ dist c (rightPin L) = R) ↔
      L / 2 ≤ R := by
  constructor
  · rintro ⟨c, hl, hr⟩
    have := dist_triangle_left (leftPin L) (rightPin L) c
    rw [dist_leftPin_rightPin hL, hl, hr] at this
    linarith
  · intro hRL
    exact ⟨arcCentre R L, dist_arcCentre_leftPin hL hRL, dist_arcCentre_rightPin hL hRL⟩

/-- **Force balance fixes the radius.** An equilibrium arc has radius `R = T/(τ b)`. -/
theorem isEquilibriumArc_radius {T τ b L R : ℝ} {c : EuclideanSpace ℝ (Fin 2)}
    (hτ : τ ≠ 0) (hb : b ≠ 0) (h : IsEquilibriumArc T τ b L R c) : R = bowRadius T τ b := by
  rw [bowRadius, eq_div_iff (mul_ne_zero hτ hb), ← h.2.2.2]; ring

/-- `τ ≤ τ_c = 2T/(bL)` iff the equilibrium radius `T/(τ b)` is at least `L/2`. -/
theorem le_criticalStress_iff {T τ b L : ℝ} (hb : 0 < b) (hL : 0 < L) (hτ : 0 < τ) :
    τ ≤ criticalStress T b L ↔ L / 2 ≤ bowRadius T τ b := by
  rw [criticalStress, bowRadius, le_div_iff₀ (by positivity),
    div_le_div_iff₀ two_pos (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **Frank–Read equilibrium criterion.** For positive line tension, Burgers vector, source
length and stress, a bowed equilibrium arc between the pins exists iff `τ ≤ τ_c = 2T/(bL)`. -/
theorem exists_equilibriumArc_iff {T τ b L : ℝ} (hT : 0 < T) (hb : 0 < b) (hL : 0 < L)
    (hτ : 0 < τ) :
    (∃ (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)), IsEquilibriumArc T τ b L R c) ↔
      τ ≤ criticalStress T b L := by
  rw [le_criticalStress_iff hb hL hτ]
  constructor
  · rintro ⟨R, c, h⟩
    rw [← isEquilibriumArc_radius hτ.ne' hb.ne' h]
    exact (exists_arc_through_pins_iff hL.le).1 ⟨c, h.2.1, h.2.2.1⟩
  · intro hRL
    have hR : 0 < bowRadius T τ b := by unfold bowRadius; positivity
    obtain ⟨c, hl, hr⟩ := (exists_arc_through_pins_iff hL.le).2 hRL
    refine ⟨bowRadius T τ b, c, hR, hl, hr, ?_⟩
    unfold bowRadius; field_simp

/-- **No static bowed equilibrium** (the model's operating-regime criterion) holds iff
`τ > τ_c = 2T/(bL)`. This does not prove dynamical loop emission. -/
theorem frankRead_operates_iff {T τ b L : ℝ} (hT : 0 < T) (hb : 0 < b) (hL : 0 < L)
    (hτ : 0 < τ) :
    (¬ ∃ (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)), IsEquilibriumArc T τ b L R c) ↔
      criticalStress T b L < τ := by
  rw [exists_equilibriumArc_iff hT hb hL hτ, not_le]

/-- **`τ_c = μ b / L`** for the line-tension estimate `T = μ b² / 2`. -/
theorem criticalStress_lineTensionEstimate (μ : ℝ) {b L : ℝ} (hb : b ≠ 0) (hL : L ≠ 0) :
    criticalStress (lineTensionEstimate μ b) b L = μ * b / L := by
  unfold criticalStress lineTensionEstimate
  field_simp

/-- At the critical stress the equilibrium radius is `L/2`: the semicircle. -/
theorem bowRadius_criticalStress {T b L : ℝ} (hT : 0 < T) (hb : 0 < b) (hL : 0 < L) :
    bowRadius T (criticalStress T b L) b = L / 2 := by
  unfold bowRadius criticalStress
  field_simp

/-- The semicircle (`R = L/2`) has bow height `L/2`. -/
theorem sagitta_semicircle (L : ℝ) : sagitta (L / 2) L = L / 2 := by
  simp [sagitta]

/-- For `R ≥ L/2` the bow height lies between `0` and `L/2`. -/
theorem sagitta_nonneg_le {R L : ℝ} (hRL : L / 2 ≤ R) (hL : 0 ≤ L) :
    0 ≤ sagitta R L ∧ sagitta R L ≤ L / 2 := by
  have hR : 0 ≤ R := by linarith
  unfold sagitta
  constructor
  · have : Real.sqrt (R ^ 2 - (L / 2) ^ 2) ≤ R :=
      Real.sqrt_le_iff.2 ⟨hR, by nlinarith⟩
    linarith
  · have : R - L / 2 ≤ Real.sqrt (R ^ 2 - (L / 2) ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    linarith

private theorem sagitta_mul {R L : ℝ} (hRL : L / 2 ≤ R) (hL : 0 ≤ L) :
    sagitta R L * (R + Real.sqrt (R ^ 2 - (L / 2) ^ 2)) = (L / 2) ^ 2 := by
  have hs : Real.sqrt (R ^ 2 - (L / 2) ^ 2) ^ 2 = R ^ 2 - (L / 2) ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  unfold sagitta; nlinarith [hs]

/-- The bow height decreases strictly with the radius for `R ≥ L/2`. -/
theorem sagitta_strictAntiOn {L : ℝ} (hL : 0 < L) :
    StrictAntiOn (fun R => sagitta R L) (Set.Ici (L / 2)) := by
  intro R₁ h₁ R₂ h₂ h12
  simp only [Set.mem_Ici] at h₁ h₂
  have e₁ := sagitta_mul h₁ hL.le
  have e₂ := sagitta_mul h₂ hL.le
  have hs : Real.sqrt (R₁ ^ 2 - (L / 2) ^ 2) ≤ Real.sqrt (R₂ ^ 2 - (L / 2) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have p₁ : 0 < R₁ + Real.sqrt (R₁ ^ 2 - (L / 2) ^ 2) := by
    have := Real.sqrt_nonneg (R₁ ^ 2 - (L / 2) ^ 2); linarith
  have hd : R₁ + Real.sqrt (R₁ ^ 2 - (L / 2) ^ 2) <
      R₂ + Real.sqrt (R₂ ^ 2 - (L / 2) ^ 2) := by
    linarith
  have q₁ : sagitta R₁ L = (L / 2) ^ 2 / (R₁ + Real.sqrt (R₁ ^ 2 - (L / 2) ^ 2)) := by
    rw [eq_div_iff p₁.ne']; exact e₁
  have q₂ : sagitta R₂ L = (L / 2) ^ 2 / (R₂ + Real.sqrt (R₂ ^ 2 - (L / 2) ^ 2)) := by
    rw [eq_div_iff (by linarith)]; exact e₂
  show sagitta R₂ L < sagitta R₁ L
  rw [q₁, q₂]
  exact div_lt_div_of_pos_left (by positivity) p₁ hd

/-- **The bow grows with the stress.** The equilibrium bow height `h(T/(τ b))` increases strictly
with `τ` on `0 < τ ≤ τ_c`, from the straight line towards the semicircle. -/
theorem sagitta_bowRadius_strictMonoOn {T b L : ℝ} (hT : 0 < T) (hb : 0 < b) (hL : 0 < L) :
    StrictMonoOn (fun τ => sagitta (bowRadius T τ b) L) (Set.Ioc 0 (criticalStress T b L)) := by
  intro τ₁ h₁ τ₂ h₂ h12
  have r₁ := (le_criticalStress_iff hb hL h₁.1).1 h₁.2
  have r₂ := (le_criticalStress_iff hb hL h₂.1).1 h₂.2
  apply sagitta_strictAntiOn hL r₂ r₁
  unfold bowRadius
  exact div_lt_div_of_pos_left hT (mul_pos h₁.1 hb) (mul_lt_mul_of_pos_right h12 hb)

end Coelestis.Elasticity
