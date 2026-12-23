import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Coelestis.Elasticity.FrankRead

/-!
# EA-58 · Orowan equation and Taylor hardening (proof)

**Theory.** Two textbook relations of crystal plasticity, both built on dislocation glide.

*Orowan equation* (Orowan 1934). A block of height `h` and width `W` (unit depth) is crossed by
`N` straight edge dislocations with Burgers vector magnitude `b`, all of the same sign and on
slip planes parallel to the top face. Dislocation `i` has glided a distance `xᵢ` in the glide
direction. A dislocation that crosses the whole width offsets the top face by one slip step `b`;
the model input is that a partial traverse contributes the linear share `b xᵢ / W`. The top face
is then offset by `Δ = b Σ xᵢ / W`, so the plastic shear strain is
`γ = Δ / h = ρ b x̄` with `ρ = N / (h W)` and `x̄ = Σ xᵢ / N` (`orowan_shear`). If each
dislocation follows a differentiable glide path `xᵢ(t)` with velocity `vᵢ(t)` and `N` is fixed,
`γ̇ = ρ b v̄` (`hasDerivAt_plasticShear`); if only a subset `S` moves, `γ̇ = ρ_m b v̄_m` with the
mobile density `ρ_m = |S| / (h W)` and the mean velocity of the mobile dislocations
(`hasDerivAt_plasticShear_mobile`).

*Taylor hardening* (Taylor 1934). A gliding dislocation is pinned by forest dislocations that
thread its slip plane. The geometric step: if the threading points form a square array of
spacing `ℓ`, their areal density is `ρ = 1/ℓ²`, so `ℓ = ρ^{-1/2}` (`squareArrayDensity_eq_iff`).
The mechanical step reuses the Frank–Read bow-out result of EA-12 (`Elasticity.FrankRead`): a
segment of length `ℓ` with line tension `T` has a static bowed equilibrium iff
`τ ≤ 2T/(b ℓ)`. With `T = β μ b²` and `ℓ = ρ^{-1/2}` this threshold is `τ = α μ b √ρ` with
`α = 2β` (`criticalStress_forestSpacing`, `taylor_hardening_iff`); the estimate `T = μ b²/2`
gives `α = 1`. The constant `α` absorbs the line-tension coefficient `β` (core cut-off and
logarithm), the idealized square geometry of the forest, and in practice the junction strength
and statistical averaging over obstacles, none of which is derived here.

*Orowan bypass stress.* The same bow-out criterion with pins replaced by impenetrable particles a
free distance `L` apart and `T = μ b²/2` gives the bypass stress `τ = μ b / L`
(`orowan_bypass_iff`).

**Setting and assumptions.** Scalar, assumption-based. Orowan: finitely many straight parallel
dislocations of one sign; the linear partial-traverse share `b xᵢ / W` is built into
`surfaceOffset`; `h, W ≠ 0`, `N ≠ 0`; the dislocation count is constant in the rate form and the
glide paths are differentiable (explicit hypothesis `hGlide`); immobile dislocations are those with
zero velocity (`hImmobile`). Taylor and bypass: positivity of `β`, `μ`, `b`, `ρ`, `L` and `τ` is an
explicit hypothesis; the pinning points are taken as rigid, and passing the obstacles means "no
static bowed equilibrium" in the sense of EA-12, not a dynamical simulation.

**Version.** Orowan: the finite block model with the averaged strain over the block. Taylor: the
square-array forest with the Frank–Read threshold, so `α = 2β`. Bypass: the original line-tension
estimate `μ b / L`.

**Not covered.** Mixed signs and mixed edge/screw character, dislocation multiplication and
annihilation (time-dependent `ρ_m`), the continuum limit of the Orowan equation and its tensorial
form `ε̇ᵖ = Σ γ̇ (s ⊗ n)_sym`; random (Poisson) forest geometry, junction strengths, the value of `α`,
the Taylor polycrystal factor `M`, the hardening law `dτ/dγ` and dislocation storage
(Kocks–Mecking); the Ashby–Orowan logarithmic correction, finite particle size `L − 2r`, particle
shearing and the dependence on the particle volume fraction.

**Proof sketch.** Orowan: pull `b / W` out of the sum and clear denominators; the rate form
differentiates the sum term by term. Taylor: compute `1/(ρ^{-1/2})² = ρ`, substitute
`ℓ = ρ^{-1/2}` into `2T/(bℓ)`, and rewrite `frankRead_operates_iff` (EA-12).

Catalogue id: unassigned (new). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-! ## Orowan equation -/

/-- Offset of the top surface of the block relative to the bottom, `Δ = Σᵢ b · xᵢ / W`, produced
by `N` straight edge dislocations of Burgers vector magnitude `b` that have glided distances `xᵢ`
across a block of width `W`. A dislocation that crosses the whole width (`xᵢ = W`) produces one
full slip step `b`; the linear share `b xᵢ / W` for a partial traverse is the model input. -/
noncomputable def surfaceOffset {N : ℕ} (b W : ℝ) (x : Fin N → ℝ) : ℝ := ∑ i, b * (x i / W)

/-- Plastic shear strain `γ = Δ / h` of a block of height `h`. -/
noncomputable def plasticShear {N : ℕ} (b h W : ℝ) (x : Fin N → ℝ) : ℝ :=
  surfaceOffset b W x / h

/-- Dislocation density `ρ = N / (h W)`: line length per unit volume of `N` straight lines
threading the `h × W` cross-section (equivalently, lines per unit cross-sectional area). -/
noncomputable def lineDensity (N : ℕ) (h W : ℝ) : ℝ := N / (h * W)

/-- Mean glide distance `x̄ = (Σᵢ xᵢ) / N`. -/
noncomputable def meanGlide {N : ℕ} (x : Fin N → ℝ) : ℝ := (∑ i, x i) / N

/-- **Orowan equation** `γ = ρ b x̄` for the block model. -/
theorem orowan_shear {N : ℕ} {b h W : ℝ} (x : Fin N → ℝ) (hN : N ≠ 0) (hh : h ≠ 0)
    (hW : W ≠ 0) :
    plasticShear b h W x = lineDensity N h W * b * meanGlide x := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [plasticShear, surfaceOffset, lineDensity, meanGlide]
  rw [← Finset.mul_sum, ← Finset.sum_div]
  field_simp

/-- When every dislocation has crossed the whole block, `γ = N b / h`: `N` full slip steps. -/
theorem plasticShear_full_traverse {N : ℕ} {b h W : ℝ} (hW : W ≠ 0) :
    plasticShear b h W (fun _ : Fin N => W) = N * b / h := by
  simp [plasticShear, surfaceOffset, hW]

/-- **Orowan rate equation** `γ̇ = ρ b v̄`: if each dislocation glides along a differentiable path
`xᵢ(t)` with velocity `vᵢ(t)`, the shear-strain rate is the density times `b` times the mean
velocity. -/
theorem hasDerivAt_plasticShear {N : ℕ} {b h W : ℝ} (x v : Fin N → ℝ → ℝ) (t : ℝ)
    (hN : N ≠ 0) (hh : h ≠ 0) (hW : W ≠ 0)
    (hGlide : ∀ i, HasDerivAt (x i) (v i t) t) :
    HasDerivAt (fun s => plasticShear b h W (fun i => x i s))
      (lineDensity N h W * b * meanGlide (fun i => v i t)) t := by
  have e : (fun s => plasticShear b h W (fun i => x i s)) =
      fun s => lineDensity N h W * b * ((∑ i, x i s) / N) :=
    funext fun s => orowan_shear (fun i => x i s) hN hh hW
  rw [e]
  exact ((HasDerivAt.fun_sum fun i _ => hGlide i).div_const _).const_mul _

/-- **Orowan rate equation with a mobile subset** `γ̇ = ρ_m b v̄_m`: if only the dislocations in
`S` move (all others have zero velocity), the rate is the mobile density `|S| / (h W)` times `b`
times the mean velocity of the mobile dislocations. -/
theorem hasDerivAt_plasticShear_mobile {N : ℕ} {b h W : ℝ} (x v : Fin N → ℝ → ℝ) (t : ℝ)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hh : h ≠ 0) (hW : W ≠ 0)
    (hGlide : ∀ i, HasDerivAt (x i) (v i t) t) (hImmobile : ∀ i ∉ S, v i t = 0) :
    HasDerivAt (fun s => plasticShear b h W (fun i => x i s))
      (lineDensity S.card h W * b * ((∑ i ∈ S, v i t) / S.card)) t := by
  obtain ⟨i₀, _⟩ := hS
  have hN : N ≠ 0 := i₀.pos.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hS' : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i₀, ‹_›⟩)
  have hsum : ∑ i ∈ S, v i t = ∑ i, v i t :=
    Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hImmobile i hi
  convert hasDerivAt_plasticShear x v t hN hh hW hGlide using 1
  simp only [lineDensity, meanGlide, hsum]
  field_simp

/-! ## Forest geometry and Taylor hardening -/

/-- Areal density `1 / ℓ²` of forest dislocations threading the slip plane at the points of a
square array of spacing `ℓ` (one threading point per cell of area `ℓ²`). -/
noncomputable def squareArrayDensity (ℓ : ℝ) : ℝ := 1 / ℓ ^ 2

/-- Forest spacing `ℓ = ρ^{-1/2}` of a square array of density `ρ`. -/
noncomputable def forestSpacing (ρ : ℝ) : ℝ := 1 / Real.sqrt ρ

/-- Taylor flow stress `τ = α μ b √ρ`. -/
noncomputable def taylorStress (α μ b ρ : ℝ) : ℝ := α * μ * b * Real.sqrt ρ

/-- Counting check: an `n × n` patch of the square array has `n²` points in area `(n ℓ)²`. -/
theorem squareArrayDensity_count (n : ℕ) {ℓ : ℝ} (hn : n ≠ 0) (hℓ : ℓ ≠ 0) :
    (Fintype.card (Fin n × Fin n) : ℝ) / ((n : ℝ) * ℓ) ^ 2 = squareArrayDensity ℓ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, squareArrayDensity]
  field_simp

/-- **Geometric step.** A square array with positive spacing `ℓ` has density `ρ > 0` iff
`ℓ = ρ^{-1/2}`. -/
theorem squareArrayDensity_eq_iff {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hρ : 0 < ρ) :
    squareArrayDensity ℓ = ρ ↔ ℓ = forestSpacing ρ := by
  constructor
  · rintro rfl
    simp [squareArrayDensity, forestSpacing, Real.sqrt_inv, Real.sqrt_sq hℓ.le]
  · rintro rfl
    rw [squareArrayDensity, forestSpacing, div_pow, one_pow, Real.sq_sqrt hρ.le, one_div_one_div]

theorem forestSpacing_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < forestSpacing ρ := by
  unfold forestSpacing; have := Real.sqrt_pos.2 hρ; positivity

/-- **Bow-out stress at forest spacing.** With line tension `T = β μ b²`, the Frank–Read
critical stress `2T / (b ℓ)` at `ℓ = ρ^{-1/2}` is the Taylor stress with `α = 2β`. -/
theorem criticalStress_forestSpacing (β μ : ℝ) {b ρ : ℝ} (hb : b ≠ 0) (hρ : 0 < ρ) :
    criticalStress (β * μ * b ^ 2) b (forestSpacing ρ) = taylorStress (2 * β) μ b ρ := by
  have hs : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  unfold criticalStress forestSpacing taylorStress
  field_simp

/-- With the estimate `T = μ b² / 2` the forest bow-out stress is `μ b √ρ` (`α = 1`). -/
theorem criticalStress_lineTensionEstimate_forestSpacing (μ : ℝ) {b ρ : ℝ} (hb : b ≠ 0)
    (hρ : 0 < ρ) :
    criticalStress (lineTensionEstimate μ b) b (forestSpacing ρ) = taylorStress 1 μ b ρ := by
  have hs : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  unfold criticalStress lineTensionEstimate forestSpacing taylorStress
  field_simp

/-- **Taylor hardening.** A segment pinned between forest dislocations at spacing `ρ^{-1/2}`, with
line tension `β μ b²`, has no static bowed equilibrium (it passes the forest) iff the resolved
shear stress exceeds `τ = α μ b √ρ` with `α = 2β`. -/
theorem taylor_hardening_iff {β μ b ρ τ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hb : 0 < b)
    (hρ : 0 < ρ) (hτ : 0 < τ) :
    (¬ ∃ (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)),
        IsEquilibriumArc (β * μ * b ^ 2) τ b (forestSpacing ρ) R c) ↔
      taylorStress (2 * β) μ b ρ < τ := by
  rw [← criticalStress_forestSpacing β μ hb.ne' hρ]
  exact frankRead_operates_iff (by positivity) hb (forestSpacing_pos hρ) hτ

/-- The Taylor stress increases strictly with the dislocation density. -/
theorem taylorStress_strictMonoOn {α μ b : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hb : 0 < b) :
    StrictMonoOn (fun ρ => taylorStress α μ b ρ) (Set.Ici 0) := by
  intro ρ₁ h₁ ρ₂ _ h12
  have := Real.sqrt_lt_sqrt h₁ h12
  simp only [taylorStress]
  exact mul_lt_mul_of_pos_left this (by positivity)

/-! ## Orowan bypass stress -/

/-- Orowan bypass stress `τ = μ b / L` for impenetrable particles with free spacing `L`. -/
noncomputable def orowanBypassStress (μ b L : ℝ) : ℝ := μ * b / L

/-- **Orowan bypass criterion.** A segment held between two impenetrable particles a distance
`L` apart, with line tension `μ b² / 2`, has no static bowed equilibrium (it bows past the
particles) iff `τ > μ b / L`. -/
theorem orowan_bypass_iff {μ b L τ : ℝ} (hμ : 0 < μ) (hb : 0 < b) (hL : 0 < L) (hτ : 0 < τ) :
    (¬ ∃ (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)),
        IsEquilibriumArc (lineTensionEstimate μ b) τ b L R c) ↔
      orowanBypassStress μ b L < τ := by
  rw [orowanBypassStress, ← criticalStress_lineTensionEstimate μ hb.ne' hL.ne']
  exact frankRead_operates_iff (by unfold lineTensionEstimate; positivity) hb hL hτ

/-- Quadrupling the density doubles the Taylor stress. -/
lemma taylorStress_four_mul (α μ b ρ : ℝ) :
    taylorStress α μ b (4 * ρ) = 2 * taylorStress α μ b ρ := by
  have : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [taylorStress, taylorStress, Real.sqrt_mul (by norm_num) ρ, this]; ring

end Coelestis.Elasticity
