import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# CM-03 · Lagrange's equilateral central configuration of the three-body problem (proof)

**Theory.** Three point masses attracting by Newtonian gravity form a *central configuration*
when every acceleration points to the centre of mass with one common factor:
`aᵢ = -λ (qᵢ - c)` for all `i`. Lagrange (1772) found that an equilateral triangle is a central
configuration for every choice of positive masses, with `λ = G M / s³`, where `M` is the total
mass and `s` the side length.

**Setting.** Positions `qᵢ` in Euclidean space `ℝᵈ` (`EuclideanSpace ℝ (Fin d)`; `d = 2` is the
planar problem, `d = 3` the spatial one), masses `mᵢ`, gravitational constant `G`. The
Newtonian acceleration of body `i` is `aᵢ = Σ_{j ≠ i} G mⱼ (qⱼ - qᵢ) / ‖qⱼ - qᵢ‖³`, and the
centre of mass is `c = M⁻¹ Σ mᵢ qᵢ` with `M = Σ mᵢ`.

**Assumptions** (explicit hypotheses): every mass is positive and the three mutual distances are
all equal to one `s > 0`. The sign of `G` is not used. The hypothesis `s > 0` (no collision)
is physically required but not used by the algebra: Lean's `x / 0 = 0` would make the collision
case hold trivially.

**Not covered.** Euler's collinear central configurations (the condition on the mass ratios is a
quintic equation in the position of the middle body; it is not stated here), the uniqueness
statement that every non-collinear three-body central configuration is equilateral, and the
rotating or homographic solutions of the equations of motion that a central configuration
generates. The rotating Lagrange solution in the plane is in the vendored Physlib
(`PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.LagrangeEquilateral`); this entry is the
static central-configuration identity for an arbitrary equilateral triangle in any dimension.

**Proof sketch.** With equal distances every term of the acceleration has the common factor
`G / s³`. Adding the vanishing term `j = i` gives `aᵢ = (G / s³) (Σⱼ mⱼ qⱼ - M qᵢ)
= (G / s³) (M c - M qᵢ) = -(G M / s³) (qᵢ - c)`.

Catalogue id: CM-03.
-/

namespace Coelestis.ClassicalMechanics

/-- Total mass of three bodies. -/
def totalMass (m : Fin 3 → ℝ) : ℝ := ∑ i, m i

/-- Centre of mass `M⁻¹ Σ mᵢ qᵢ` of three bodies. -/
noncomputable def centreOfMass {d : ℕ} (m : Fin 3 → ℝ) (q : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (totalMass m)⁻¹ • ∑ i, m i • q i

/-- Newtonian gravitational acceleration of body `i`,
`Σ_{j ≠ i} G mⱼ (qⱼ - qᵢ) / ‖qⱼ - qᵢ‖³`. -/
noncomputable def newtonAcceleration {d : ℕ} (G : ℝ) (m : Fin 3 → ℝ)
    (q : Fin 3 → EuclideanSpace ℝ (Fin d)) (i : Fin 3) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.univ.erase i, (G * m j / ‖q j - q i‖ ^ 3) • (q j - q i)

/-- A central configuration: one factor `λ` with `aᵢ = -λ (qᵢ - c)` for every body. -/
def IsCentralConfiguration {d : ℕ} (G : ℝ) (m : Fin 3 → ℝ)
    (q : Fin 3 → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ lam : ℝ, ∀ i, newtonAcceleration G m q i = -lam • (q i - centreOfMass m q)

/-- **Lagrange, equilateral triangle.** For positive masses at the vertices of an equilateral
triangle of side `s > 0`, each Newtonian acceleration is `-(G M / s³) (qᵢ - c)`. -/
theorem newtonAcceleration_of_equilateral {d : ℕ} (G s : ℝ) (m : Fin 3 → ℝ)
    (q : Fin 3 → EuclideanSpace ℝ (Fin d)) (hm : ∀ i, 0 < m i) (_hs : 0 < s)
    (h01 : ‖q 0 - q 1‖ = s) (h12 : ‖q 1 - q 2‖ = s) (h20 : ‖q 2 - q 0‖ = s) (i : Fin 3) :
    newtonAcceleration G m q i = -(G * totalMass m / s ^ 3) • (q i - centreOfMass m q) := by
  have hM : totalMass m ≠ 0 :=
    (Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty).ne'
  have hdist : ∀ j k : Fin 3, j ≠ k → ‖q j - q k‖ = s := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;>
      first
        | exact absurd rfl hjk
        | assumption
        | rwa [norm_sub_rev]
  have hterm : newtonAcceleration G m q i = ∑ j, (G / s ^ 3) • (m j • (q j - q i)) := by
    unfold newtonAcceleration
    rw [← Finset.sum_erase (a := i) Finset.univ (by simp)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hdist j i (Finset.ne_of_mem_erase hj), smul_smul]
    ring_nf
  have hc : ∑ j, m j • q j = totalMass m • centreOfMass m q := by
    rw [centreOfMass, smul_smul, mul_inv_cancel₀ hM, one_smul]
  have hsum : ∑ j, m j • (q j - q i) = totalMass m • (centreOfMass m q - q i) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hc]
    rfl
  rw [hterm, ← Finset.smul_sum, hsum, smul_smul, neg_smul, ← smul_neg, neg_sub]
  congr 1
  ring

/-- **Lagrange, equilateral triangle.** Three positive masses at the vertices of an equilateral
triangle of side `s > 0` form a central configuration. -/
theorem isCentralConfiguration_of_equilateral {d : ℕ} (G s : ℝ) (m : Fin 3 → ℝ)
    (q : Fin 3 → EuclideanSpace ℝ (Fin d)) (hm : ∀ i, 0 < m i) (hs : 0 < s)
    (h01 : ‖q 0 - q 1‖ = s) (h12 : ‖q 1 - q 2‖ = s) (h20 : ‖q 2 - q 0‖ = s) :
    IsCentralConfiguration G m q :=
  ⟨G * totalMass m / s ^ 3, newtonAcceleration_of_equilateral G s m q hm hs h01 h12 h20⟩

end Coelestis.ClassicalMechanics
