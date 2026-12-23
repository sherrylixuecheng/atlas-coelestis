import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AM-41 · Finite-lattice Gross–Pitaevskii ground-state density

On a nonempty finite lattice, the density is nonnegative with total mass one. For real
nonnegative site amplitudes it is the square of the amplitude. The kinetic hopping has
nonnegative weights and contributes minus the weighted products of amplitudes. The diagonal
kinetic energy is included in the site potential. Repulsive onsite interactions give a positive
coefficient of the squared density.

The compact simplex gives existence. The midpoint inequality for the geometric mean makes
the hopping term convex, and the onsite interaction makes the full energy strictly midpoint
convex. Together these give a unique ground-state density and hence a unique nonnegative
amplitude. This finite-lattice result leaves the continuum harmonic-trap problem (AM-27),
strict positivity, phase characterization and the stationary equation open.
-/

namespace Coelestis.AMOPhysics

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Densities of total mass one on the lattice. -/
def gpDensities (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {ρ | (∀ i, 0 ≤ ρ i) ∧ ∑ i, ρ i = 1}

/-- Discrete Gross–Pitaevskii energy on nonnegative amplitudes expressed in the density. -/
noncomputable def gpLatticeEnergy (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (ρ : ι → ℝ) : ℝ :=
  (∑ i, (V i * ρ i + g * ρ i ^ 2)) -
    ∑ i, ∑ j, w i j * (√(ρ i) * √(ρ j))

private theorem gp_geometric_mean_midpoint {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (√a * √b + √c * √d) / 2 ≤ √((a + c) / 2) * √((b + d) / 2) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have hleft : ((√a * √b + √c * √d) / 2) ^ 2 =
      (a * b + c * d + 2 * (√a * √b * √c * √d)) / 4 := by
    calc
      _ = ((√a)^2 * (√b)^2 + (√c)^2 * (√d)^2 +
          2 * (√a * √b * √c * √d)) / 4 := by ring
      _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd]
  have hright : (√((a + c) / 2) * √((b + d) / 2)) ^ 2 =
      (a + c) / 2 * ((b + d) / 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hcross : 0 ≤ a * d + c * b - 2 * (√a * √b * √c * √d) := by
    calc
      0 ≤ (√a * √d - √c * √b)^2 := sq_nonneg _
      _ = (√a)^2 * (√d)^2 + (√c)^2 * (√b)^2 -
          2 * (√a * √b * √c * √d) := by ring
      _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd]
  rw [hleft, hright]
  linarith only [hcross]

private theorem gp_density_midpoint_bound (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) {ρ σ : ι → ℝ}
    (hρ : ρ ∈ gpDensities ι) (hσ : σ ∈ gpDensities ι) :
    gpLatticeEnergy V w g (fun i => (ρ i + σ i) / 2) ≤
      (gpLatticeEnergy V w g ρ + gpLatticeEnergy V w g σ) / 2 -
        g / 4 * ∑ i, (ρ i - σ i)^2 := by
  have hhop : ((∑ i, ∑ j, w i j * (√(ρ i) * √(ρ j))) +
      (∑ i, ∑ j, w i j * (√(σ i) * √(σ j)))) / 2 ≤
      ∑ i, ∑ j, w i j * (√((ρ i + σ i) / 2) * √((ρ j + σ j) / 2)) := by
    simp only [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc
      _ = w i j * ((√(ρ i) * √(ρ j) + √(σ i) * √(σ j)) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (gp_geometric_mean_midpoint (hρ.1 i) (hρ.1 j) (hσ.1 i) (hσ.1 j)) (hw i j)
  have hlocal :
      (∑ i, (V i * ((ρ i + σ i) / 2) + g * ((ρ i + σ i) / 2)^2)) =
      ((∑ i, (V i * ρ i + g * ρ i ^ 2)) + ∑ i, (V i * σ i + g * σ i ^ 2)) / 2 -
        g / 4 * ∑ i, (ρ i - σ i)^2 := by
    simp only [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold gpLatticeEnergy
  rw [hlocal]
  linarith only [hhop]

/-- For nonnegative hopping and repulsive onsite coupling the finite GP energy has exactly
one minimizer on the normalized density simplex. -/
theorem gp_lattice_unique_ground_density [Nonempty ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ) (hw : ∀ i j, 0 ≤ w i j) (hg : 0 < g) :
    ∃! ρ, ρ ∈ gpDensities ι ∧ IsMinOn (gpLatticeEnergy V w g) (gpDensities ι) ρ := by
  classical
  have hsum : Continuous (fun ρ : ι → ℝ => ∑ i, ρ i) := by fun_prop
  have hclosed : IsClosed (gpDensities ι) := by
    have hset : gpDensities ι = (⋂ i, {ρ : ι → ℝ | 0 ≤ ρ i}) ∩
        {ρ | ∑ i, ρ i = 1} := by
      ext ρ
      simp [gpDensities]
    rw [hset]
    exact (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_eq hsum continuous_const)
  have hcompact : IsCompact (gpDensities ι) := by
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
    intro ρ hρ
    refine ⟨hρ.1, fun i => ?_⟩
    have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hρ.1 j)
      (Finset.mem_univ i)
    change ρ i ≤ (1 : ℝ)
    simpa only [hρ.2] using h
  have hnonempty : (gpDensities ι).Nonempty := by
    let i : ι := Classical.choice inferInstance
    refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
    · intro j
      change 0 ≤ if j = i then (1 : ℝ) else 0
      split <;> norm_num
    · simp
  have hcontinuous : Continuous (gpLatticeEnergy V w g) := by
    unfold gpLatticeEnergy
    fun_prop
  obtain ⟨ρ, hρ, hmin⟩ := hcompact.exists_isMinOn hnonempty hcontinuous.continuousOn
  refine ⟨ρ, ⟨hρ, hmin⟩, ?_⟩
  rintro σ ⟨hσ, hσmin⟩
  by_contra hne
  have hequal : gpLatticeEnergy V w g ρ = gpLatticeEnergy V w g σ :=
    le_antisymm (hmin hσ) (hσmin hρ)
  have hmid : (fun i => (ρ i + σ i) / 2) ∈ gpDensities ι := by
    refine ⟨fun i => by have := hρ.1 i; have := hσ.1 i; positivity, ?_⟩
    simp [← Finset.sum_div, Finset.sum_add_distrib, hρ.2, hσ.2]
  have hpos : 0 < ∑ i, (ρ i - σ i)^2 := by
    obtain ⟨i, hi⟩ : ∃ i, ρ i ≠ σ i := by
      by_contra! hall
      exact hne (funext hall).symm
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))
      (Finset.single_le_sum (fun j _ => sq_nonneg (ρ j - σ j)) (Finset.mem_univ i))
  have hbound := gp_density_midpoint_bound V w g hw hρ hσ
  have hgap : 0 < g / 4 * ∑ i, (ρ i - σ i)^2 := by positivity
  have hmidmin : gpLatticeEnergy V w g ρ ≤ gpLatticeEnergy V w g
      (fun i => (ρ i + σ i) / 2) := hmin hmid
  linarith only [hbound, hgap, hequal, hmidmin]

end Coelestis.AMOPhysics
