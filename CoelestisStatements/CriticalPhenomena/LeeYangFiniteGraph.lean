import CoelestisStatements.CriticalPhenomena.LeeYangCoefficientContraction

/-!
# CP-08 · Lee–Yang circle theorem on arbitrary finite ferromagnetic graphs

An edge e between i e and j e contributes 1 for parallel spins and a e
for unlike spins, with 0 ≤ a e ≤ 1 (physically exp(−2βJₑ)). A vertex
with spin true contributes its fugacity. Index edges separately to allow
parallel edges, loops, isolated vertices and nonuniform ferromagnetic bonds.
Attach one bond by contracting each of its two new variables into the
corresponding vertex. Induction gives open-polydisc stability. Reversing
all spins excludes the exterior of the circle at uniform fugacity.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- Normalized edge weights of a spin configuration. -/
noncomputable def leeYangGraphWeight (s : Finset E) (i j : E → V) (a : E → ℝ)
    (σ : V → Bool) : ℂ :=
  ∏ e ∈ s, if σ (i e) = σ (j e) then 1 else (a e : ℂ)

/-- Glue one auxiliary variable to an existing site by retaining equal occupations. -/
theorem leeYang_glue_site (k : V) (P Q : (V → Bool) → ℂ)
    (h : ∀ z : V → ℂ, (∀ v, ‖z v‖ < 1) → ∀ w : ℂ, ‖w‖ < 1 →
      leeYangCoeffEval Finset.univ (fun σ => P σ + Q σ * w) z ≠ 0)
    (z : V → ℂ) (hz : ∀ v, ‖z v‖ < 1) :
    leeYangCoeffEval Finset.univ (fun σ => if σ k then Q σ else P σ) z ≠ 0 := by
  sorry

/-- Appending an arbitrary ferromagnetic edge preserves open-polydisc stability. -/
theorem leeYang_attach_bond (i j : V) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (C : (V → Bool) → ℂ)
    (h : ∀ z : V → ℂ, (∀ v, ‖z v‖ < 1) → leeYangCoeffEval Finset.univ C z ≠ 0)
    (z : V → ℂ) (hz : ∀ v, ‖z v‖ < 1) :
    leeYangCoeffEval Finset.univ
      (fun σ => (if σ i = σ j then 1 else (a : ℂ)) * C σ) z ≠ 0 := by
  sorry

/-- The multivariate Ising partition function never vanishes in the open unit polydisc. -/
theorem leeYang_finite_graph_stable (s : Finset E) (i j : E → V) (a : E → ℝ)
    (ha : ∀ e ∈ s, a e ∈ Set.Icc (0 : ℝ) 1)
    (z : V → ℂ) (hz : ∀ v, ‖z v‖ < 1) :
    leeYangCoeffEval Finset.univ (leeYangGraphWeight s i j a) z ≠ 0 := by
  sorry

/-- Every zero in the common fugacity lies on the unit circle. -/
theorem leeYang_finite_graph_circle (s : Finset E) (i j : E → V) (a : E → ℝ)
    (ha : ∀ e ∈ s, a e ∈ Set.Icc (0 : ℝ) 1) (z : ℂ)
    (hzero : leeYangCoeffEval Finset.univ (leeYangGraphWeight s i j a) (fun _ => z) = 0) :
    ‖z‖ = 1 := by
  sorry

end Coelestis.CriticalPhenomena
