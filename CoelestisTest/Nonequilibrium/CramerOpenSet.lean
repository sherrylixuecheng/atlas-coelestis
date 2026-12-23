import Coelestis.Nonequilibrium.CramerOpenSet

/-! Tests for NE-18 (Cramér bounds for i.i.d. real sample means).

Concrete i.i.d. data: the coordinates of `ℕ → ℝ` under the infinite product of standard
Gaussian laws `N(0, 1)`. Independence, identical distribution and measurability are
discharged from Mathlib's `infinitePi`; the cumulant generating function is `t²/2`. -/

open Coelestis.Nonequilibrium MeasureTheory ProbabilityTheory Set Filter

namespace CoelestisTest.Nonequilibrium.CramerOpenSet

local notation "Pg" => Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

private theorem coord_law (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ => ω i) (gaussianReal 0 1) Pg :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).hasLaw

private theorem coord_indep : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) Pg :=
  iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ (x : ℝ) => x)
    (fun _ => measurable_id)

private theorem coord_same (i : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω : ℕ → ℝ => ω 0) Pg Pg :=
  ⟨(coord_law i).aemeasurable, (coord_law 0).aemeasurable,
    (coord_law i).map_eq.trans (coord_law 0).map_eq.symm⟩

private theorem coord_cgf (t : ℝ) : cgf (fun ω : ℕ → ℝ => ω 0) Pg t = t ^ 2 / 2 := by
  rw [cgf, mgf_gaussianReal (coord_law 0) t, Real.log_exp]
  norm_num

/-- Known answer: the standard Gaussian cumulant generating function at `t = 2` is 2. -/
example : cgf (fun ω : ℕ → ℝ => ω 0) Pg 2 = 2 := by
  rw [coord_cgf]
  norm_num

-- A degenerate law is included. Its transform vanishes at its atom.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (x t : ℝ) :
    t*x - cgf (fun _ => x) μ t = 0 := by
  rw [cgf, mgf_const, Real.log_exp, sub_self]

/-- `cramer_open_set_lower` for the Gaussian sample mean, open set `(0, 1)`, point `x = 1/2`
(Legendre cost `1/8`) and test rate `r = 1`. -/
example :
    ∀ᶠ n : ℕ in atTop, (1/2 : ℝ) * Real.exp (-(n : ℝ) * 1) ≤
      (Pg).real {ω | (∑ i ∈ Finset.range n, ω i) / (n : ℝ) ∈ Ioo 0 1} :=
  cramer_open_set_lower Pg (fun i ω => ω i) (fun i => measurable_pi_apply i) coord_indep
    (fun ω => ω 0) (measurable_pi_apply 0) coord_same (Ioo 0 1) isOpen_Ioo (1 / 2) (by norm_num) 1
    (fun t _ => by
      rw [coord_cgf]
      nlinarith [sq_nonneg (t - 1 / 2)])

/-- Both large-deviation bounds of `cramer_real_iid` for the Gaussian sample; the moment
condition holds because every exponential moment of `N(0, 1)` is finite. -/
example :=
  cramer_real_iid Pg (fun i ω => ω i) (fun i => measurable_pi_apply i) coord_indep
    (fun ω => ω 0) (measurable_pi_apply 0) coord_same (by
      have hset : integrableExpSet (fun ω : ℕ → ℝ => ω 0) Pg = univ := by
        rw [integrableExpSet_eq_of_mgf (X := fun ω : ℕ → ℝ => ω 0) (μ := Pg) (Y := id)
            (μ' := gaussianReal 0 1),
          integrableExpSet_id_gaussianReal]
        ext t
        rw [mgf_gaussianReal (coord_law 0) t, mgf_id_gaussianReal]
      rw [hset, interior_univ]
      exact mem_univ 0)

-- The bound with an abstract i.i.d. sequence of the zero law.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (same : ∀ i, IdentDistrib (X i) (fun _ => (0 : ℝ)) μ μ) :
    ∀ᶠ n : ℕ in atTop, (1/2 : ℝ) * Real.exp (-(n : ℝ) * 1) ≤
      μ.real {ω | (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ∈ Ioo (-1) 1} := by
  refine cramer_open_set_lower μ X hx hi (fun _ => 0) measurable_const same _
    isOpen_Ioo 0 (by norm_num) 1 ?_
  intro t _
  simp [cgf, mgf_const]

end CoelestisTest.Nonequilibrium.CramerOpenSet
