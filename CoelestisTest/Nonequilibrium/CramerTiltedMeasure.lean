import Coelestis.Nonequilibrium.CramerTiltedMeasure

/-! NE-54 · Tests for `cramer_iid_tilt_window`.

Witness: on the one-point probability space `(Unit, δ_())` the constant observations
`X i = 1` are independent and identically distributed, their exponential moments are
integrable at every tilt, so every hypothesis holds at `δ = 1`, `n = 2`. Known answers:
for the constant law the cumulant generating function is `t ↦ t`, with slope `1`. -/

set_option autoImplicit false
open Set Filter Topology
open MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

/-- Any family of observations on the one-point probability space is independent. -/
private lemma unit_iIndepFun (X : ℕ → Unit → ℝ) : iIndepFun X (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hall : ∀ i ∈ S, () ∈ X i ⁻¹' sets i
  · have hmem : () ∈ ⋂ i ∈ S, X i ⁻¹' sets i := Set.mem_iInter₂.mpr hall
    rw [Measure.dirac_apply_of_mem hmem,
      Finset.prod_eq_one (fun i hi => Measure.dirac_apply_of_mem (hall i hi))]
  · push_neg at hall
    obtain ⟨j, hj, hjn⟩ := hall
    have hnot : () ∉ ⋂ i ∈ S, X i ⁻¹' sets i := fun h => hjn (Set.mem_iInter₂.mp h j hj)
    rw [Measure.dirac_apply, Set.indicator_of_notMem hnot,
      Finset.prod_eq_zero hj (by rw [Measure.dirac_apply, Set.indicator_of_notMem hjn])]

private lemma unit_integrableExpSet :
    integrableExpSet (fun _ : Unit => (1 : ℝ)) (Measure.dirac ()) = univ :=
  Set.eq_univ_of_forall fun _ => integrable_const _

private lemma unit_cgf :
    cgf (fun _ : Unit => (1 : ℝ)) (Measure.dirac ()) = fun u => u := by
  funext u
  rw [cgf_const, mul_one]

-- Known answers for the constant law: `Λ(t) = t` and `Λ'(t) = 1`.
example : cgf (fun _ : Unit => (1 : ℝ)) (Measure.dirac ()) 3 = 3 := by
  rw [unit_cgf]

example (t : ℝ) : deriv (cgf (fun _ : Unit => (1 : ℝ)) (Measure.dirac ())) t = 1 := by
  rw [unit_cgf, deriv_id'']

-- Every hypothesis of the i.i.d. window bound is discharged.
example (t : ℝ) :
    let a := deriv (cgf (fun _ : Unit => (1 : ℝ)) (Measure.dirac ())) t
    let v := iteratedDeriv 2 (cgf (fun _ : Unit => (1 : ℝ)) (Measure.dirac ())) t
    1 - v / (((2 : ℕ) : ℝ) * (1 : ℝ) ^ 2) ≤
      Real.exp (((2 : ℕ) : ℝ) * (t * a - cgf (fun _ : Unit => (1 : ℝ)) (Measure.dirac ()) t +
        |t| * 1)) *
        (Measure.dirac ()).real
          {w : Unit | |(∑ i ∈ Finset.range 2, (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) i w) /
            ((2 : ℕ) : ℝ) - a| < 1} :=
  cramer_iid_tilt_window (Measure.dirac ()) (fun _ _ => (1 : ℝ))
    (fun _ => measurable_const) (unit_iIndepFun _) (fun _ => (1 : ℝ))
    (fun _ => IdentDistrib.refl aemeasurable_const) t 1
    (by rw [unit_integrableExpSet, interior_univ]; exact mem_univ t) one_pos 2 two_pos

end Coelestis.Nonequilibrium
