import Coelestis.DFT.PartitionPotential
import Mathlib.Analysis.Convex.Mul

/-!
# DF-21 · Two fragments on a two-site lattice

Each fragment has unit occupation. Its independent coordinate is the density at the
non-reference site, in `(0, 1)`. The target total density at that site is one. The fragment
energies are quadratics centered at one quarter and three quarters, with a common linear term.
The known partition potential difference is minus one.
-/

namespace CoelestisTest.DFT.PartitionPotential

open scoped BigOperators
open Set Coelestis.DFT

private noncomputable def siteDensity : (Unit → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj ()

private noncomputable def center (a : Bool) : ℝ := if a then 3 / 4 else 1 / 4

private noncomputable def fragmentEnergy (a : Bool) (n : Unit → ℝ) : ℝ :=
  (siteDensity n - center a) ^ 2 + siteDensity n

private noncomputable def admissible (_ : Bool) : Set (Unit → ℝ) :=
  siteDensity ⁻¹' Ioo 0 1

private noncomputable def density (a : Bool) (_ : Unit) : ℝ := center a

example :
    (∀ a, IsMinOn (fun n => fragmentEnergy a n + (-siteDensity) n) (admissible a) (density a)) ∧
    ∀ p : (Unit → ℝ) →L[ℝ] ℝ,
      (∀ a, IsMinOn (fun n => fragmentEnergy a n + p n) (admissible a) (density a)) →
      p = -siteDensity := by
  have hconvex (a : Bool) : ConvexOn ℝ (admissible a) (fragmentEnergy a) := by
    let shift : (Unit → ℝ) →ᵃ[ℝ] ℝ :=
      siteDensity.toLinearMap.toAffineMap - AffineMap.const ℝ _ (center a)
    have hsquare : ConvexOn ℝ (univ : Set ℝ) (fun t => t ^ 2) :=
      (show Even (2 : ℕ) by decide).convexOn_pow
    have hlinear : ConvexOn ℝ (univ : Set (Unit → ℝ)) siteDensity := by
      simpa using (convexOn_id (convex_univ (𝕜 := ℝ) (E := ℝ)))
        |>.comp_linearMap siteDensity.toLinearMap
    have hshifted : ConvexOn ℝ (univ : Set (Unit → ℝ)) (fun n => (siteDensity n - center a) ^ 2) := by
      simpa [shift, Function.comp_def] using hsquare.comp_affineMap shift
    exact (hshifted.add hlinear).subset (subset_univ _) ((convex_Ioo 0 1).linear_preimage _)
  have hinterior (a : Bool) : density a ∈ interior (admissible a) := by
    have hopen : IsOpen (admissible a) := isOpen_Ioo.preimage siteDensity.continuous
    rw [hopen.interior_eq]
    cases a <;> norm_num [admissible, density, siteDensity, center]
  have hdiff (a : Bool) : DifferentiableAt ℝ (fragmentEnergy a) (density a) := by
    unfold fragmentEnergy
    fun_prop
  have hmin (trial : Bool → Unit → ℝ) (_ : ∀ a, trial a ∈ admissible a)
      (htotal : (∑ a, trial a) = ∑ a, density a) :
      (∑ a, fragmentEnergy a (density a)) ≤ ∑ a, fragmentEnergy a (trial a) := by
    have hlinear := congrArg siteDensity htotal
    simp only [Fintype.sum_bool, fragmentEnergy] at hlinear ⊢
    simp only [siteDensity, ContinuousLinearMap.proj_apply, Pi.add_apply, density, sub_self,
      zero_pow (by decide : 2 ≠ 0), zero_add] at hlinear ⊢
    nlinarith [sq_nonneg (trial false () - center false), sq_nonneg (trial true () - center true)]
  have hknown (a : Bool) :
      IsMinOn (fun n => fragmentEnergy a n + (-siteDensity) n) (admissible a) (density a) := by
    intro n _
    change fragmentEnergy a (density a) + (-siteDensity) (density a) ≤
      fragmentEnergy a n + (-siteDensity) n
    simp only [fragmentEnergy, neg_apply, add_neg_cancel_right, density, siteDensity,
      ContinuousLinearMap.proj_apply, sub_self, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hunique := existsUnique_partitionPotential fragmentEnergy admissible density
    hconvex hinterior hdiff hmin
  exact ⟨hknown, fun _ hp => hunique.unique hp hknown⟩

end CoelestisTest.DFT.PartitionPotential
