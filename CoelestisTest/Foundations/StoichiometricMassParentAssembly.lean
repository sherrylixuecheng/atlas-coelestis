import Coelestis.Foundations.StoichiometricMassParentAssembly

set_option autoImplicit false

namespace Coelestis.Foundations

open BioCore

private def ammonia : Species := ⟨"NH3", [(7, 1), (1, 3)]⟩
private def proton : Species := ⟨"H+", [(1, 1), (0, 1)]⟩
private def ammonium : Species := ⟨"NH4+", [(7, 1), (1, 4), (0, 1)]⟩

private def protonation : FSum := [(-1, ammonia), (-1, proton), (1, ammonium)]
private def initial : FSum := [(1, ammonia), (1, proton)]
private def final : FSum := initial ++ protonation

/-- Nominal H and N weights, with a deliberately nonzero charge-label weight. -/
private noncomputable def testMass (q : Qty) : ℝ :=
  if q = 1 then 1 else if q = 7 then 14 else 100

private theorem protonation_path : Reach [protonation] initial final := by
  apply Reach.step protonation (List.mem_singleton_self _)
  · intro entry hEntry
    simp only [protonation, List.mem_cons, List.mem_nil_iff, or_false] at hEntry
    rcases hEntry with rfl | rfl | rfl <;> decide
  · exact Reach.refl final

private theorem initial_mass : bioCoreStateMass testMass initial = 18 := by
  norm_num [bioCoreStateMass, bioCoreSpeciesMass, bioCoreAtomicNumbers, testMass, initial,
    ammonia, proton, Finset.mem_Icc]

/-- Both inventories carry charge +1. Whole mass remains 18 after the feasible reaction. -/
example : net initial 0 = 1 ∧ net final 0 = 1 ∧ bioCoreStateMass testMass final = 18 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [bioCoreStateMass_conserved testMass ?_ protonation_path, initial_mass]
  intro reaction hReaction
  rw [List.mem_singleton.mp hReaction]
  decide

/-- Repeated atom rows add. The upper endpoint is included, and the out-of-range label
and abstract group carry zero mass in the resolved formula. -/
example :
    bioCoreSpeciesMass testMass ⟨"resolved test", [(1, 1), (1, 2), (118, 1),
      (119, 1), (1000, 2)]⟩ = 103 := by
  norm_num [bioCoreSpeciesMass, bioCoreAtomicNumbers, testMass, Finset.mem_Icc]

private def oneSample : FSum := [(1, ammonium)]
private def threeSamples : FSum := scale 3 oneSample

private theorem oneSample_net_nonneg (q : Qty) : 0 ≤ net oneSample q := by
  simp only [oneSample, net, amount, ammonium, one_mul, add_zero]
  split_ifs <;> omega

/-- Rescaling a nonempty native ammonium sample keeps every elemental mass fraction. -/
example :
    ∀ q ∈ bioCoreAtomicNumbers,
      testMass q * (net threeSamples q : ℝ) / bioCoreStateMass testMass threeSamples =
        testMass q * (net oneSample q : ℝ) / bioCoreStateMass testMass oneSample := by
  apply (bioCoreStateMassFractions_eq_iff testMass threeSamples oneSample ?_ ?_ ?_ ?_ ?_).mpr
  · exact ⟨3, by norm_num, fun q _ => by
      simp [threeSamples, net_scale, Int.cast_mul]⟩
  · intro q _
    unfold testMass
    split_ifs <;> norm_num
  · intro q _
    rw [threeSamples, net_scale]
    exact mul_nonneg (by norm_num) (oneSample_net_nonneg q)
  · exact fun q _ => oneSample_net_nonneg q
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩

/-- The hydrogen fraction is 4/18 in a single ammonium formula unit. -/
example :
    testMass 1 * (net oneSample 1 : ℝ) / bioCoreStateMass testMass oneSample = 2 / 9 := by
  norm_num [testMass, bioCoreStateMass, bioCoreSpeciesMass, bioCoreAtomicNumbers,
    oneSample, ammonium, net, amount, Finset.mem_Icc]

end Coelestis.Foundations
