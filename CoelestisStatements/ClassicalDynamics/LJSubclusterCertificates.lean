import Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness

/-!
# MD-10 · Three-dimensional subcluster bounds for LJ8

An increasing enumeration of any retained set preserves each unordered pair exactly once.
This transfers the collision-free LJ5, LJ6 and LJ7 bounds of Xinze Li, arXiv:2611.37098
(Proposition B.1, Theorems 1.1–1.2 and the rational bound in Theorem 1.3), to the
incident-edge filters of FormalChem. The three global bounds remain explicit hypotheses.
No certificate replay, LJ8 optimality or uniqueness is asserted here.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel

/-- Xinze Li, arXiv:2611.37098v1, Table 5, in the energy variable. -/
noncomputable def lj7EnergyPolynomial (x : ℝ) : ℝ :=
    1399456781379466377270523731172141859603411073 * x ^ 10 +
    200036520554935126465463804801568623748648507534 * x ^ 9 +
    12860523653172533466917560087422337061193668059389 * x ^ 8 +
    489827799914910853451221656376320810102637680743368 * x ^ 7 +
    12242543274720061553350603201343124043829683994585090 * x ^ 6 +
    209851605185494732037688486696176642520421884969858900 * x ^ 5 +
    2498917003631425785256506501511603307071584232823829250 * x ^ 4 +
    20416509760932493962436636496053671424957052943268525000 * x ^ 3 +
    109547464206407073165712351966372355314569080534831328125 * x ^ 2 +
    348627089429115859561890540117724881599871903142230468750 * x ^ 1 +
    (499752022931321168478747788908886357408757131218212890625)

/-- The polynomial alone isolates a candidate. Identifying it with the minimum
requires the separate geometric and exclusion arguments of the paper. -/
theorem lj7_root_enclosure :
    ∃ e : ℝ, e ∈ Set.Ioo (-(165053841681 : ℝ) / 10000000000)
      (-(165053841680 : ℝ) / 10000000000) ∧ lj7EnergyPolynomial e = 0 ∧
      ∀ x : ℝ, lj7EnergyPolynomial x = 0 → e ≤ x := by
  sorry

/-- It suffices to prove the polynomial identity at every global minimizer.
The existence theorem supplies the minimizer, and the root enclosure supplies the bound. -/
theorem lj7_lower_of_minimizer_polynomial
    (hpoly : ∀ X : Config 7, CollisionFree X →
      (∀ Y : Config 7, CollisionFree Y → ljEnergy X ≤ ljEnergy Y) →
        lj7EnergyPolynomial (ljEnergy X) = 0)
    (Y : Config 7) (hY : CollisionFree Y) :
    -(165053841681 : ℝ) / 10000000000 ≤ ljEnergy Y := by
  sorry

theorem lj_inducedEnergy_lower_bound {N m : ℕ} {L : ℝ}
    (hL : ∀ Y : Config m, CollisionFree Y → L ≤ ljEnergy Y)
    (X : Config N) (hfree : CollisionFree X) (S : Finset (Fin N)) (hS : S.card = m) :
    L ≤ inducedEnergy X S := by
  sorry

theorem lj8_incident_filters_of_subcluster_bounds (X : Config 8) (hfree : CollisionFree X)
    (hE : ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper)
    (h5 : ∀ Y : Config 5, CollisionFree Y → -(71123847 : ℝ) / 7812500 ≤ ljEnergy Y)
    (h6 : ∀ Y : Config 6, CollisionFree Y → -(3267 : ℝ) / 257 ≤ ljEnergy Y)
    (h7 : ∀ Y : Config 7, CollisionFree Y → -(165053841681 : ℝ) / 10000000000 ≤ ljEnergy Y) :
    LJ8RigidityUniqueness.passesIncidentFilters X := by
  sorry

end Coelestis.ClassicalDynamics
