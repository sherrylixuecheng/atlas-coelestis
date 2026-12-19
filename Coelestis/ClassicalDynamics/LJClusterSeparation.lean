import Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness
import Conjectures.LJ8GlobalMin.LJ8UpperAndSeparation
import Conjectures.MorseAnd2DLJ.LJ2DSeparationAndWitness

/-!
# MD-10 · Lennard–Jones cluster energy and separation

In reduced units the pair energy has minimum −1 at unit distance. Counting the other pairs
bounds the energy of a selected pair, and monotonicity on the repulsive branch gives a minimum
distance on each collision-free energy sublevel. The specific levels for planar clusters of
sizes 5–7 and the spatial cluster of size 8 are supported by rational trial configurations.

A planar deletion bound sharpens the pair budget. The spatial incident-edge caps use explicit
lower bounds for each retained cluster of sizes 5–7 and the imported weak-edge budget.
The stronger separation used by the graph certificates, the graph exclusions, and uniqueness
remain outside these results.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open GeneralSoundnessKernel (Config CollisionFree sqDist)
open LJ2DSeparationAndWitness (ljEnergy ljPair)

open scoped BigOperators

private theorem ljPair_separation {q a : ℝ} (hq : 0 < q) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hpair : ljPair q < ljPair a) : a < q := by
  by_contra! hqa
  exact (not_le_of_gt hpair)
    (LJ2DSeparationAndWitness.ljPair_strictAntiOn.antitoneOn ⟨hq, hqa.trans ha₁⟩ ⟨ha, ha₁⟩ hqa)

theorem ljCluster_energy_lower_bound {d N : ℕ} (X : Config d N) :
    -(N.choose 2 : ℝ) ≤ ljEnergy d N X := by
  have h := Finset.sum_le_sum (s := GeneralSoundnessKernel.unorderedPairs N)
    (fun p _ => LJ2DSeparationAndWitness.ljPair_ge_neg_one (sqDist X p.1 p.2))
  simpa [ljEnergy, GeneralSoundnessKernel.unordered_pairs_card] using h

theorem ljCluster_sublevel_separation {d N : ℕ} (X : Config d N) (hfree : CollisionFree X)
    {U a : ℝ} (hE : ljEnergy d N X ≤ U) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hcut : U + (N.choose 2 : ℝ) - 1 < ljPair a) :
    ∀ i j, i ≠ j → a < sqDist X i j := by
  suffices hord : ∀ i j, i < j → a < sqDist X i j by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hord i j hlt
    · have hsym : sqDist X j i = sqDist X i j := by
        unfold sqDist
        exact Finset.sum_congr rfl (fun k _ => sub_sq_comm _ _)
      simpa only [hsym] using hord j i hgt
  intro i j hij
  let T := GeneralSoundnessKernel.unorderedPairs N
  let f : Fin N × Fin N → ℝ := fun p => ljPair (sqDist X p.1 p.2)
  have hp : (i, j) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hsum : -((T.erase (i, j)).card : ℝ) ≤ ∑ p ∈ T.erase (i, j), f p := by
    have h := Finset.sum_le_sum (s := T.erase (i, j))
      (fun p _ => LJ2DSeparationAndWitness.ljPair_ge_neg_one (sqDist X p.1 p.2))
    simpa [f] using h
  have hcard : ((T.erase (i, j)).card : ℝ) + 1 = (N.choose 2 : ℝ) := by
    have h : (T.erase (i, j)).card + 1 = N.choose 2 := by
      rw [← Finset.card_insert_of_notMem (Finset.notMem_erase (i, j) T),
        Finset.insert_erase hp]
      exact GeneralSoundnessKernel.unordered_pairs_card N
    exact_mod_cast h
  change (∑ p ∈ T, f p) ≤ U at hE
  rw [← Finset.sum_erase_add T f hp] at hE
  change (∑ p ∈ T.erase (i, j), f p) + ljPair (sqDist X i j) ≤ U at hE
  exact ljPair_separation (hfree i j hij.ne) ha ha₁ (by linarith only [hE, hsum, hcard, hcut])

theorem lj8_sublevel_separation (X : LJ8SoundnessKernel.Config 8)
    (hfree : LJ8SoundnessKernel.CollisionFree X)
    (hE : LJ8SoundnessKernel.ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper) :
    ∀ i j, i ≠ j → (798 / 1000 : ℝ) ^ 2 < LJ8SoundnessKernel.sqDist X i j := by
  exact ljCluster_sublevel_separation X hfree (a := (798 / 1000 : ℝ) ^ 2)
    hE (by norm_num) (by norm_num)
    (by norm_num [LJ8RigidityUniqueness.energyUpper, ljPair, Nat.choose])

theorem lj8_global_minimizer_separation (X : LJ8SoundnessKernel.Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X) :
    ∀ i j, i ≠ j → (798 / 1000 : ℝ) ^ 2 < LJ8SoundnessKernel.sqDist X i j := by
  obtain ⟨hfree, hE⟩ := LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound
  exact lj8_sublevel_separation X hmin.1 ((hmin.2 _ hfree).trans hE.le)

theorem lj2d_5_sublevel_separation (X : Config 2 5) (hfree : CollisionFree X)
    (hE : ljEnergy 2 5 X ≤ -7.1780237) :
    ∀ i j, i ≠ j → (848 / 1000 : ℝ) ^ 2 < sqDist X i j := by
  exact ljCluster_sublevel_separation X hfree (a := (848 / 1000 : ℝ) ^ 2)
    hE (by norm_num) (by norm_num)
    (by norm_num [ljPair, Nat.choose])

theorem lj2d_6_sublevel_separation (X : Config 2 6) (hfree : CollisionFree X)
    (hE : ljEnergy 2 6 X ≤ -9.3582743) :
    ∀ i j, i ≠ j → (816 / 1000 : ℝ) ^ 2 < sqDist X i j := by
  exact ljCluster_sublevel_separation X hfree (a := (816 / 1000 : ℝ) ^ 2)
    hE (by norm_num) (by norm_num)
    (by norm_num [ljPair, Nat.choose])

theorem lj2d_7_sublevel_separation (X : Config 2 7) (hfree : CollisionFree X)
    (hE : ljEnergy 2 7 X ≤ -12.5348665) :
    ∀ i j, i ≠ j → (796 / 1000 : ℝ) ^ 2 < sqDist X i j := by
  exact ljCluster_sublevel_separation X hfree (a := (796 / 1000 : ℝ) ^ 2)
    hE (by norm_num) (by norm_num)
    (by norm_num [ljPair, Nat.choose])

theorem lj2d_sublevel_separation_of_deletion {N : ℕ} (hN : 2 ≤ N)
    (X : Config 2 N) (hfree : CollisionFree X)
    {U L a : ℝ} (hE : ljEnergy 2 N X ≤ U)
    (hprev : ∀ f : Fin (N - 1) ↪ Fin N, L ≤ ljEnergy 2 (N - 1) (fun k => X (f k)))
    (ha : 0 < a) (ha₁ : a ≤ 1) (hcut : (N : ℝ) - 1 + U - L - 1 < ljPair a) :
    ∀ i j, i ≠ j → a < sqDist X i j := by
  intro i j hij
  exact ljPair_separation (hfree i j hij) ha ha₁
    ((LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin hN X U L hE hprev i j hij).trans_lt hcut)

theorem lj8_passes_incident_filters_of_retained_bounds (X : LJ8SoundnessKernel.Config 8)
    (hE : LJ8SoundnessKernel.ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper)
    (h7 : ∀ S : Finset (Fin 8), S.card = 7 →
      -(165053841681 : ℝ) / 10000000000 ≤ LJ8SoundnessKernel.inducedEnergy X S)
    (h6 : ∀ S : Finset (Fin 8), S.card = 6 →
      -(3267 : ℝ) / 257 ≤ LJ8SoundnessKernel.inducedEnergy X S)
    (h5 : ∀ S : Finset (Fin 8), S.card = 5 →
      -(71123847 : ℝ) / 7812500 ≤ LJ8SoundnessKernel.inducedEnergy X S) :
    LJ8RigidityUniqueness.passesIncidentFilters X := by
  classical
  intro S
  let W := LJ8RigidityUniqueness.weakEdges X
  let T := LJ8SoundnessKernel.incidentPairs Sᶜ
  let m := (W.filter fun p => p.1 ∈ S ∨ p.2 ∈ S).card
  change (S.card = 1 → m ≤ 4) ∧ (S.card = 2 → m ≤ 7) ∧ (S.card = 3 → m ≤ 9)
  have htotal : T.card = (8 : ℕ).choose 2 - (8 - S.card).choose 2 := by
    have hT : T = GeneralSoundnessKernel.incidentPairs S := by
      ext p
      simp [T, LJ8SoundnessKernel.incidentPairs, LJ8SoundnessKernel.unorderedPairs,
        GeneralSoundnessKernel.incidentPairs, GeneralSoundnessKernel.unorderedPairs]
    rw [hT, GeneralSoundnessKernel.incident_pairs_card]
  have hm : (T.filter fun p => p ∈ W).card = m := by
    change (T.filter fun p => p ∈ W).card = (W.filter fun p => p.1 ∈ S ∨ p.2 ∈ S).card
    congr 1
    ext p
    simp only [T, W, LJ8SoundnessKernel.incidentPairs, LJ8RigidityUniqueness.weakEdges,
      Finset.mem_filter, Finset.mem_compl, not_and_or, not_not] <;> tauto
  have hstrong : ((T.filter fun p => p ∉ W).card : ℝ) + (m : ℝ) = T.card := by
    rw [← hm, add_comm]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := T) (p := fun p => p ∈ W)
  have hret (L : ℝ) (hL : L ≤ LJ8SoundnessKernel.inducedEnergy X Sᶜ) :
      L - (T.card : ℝ) + 3 / 4 * (m : ℝ) ≤ LJ8SoundnessKernel.ljEnergy X := by
    have h := LJ8SoundnessKernel.vertex_deletion_lower_bound X Sᶜ W L hL
      (fun p _ hp => (Finset.mem_filter.mp hp).2)
    change L - ((T.filter fun p => p ∉ W).card : ℝ) -
      ((T.filter fun p => p ∈ W).card : ℝ) / 4 ≤ LJ8SoundnessKernel.ljEnergy X at h
    rw [hm] at h
    linarith only [hstrong, h]
  have hcap (L : ℝ) (n cap : ℕ) (hcard : T.card = n)
      (hL : L ≤ LJ8SoundnessKernel.inducedEnergy X Sᶜ)
      (hcut : LJ8RigidityUniqueness.energyUpper < L - (n : ℝ) + 3 / 4 * ((cap : ℝ) + 1)) :
      m ≤ cap := by
    by_contra! hm'
    have hm'' : (cap : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm'
    have h := hret L hL
    rw [hcard] at h
    linarith only [hm'', h, hE, hcut]
  have hcompl : (Sᶜ).card = 8 - S.card := by simp [Finset.card_compl]
  refine ⟨fun hS => ?_, fun hS => ?_, fun hS => ?_⟩
  · exact hcap _ 7 4 (by simpa [hS, Nat.choose] using htotal)
      (h7 _ (by simp [hcompl, hS])) (by norm_num [LJ8RigidityUniqueness.energyUpper])
  · exact hcap _ 13 7 (by simpa [hS, Nat.choose] using htotal)
      (h6 _ (by simp [hcompl, hS])) (by norm_num [LJ8RigidityUniqueness.energyUpper])
  · exact hcap _ 18 9 (by simpa [hS, Nat.choose] using htotal)
      (h5 _ (by simp [hcompl, hS])) (by norm_num [LJ8RigidityUniqueness.energyUpper])

end Coelestis.ClassicalDynamics
