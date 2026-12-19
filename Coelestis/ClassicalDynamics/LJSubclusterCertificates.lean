import Coelestis.ClassicalDynamics.LJClusterExistence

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
  -- After t = -33 - 2x every nonconstant coefficient is positive.
  let P : ℝ → ℝ := fun t =>
    1399456781379466377270523731172141859603411073 * t ^ 10 +
    61747696745353651568345221683669566171828639022 * t ^ 9 +
    1200780974559418565326755743648397567942618394725 * t ^ 8 +
    12700477051621101547581553682020245943513893690088 * t ^ 7 +
    73066282585888659936098947943005912574079256961714 * t ^ 6 +
    201827192654430452004822890840338802094900061040916 * t ^ 5 +
    162586125176858320984087940642477633406903245746786 * t ^ 4 +
    61389349023023513784260849447588503548907327709800 * t ^ 3 +
    764830305680088098653025080717405263642443773851149 * t ^ 2 +
    1019928192650183631210570209323325493275205869681262 * t ^ 1 +
    (-11071695843638848628175838187551326681782051236359)
  have shift (x : ℝ) : 1024 * lj7EnergyPolynomial x = P (-33 - 2 * x) := by
    unfold lj7EnergyPolynomial
    dsimp only [P]
    ring
  have mono : StrictMonoOn P (Set.Ici 0) := by
    intro u hu v hv huv
    change 0 ≤ u at hu
    change 0 ≤ v at hv
    dsimp only [P]
    refine add_lt_add_of_lt_of_le ?_ (le_refl _)
    apply add_lt_add_of_le_of_lt
    · gcongr <;> exact huv.le
    · simpa only [pow_one] using mul_lt_mul_of_pos_left huv (by norm_num : (0 : ℝ) < 1019928192650183631210570209323325493275205869681262)
  have cont : Continuous lj7EnergyPolynomial := by
    unfold lj7EnergyPolynomial
    fun_prop
  obtain ⟨e, he, heq⟩ := intermediate_value_Ioo'
    (a := -(165053841681 : ℝ) / 10000000000)
    (b := -(165053841680 : ℝ) / 10000000000) (by norm_num) cont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from
      ⟨by norm_num [lj7EnergyPolynomial], by norm_num [lj7EnergyPolynomial]⟩)
  refine ⟨e, he, heq, ?_⟩
  intro x hx
  by_contra! hxe
  have hpos : 0 ≤ -33 - 2 * e := by linarith [he.2]
  have hlt : -33 - 2 * e < -33 - 2 * x := by linarith
  have h := mono hpos (hpos.trans hlt.le) hlt
  rw [← shift e, ← shift x, heq, hx] at h
  exact lt_irrefl _ h

/-- It suffices to prove the polynomial identity at every global minimizer.
The existence theorem supplies the minimizer, and the root enclosure supplies the bound. -/
theorem lj7_lower_of_minimizer_polynomial
    (hpoly : ∀ X : Config 7, CollisionFree X →
      (∀ Y : Config 7, CollisionFree Y → ljEnergy X ≤ ljEnergy Y) →
        lj7EnergyPolynomial (ljEnergy X) = 0)
    (Y : Config 7) (hY : CollisionFree Y) :
    -(165053841681 : ℝ) / 10000000000 ≤ ljEnergy Y := by
  obtain ⟨X, hfree, hmin⟩ := ljCluster_global_minimizer_exists (N := 7) (d := 3) (by decide)
  obtain ⟨e, he, _, hleast⟩ := lj7_root_enclosure
  exact he.1.le.trans ((hleast _ (hpoly X hfree hmin)).trans (hmin Y hY))

theorem lj_inducedEnergy_lower_bound {N m : ℕ} {L : ℝ}
    (hL : ∀ Y : Config m, CollisionFree Y → L ≤ ljEnergy Y)
    (X : Config N) (hfree : CollisionFree X) (S : Finset (Fin N)) (hS : S.card = m) :
    L ≤ inducedEnergy X S := by
  let e := S.orderEmbOfFin hS
  let Y : Config m := fun i => X (e i)
  have hY : CollisionFree Y := fun i j hij => hfree _ _ (e.injective.ne hij)
  apply le_trans (hL Y hY)
  apply le_of_eq
  unfold ljEnergy inducedEnergy
  let lift (p : Fin m × Fin m) := (e p.1, e p.2)
  have preimage (i : Fin N) (hi : i ∈ S) : ∃ j, e j = i := by
    change i ∈ Set.range (S.orderEmbOfFin hS)
    rw [Finset.range_orderEmbOfFin]
    exact hi
  refine Finset.sum_nbij lift ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.strictMono (Finset.mem_filter.mp hp).2⟩,
       S.orderEmbOfFin_mem hS _, S.orderEmbOfFin_mem hS _⟩
  · intro p _ q _ heq
    exact Prod.ext (e.injective (congrArg Prod.fst heq)) (e.injective (congrArg Prod.snd heq))
  · rintro ⟨i, j⟩ hp
    obtain ⟨hij, hi, hj⟩ := Finset.mem_filter.mp hp
    obtain ⟨u, rfl⟩ := preimage i hi
    obtain ⟨v, rfl⟩ := preimage j hj
    exact ⟨(u, v), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, e.strictMono.lt_iff_lt.mp (Finset.mem_filter.mp hij).2⟩, rfl⟩
  · intro p _
    rfl

theorem lj8_incident_filters_of_subcluster_bounds (X : Config 8) (hfree : CollisionFree X)
    (hE : ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper)
    (h5 : ∀ Y : Config 5, CollisionFree Y → -(71123847 : ℝ) / 7812500 ≤ ljEnergy Y)
    (h6 : ∀ Y : Config 6, CollisionFree Y → -(3267 : ℝ) / 257 ≤ ljEnergy Y)
    (h7 : ∀ Y : Config 7, CollisionFree Y → -(165053841681 : ℝ) / 10000000000 ≤ ljEnergy Y) :
    LJ8RigidityUniqueness.passesIncidentFilters X := by
  exact lj8_passes_incident_filters_of_retained_bounds X hE
    (lj_inducedEnergy_lower_bound h7 X hfree)
    (lj_inducedEnergy_lower_bound h6 X hfree)
    (lj_inducedEnergy_lower_bound h5 X hfree)

end Coelestis.ClassicalDynamics
