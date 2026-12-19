import Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness
import Conjectures.LJ8GlobalMin.LJ8UpperAndSeparation

/-!
# MD-10 · Stationary separation for the spatial eight-particle Lennard–Jones cluster

Use reduced units with unit pair equilibrium distance and unit well depth. For a collision-free
configuration below the Cs trial energy bound, dilation stationarity forces at least one pair
past distance 1.46. The virial identity rewrites the energy as a sum of shifted pair terms.
Bounding the contribution of that long pair separately gives a lower distance bound of 0.832.
A global minimizer satisfies the energy and dilation stationarity hypotheses. The bound concerns
separation and leaves stronger graph-certificate requirements and uniqueness open.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel
open scoped BigOperators Topology

/-- At low energy, a dilation-stationary LJ8 configuration has a long pair. -/
theorem lj8_stationary_sublevel_has_long_pair (X : Config 8) (hfree : CollisionFree X)
    (hstat : HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1)
    (hE : ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper) :
    ∃ p ∈ unorderedPairs 8, (73 / 50 : ℝ) ^ 2 < sqDist X p.1 p.2 := by
  by_contra! h
  have hbox (p : Fin 8 × Fin 8) (hp : p ∈ unorderedPairs 8) :
      0 < sqDist X p.1 p.2 ∧ sqDist X p.1 p.2 ≤ (73 / 50 : ℝ) ^ 2 :=
    ⟨hfree _ _ (Finset.mem_filter.mp hp).2.ne, h p hp⟩
  have hE' : ljEnergy X ≤ -(1982148919215 / 100000000000 : ℝ) := by
    simpa only [LJ8RigidityUniqueness.energyUpper, neg_div] using hE
  exact (not_lt_of_ge hE') (lj8_zero_long_stationary_excluded X hstat hbox)

/-- The long pair improves the short-distance bound from the virial energy budget. -/
theorem lj8_stationary_sublevel_separation_refined (X : Config 8) (hfree : CollisionFree X)
    (hstat : HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1)
    (hE : ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper) :
    ∀ i j, i ≠ j → (104 / 125 : ℝ) ^ 2 < sqDist X i j := by
  obtain ⟨e, he, helong⟩ := lj8_stationary_sublevel_has_long_pair X hfree hstat hE
  let T := unorderedPairs 8
  let x : Fin 8 × Fin 8 → ℝ := fun p => (sqDist X p.1 p.2)⁻¹ ^ 3
  let g : ℝ → ℝ := fun z => 4 * z ^ 2 - 5 * z
  let t : ℝ := (((73 / 50 : ℝ) ^ 2)⁻¹) ^ 3
  have hex : x e ≤ t := by
    have hpos : 0 < (73 / 50 : ℝ) ^ 2 := by norm_num
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos.trans helong).le)
      ((inv_le_inv₀ (hpos.trans helong) hpos).2 helong.le) 3
  have helower : -(19 / 40 : ℝ) ≤ g (x e) := by
    have ht : t < 1 / 8 := by norm_num [t]
    have hsum : x e + t ≤ (1 / 8 : ℝ) + 1 / 8 :=
      add_le_add (hex.trans ht.le) ht.le
    have hmul : 4 * (x e + t) ≤ (1 : ℝ) := by
      calc
        _ ≤ 4 * ((1 / 8 : ℝ) + 1 / 8) := mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = 1 := by norm_num
    have hm : 0 ≤ (t - x e) * (5 - 4 * (x e + t)) :=
      mul_nonneg (sub_nonneg.mpr hex) (sub_nonneg.mpr (hmul.trans (by norm_num)))
    have hcut : -(19 / 40 : ℝ) ≤ g t := by norm_num [g, t]
    have hdiff : 0 ≤ g (x e) - g t := by
      calc
        0 ≤ (t - x e) * (5 - 4 * (x e + t)) := hm
        _ = g (x e) - g t := by
          dsimp only [g]
          ring
    exact hcut.trans (sub_nonneg.mp hdiff)
  have hg (z : ℝ) : -(25 / 16 : ℝ) ≤ g z := by
    dsimp [g]
    nlinarith only [sq_nonneg (z - 5 / 8)]
  have hshift : ljEnergy X = ∑ p ∈ T, g (x p) := by
    rw [ljEnergy_virial_shift X hstat 3]
    apply Finset.sum_congr rfl
    intro p _
    dsimp [g, x]
    ring
  suffices hord : ∀ i j : Fin 8, i < j → (104 / 125 : ℝ) ^ 2 < sqDist X i j by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hord i j hlt
    · have hsym : sqDist X j i = sqDist X i j := by
        unfold sqDist
        exact Finset.sum_congr rfl (fun k _ => sub_sq_comm _ _)
      simpa only [hsym] using hord j i hgt
  intro i j hij
  by_contra! hshort
  let p : Fin 8 × Fin 8 := (i, j)
  have hp : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hpe : p ≠ e := by
    intro heq
    have hle : sqDist X p.1 p.2 ≤ (104 / 125 : ℝ) ^ 2 := hshort
    rw [heq] at hle
    exact (not_lt_of_ge hle) ((show (104 / 125 : ℝ) ^ 2 < (73 / 50 : ℝ) ^ 2 by norm_num).trans helong)
  have he' : e ∈ T.erase p := Finset.mem_erase.mpr ⟨hpe.symm, he⟩
  have hcard : ((T.erase p).erase e).card = 26 := by
    have htotal : (unorderedPairs 8).card = 28 := by decide
    change T.card = 28 at htotal
    rw [Finset.card_erase_of_mem he', Finset.card_erase_of_mem hp, htotal]
  have hrest : -(26 : ℝ) * (25 / 16) ≤ ∑ u ∈ (T.erase p).erase e, g (x u) := by
    have h := Finset.sum_le_sum (s := (T.erase p).erase e) (fun u _ => hg (x u))
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] at h
    simpa only [mul_neg, neg_mul] using h
  rw [hshift, ← Finset.sum_erase_add T (fun u => g (x u)) hp,
    ← Finset.sum_erase_add (T.erase p) (fun u => g (x u)) he'] at hE
  let a : ℝ := (((104 / 125 : ℝ) ^ 2)⁻¹) ^ 3
  have hq := hfree i j hij.ne
  have hcutpos : 0 < (104 / 125 : ℝ) ^ 2 := by norm_num
  have hax : a ≤ x p :=
    pow_le_pow_left₀ (inv_nonneg.mpr hcutpos.le)
      ((inv_le_inv₀ hcutpos hq).2 hshort) 3
  have ha : (1 : ℝ) ≤ a := by norm_num [a]
  have hm : 0 ≤ (x p - a) * (4 * (x p + a) - 5) :=
    mul_nonneg (sub_nonneg.mpr hax) (by linarith only [ha, hax])
  have hgp : g a ≤ g (x p) := by
    dsimp [g]
    nlinarith only [hm]
  have hcut : LJ8RigidityUniqueness.energyUpper <
      -(26 : ℝ) * (25 / 16) - 19 / 40 + g a := by
    norm_num [LJ8RigidityUniqueness.energyUpper, g, a]
  have htotal_lower :
      -(26 : ℝ) * (25 / 16) - 19 / 40 + g a ≤
        (∑ u ∈ (T.erase p).erase e, g (x u)) + g (x e) + g (x p) := by
    simpa only [sub_eq_add_neg] using add_le_add (add_le_add hrest helower) hgp
  exact (not_lt_of_ge (htotal_lower.trans hE)) hcut

/-- Every collision-free global minimizer satisfies the refined separation bound. -/
theorem lj8_global_minimizer_separation_refined (X : Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X) :
    ∀ i j, i ≠ j → (104 / 125 : ℝ) ^ 2 < sqDist X i j := by
  obtain ⟨hfree, hE⟩ := LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound
  have hlocal : IsLocalMin (fun σ => ljEnergy (dilate σ X)) 1 := by
    change ∀ᶠ σ : ℝ in 𝓝 1, ljEnergy (dilate (1 : ℝ) X) ≤ ljEnergy (dilate σ X)
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with σ hσ
    have hpos : 0 < σ := hσ
    have hdil : CollisionFree (dilate σ X) := by
      intro i j hij
      have hsq : sqDist (dilate σ X) i j = σ ^ 2 * sqDist X i j := by
        simp only [sqDist, dilate, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hsq]
      exact mul_pos (pow_pos hpos 2) (hmin.1 i j hij)
    have hone : dilate (1 : ℝ) X = X := by
      funext i k
      simp [dilate]
    rw [hone]
    exact hmin.2 _ hdil
  exact lj8_stationary_sublevel_separation_refined X hmin.1
    (dilation_stationary_of_isLocalExtr X (Or.inl hlocal)) ((hmin.2 _ hfree).trans hE.le)

end Coelestis.ClassicalDynamics
