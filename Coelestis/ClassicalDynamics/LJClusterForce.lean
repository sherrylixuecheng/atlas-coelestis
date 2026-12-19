import Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness
import Conjectures.LJ8GlobalMin.LJ8UpperAndSeparation

/-!
# MD-10 · Axial force balance and separation in Lennard–Jones clusters

Use reduced units with unit equilibrium distance and unit well depth. Small translations
preserve collision freedom, so global minimization gives axial stationarity. At both
ends of a shortest edge, the magnitude of each projected virial contribution is bounded
by the absolute pair virial. Dilation stationarity fixes the sum of the nonnegative
shifted virials, yielding the distance bound 0.865 for eight particles.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel LJ8UpperAndSeparation
open scoped BigOperators Topology

/-- Global minimization among collision-free configurations implies axial stationarity. -/
theorem lj_axial_stationary_of_global_minimum {N : ℕ} (X : Config N)
    (hfree : CollisionFree X) (hmin : ∀ Y : Config N, CollisionFree Y → ljEnergy X ≤ ljEnergy Y)
    (i j : Fin N) :
    HasDerivAt
      (fun t => ljEnergy (translateParticle X i (fun a => X i a - X j a) t)) 0 0 := by
  let u : Fin 3 → ℝ := fun a => X i a - X j a
  have hzero : translateParticle X i u 0 = X := by
    funext k a
    by_cases hk : k = i <;> simp [translateParticle, hk]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, CollisionFree (translateParticle X i u t) := by
    unfold CollisionFree
    apply Filter.eventually_all.mpr
    intro a
    apply Filter.eventually_all.mpr
    intro b
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h => (h hab).elim
    have hcont : Continuous (fun t : ℝ => sqDist (translateParticle X i u t) a b) := by
      unfold sqDist translateParticle
      simp only [Fin.sum_univ_three]
      split_ifs <;> fun_prop
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < sqDist (translateParticle X i u t) a b :=
      continuousAt_const.eventually_lt hcont.continuousAt (by rw [hzero]; exact hfree a b hab)
    exact hpos.mono fun _ h _ => h
  have hlocal : IsLocalMin (fun t => ljEnergy (translateParticle X i u t)) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0,
      ljEnergy (translateParticle X i u 0) ≤ ljEnergy (translateParticle X i u t)
    rw [hzero]
    exact hnear.mono fun t ht => hmin _ ht
  have hderiv := ljEnergy_hasDerivAt_translateParticle_zero X hfree i u
  rwa [hlocal.hasDerivAt_eq_zero hderiv] at hderiv

theorem lj_sqDist_symm {N : ℕ} (X : Config N) (i j : Fin N) :
    sqDist X i j = sqDist X j i := by
  unfold sqDist
  exact Finset.sum_congr rfl fun a _ => sub_sq_comm _ _

private noncomputable def pairVirial (q : ℝ) : ℝ := q⁻¹ ^ 6 - q⁻¹ ^ 3

private noncomputable def shiftedVirial (q : ℝ) : ℝ := pairVirial q + 1 / 4

private theorem shiftedVirial_nonneg (q : ℝ) : 0 ≤ shiftedVirial q := by
  unfold shiftedVirial pairVirial
  nlinarith only [sq_nonneg (q⁻¹ ^ 3 - 1 / 2 : ℝ)]

theorem projected_force_le_abs (X : Config 8) (i j k : Fin 8)
    (hshort : sqDist X i j ≤ sqDist X i k) (hpos : 0 < sqDist X i k) :
    (12 * (sqDist X i k)⁻¹ ^ 4 - 12 * (sqDist X i k)⁻¹ ^ 7) *
      coordDot (fun a => X i a - X k a) (fun a => X i a - X j a) ≤
      12 * |(sqDist X i k)⁻¹ ^ 6 - (sqDist X i k)⁻¹ ^ 3| := by
  let q := sqDist X i k
  let d := coordDot (fun a => X i a - X k a) (fun a => X i a - X j a)
  let v : Fin 3 → ℝ := fun a => X i a - X k a
  let u : Fin 3 → ℝ := fun a => X i a - X j a
  have hd : |d| ≤ q := by
    have hminus := add_nonneg (add_nonneg (sq_nonneg (v 0 - u 0)) (sq_nonneg (v 1 - u 1)))
      (sq_nonneg (v 2 - u 2))
    have hplus := add_nonneg (add_nonneg (sq_nonneg (v 0 + u 0)) (sq_nonneg (v 1 + u 1)))
      (sq_nonneg (v 2 + u 2))
    have hq : q = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      simp [q, v, sqDist, Fin.sum_univ_three]
    have hu : sqDist X i j = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
      simp [u, sqDist, Fin.sum_univ_three]
    have hdot : d = v 0 * u 0 + v 1 * u 1 + v 2 * u 2 := by
      simp [d, v, u, coordDot, Fin.sum_univ_three]
    change sqDist X i j ≤ q at hshort
    rw [hq, hu] at hshort
    rw [hq]
    exact abs_le.mpr ⟨by rw [hdot]; nlinarith only [hplus, hshort],
      by rw [hdot]; nlinarith only [hminus, hshort]⟩
  have hdiv : |d / q| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_one hpos).mpr hd
  change (12 * q⁻¹ ^ 4 - 12 * q⁻¹ ^ 7) * d ≤ 12 * |pairVirial q|
  have hfactor : (12 * q⁻¹ ^ 4 - 12 * q⁻¹ ^ 7) * d =
      12 * (-(pairVirial q) * (d / q)) := by
    have hn : q ≠ 0 := hpos.ne'
    unfold pairVirial
    field_simp [hn] <;> ring
  rw [hfactor]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    -(pairVirial q) * (d / q) ≤ |-(pairVirial q) * (d / q)| := le_abs_self _
    _ = |pairVirial q| * |d / q| := by rw [abs_mul, abs_neg]
    _ ≤ |pairVirial q| * 1 := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
    _ = |pairVirial q| := mul_one _

private theorem projected_force_le (X : Config 8) (i j k : Fin 8)
    (hshort : sqDist X i j ≤ sqDist X i k) (hpos : 0 < sqDist X i k) :
    (12 * (sqDist X i k)⁻¹ ^ 4 - 12 * (sqDist X i k)⁻¹ ^ 7) *
      coordDot (fun a => X i a - X k a) (fun a => X i a - X j a) ≤
      12 * (shiftedVirial (sqDist X i k) + 1 / 4) := by
  let q := sqDist X i k
  have hvirial : |pairVirial q| ≤ shiftedVirial q + 1 / 4 := by
    apply abs_le.mpr
    have h := shiftedVirial_nonneg q
    unfold shiftedVirial at h ⊢
    constructor <;> linarith only [h]
  exact (projected_force_le_abs X i j k hshort hpos).trans
    (mul_le_mul_of_nonneg_left hvirial (by norm_num))

private theorem endpoint_virial_le (X : Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X) (i j : Fin 8) (hij : i ≠ j)
    (hshort : ∀ k, k ≠ i → sqDist X i j ≤ sqDist X i k) :
    pairVirial (sqDist X i j) ≤
      (∑ k ∈ (Finset.univ.erase i).erase j, shiftedVirial (sqDist X i k)) + 3 / 2 := by
  let S := (Finset.univ.erase i).erase j
  let q := sqDist X i j
  have hq : q ≠ 0 := (hmin.1 i j hij).ne'
  have hbalance := stationary_axial_force_balance X hmin.1 i j hij
    (lj_axial_stationary_of_global_minimum X hmin.1 hmin.2 i j)
  have hleft : 12 * (q⁻¹ ^ 7 - q⁻¹ ^ 4) * q = 12 * pairVirial q := by
    unfold pairVirial
    field_simp [hq] <;> ring
  change 12 * (q⁻¹ ^ 7 - q⁻¹ ^ 4) * q = _ at hbalance
  rw [hleft] at hbalance
  have hle := Finset.sum_le_sum (s := S) (fun k hk =>
    have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    projected_force_le X i j k (hshort k hki) (hmin.1 i k hki.symm))
  rw [← hbalance, ← Finset.mul_sum, Finset.sum_add_distrib] at hle
  have hcard : S.card = 6 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] at hle
  linarith only [hle]

theorem global_minimum_dilation_stationary (X : Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X) :
    HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1 := by
  apply dilation_stationary_of_isLocalExtr X
  left
  change ∀ᶠ σ : ℝ in 𝓝 1, ljEnergy (dilate (1 : ℝ) X) ≤ ljEnergy (dilate σ X)
  have hone : dilate (1 : ℝ) X = X := by
    funext i a
    simp [dilate]
  rw [hone]
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with σ hσ
  apply hmin.2
  intro i j hij
  have hdist : sqDist (dilate σ X) i j = σ ^ 2 * sqDist X i j := by
    simp only [sqDist, dilate, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hdist]
  exact mul_pos (pow_pos (show 0 < σ from hσ) 2) (hmin.1 i j hij)

/-- The two endpoint stars, omitting the joining edge, use distinct unordered pairs. -/
theorem two_endpoint_sum_le (X : Config 8) (i j : Fin 8) (hij : i < j)
    (weight : ℝ → ℝ) (hw : ∀ q, 0 ≤ weight q) :
    (∑ k ∈ (Finset.univ.erase i).erase j, weight (sqDist X i k)) +
      (∑ k ∈ (Finset.univ.erase j).erase i, weight (sqDist X j k)) ≤
      (∑ p ∈ unorderedPairs 8, weight (sqDist X p.1 p.2)) - weight (sqDist X i j) := by
  let S := (Finset.univ.erase i).erase j
  let T := unorderedPairs 8
  let A := ({i, j} : Finset (Fin 8)) ×ˢ S
  let edge (p : Fin 8 × Fin 8) := if p.1 < p.2 then p else (p.2, p.1)
  let w (p : Fin 8 × Fin 8) := weight (sqDist X p.1 p.2)
  have hS : (Finset.univ.erase j).erase i = S := by
    ext k
    simp [S, and_comm]
  have hmem (p : Fin 8 × Fin 8) (hp : p ∈ A) :
      (p.1 = i ∨ p.1 = j) ∧ p.2 ≠ j ∧ p.2 ≠ i := by
    simpa [A, S] using hp
  have hne (p : Fin 8 × Fin 8) (hp : p ∈ A) : p.1 ≠ p.2 := by
    rcases hmem p hp with ⟨h | h, hj, hi⟩
    · rw [h]
      exact hi.symm
    · rw [h]
      exact hj.symm
  have hinj : Set.InjOn edge (↑A : Set (Fin 8 × Fin 8)) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hr h
    obtain ⟨hap, hbj, hbi⟩ := hmem (a, b) hp
    obtain ⟨hcp, hdj, hdi⟩ := hmem (c, d) hr
    dsimp [edge] at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h
    · exact Prod.ext h.1 h.2
    · rcases hap with ha | ha
      · exact (hdi (h.1.symm.trans ha)).elim
      · exact (hdj (h.1.symm.trans ha)).elim
    · rcases hap with ha | ha
      · exact (hdi (h.2.symm.trans ha)).elim
      · exact (hdj (h.2.symm.trans ha)).elim
    · exact Prod.ext h.2 h.1
  have hsub : A.image edge ⊆ T.erase (i, j) := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_, hj, hi⟩ := hmem p hp
    apply Finset.mem_erase.mpr
    by_cases h : p.1 < p.2
    · simp only [edge, h, if_true]
      exact ⟨fun heq => hj (congrArg Prod.snd heq),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · simp only [edge, h, if_false]
      exact ⟨fun heq => hi (congrArg Prod.fst heq),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (le_of_not_gt h) (hne p hp).symm⟩⟩
  have hweights (p : Fin 8 × Fin 8) : w (edge p) = w p := by
    by_cases h : p.1 < p.2
    · simp [edge, h]
    · simp [edge, w, h, lj_sqDist_symm X p.2 p.1]
  have hsum : (∑ p ∈ A.image edge, w p) =
      (∑ k ∈ S, weight (sqDist X i k)) +
      (∑ k ∈ S, weight (sqDist X j k)) := by
    rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    simp_rw [hweights]
    dsimp only [A]
    rw [Finset.sum_product, Finset.sum_insert (by simp [hij.ne]), Finset.sum_singleton]
  have hrest : (∑ p ∈ A.image edge, w p) ≤ ∑ p ∈ T.erase (i, j), w p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => hw (sqDist X p.1 p.2))
  have hp : (i, j) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  rw [hsum] at hrest
  rw [hS]
  change _ + _ ≤ (∑ p ∈ T, w p) - w (i, j)
  rw [← Finset.sum_erase_add T w hp, add_sub_cancel_right]
  exact hrest

private theorem two_endpoint_budget (X : Config 8)
    (hstat : HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1)
    (i j : Fin 8) (hij : i < j) :
    (∑ k ∈ (Finset.univ.erase i).erase j, shiftedVirial (sqDist X i k)) +
      (∑ k ∈ (Finset.univ.erase j).erase i, shiftedVirial (sqDist X j k)) ≤
      7 - shiftedVirial (sqDist X i j) := by
  let T := unorderedPairs 8
  let w (p : Fin 8 × Fin 8) := shiftedVirial (sqDist X p.1 p.2)
  have htotal : (∑ p ∈ T, w p) = 7 := by
    have hv := stationary_virial_identity X hstat
    change (∑ p ∈ T, pairVirial (sqDist X p.1 p.2)) = 0 at hv
    have hcard : T.card = 28 := by
      change (unorderedPairs 8).card = 28
      decide
    simp only [w, shiftedVirial, Finset.sum_add_distrib, hv, Finset.sum_const,
      hcard, nsmul_eq_mul]
    norm_num
  have h := two_endpoint_sum_le X i j hij shiftedVirial shiftedVirial_nonneg
  change (∑ p ∈ unorderedPairs 8, shiftedVirial (sqDist X p.1 p.2)) = 7 at htotal
  rwa [htotal] at h

/-- The axial force and dilation virial budgets exclude distances at or below 0.865. -/
theorem lj8_global_minimizer_separation_force (X : Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X) :
    ∀ i j, i ≠ j → (173 / 200 : ℝ) ^ 2 < sqDist X i j := by
  let T := unorderedPairs 8
  let f (p : Fin 8 × Fin 8) := sqDist X p.1 p.2
  let D := T.image f
  have hD : D.Nonempty := ⟨f (0, 1), Finset.mem_image_of_mem f (by decide)⟩
  obtain ⟨⟨i, j⟩, hp, heq⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
  have hij := (Finset.mem_filter.mp hp).2
  have hshort (a b : Fin 8) (hab : a ≠ b) : sqDist X i j ≤ sqDist X a b := by
    rcases lt_or_gt_of_ne hab with h | h
    · have hm : (a, b) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      change f (i, j) ≤ _
      rw [heq]
      exact Finset.min'_le D _ (Finset.mem_image_of_mem f hm)
    · rw [lj_sqDist_symm X a b]
      have hm : (b, a) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      change f (i, j) ≤ _
      rw [heq]
      exact Finset.min'_le D _ (Finset.mem_image_of_mem f hm)
  have hi := endpoint_virial_le X hmin i j hij.ne (fun k hk => hshort i k hk.symm)
  have hj := endpoint_virial_le X hmin j i hij.ne.symm
    (fun k hk => (lj_sqDist_symm X j i).le.trans (hshort j k hk.symm))
  rw [lj_sqDist_symm X j i] at hj
  have hbudget := two_endpoint_budget X (global_minimum_dilation_stationary X hmin) i j hij
  have hv : pairVirial (sqDist X i j) ≤ 13 / 4 := by
    simp only [shiftedVirial] at hi hj hbudget
    linarith only [hi, hj, hbudget]
  have hcut : (173 / 200 : ℝ) ^ 2 < sqDist X i j := by
    by_contra! h
    let a : ℝ := (((173 / 200 : ℝ) ^ 2)⁻¹) ^ 3
    let x : ℝ := (sqDist X i j)⁻¹ ^ 3
    have hax : a ≤ x := pow_le_pow_left₀ (by positivity)
      ((inv_le_inv₀ (by norm_num) (hmin.1 i j hij.ne)).2 h) 3
    have ha : 1 ≤ a := by norm_num [a]
    have hmono : 0 ≤ (x - a) * (x + a - 1) :=
      mul_nonneg (sub_nonneg.mpr hax) (by linarith only [ha, hax])
    have hval : (13 / 4 : ℝ) < a ^ 2 - a := by norm_num [a]
    have hx : x ^ 2 - x ≤ (13 / 4 : ℝ) := by
      simpa only [x, ← pow_mul, show (3 : ℕ) * 2 = 6 by decide, pairVirial] using hv
    have hdiff : 0 ≤ (x ^ 2 - x) - (a ^ 2 - a) := by
      calc
        0 ≤ (x - a) * (x + a - 1) := hmono
        _ = (x ^ 2 - x) - (a ^ 2 - a) := by ring
    exact (not_lt_of_ge ((sub_nonneg.mp hdiff).trans hx)) hval
  exact fun a b hab => hcut.trans_le (hshort a b hab)

end Coelestis.ClassicalDynamics
