import Coelestis.CondensedMatter.OneHoleFockSign
import QM.ManyBody.Wavefunction.SlaterCondon

/-!
# CD-78 · Compression of a single CAR hopping term to one-hole states (part of CD-11)

Use the finite CAR matrices of lean_dft. A map from ordered spin orbitals
to sites has all orbitals of an earlier site before those of a later site.
The one-hole projection keeps the occupation sets with exactly one electron
at each site other than the hole. An off-site term vanishes under projection
unless it removes an occupied orbital and inserts into the hole. In that
case its image is another one-hole configuration and the alternating hole
gauge gives coefficient -1. The theorem treats individual off-site terms.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open QM.ManyBody

variable {sites modes : ℕ}

/-- No double occupancy, with exactly one empty site. -/
def OneHoleCAROccupation (site : Fin modes → Fin sites) (hole : Fin sites)
    (s : Finset (Fin modes)) : Prop :=
  Set.InjOn site (s : Set (Fin modes)) ∧ s.image site = Finset.univ.erase hole

/-- Orthogonal occupation-basis projection to the no-double-occupancy
sector with one hole. -/
noncomputable def oneHoleCARProjector (site : Fin modes → Fin sites) : FockOp modes := by
  classical
  exact Matrix.diagonal (fun s => if ∃ hole, OneHoleCAROccupation site hole s then 1 else 0)

private theorem image_erase_injOn (site : Fin modes → Fin sites)
    {s : Finset (Fin modes)} {q : Fin modes} (hs : Set.InjOn site (s : Set (Fin modes)))
    (hq : q ∈ s) : (s.erase q).image site = (s.image site).erase (site q) := by
  apply Finset.Subset.antisymm _ (Finset.erase_image_subset_image_erase site s q)
  intro j hj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨k, Finset.mem_of_mem_erase hk, rfl⟩⟩
  intro h
  exact (Finset.mem_erase.mp hk).1 (hs (Finset.mem_of_mem_erase hk) hq h)

/-- Removing an occupied electron and creating one at the hole exchanges
the occupied site and the hole, without creating double occupancy. -/
theorem oneHoleCAR_move_occupation (site : Fin modes → Fin sites) (hole : Fin sites)
    (s : Finset (Fin modes)) (p q : Fin modes) (hs : OneHoleCAROccupation site hole s)
    (hq : q ∈ s) (hp : site p = hole) :
    OneHoleCAROccupation site (site q) (insert p (s.erase q)) := by
  have hnot : hole ∉ s.image site := by simp [hs.2]
  have hcross {k : Fin modes} (hk : k ∈ s) : site k ≠ site p :=
    fun he => hnot (Finset.mem_image.mpr ⟨k, hk, he.trans hp⟩)
  have hsites : site q ≠ hole := by simpa only [hp] using hcross hq
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    change a ∈ insert p (s.erase q) at ha
    change b ∈ insert p (s.erase q) at hb
    rcases Finset.mem_insert.mp ha with rfl | haErase
    · rcases Finset.mem_insert.mp hb with rfl | hbErase
      · rfl
      · exact ((hcross (Finset.mem_of_mem_erase hbErase)) hab.symm).elim
    · rcases Finset.mem_insert.mp hb with rfl | hbErase
      · exact ((hcross (Finset.mem_of_mem_erase haErase)) hab).elim
      · exact hs.1 (Finset.mem_of_mem_erase haErase) (Finset.mem_of_mem_erase hbErase) hab
  · rw [Finset.image_insert, image_erase_injOn site hs.1 hq, hs.2, hp]
    ext j
    by_cases hj : j = hole
    · subst j
      simp [hsites.symm]
    · simp [hj]

private theorem below_eq_site_count (site : Fin modes → Fin sites)
    (horder : ∀ a b, site a < site b → a < b) (p : Fin modes)
    (s : Finset (Fin modes)) (hinj : Set.InjOn site (s : Set (Fin modes)))
    (hp : site p ∉ s.image site) :
    below p s = ((s.image site).filter (· < site p)).card := by
  rw [below, Finset.filter_image]
  have hfilters : s.filter (· < p) = s.filter (fun k => site k < site p) := by
    ext k
    simp only [Finset.mem_filter]
    constructor
    · intro hk
      have hne : site k ≠ site p := fun he => hp (Finset.mem_image.mpr ⟨k, hk.1, he⟩)
      exact ⟨hk.1, lt_of_not_ge (fun h => (not_lt_of_ge hk.2.le)
        (horder p k (lt_of_le_of_ne h hne.symm)))⟩
    · exact fun hk => ⟨hk.1, horder k p hk.2⟩
  rw [hfilters]
  symm
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  exact hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h

private theorem fin_site_count (a b c : Fin sites) :
    (((Finset.univ.erase b).erase c).filter (· < a)).card =
      (((Finset.range a.val).erase b.val).erase c.val).card := by
  let s := ((Finset.univ.erase b).erase c).filter (· < a)
  have himage : s.image Fin.val = ((Finset.range a.val).erase b.val).erase c.val := by
    ext i
    simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨⟨hjc, hjb⟩, hja⟩, rfl⟩
      exact ⟨(fun h => hjc (Fin.val_injective h)), (fun h => hjb (Fin.val_injective h)), hja⟩
    · rintro ⟨hic, hib, hia⟩
      let j : Fin sites := ⟨i, hia.trans a.isLt⟩
      refine ⟨j, ⟨⟨?_, ?_⟩, hia⟩, rfl⟩
      · exact fun h => hic (congrArg Fin.val h)
      · exact fun h => hib (congrArg Fin.val h)
  rw [← himage, Finset.card_image_of_injective _ Fin.val_injective]

private theorem gauge_sign (site : Fin modes → Fin sites)
    (horder : ∀ a b, site a < site b → a < b) (hole : Fin sites) (s : Finset (Fin modes))
    (p q : Fin modes) (hs : OneHoleCAROccupation site hole s) (hq : q ∈ s) (hp : site p = hole) :
    ((-1 : ℂ) ^ (site q).val * (-1 : ℂ) ^ hole.val) *
      (jwSign p (s.erase q) * jwSign q (s.erase q)) = -1 := by
  have himage : (s.erase q).image site = (Finset.univ.erase hole).erase (site q) := by
    rw [image_erase_injOn site hs.1 hq, hs.2]
  have hnotp : site p ∉ (s.erase q).image site := by simp [himage, hp]
  have hnotq : site q ∉ (s.erase q).image site := by simp [himage]
  have hinj : Set.InjOn site (s.erase q : Set (Fin modes)) :=
    fun _ ha _ hb h => hs.1 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) h
  have hr : below q (s.erase q) = oneHoleBeforeRemoval hole.val (site q).val := by
    rw [below_eq_site_count site horder q (s.erase q) hinj hnotq, himage, fin_site_count]
    unfold oneHoleBeforeRemoval
    have hnone : (site q).val ∉ (Finset.range (site q).val).erase hole.val := by simp
    rw [Finset.erase_eq_of_notMem hnone]
  have hi : below p (s.erase q) = oneHoleBeforeInsertion hole.val (site q).val := by
    simp only [below_eq_site_count site horder p (s.erase q) hinj hnotp, himage, hp,
      fin_site_count, oneHoleBeforeInsertion]
  have hne : hole.val ≠ (site q).val := by
    intro he
    have hsite := Fin.val_injective he
    have hmem : site q ∈ s.image site := Finset.mem_image.mpr ⟨q, hq, rfl⟩
    rw [hs.2, ← hsite] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hreal := oneHole_ordered_fock_sign hole.val (site q).val hne 1
  rw [jwSign, jwSign, hi, hr]
  rw [mul_comm ((-1 : ℂ) ^ (site q).val) ((-1 : ℂ) ^ hole.val),
    mul_comm ((-1 : ℂ) ^ oneHoleBeforeInsertion hole.val (site q).val)
      ((-1 : ℂ) ^ oneHoleBeforeRemoval hole.val (site q).val)]
  exact_mod_cast (by simpa using hreal :
    ((-1 : ℝ) ^ hole.val * (-1 : ℝ) ^ (site q).val) *
      ((-1 : ℝ) ^ oneHoleBeforeRemoval hole.val (site q).val *
        (-1 : ℝ) ^ oneHoleBeforeInsertion hole.val (site q).val) = -1)

/-- The exact projected off-site CAR hopping entry in the alternating hole
gauge. In the surviving case the target has hole at the source site, so
the two phase factors are those of the target and source basis states. -/
theorem oneHoleCAR_projected_hop_entry (site : Fin modes → Fin sites)
    (horder : ∀ a b, site a < site b → a < b) (hole : Fin sites)
    (s t : Finset (Fin modes)) (p q : Fin modes) (hs : OneHoleCAROccupation site hole s)
    (hoff : site p ≠ site q) :
    ((-1 : ℂ) ^ (site q).val * (-1 : ℂ) ^ hole.val) *
      (oneHoleCARProjector site * (cre p * ann q) * oneHoleCARProjector site) t s =
        if q ∈ s ∧ site p = hole ∧ t = insert p (s.erase q) then -1 else 0 := by
  classical
  unfold oneHoleCARProjector
  have hOccupied : ∃ j, OneHoleCAROccupation site j s := ⟨hole, hs⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos hOccupied, mul_one, hop_apply]
  by_cases hlegal : q ∈ s ∧ site p = hole ∧ t = insert p (s.erase q)
  · obtain ⟨hq, hp, rfl⟩ := hlegal
    have hnot : p ∉ s.erase q := by
      intro h
      have he : site p ∈ s.image site := Finset.mem_image.mpr ⟨p, Finset.mem_of_mem_erase h, rfl⟩
      rw [hs.2, hp] at he
      exact (Finset.mem_erase.mp he).1 rfl
    rw [if_pos ⟨site q, oneHoleCAR_move_occupation site hole s p q hs hq hp⟩, one_mul,
      if_pos ⟨hq, hnot, rfl⟩, if_pos ⟨hq, hp, rfl⟩]
    exact gauge_sign site horder hole s p q hs hq hp
  · rw [if_neg hlegal]
    by_cases hraw : q ∈ s ∧ p ∉ s.erase q ∧ t = insert p (s.erase q)
    · obtain ⟨hq, hp, rfl⟩ := hraw
      have hph : site p ≠ hole := fun h => hlegal ⟨hq, h, rfl⟩
      have hmem : site p ∈ s.image site := by simp [hs.2, hph]
      obtain ⟨k, hk, hkp⟩ := Finset.mem_image.mp hmem
      have hkq : k ≠ q := fun h => hoff (hkp.symm.trans (congrArg site h))
      have hkerase := Finset.mem_erase.mpr ⟨hkq, hk⟩
      have hbad : ¬∃ j, OneHoleCAROccupation site j (insert p (s.erase q)) := by
        rintro ⟨j, hj⟩
        have hpk := hj.1 (Finset.mem_insert_self p _) (Finset.mem_insert_of_mem hkerase) hkp.symm
        apply hp
        rw [hpk]
        exact hkerase
      rw [if_neg hbad, zero_mul, mul_zero]
    · rw [if_neg hraw, mul_zero, mul_zero]

end Coelestis.CondensedMatter
