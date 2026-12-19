import QM.ManyBody.RDM
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.NormNum

/-!
# MB-28 · Removing an empty natural orbital

A zero diagonal 1-RDM entry at the last mode implies that all
occupation configurations containing the mode have zero amplitude.
Discarding that mode preserves the norm, particle-number sector and
the full 1-RDM block on the retained orbitals. Consequently a
pure-state representable occupation vector on the rank-deficient
boundary reduces to one fewer mode without changing any nonzero
occupations. This does not classify the interior constraints.
-/
namespace Coelestis.ManyBody

open Matrix QM.ManyBody Finset

/-- Restriction to configurations that omit the last mode. -/
def omitEmptyLast {d : ℕ} (Ψ : Fock (d + 1)) : Fock d :=
  WithLp.toLp 2 (fun s : Finset (Fin d) ↦ Ψ (s.map Fin.castSuccEmb))

/-- Zero occupation removes every configuration containing that orbital. -/
theorem empty_last_amplitude {d : ℕ} {Ψ : Fock (d + 1)}
    (h : (rdm1 Ψ (Fin.last d) (Fin.last d)).re = 0)
    {s : Finset (Fin (d + 1))} (hs : Fin.last d ∈ s) : Ψ s = 0 := by
  rw [rdm1_diag_re] at h
  have hb := Finset.single_le_sum (f := fun t : Finset (Fin (d + 1)) ↦
    if Fin.last d ∈ t then ‖Ψ t‖ ^ 2 else 0)
    (fun t _ ↦ by split_ifs <;> positivity) (Finset.mem_univ s)
  rw [ite_eq_left hs, h] at hb
  have hz : ‖Ψ s‖ = 0 := by nlinarith [norm_nonneg (Ψ s)]
  exact norm_eq_zero.mp hz

/-- The last zero-occupation mode can be discarded preserving the remaining
one-body density and the particle-number sector. -/
theorem empty_last_reduction {d N : ℕ} {Ψ : Fock (d + 1)}
    (hN : IsNState N Ψ) (h : (rdm1 Ψ (Fin.last d) (Fin.last d)).re = 0) :
    IsNState N (omitEmptyLast Ψ) ∧
      rdm1 (omitEmptyLast Ψ) = (rdm1 Ψ).submatrix Fin.castSucc Fin.castSucc := by
  classical
  let e : Fin d ↪ Fin (d + 1) := Fin.castSuccEmb
  let f : Finset (Fin d) → Finset (Fin (d + 1)) := fun s ↦ s.map e
  have hf : Function.Injective f := Finset.map_injective e
  have hNo (s : Finset (Fin d)) : Fin.last d ∉ f s := by
    simp [f, e, Finset.mem_map, Fin.castSucc_ne_last]
  have hRange (s : Finset (Fin (d + 1))) (hs : Fin.last d ∉ s) : ∃ t, f t = s := by
    refine ⟨s.preimage e e.injective.injOn, ?_⟩
    ext a
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · simp [hNo, hs]
    · change e i ∈ (s.preimage e e.injective.injOn).map e ↔ e i ∈ s
      simp
  have hSum {R : Type} [AddCommMonoid R] (g : Finset (Fin (d + 1)) → R)
      (hg : ∀ s, Fin.last d ∈ s → g s = 0) : (∑ s, g s) = ∑ t, g (f t) := by
    rw [← Finset.sum_image (fun x _ y _ hxy ↦ hf hxy)]
    symm
    apply sum_subset (subset_univ _)
    intro s _ hs
    apply hg
    by_contra hn
    obtain ⟨t, rfl⟩ := hRange s hn
    exact hs (mem_image_of_mem _ (mem_univ t))
  have hMapOcc (i : Fin d) (t : Finset (Fin d)) : e i ∈ f t ↔ i ∈ t := by simp [f]
  have hSign (i : Fin d) (t : Finset (Fin d)) :
      jwSign (e i) (f t) = jwSign i t := by
    unfold jwSign below
    congr 1
    have hm : (f t).filter (· < e i) = (t.filter (· < i)).map e := by
      ext a
      simp only [mem_filter, mem_map, f]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hji⟩
        exact ⟨j, ⟨hj, hji⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hji⟩, rfl⟩
        exact ⟨⟨j, hj, rfl⟩, hji⟩
    rw [hm, Finset.card_map]
  have hCut (t : Finset (Fin d)) : omitEmptyLast Ψ t = Ψ (f t) := rfl
  have hAnn (i : Fin d) (t : Finset (Fin d)) :
      annOp i (omitEmptyLast Ψ) t = annOp (e i) Ψ (f t) := by
    change (ann i *ᵥ (omitEmptyLast Ψ).ofLp) t = (ann (e i) *ᵥ Ψ.ofLp) (f t)
    simp only [ann_mulVec, hMapOcc, hSign]
    split_ifs
    · rfl
    · change jwSign i t * omitEmptyLast Ψ (insert i t) =
        jwSign i t * Ψ (insert (e i) (f t))
      rw [hCut]
      simp [f, map_insert]
  have hAnnZero (i : Fin d) (s : Finset (Fin (d + 1))) (hs : Fin.last d ∈ s) :
      annOp (e i) Ψ s = 0 := by
    change (ann (e i) *ᵥ Ψ.ofLp) s = 0
    rw [ann_mulVec]
    split_ifs with hi
    · rfl
    · rw [show Ψ.ofLp (insert (e i) s) = Ψ (insert (e i) s) from rfl,
        empty_last_amplitude h (mem_insert_of_mem hs), mul_zero]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hSq : ‖Ψ‖ ^ 2 = ‖omitEmptyLast Ψ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact hSum (fun s ↦ ‖Ψ s‖ ^ 2) (fun s hs ↦ by simp [empty_last_amplitude h hs])
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa [hN.1] using hSq.symm)
  · ext t
    have ht := congrArg (fun v : Fock (d + 1) ↦ v (f t)) hN.2
    simp only [numTotOp, ofLp_toEuclideanCLM, numTot_mulVec, PiLp.smul_apply, smul_eq_mul,
      f, Finset.card_map] at ht ⊢
    exact ht
  · ext i j
    change rdm1 (omitEmptyLast Ψ) i j = rdm1 Ψ (e i) (e j)
    unfold rdm1
    rw [inner_creOp, inner_creOp]
    simp only [PiLp.inner_apply, hAnn]
    symm
    exact hSum (fun s ↦ inner ℂ (annOp (e i) Ψ s) (annOp (e j) Ψ s))
      (fun s hs ↦ by simp [hAnnZero i s hs])

end Coelestis.ManyBody
