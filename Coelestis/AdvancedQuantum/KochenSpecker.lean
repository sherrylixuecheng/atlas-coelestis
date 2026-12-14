import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# QA-12 · Kochen–Specker theorem in every dimension `d ≥ 4` (proof)

Proofs of the statements in `CoelestisStatements/AdvancedQuantum/KochenSpecker.lean`, under the
same names. Catalogue id QA-12 (propositions QA-12.1, QA-12.2).

**Proof sketch.**
* *QA-12.2 (parity).* Each of the 18 Cabello–Estebaranz–García-Alcaine vectors lies in exactly two
  of the 9 bases. If every basis contained exactly one vector of value 1, summing over the 9 bases
  would give 9, while each vector is counted twice, giving an even number. Lean checks this by
  writing out the 9 equations and calling `omega`.
* *QA-12.1.* Write `E` with an orthonormal basis `e` indexed by `Fin 4 ⊕ Fin m`, `4 + m = dim E`
  (Mathlib's `stdOrthonormalBasis`). One basis vector has value 1; swap it into position
  `Sum.inl 0`, so the last `m` basis vectors all have value 0. Place the normalized CEG vectors in
  the span of the first four basis vectors (`cegEmb`). Each CEG basis together with the last `m`
  basis vectors is an orthonormal basis of `E` (`cegFamily_orthonormal`, from the integer
  orthogonality relations checked by `decide`), so its four CEG vectors have values summing to 1.
  This is a 0/1 colouring of the CEG set, impossible by QA-12.2.
-/

namespace Coelestis.AdvancedQuantum

open Module

/-- A **Kochen–Specker value assignment** (noncontextual 0/1 hidden-variable assignment) on a
finite-dimensional real or complex inner-product space `E`: a function `v` giving each vector a value
in `{0, 1}` (here `v x ≤ 1` in `ℕ`) such that every orthonormal basis `B` of `E` (a finite set of
orthonormal vectors with `dim E` elements) contains exactly one vector of value 1:
`∑_{x ∈ B} v x = 1`. Noncontextuality is built in: the value of `x` is the same in every basis that
contains `x`. -/
def IsKSAssignment (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (v : E → ℕ) : Prop :=
  (∀ x, v x ≤ 1) ∧
    ∀ B : Finset E, Orthonormal 𝕜 ((↑) : B → E) → B.card = finrank 𝕜 E → ∑ x ∈ B, v x = 1

/-- The 18 (unnormalized) vectors of ℝ⁴ of the Cabello–Estebaranz–García-Alcaine Kochen–Specker set
(Phys. Lett. A 212 (1996) 183, doi:10.1016/0375-9601(96)00134-x), with entries `0, ±1`. -/
def cegVec : Fin 18 → Fin 4 → ℤ :=
  ![![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 1, 0, 0], ![1, -1, 0, 0], ![0, 1, 0, 0], ![1, 0, 1, 0],
    ![1, 0, -1, 0], ![1, -1, 1, -1], ![1, -1, -1, 1], ![0, 0, 1, 1], ![1, 1, 1, 1],
    ![0, 1, 0, -1], ![1, 0, 0, 1], ![1, 0, 0, -1], ![0, 1, -1, 0], ![1, 1, -1, 1],
    ![1, 1, 1, -1], ![-1, 1, 1, 1]]

/-- The 9 orthogonal bases of the CEG set, as lists of four indices into `cegVec`. Each of the
18 vectors occurs in exactly two bases. -/
def cegBasis : Fin 9 → Fin 4 → Fin 18 :=
  ![![0, 1, 2, 3], ![0, 4, 5, 6], ![7, 8, 2, 9], ![7, 10, 6, 11], ![1, 4, 12, 13],
    ![8, 10, 13, 14], ![15, 16, 3, 9], ![15, 17, 5, 11], ![16, 17, 12, 14]]

theorem cegBasis_orthogonal : ∀ b : Fin 9, ∀ i j : Fin 4, i ≠ j →
    ∑ l, cegVec (cegBasis b i) l * cegVec (cegBasis b j) l = 0 := by
  decide

theorem cegVec_normSq_ne_zero : ∀ k : Fin 18, ∑ l, cegVec k l ^ 2 ≠ 0 := by
  decide

/-- **QA-12.2 · The CEG set admits no Kochen–Specker colouring.** There is no assignment of
values `w k ∈ ℕ` to the 18 CEG vectors with exactly value-sum 1 in each of the 9 bases (in
particular no 0/1 assignment with exactly one 1 per basis). -/
theorem ceg_no_coloring (w : Fin 18 → ℕ) : ¬ ∀ b, ∑ i, w (cegBasis b i) = 1 := by
  intro hw
  have h0 := hw 0; have h1 := hw 1; have h2 := hw 2; have h3 := hw 3; have h4 := hw 4
  have h5 := hw 5; have h6 := hw 6; have h7 := hw 7; have h8 := hw 8
  simp only [Fin.sum_univ_four, cegBasis] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  simp at h0 h1 h2 h3 h4 h5 h6 h7 h8
  omega

noncomputable def cegCoeff (k : Fin 18) (l : Fin 4) : ℝ :=
  (cegVec k l : ℝ) / √(∑ l, (cegVec k l : ℝ) ^ 2)

theorem cegCoeff_inner (b : Fin 9) (i j : Fin 4) :
    ∑ l, cegCoeff (cegBasis b i) l * cegCoeff (cegBasis b j) l = if i = j then 1 else 0 := by
  simp only [cegCoeff, div_mul_div_comm, ← Finset.sum_div]
  split_ifs with hij
  · subst hij
    have hpos : (0 : ℝ) ≤ ∑ l, (cegVec (cegBasis b i) l : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hne : (∑ l, (cegVec (cegBasis b i) l : ℝ) ^ 2) ≠ 0 := by
      exact_mod_cast cegVec_normSq_ne_zero (cegBasis b i)
    rw [Real.mul_self_sqrt hpos, div_eq_one_iff_eq hne]
    simp [sq]
  · have h0 : (∑ l, (cegVec (cegBasis b i) l : ℝ) * cegVec (cegBasis b j) l) = 0 := by
      exact_mod_cast cegBasis_orthogonal b i j hij
    rw [h0, zero_div]

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

noncomputable def cegEmb (e : Fin 4 → E) (k : Fin 18) : E :=
  ∑ l, ((cegCoeff k l : ℝ) : 𝕜) • e l

theorem inner_cegEmb {e : Fin 4 → E} (he : Orthonormal 𝕜 e) (k k' : Fin 18) :
    inner 𝕜 (cegEmb (𝕜 := 𝕜) e k) (cegEmb (𝕜 := 𝕜) e k') =
      ((∑ l, cegCoeff k l * cegCoeff k' l : ℝ) : 𝕜) := by
  rw [cegEmb, cegEmb, he.inner_sum]
  simp [RCLike.ofReal_mul]

noncomputable def cegFamily {m : ℕ} (e : Fin 4 ⊕ Fin m → E) (b : Fin 9) : Fin 4 ⊕ Fin m → E :=
  Sum.elim (fun i => cegEmb (𝕜 := 𝕜) (e ∘ Sum.inl) (cegBasis b i)) (e ∘ Sum.inr)

theorem cegFamily_orthonormal {m : ℕ} {e : Fin 4 ⊕ Fin m → E} (he : Orthonormal 𝕜 e)
    (b : Fin 9) : Orthonormal 𝕜 (cegFamily (𝕜 := 𝕜) e b) := by
  classical
  have hl : Orthonormal 𝕜 (e ∘ Sum.inl) := he.comp _ Sum.inl_injective
  rw [orthonormal_iff_ite] at he ⊢
  rintro (i | k) (j | l)
  · simp only [cegFamily, Sum.elim_inl, Sum.inl.injEq]
    rw [inner_cegEmb hl, cegCoeff_inner]
    split_ifs <;> simp
  · simp [cegFamily, cegEmb, sum_inner, inner_smul_left, he]
  · simp [cegFamily, cegEmb, inner_sum, inner_smul_right, he]
  · simpa [cegFamily] using he (Sum.inr k) (Sum.inr l)

theorem IsKSAssignment.sum_eq_one {v : E → ℕ} (hv : IsKSAssignment 𝕜 v) {ι : Type*}
    [Fintype ι] {f : ι → E} (hf : Orthonormal 𝕜 f) (hcard : Fintype.card ι = finrank 𝕜 E) :
    ∑ i, v (f i) = 1 := by
  classical
  have hinj := hf.linearIndependent.injective
  have hB : Orthonormal 𝕜 ((↑) : (Finset.univ.image f) → E) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hf.1 i
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact hf.2 fun hij => hxy (by subst hij; rfl)
  have h := hv.2 _ hB (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard])
  rwa [Finset.sum_image fun i _ j _ hij => hinj hij] at h

/-- **QA-12.1 · Kochen–Specker theorem, `dim ≥ 4`.** On a real or complex inner-product space of
finite dimension at least 4 there is no Kochen–Specker value assignment. -/
theorem kochen_specker [FiniteDimensional 𝕜 E] (hdim : 4 ≤ finrank 𝕜 E) (v : E → ℕ) :
    ¬ IsKSAssignment 𝕜 v := by
  intro hv
  obtain ⟨m, hm⟩ : ∃ m, finrank 𝕜 E = 4 + m := ⟨_, (Nat.add_sub_cancel' hdim).symm⟩
  let σ : Fin 4 ⊕ Fin m ≃ Fin (finrank 𝕜 E) := finSumFinEquiv.trans (finCongr hm.symm)
  have hcard : Fintype.card (Fin 4 ⊕ Fin m) = finrank 𝕜 E := by simp [hm]
  have he₀ : Orthonormal 𝕜 ((stdOrthonormalBasis 𝕜 E) ∘ σ) :=
    (stdOrthonormalBasis 𝕜 E).orthonormal.comp _ σ.injective
  have hsum₀ := hv.sum_eq_one he₀ hcard
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum₀ ▸ one_ne_zero)
  let τ := Equiv.swap (Sum.inl 0 : Fin 4 ⊕ Fin m) a
  have he : Orthonormal 𝕜 ((stdOrthonormalBasis 𝕜 E) ∘ σ ∘ τ) := he₀.comp _ τ.injective
  set e := (stdOrthonormalBasis 𝕜 E) ∘ σ ∘ τ with he_def
  have hsum := hv.sum_eq_one he hcard
  rw [Fintype.sum_sum_type] at hsum
  have h0 : v (e (Sum.inl 0)) ≠ 0 := by simpa [e, τ] using ha
  have hrest : ∑ k, v (e (Sum.inr k)) = 0 := by
    have : 1 ≤ ∑ i : Fin 4, v (e (Sum.inl i)) :=
      le_trans (Nat.one_le_iff_ne_zero.2 h0)
        (Finset.single_le_sum (f := fun i => v (e (Sum.inl i))) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ 0))
    omega
  apply ceg_no_coloring (fun k => v (cegEmb (𝕜 := 𝕜) (e ∘ Sum.inl) k))
  intro b
  have h := hv.sum_eq_one (cegFamily_orthonormal he b) hcard
  rw [Fintype.sum_sum_type] at h
  simpa [cegFamily, hrest] using h

end Coelestis.AdvancedQuantum
