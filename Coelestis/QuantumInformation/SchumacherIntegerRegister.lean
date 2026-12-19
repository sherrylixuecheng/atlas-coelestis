import Coelestis.QuantumInformation.SchumacherCodingTheorem

/-!
# QI-29 · Compression using whole qubits

A finite register is embedded into a register of bit strings. The encoder
lands in the embedded subspace. The decoder handles the unused states by a
trace-preserving replacement operation, with zero contribution to the
end-to-end fidelity. A strict rate slack absorbs the integer rounding.
-/

set_option autoImplicit false
open Filter Matrix Topology
open scoped Matrix
namespace Coelestis.QuantumInformation

variable {I J A B K η : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  [Fintype K] [Fintype η] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq η]

private def SchumacherCode.transmissionRelabel
    (C : SchumacherCode I J A B) (e : K ≃ J) : SchumacherCode I K A B where
  encode a := (C.encode a).submatrix e id
  decode b := (C.decode b).submatrix id e
  encode_complete := by
    simp only [Matrix.conjTranspose_submatrix]
    simp_rw [Matrix.submatrix_mul_equiv _ _ id e id, Matrix.submatrix_id_id]
    exact C.encode_complete
  decode_complete := by
    have hm (b : B) : ((C.decode b)ᴴ).submatrix e id * (C.decode b).submatrix id e =
        ((C.decode b)ᴴ * C.decode b).submatrix e e :=
      Matrix.submatrix_mul_equiv _ _ e (Equiv.refl I) e
    simp only [Matrix.conjTranspose_submatrix, hm]
    have h := congrArg (fun M : Matrix J J ℂ => M.submatrix e e) C.decode_complete
    ext i j
    simpa [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrArg (fun M : Matrix K K ℂ => M i j) h

private theorem schumacher_transmission_relabel_fidelity
    (C : SchumacherCode I J A B) (e : K ≃ J) (ρ : Matrix I I ℂ) :
    (C.transmissionRelabel e).fidelity ρ = C.fidelity ρ := by
  unfold SchumacherCode.fidelity
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change ‖Matrix.trace (ρ * ((C.decode b).submatrix id e * (C.encode a).submatrix e id))‖ ^ 2 = _
  rw [Matrix.submatrix_mul_equiv _ _ id e id, Matrix.submatrix_id_id]

private def padDecoder (j₀ : J) : Unit ⊕ η → Matrix J (J ⊕ η) ℂ :=
  Sum.elim (fun _ => schumacherKeep) (schumacherDrop j₀)

private theorem padDecoder_complete (j₀ : J) :
    ∑ l : Unit ⊕ η, (padDecoder j₀ l)ᴴ * padDecoder j₀ l = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [padDecoder, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
  exact (schumacher_kraus_complete (η := η) j₀).1

private noncomputable def SchumacherCode.padTransmission
    (C : SchumacherCode I J A B) (j₀ : J) :
    SchumacherCode I (J ⊕ η) A ((Unit ⊕ η) × B) where
  encode a := (schumacherKeep (κ := J) (η := η))ᴴ * C.encode a
  decode lb := C.decode lb.2 * padDecoder j₀ lb.1
  encode_complete := by
    let K : Matrix J (J ⊕ η) ℂ := schumacherKeep
    have hkeep : K * Kᴴ = 1 := (schumacher_kraus_complete (η := η) j₀).2
    change (∑ a, (Kᴴ * C.encode a)ᴴ * (Kᴴ * C.encode a)) = 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp_rw [Matrix.mul_assoc, ← Matrix.mul_assoc K Kᴴ, hkeep, Matrix.one_mul]
    exact C.encode_complete
  decode_complete := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_mul]
    have hregroup (l : Unit ⊕ η) (b : B) :
        (padDecoder j₀ l)ᴴ * (C.decode b)ᴴ * (C.decode b * padDecoder j₀ l) =
          (padDecoder j₀ l)ᴴ * ((C.decode b)ᴴ * C.decode b) * padDecoder j₀ l := by
      simp only [Matrix.mul_assoc]
    simp_rw [hregroup, ← Matrix.sum_mul, ← Matrix.mul_sum, C.decode_complete, Matrix.mul_one]
    exact padDecoder_complete j₀

private theorem schumacher_pad_fidelity (C : SchumacherCode I J A B) (j₀ : J)
    (ρ : Matrix I I ℂ) :
    (C.padTransmission (η := η) j₀).fidelity ρ = C.fidelity ρ := by
  have hdrop (l : η) : schumacherDrop j₀ l * (schumacherKeep (κ := J) (η := η))ᴴ = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_sum_type]
    simp [schumacherDrop, schumacherKeep, Matrix.conjTranspose_apply]
  have hkeep := (schumacher_kraus_complete (η := η) j₀).2
  unfold SchumacherCode.fidelity
  refine Finset.sum_congr rfl fun a _ => ?_
  let K : Matrix J (J ⊕ η) ℂ := schumacherKeep
  change K * Kᴴ = 1 at hkeep
  change ∀ l : η, schumacherDrop j₀ l * Kᴴ = 0 at hdrop
  have he (l : Unit ⊕ η) (b : B) :
      (C.padTransmission (η := η) j₀).decode (l, b) * (C.padTransmission (η := η) j₀).encode a =
        C.decode b * ((padDecoder j₀ l * Kᴴ) * C.encode a) := by
    change C.decode b * padDecoder j₀ l * (Kᴴ * C.encode a) = _
    simp only [Matrix.mul_assoc]
  have hleft : padDecoder (η := η) j₀ (Sum.inl ()) * Kᴴ = 1 := hkeep
  have hright (l : η) : padDecoder j₀ (Sum.inr l) * Kᴴ = 0 := hdrop l
  simp_rw [he]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [hleft, hright, Matrix.one_mul,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero]

private theorem schumacher_embed_qubits_with_padding
    (C : SchumacherCode I J A B) (j₀ : J) (q m : ℕ)
    (hq : Fintype.card J + m = 2 ^ q) :
    ∃ D : SchumacherCode I (Fin q → Bool) A ((Unit ⊕ Fin m) × B),
      ∀ ρ, D.fidelity ρ = C.fidelity ρ := by
  have he : Fintype.card (Fin q → Bool) = Fintype.card (J ⊕ Fin m) := by
    simpa only [Fintype.card_pi_const, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin]
      using hq.symm
  let e := Fintype.equivOfCardEq he
  exact ⟨(C.padTransmission (η := Fin m) j₀).transmissionRelabel e, fun ρ =>
    (schumacher_transmission_relabel_fidelity _ e ρ).trans (schumacher_pad_fidelity C j₀ ρ)⟩

/-- Embed a compressed register into q actual qubits while preserving
entanglement fidelity for every input density matrix. -/
theorem schumacher_embed_qubits (C : SchumacherCode I J A B) (j₀ : J) (q : ℕ)
    (hq : Fintype.card J ≤ 2 ^ q) :
    ∃ D : SchumacherCode I (Fin q → Bool) A ((Unit ⊕ Fin (2 ^ q - Fintype.card J)) × B),
      ∀ ρ, D.fidelity ρ = C.fidelity ρ :=
  schumacher_embed_qubits_with_padding C j₀ q _ (by omega)

private theorem schumacher_compressed_nonempty [Nonempty I] (C : SchumacherCode I J A B) :
    Nonempty J := by
  by_contra hn
  letI : IsEmpty J := not_nonempty_iff.mp hn
  let i : I := Classical.choice inferInstance
  have h := congrArg (fun M : Matrix I I ℂ => M i i) C.encode_complete
  simpa [Matrix.sum_apply, Matrix.mul_apply] using h

/-- At every rate strictly above spectral entropy there is a sequence of
integer-qubit codes with fidelity tending to one, with q ≤ n R eventually. -/
theorem schumacher_integer_qubit_achievable {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (U : ∀ n : ℕ, Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hV : ∀ n, U n * (U n)ᴴ = 1)
    (R : ℝ) (hr : schumacherEntropyBits p < R) :
    ∃ (q : ℕ → ℕ) (s : ∀ n : ℕ, Finset (Fin n → ι)),
      ∃ C : ∀ n, SchumacherCode (Fin n → ι) (Fin (q n) → Bool)
          (Unit ⊕ ↥((s n)ᶜ : Finset (Fin n → ι)))
          ((Unit ⊕ Fin (2 ^ q n - (s n).card)) × Unit),
        (∀ᶠ n : ℕ in atTop, (q n : ℝ) ≤ (n : ℝ) * R) ∧
        Tendsto (fun n => (C n).fidelity (schumacherBlockState p (U n))) atTop (𝓝 1) := by
  classical
  obtain ⟨R', hR', hlt⟩ := exists_between hr
  obtain ⟨s, C, hsize, hlim⟩ := schumacher_coding_achievable_limit p hp U hU hV R' hR'
  let q (n : ℕ) := ⌈Real.logb 2 ((s n).card : ℝ)⌉₊
  obtain ⟨i₀, _⟩ := p.support_nonempty
  letI : Nonempty ι := ⟨i₀⟩
  have hne (n : ℕ) : Nonempty (↥(s n)) := schumacher_compressed_nonempty (C n)
  have hn (n : ℕ) : 0 < ((s n).card : ℝ) := by
    haveI := hne n
    exact_mod_cast (show 0 < (s n).card by simpa using Fintype.card_pos (α := ↥(s n)))
  have hfit (n : ℕ) : Fintype.card ↥(s n) ≤ 2 ^ q n := by
    rw [Fintype.card_coe]
    have h := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (hn n)).mp
      (Nat.le_ceil (Real.logb 2 ((s n).card : ℝ)))
    rw [Real.rpow_natCast] at h
    dsimp only [q]
    exact_mod_cast h
  have hpadded (n : ℕ) :
      ∃ D : SchumacherCode (Fin n → ι) (Fin (q n) → Bool)
          (Unit ⊕ ↥((s n)ᶜ : Finset (Fin n → ι)))
          ((Unit ⊕ Fin (2 ^ q n - (s n).card)) × Unit),
        ∀ ρ, D.fidelity ρ = (C n).fidelity ρ := by
    apply schumacher_embed_qubits_with_padding (C n) (Classical.choice (hne n))
    rw [Fintype.card_coe]
    have h := hfit n
    rw [Fintype.card_coe] at h
    omega
  choose D hD using hpadded
  refine ⟨q, s, D, ?_, ?_⟩
  · have hδ : 0 < R - R' := sub_pos.mpr hlt
    have hev : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) * (R - R') := by
      have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      exact (ht.atTop_mul_const hδ).eventually (eventually_gt_atTop 1)
    filter_upwards [hsize, hev] with n hs hd
    have hlog : Real.logb 2 ((s n).card : ℝ) ≤ (n : ℝ) * R' :=
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (hn n)).mpr hs
    have hfloor := Nat.lt_floor_add_one ((n : ℝ) * R)
    have hq : q n ≤ ⌊(n : ℝ) * R⌋₊ := Nat.ceil_le.mpr (by nlinarith)
    have hR : 0 ≤ (n : ℝ) * R := by
      have hlog0 : 0 ≤ Real.logb 2 ((s n).card : ℝ) := by
        apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hn n : 0 < (s n).card))
      nlinarith
    exact (by exact_mod_cast hq : (q n : ℝ) ≤ (⌊(n : ℝ) * R⌋₊ : ℕ)).trans
      (Nat.floor_le hR)
  · simpa only [hD] using hlim

/-- A sequence with a strict deficit in whole qubits per source symbol
obeys the same strong converse. -/
theorem schumacher_integer_qubit_converse {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (U : ∀ n : ℕ, Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hV : ∀ n, U n * (U n)ᴴ = 1)
    (R : ℝ) (hr : R < schumacherEntropyBits p)
    (q : ℕ → ℕ) {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (C : ∀ n, SchumacherCode (Fin n → ι) (Fin (q n) → Bool) (A n) (B n))
    (hsize : ∀ᶠ n : ℕ in atTop, (q n : ℝ) ≤ (n : ℝ) * R) :
    Tendsto (fun n => (C n).fidelity (schumacherBlockState p (U n))) atTop (𝓝 0) := by
  apply schumacher_coding_strong_converse p hp U hU hV R hr C
  filter_upwards [hsize] with n hn
  rw [Fintype.card_pi_const, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hn


private def SchumacherCode.reverse (C : SchumacherCode I J A B) : SchumacherCode J I B A :=
  ⟨C.decode, C.encode, C.decode_complete, C.encode_complete⟩

/-- Embed a block density matrix on its supported coordinates and put zero
on the orthogonal complement. -/
noncomputable def schumacherZeroExtend (ρ : Matrix I I ℂ) : Matrix (I ⊕ η) (I ⊕ η) ℂ :=
  (schumacherKeep (κ := I) (η := η))ᴴ * ρ * (schumacherKeep (κ := I) (η := η))

private theorem schumacher_zero_trace (ρ : Matrix I I ℂ)
    (M : Matrix (I ⊕ η) (I ⊕ η) ℂ) :
    Matrix.trace (schumacherZeroExtend ρ * M) =
      Matrix.trace (ρ * ((schumacherKeep (κ := I) (η := η)) * M *
        Matrix.conjTranspose (schumacherKeep (κ := I) (η := η)))) := by
  let K : Matrix I (I ⊕ η) ℂ := schumacherKeep
  change Matrix.trace (Kᴴ * ρ * K * M) = Matrix.trace (ρ * (K * M * Kᴴ))
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Kᴴ, Matrix.mul_assoc, Matrix.mul_assoc]

private theorem schumacher_drop_keep_zero (i₀ : I) (l : η) :
    schumacherDrop i₀ l * (schumacherKeep (κ := I) (η := η))ᴴ = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_sum_type]
  simp [schumacherDrop, schumacherKeep, Matrix.conjTranspose_apply]

/-- With zero weight on the extra input coordinates, a code on the source
support extends to the full source space without any fidelity change. -/
theorem schumacher_extend_zero_source (C : SchumacherCode I J A B) (i₀ : I) :
    ∃ D : SchumacherCode (I ⊕ η) J ((Unit ⊕ η) × A) B,
      ∀ ρ, D.fidelity (schumacherZeroExtend ρ) = C.fidelity ρ := by
  let D := ((C.reverse).padTransmission (η := η) i₀).reverse
  refine ⟨D, fun ρ => ?_⟩
  let K : Matrix I (I ⊕ η) ℂ := schumacherKeep
  have hkeep : K * Kᴴ = 1 := (schumacher_kraus_complete (η := η) i₀).2
  have hdrop (l : η) : schumacherDrop i₀ l * Kᴴ = 0 := schumacher_drop_keep_zero i₀ l
  unfold SchumacherCode.fidelity
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have he (l : Unit ⊕ η) (a : A) (b : B) :
      Matrix.trace (schumacherZeroExtend ρ * (D.decode b * D.encode (l, a))) =
        Matrix.trace (ρ * (C.decode b * C.encode a * (padDecoder i₀ l * Kᴴ))) := by
    rw [schumacher_zero_trace]
    change Matrix.trace (ρ * (K *
      ((Kᴴ * C.decode b) * (C.encode a * padDecoder i₀ l)) * Kᴴ)) = _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc K Kᴴ, hkeep, Matrix.one_mul]
  have hleft : padDecoder (η := η) i₀ (Sum.inl ()) * Kᴴ = 1 := hkeep
  have hright (l : η) : padDecoder i₀ (Sum.inr l) * Kᴴ = 0 := hdrop l
  simp only [he, hleft, hright, Matrix.mul_one,
    Matrix.mul_zero, Matrix.trace_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, Fintype.sum_unique, add_zero]

private noncomputable def SchumacherCode.restrictSource
    (C : SchumacherCode (I ⊕ η) J A B) (i₀ : I) :
    SchumacherCode I J A (B × (Unit ⊕ η)) where
  encode a := C.encode a * (schumacherKeep (κ := I) (η := η))ᴴ
  decode bl := padDecoder i₀ bl.2 * C.decode bl.1
  encode_complete := by
    let K : Matrix I (I ⊕ η) ℂ := schumacherKeep
    change (∑ a, (C.encode a * Kᴴ)ᴴ * (C.encode a * Kᴴ)) = 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hr (a : A) :
        K * (C.encode a)ᴴ * (C.encode a * Kᴴ) =
          K * ((C.encode a)ᴴ * C.encode a) * Kᴴ := by
      simp only [Matrix.mul_assoc]
    simp_rw [hr, ← Matrix.sum_mul, ← Matrix.mul_sum, C.encode_complete, Matrix.mul_one]
    exact (schumacher_kraus_complete (η := η) i₀).2
  decode_complete := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_mul]
    have hr (b : B) (l : Unit ⊕ η) :
        (C.decode b)ᴴ * (padDecoder i₀ l)ᴴ * (padDecoder i₀ l * C.decode b) =
          (C.decode b)ᴴ * ((padDecoder i₀ l)ᴴ * padDecoder i₀ l) * C.decode b := by
      simp only [Matrix.mul_assoc]
    simpa only [hr, ← Matrix.sum_mul, ← Matrix.mul_sum, padDecoder_complete,
      Matrix.mul_one] using C.decode_complete

/-- Restricting any code to the positive support before encoding and adding a
replacement branch after decoding can only increase its fidelity. Thus the
strong converse on the positive support also bounds arbitrary full-space
codes on a zero-extended state. -/
theorem schumacher_restrict_zero_source (C : SchumacherCode (I ⊕ η) J A B) (i₀ : I) :
    ∃ D : SchumacherCode I J A (B × (Unit ⊕ η)),
      ∀ ρ, C.fidelity (schumacherZeroExtend ρ) ≤ D.fidelity ρ := by
  let D := C.restrictSource i₀
  refine ⟨D, fun ρ => ?_⟩
  unfold SchumacherCode.fidelity
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [schumacher_zero_trace]
  let K : Matrix I (I ⊕ η) ℂ := schumacherKeep
  have he : (K * (C.decode b * C.encode a) * Kᴴ) =
      D.decode (b, Sum.inl ()) * D.encode a := by
    change _ = (K * C.decode b) * (C.encode a * Kᴴ)
    simp only [Matrix.mul_assoc]
  rw [he]
  exact Finset.single_le_sum
    (f := fun l => ‖Matrix.trace (ρ * (D.decode (b, l) * D.encode a))‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (Sum.inl ()))


/-- The normalized spectral distribution on the support retains exactly
the original positive masses. -/
noncomputable def schumacherSupportPMF {ι : Type*} (p : PMF ι) : PMF p.support :=
  ⟨fun i => p i, by
    apply CompleteLattice.summable.hasSum_iff.mpr
    exact (tsum_subtype_eq_of_support_subset (show Function.support p ⊆ p.support from le_rfl)).trans
      p.tsum_coe⟩

theorem schumacher_support_strictly_positive {ι : Type*} (p : PMF ι) (i : p.support) :
    0 < (schumacherSupportPMF p i).toReal :=
  ENNReal.toReal_pos ((p.mem_support_iff i.val).mp i.property) (p.apply_ne_top i.val)

/-- Deleting the zero modes does not change the entropy threshold. -/
theorem schumacher_support_entropy {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : PMF ι) [Fintype p.support] :
    schumacherEntropyBits (schumacherSupportPMF p) = schumacherEntropyBits p := by
  unfold schumacherEntropyBits iidSpectralEntropy
  congr 1
  let f (i : ι) := (p i).toReal * iidSpectralInfo p i
  change (∑ i : p.support, f i.val) = ∑ i, f i
  have hsupport : Function.support f ⊆ p.support := by
    intro i hi
    apply (p.mem_support_iff i).mpr
    intro hz
    exact hi (by simp [f, hz])
  simpa only [tsum_fintype] using tsum_subtype_eq_of_support_subset hsupport

private theorem schumacher_zero_extend_diagonal (w : I → ℂ) :
    schumacherZeroExtend (η := η) (Matrix.diagonal w) =
      Matrix.diagonal (Sum.elim w (fun _ : η => 0)) := by
  ext i j
  rw [schumacherZeroExtend, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  cases i with
  | inr i => cases j <;> simp [schumacherKeep, Matrix.diagonal_apply]
  | inl i =>
    cases j with
    | inr j => simp [schumacherKeep, Matrix.diagonal_apply]
    | inl j =>
      by_cases h : i = j
      · subst j
        simp [schumacherKeep, Matrix.diagonal_apply, eq_comm]
      · apply Eq.trans _ (show (0 : ℂ) = Matrix.diagonal
          (Sum.elim w (fun _ : η => 0)) (Sum.inl i) (Sum.inl j) by
            simp [Matrix.diagonal_apply, h])
        apply Finset.sum_eq_zero
        intro x _
        by_cases hx : x = i
        · subst x
          simp [schumacherKeep, Ne.symm h]
        · simp [schumacherKeep, Ne.symm hx]

/-- Products of supported eigenvectors index precisely the supported
block eigenvectors. The other block coordinates carry zero weight. -/
noncomputable def schumacherSupportWords {ι : Type*} (p : PMF ι) (n : ℕ) :
    ((Fin n → p.support) ⊕ {x : Fin n → ι // ¬ ∀ j, x j ∈ p.support}) ≃ (Fin n → ι) := by
  classical
  exact (Equiv.sumCongr (Equiv.subtypePiEquivPi).symm (Equiv.refl _)).trans
    (Equiv.sumCompl fun x : Fin n → ι => ∀ j, x j ∈ p.support)

/-- Relabeling the full product source by supported words and discarded
words identifies it with the zero-extension of the supported source. -/
theorem schumacher_full_block_eq_zero_extend {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF ι) [Fintype p.support] [DecidableEq p.support] (n : ℕ)
    [Fintype {x : Fin n → ι // ¬ ∀ j, x j ∈ p.support}]
    [DecidableEq {x : Fin n → ι // ¬ ∀ j, x j ∈ p.support}] :
    (schumacherBlockState p (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ)).submatrix
      (schumacherSupportWords p n) (schumacherSupportWords p n) =
    schumacherZeroExtend (η := {x : Fin n → ι // ¬ ∀ j, x j ∈ p.support})
      (schumacherBlockState (schumacherSupportPMF p)
        (1 : Matrix (Fin n → p.support) (Fin n → p.support) ℂ)) := by
  classical
  simp only [schumacherBlockState, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [schumacher_zero_extend_diagonal, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext x
  cases x with
  | inl x => rfl
  | inr x =>
    obtain ⟨j, hj⟩ := not_forall.mp x.property
    change ((∏ j, (p (x.val j)).toReal : ℝ) : ℂ) = 0
    have hz : p (x.val j) = 0 := (p.apply_eq_zero_iff _).mpr hj
    have hprod : ∏ j, (p (x.val j)).toReal = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hz])
    simp [hprod]


/-- In the full split eigenbasis with any zero-weight sectors, whole-qubit
codes achieve the entropy rate of the supported distribution. -/
theorem schumacher_zero_extended_qubit_achievable {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι] {η : ℕ → Type*}
    [∀ n, Fintype (η n)] [∀ n, DecidableEq (η n)]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (R : ℝ) (hr : schumacherEntropyBits p < R) :
    ∃ (q : ℕ → ℕ) (s : ∀ n : ℕ, Finset (Fin n → ι)),
      ∃ C : ∀ n, SchumacherCode ((Fin n → ι) ⊕ η n) (Fin (q n) → Bool)
          ((Unit ⊕ η n) × (Unit ⊕ ↥((s n)ᶜ : Finset (Fin n → ι))))
          ((Unit ⊕ Fin (2 ^ q n - (s n).card)) × Unit),
        (∀ᶠ n : ℕ in atTop, (q n : ℝ) ≤ (n : ℝ) * R) ∧
        Tendsto (fun n => (C n).fidelity (schumacherZeroExtend
          (schumacherBlockState p (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ)))) atTop (𝓝 1) := by
  classical
  obtain ⟨q, s, C, hsize, hlim⟩ := schumacher_integer_qubit_achievable p hp
    (fun _ => 1) (fun _ => by simp) (fun _ => by simp) R hr
  obtain ⟨i, hi⟩ := p.support_nonempty
  have he (n : ℕ) := schumacher_extend_zero_source (η := η n) (C n) (fun _ => i)
  choose D hh using he
  refine ⟨q, s, D, hsize, ?_⟩
  simpa only [hh] using hlim

/-- Arbitrary codes on the full split eigenbasis obey the strong converse
below the entropy of the positive support even in the presence of zero
eigenvalues. -/
theorem schumacher_zero_extended_qubit_converse {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι] {η : ℕ → Type*}
    [∀ n, Fintype (η n)] [∀ n, DecidableEq (η n)]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal) (R : ℝ) (hr : R < schumacherEntropyBits p)
    (q : ℕ → ℕ) {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (C : ∀ n, SchumacherCode ((Fin n → ι) ⊕ η n) (Fin (q n) → Bool) (A n) (B n))
    (hsize : ∀ᶠ n : ℕ in atTop, (q n : ℝ) ≤ (n : ℝ) * R) :
    Tendsto (fun n => (C n).fidelity (schumacherZeroExtend
      (schumacherBlockState p (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ)))) atTop (𝓝 0) := by
  classical
  obtain ⟨i, hi⟩ := p.support_nonempty
  have he (n : ℕ) := schumacher_restrict_zero_source (C n) (fun _ => i)
  choose D hh using he
  have hlim := schumacher_integer_qubit_converse p hp
    (fun _ => 1) (fun _ => by simp) (fun _ => by simp) R hr q D hsize
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => hh n _)
  unfold SchumacherCode.fidelity
  positivity

end Coelestis.QuantumInformation
