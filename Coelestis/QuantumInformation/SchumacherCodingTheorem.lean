import Coelestis.QuantumInformation.SchumacherAchievableRate

/-!
# QI-29 · Schumacher coding and strong converse in qubit units

A finite memoryless source is represented on its positive spectral support,
with product eigenvalues. A unitary can express each block in another
orthonormal basis. Above the entropy, the retained spectral code is a
trace-preserving encoder and decoder and attains any fidelity target below
one in all sufficiently long blocks. Below entropy every sequence of finite
Kraus codes under the same dimension constraint has entanglement fidelity
tending to zero. Rate is the logarithm base two of the transmitted dimension
per source symbol.
-/

set_option autoImplicit false
open Filter Matrix Topology
open scoped Matrix
namespace Coelestis.QuantumInformation

/-- An encoder and decoder with a common finite transmitted alphabet. -/
structure SchumacherCode (I J A B : Type*) [Fintype I] [Fintype J]
    [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J] where
  encode : A → Matrix J I ℂ
  decode : B → Matrix I J ℂ
  encode_complete : ∑ a, (encode a)ᴴ * encode a = 1
  decode_complete : ∑ b, (decode b)ᴴ * decode b = 1

variable {I J A B : Type*} [Fintype I] [Fintype J]
  [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J]

/-- The trace formula for the entanglement fidelity of the decoded channel. -/
noncomputable def SchumacherCode.fidelity (C : SchumacherCode I J A B) (ρ : Matrix I I ℂ) :
    ℝ :=
  ∑ a, ∑ b, ‖Matrix.trace (ρ * (C.decode b * C.encode a))‖ ^ 2

/-- Put a code given in eigenbasis coordinates into the physical basis.
The columns of U express the eigenvectors in the physical basis. -/
noncomputable def SchumacherCode.changeBasis (C : SchumacherCode I J A B) (U : Matrix I I ℂ)
    (hU : Uᴴ * U = 1) (hV : U * Uᴴ = 1) : SchumacherCode I J A B where
  encode a := C.encode a * Uᴴ
  decode b := U * C.decode b
  encode_complete := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp_rw [show ∀ a, U * (C.encode a)ᴴ * (C.encode a * Uᴴ) =
      U * ((C.encode a)ᴴ * C.encode a) * Uᴴ from fun a => by simp [Matrix.mul_assoc]]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, C.encode_complete, Matrix.mul_one, hV]
  decode_complete := by
    simp only [Matrix.conjTranspose_mul]
    simp_rw [show ∀ b, (C.decode b)ᴴ * Uᴴ * (U * C.decode b) =
      (C.decode b)ᴴ * ((Uᴴ * U) * C.decode b) from fun b => by simp [Matrix.mul_assoc]]
    simpa [hU] using C.decode_complete

theorem schumacher_fidelity_change_basis (C : SchumacherCode I J A B)
    (ρ U : Matrix I I ℂ) (hU : Uᴴ * U = 1) (hV : U * Uᴴ = 1) :
    (C.changeBasis U hU hV).fidelity (U * ρ * Uᴴ) = C.fidelity ρ := by
  unfold SchumacherCode.fidelity
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change ‖Matrix.trace ((U * ρ * Uᴴ) * ((U * C.decode b) * (C.encode a * Uᴴ)))‖ ^ 2 = _
  have heq : (U * ρ * Uᴴ) * ((U * C.decode b) * (C.encode a * Uᴴ)) =
      U * (ρ * ((Uᴴ * U) * (C.decode b * C.encode a))) * Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [heq, hU, Matrix.one_mul, Matrix.trace_mul_comm _ Uᴴ, ← Matrix.mul_assoc,
    hU, Matrix.one_mul]

private def SchumacherCode.relabel {I' : Type*} [Fintype I'] [DecidableEq I']
    (C : SchumacherCode I J A B) (e : I' ≃ I) : SchumacherCode I' J A B where
  encode a := (C.encode a).submatrix id e
  decode b := (C.decode b).submatrix e id
  encode_complete := by
    simp only [Matrix.conjTranspose_submatrix]
    simp_rw [show ∀ a, ((C.encode a)ᴴ).submatrix e id * (C.encode a).submatrix id e =
      ((C.encode a)ᴴ * C.encode a).submatrix e e from fun a =>
        Matrix.submatrix_mul_equiv _ _ e (Equiv.refl J) e]
    have h := congrArg (fun M : Matrix I I ℂ => M.submatrix e e) C.encode_complete
    ext i j
    simpa [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrArg (fun M : Matrix I' I' ℂ => M i j) h
  decode_complete := by
    simp only [Matrix.conjTranspose_submatrix]
    simp_rw [Matrix.submatrix_mul_equiv _ _ id e id, Matrix.submatrix_id_id]
    exact C.decode_complete

private theorem schumacher_fidelity_relabel {I' : Type*} [Fintype I'] [DecidableEq I']
    (C : SchumacherCode I J A B) (e : I' ≃ I) (ρ : Matrix I I ℂ) :
    (C.relabel e).fidelity (ρ.submatrix e e) = C.fidelity ρ := by
  unfold SchumacherCode.fidelity
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change ‖Matrix.trace (ρ.submatrix e e *
    ((C.decode b).submatrix e id * (C.encode a).submatrix id e))‖ ^ 2 = _
  have hmul : (C.decode b).submatrix e id * (C.encode a).submatrix id e =
      (C.decode b * C.encode a).submatrix e e :=
    Matrix.submatrix_mul_equiv _ _ e (Equiv.refl J) e
  rw [hmul, Matrix.submatrix_mul_equiv _ _ e e e]
  have h (M : Matrix I I ℂ) : Matrix.trace (M.submatrix e e) = Matrix.trace M := by
    exact e.sum_comp (fun i => M i i)
  rw [h]

private noncomputable def schumacherSplitCode {κ η : Type*} [Fintype κ] [Fintype η]
    [DecidableEq κ] [DecidableEq η] (k₀ : κ) :
    SchumacherCode (κ ⊕ η) κ (Unit ⊕ η) Unit where
  encode := Sum.elim (fun _ => schumacherKeep) (schumacherDrop k₀)
  decode _ := schumacherKeepᴴ
  encode_complete := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
    exact (schumacher_kraus_complete (η := η) k₀).1
  decode_complete := by
    simpa using (schumacher_kraus_complete (η := η) k₀).2

private noncomputable def schumacherSplit (s : Finset I) : (↥s ⊕ ↥(sᶜ : Finset I)) ≃ I :=
  (Equiv.sumCongr (Equiv.refl ↥s)
    (Equiv.subtypeEquivProp (show (fun i : I => i ∈ sᶜ) = (fun i => i ∉ s) from
      funext fun _ => propext Finset.mem_compl))).trans (Equiv.sumCompl fun i => i ∈ s)

private theorem schumacher_split_lower (s : Finset I) (k₀ : ↥s) (w : I → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hm : a < ∑ i ∈ s, w i) :
    a ^ 2 < ((schumacherSplitCode (η := ↥(sᶜ : Finset I)) k₀).relabel
        (schumacherSplit s).symm).fidelity (Matrix.diagonal fun i => (w i : ℂ)) := by
  let e := schumacherSplit s
  let C := schumacherSplitCode (η := ↥(sᶜ : Finset I)) k₀
  let ρ := Matrix.diagonal fun i => (w i : ℂ)
  have hρ : ρ = (ρ.submatrix e e).submatrix e.symm e.symm := by
    ext i j
    simp [Matrix.submatrix_apply]
  change a ^ 2 < (C.relabel e.symm).fidelity ρ
  rw [hρ, schumacher_fidelity_relabel]
  have hd : ρ.submatrix e e = Matrix.diagonal (Sum.elim
      (fun k : ↥s => (w k.val : ℂ)) (fun j : ↥(sᶜ : Finset I) => (w j.val : ℂ))) := by
    rw [Matrix.submatrix_diagonal_equiv]
    congr 1
    funext i
    cases i <;> rfl
  rw [hd]
  simp only [C, SchumacherCode.fidelity, schumacherSplitCode, Fintype.sum_sum_type,
    Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
  exact schumacher_achievable_fidelity w s k₀ a ha hm

/-- The entropy of a finite positive spectrum measured in bits. -/
noncomputable def schumacherEntropyBits {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : PMF ι) : ℝ :=
  iidSpectralEntropy p / Real.log 2

private theorem schumacher_qubit_budget (n : ℕ) (R : ℝ) :
    (2 : ℝ) ^ ((n : ℝ) * R) = Real.exp (n * (R * Real.log 2)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- The block density matrix in an orthonormal basis. The product law
on positive eigenvalues is normalized by the one-letter PMF. -/
noncomputable def schumacherBlockState {ι : Type*} (p : PMF ι) {n : ℕ}
    [Fintype (Fin n → ι)] [DecidableEq (Fin n → ι)] (U : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  U * Matrix.diagonal (fun x => ((∏ j, (p (x j)).toReal : ℝ) : ℂ)) * Uᴴ

/-- A rate above spectral entropy in qubits per symbol yields genuine
trace-preserving Kraus codes at every sufficiently long block length.
The same block unitary is used in the input state, encoder and decoder. -/
theorem schumacher_coding_achievability {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (U : ∀ n : ℕ, Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hV : ∀ n, U n * (U n)ᴴ = 1)
    (R : ℝ) (hr : schumacherEntropyBits p < R) (f : ℝ) (hf : f < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset (Fin n → ι), s.Nonempty ∧
      (s.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) ∧
      ∃ C : SchumacherCode (Fin n → ι) ↥s (Unit ⊕ ↥(sᶜ : Finset (Fin n → ι))) Unit,
        f < C.fidelity (schumacherBlockState p (U n)) := by
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hrate : iidSpectralEntropy p < R * Real.log 2 := (div_lt_iff₀ hl).mp hr
  let a := Real.sqrt (max f 0)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hasq : a ^ 2 = max f 0 := Real.sq_sqrt (le_max_right _ _)
  have ha1 : a < 1 := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) h 2
    rw [hasq, one_pow] at hsq
    exact (max_lt hf zero_lt_one).not_ge hsq
  filter_upwards [schumacher_achievable_rate p hp _ hrate a ha ha1] with n hn
  obtain ⟨s, hne, hs, hm⟩ := hn
  obtain ⟨k, hk⟩ := hne
  let C := (schumacherSplitCode (η := ↥(sᶜ : Finset (Fin n → ι))) ⟨k, hk⟩).relabel
    (schumacherSplit s).symm
  refine ⟨s, ⟨k, hk⟩, ?_, C.changeBasis (U n) (hU n) (hV n), ?_⟩
  · rwa [schumacher_qubit_budget]
  · unfold schumacherBlockState
    rw [schumacher_fidelity_change_basis]
    exact (le_max_left f 0).trans_lt (hasq ▸ schumacher_split_lower s ⟨k, hk⟩ _ a ha hm)

/-- There is a single sequence of codes whose fidelities tend to one.
At each block length maximize the retained mass over the finite set of
spectral subsets that fit the dimension budget. -/
theorem schumacher_coding_achievable_limit {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (U : ∀ n : ℕ, Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hV : ∀ n, U n * (U n)ᴴ = 1)
    (R : ℝ) (hr : schumacherEntropyBits p < R) :
    ∃ s : ∀ n : ℕ, Finset (Fin n → ι),
      ∃ C : ∀ n, SchumacherCode (Fin n → ι) ↥(s n)
          (Unit ⊕ ↥((s n)ᶜ : Finset (Fin n → ι))) Unit,
        (∀ᶠ n : ℕ in atTop, ((s n).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R)) ∧
        Tendsto (fun n => (C n).fidelity (schumacherBlockState p (U n))) atTop (𝓝 1) := by
  classical
  let w (n : ℕ) (x : Fin n → ι) := ∏ j, (p (x j)).toReal
  let budget (n : ℕ) := (2 : ℝ) ^ ((n : ℝ) * R)
  let mass (n : ℕ) (s : Finset (Fin n → ι)) := ∑ x ∈ s, w n x
  obtain ⟨i₀, _⟩ := p.support_nonempty
  let available (n : ℕ) : Finset (Finset (Fin n → ι)) :=
    insert {fun _ => i₀} (Finset.univ.filter fun t => t.Nonempty ∧ (t.card : ℝ) ≤ budget n)
  have hex (n : ℕ) : ∃ s ∈ available n, ∀ t ∈ available n, mass n t ≤ mass n s :=
    Finset.exists_max_image _ _ ⟨_, Finset.mem_insert_self _ _⟩
  choose s hs hmax using hex
  have hne (n : ℕ) : (s n).Nonempty := by
    rcases Finset.mem_insert.mp (hs n) with h | h
    · rw [h]
      exact Finset.singleton_nonempty _
    · exact (Finset.mem_filter.mp h).2.1
  choose k hk using hne
  let K (n : ℕ) := (schumacherSplitCode (η := ↥((s n)ᶜ : Finset (Fin n → ι)))
    ⟨k n, hk n⟩).relabel (schumacherSplit (s n)).symm
  let C (n : ℕ) := (K n).changeBasis (U n) (hU n) (hV n)
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hrate : iidSpectralEntropy p < R * Real.log 2 := (div_lt_iff₀ hl).mp hr
  have havail {n : ℕ} {t : Finset (Fin n → ι)} (ht : t.Nonempty)
      (hb : (t.card : ℝ) ≤ Real.exp (n * (R * Real.log 2))) : t ∈ available n := by
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ht, by simpa [budget, schumacher_qubit_budget] using hb⟩)
  refine ⟨s, C, ?_, ?_⟩
  · filter_upwards [schumacher_achievable_rate p hp _ hrate 0 le_rfl zero_lt_one] with n hn
    obtain ⟨t, ht, hb, _⟩ := hn
    rcases Finset.mem_insert.mp (hs n) with hh | hh
    · have hb' : (t.card : ℝ) ≤ budget n := by simpa [budget, schumacher_qubit_budget] using hb
      rw [hh, Finset.card_singleton, Nat.cast_one]
      have hcard : 1 ≤ t.card := Finset.one_le_card.mpr ht
      exact (by exact_mod_cast hcard : (1 : ℝ) ≤ t.card).trans hb'
    · exact (Finset.mem_filter.mp hh).2.2
  have hfidelity (n : ℕ) : (C n).fidelity (schumacherBlockState p (U n)) =
      (K n).fidelity (Matrix.diagonal fun x => (w n x : ℂ)) := by
    unfold C schumacherBlockState
    rw [schumacher_fidelity_change_basis]
  apply tendsto_order.mpr
  constructor
  · intro f hf
    let a := Real.sqrt (max f 0)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hasq : a ^ 2 = max f 0 := Real.sq_sqrt (le_max_right _ _)
    have ha1 : a < 1 := by
      by_contra! h
      have hsq := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) h 2
      rw [hasq, one_pow] at hsq
      exact (max_lt hf zero_lt_one).not_ge hsq
    filter_upwards [schumacher_achievable_rate p hp _ hrate a ha ha1] with n hn
    obtain ⟨t, ht, hb, hm⟩ := hn
    have hmass : a < mass n (s n) := hm.trans_le (hmax n t (havail ht hb))
    rw [hfidelity]
    exact (le_max_left f 0).trans_lt
      (hasq ▸ schumacher_split_lower (s n) ⟨k n, hk n⟩ (w n) a ha hmass)
  · intro f hf
    apply Eventually.of_forall
    intro n
    rw [hfidelity]
    have hw (x : Fin n → ι) : 0 ≤ w n x := Finset.prod_nonneg fun j _ => (hp _).le
    have hsum : ∑ x, w n x = 1 := by
      simpa [w] using schumacher_weight_sum p (n := n) Finset.univ
    have h := schumacher_arbitrary_code_converse (K n).encode (K n).decode
      (K n).encode_complete (K n).decode_complete (w n) hw hsum 0 le_rfl
    have htail : (∑ x, if 0 < w n x then w n x else 0) ≤ 1 := by
      rw [← hsum]
      exact Finset.sum_le_sum fun x _ => by split_ifs <;> exact (by first | exact le_rfl | exact hw x)
    rw [zero_mul, add_zero] at h
    simp only [SchumacherCode.fidelity, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    exact (h.trans htail).trans_lt hf

/-- A strict rate deficit forces entanglement fidelity to zero for arbitrary
finite Kraus codes on the same source, in any orthonormal basis. -/
theorem schumacher_coding_strong_converse {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (U : ∀ n : ℕ, Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hV : ∀ n, U n * (U n)ᴴ = 1)
    (R : ℝ) (hr : R < schumacherEntropyBits p)
    {J A B : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (C : ∀ n, SchumacherCode (Fin n → ι) (J n) (A n) (B n))
    (hsize : ∀ᶠ n : ℕ in atTop, (Fintype.card (J n) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R)) :
    Tendsto (fun n => (C n).fidelity (schumacherBlockState p (U n))) atTop (𝓝 0) := by
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hrate : R * Real.log 2 < iidSpectralEntropy p := (lt_div_iff₀ hl).mp hr
  let K := fun n => (C n).changeBasis (U n)ᴴ (by simpa using hV n) (by simpa using hU n)
  have hspec : ∀ n, (K n).fidelity
      (Matrix.diagonal fun x : Fin n → ι => ((∏ j, (p (x j)).toReal : ℝ) : ℂ)) =
      (C n).fidelity (schumacherBlockState p (U n)) := by
    intro n
    have h := schumacher_fidelity_change_basis (C n) (schumacherBlockState p (U n)) (U n)ᴴ
      (by simpa using hV n) (by simpa using hU n)
    have he : (U n)ᴴ * schumacherBlockState p (U n) * ((U n)ᴴ)ᴴ =
        Matrix.diagonal (fun x : Fin n → ι => ((∏ j, (p (x j)).toReal : ℝ) : ℂ)) := by
      let P : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
        Matrix.diagonal fun x => ((∏ j, (p (x j)).toReal : ℝ) : ℂ)
      change (U n)ᴴ * (U n * P * (U n)ᴴ) * ((U n)ᴴ)ᴴ = P
      rw [Matrix.conjTranspose_conjTranspose]
      calc
        _ = (((U n)ᴴ * U n) * P) * ((U n)ᴴ * U n) := by simp only [Matrix.mul_assoc]
        _ = P := by rw [hU n, Matrix.one_mul, Matrix.mul_one]
    rw [he] at h
    exact h
  simp_rw [← hspec, SchumacherCode.fidelity, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  exact schumacher_strong_converse p hp _ hrate (fun n => (K n).encode) (fun n => (K n).decode)
    (fun n => (K n).encode_complete) (fun n => (K n).decode_complete)
    (hsize.mono fun n hn => by rwa [schumacher_qubit_budget] at hn)

end Coelestis.QuantumInformation
