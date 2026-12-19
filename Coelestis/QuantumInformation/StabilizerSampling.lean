import Coelestis.QuantumInformation.StabilizerUpdateCost

/-!
# QI-25 · Sequential signed Pauli measurements

The input is the pure state C†|0…0⟩ for a supplied Clifford decoder C. Pull each
observable back through C and the previous random branches. A flipping site j
makes the bit fair. Append the signed product K = ±Q Zⱼ to the history, since
(1+K)/2 acts on the zero column exactly as the chosen projector. The witness W
keeps the unnormalised branch amplitude, so W†W records its joint Born weight.
Only Pauli codes enter the sampler. Dense passes charge one slot per output
site and phase, assuming random-access rows. No conversion from arbitrary
generators, bit complexity or Lean evaluator timing is asserted.
-/

set_option autoImplicit false
open Matrix Finset
namespace Coelestis.QuantumInformation

abbrev GkWord (n : ℕ) := ZMod 4 × (Fin n → Fin 4)
abbrev GkOp (n : ℕ) := Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
abbrev GkObs (n : ℕ) := Bool × (Fin n → Fin 4)

variable {n : ℕ}

def gkSitePhase : Fin 4 → Fin 4 → ZMod 4 :=
  ![![0,0,0,0], ![0,0,1,3], ![0,3,0,1], ![0,1,3,0]]

def gkSiteLabel : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]

def gkTimes (a b : GkWord n) : GkWord n :=
  (a.1 + b.1 + ∑ i, gkSitePhase (a.2 i) (b.2 i),
    fun i => gkSiteLabel (a.2 i) (b.2 i))

def gkDelta (a b : GkWord n) : ZMod 4 :=
  ∑ i, (gkSitePhase (b.2 i) (a.2 i) - gkSitePhase (a.2 i) (b.2 i))

def gkTurn (k a : GkWord n) : GkWord n :=
  if gkDelta a k = 0 then a else gkTimes a k

def gkPull (C : List (GkGate n)) (hist : List (GkWord n)) (a : GkWord n) : GkWord n :=
  hist.foldr gkTurn (gkCircuitUpdate C a)

def gkPivotZ (j : Fin n) : GkWord n := (0, fun i => if i = j then 3 else 0)

def gkSigned (x : GkObs n) : GkWord n := (gkSignPhase x.1, x.2)

def gkWithBit (b : Bool) (q : GkWord n) : GkWord n := (gkSignPhase b + q.1, q.2)

def gkPivot (q : GkWord n) := (List.finRange n).find? (fun j => gkXBit (q.2 j))

/-- False denotes +1. A deterministic step ignores its coin. -/
def gkSample (C : List (GkGate n)) (hist : List (GkWord n)) (x : GkObs n)
    (coin : Bool) : Bool × List (GkWord n) :=
  let q := gkPull C hist (gkSigned x)
  match gkPivot q with
  | none => (decide (q.1 ≠ 0), hist)
  | some j => (coin, gkTimes (gkWithBit coin q) (gkPivotZ j) :: hist)

/-- W's zero column is the current unnormalised ket. -/
def GkBranch (C : List (GkGate n)) (hist : List (GkWord n)) (W : GkOp n) (w : ℝ) : Prop :=
  0 < w ∧ Wᴴ * W = (w : ℂ) • (1 : GkOp n) ∧
    ∀ a, gkPauliMat a * W = W * gkPauliMat (gkPull C hist a)

def gkZeroCol (n : ℕ) : GkOp n := Matrix.single 0 0 1

noncomputable def gkProject (x : GkObs n) (b : Bool) : GkOp n :=
  (2 : ℂ)⁻¹ • (1 + gkPauliMat (gkWithBit b (gkSigned x)))

private lemma phase_val_one : (1 : ZMod 4).val = 1 := rfl

set_option maxHeartbeats 800000 in
private lemma site_mul (a b : Fin 4) :
    gkSigma a * gkSigma b = gkPhase (gkSitePhase a b) • gkSigma (gkSiteLabel a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [gkSigma, gkSiteLabel, gkSitePhase, gkPhase, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, phase_val_one, show (3 : ZMod 4).val = 3 from rfl,
      pow_succ, Complex.I_mul_I] <;> ring

private lemma phase_sum (f : Fin n → ZMod 4) (s : Finset (Fin n)) :
    gkPhase (∑ i ∈ s, f i) = ∏ i ∈ s, gkPhase (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [gkPhase]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, gkPhase_add, ih]

theorem gkTimes_mat (a b : GkWord n) :
    gkPauliMat (gkTimes a b) = gkPauliMat a * gkPauliMat b := by
  simp only [gkTimes, gkPauliMat, gkPauliString, gkPhase_add, phase_sum,
    smul_mul_assoc, mul_smul_comm, gkTensor_mul, site_mul]
  ext i j
  simp only [gkTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]
  ring

private lemma swap_word (a b : GkWord n) :
    gkPauliMat b * gkPauliMat a = gkPhase (gkDelta a b) • (gkPauliMat a * gkPauliMat b) := by
  have h : gkTimes b a = (gkDelta a b + (gkTimes a b).1, (gkTimes a b).2) := by
    apply Prod.ext
    · simp only [gkTimes, gkDelta, sum_sub_distrib]
      abel
    · funext i
      exact (show ∀ x y, gkSiteLabel x y = gkSiteLabel y x by decide) _ _
  rw [← gkTimes_mat, ← gkTimes_mat, h]
  simp only [gkPauliMat, gkPhase_add, mul_smul]

private lemma delta_cases (a b : GkWord n) : gkDelta a b = 0 ∨ gkDelta a b = 2 := by
  have h : gkDelta a b + gkDelta a b = 0 := by
    unfold gkDelta
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    exact (show ∀ x y, (gkSitePhase x y - gkSitePhase y x) +
      (gkSitePhase x y - gkSitePhase y x) = 0 by decide) _ _
  exact (show ∀ k : ZMod 4, k + k = 0 → k = 0 ∨ k = 2 by decide) _ h

private lemma phase_two : gkPhase 2 = -1 := gkPhase_signPhase true

private lemma pivot_anti (a : GkWord n) (j : Fin n) (hj : gkXBit (a.2 j) = true) :
    gkPauliMat (gkPivotZ j) * gkPauliMat a = -(gkPauliMat a * gkPauliMat (gkPivotZ j)) := by
  have hd : gkDelta a (gkPivotZ j) = 2 := by
    unfold gkDelta
    rw [sum_eq_single j]
    · simp only [gkPivotZ, eq_self_iff_true, if_true]
      exact (show ∀ x, gkXBit x = true → gkSitePhase 3 x - gkSitePhase x 3 = 2 by decide) _ hj
    · intro i _ hij
      simp only [gkPivotZ, if_neg hij]
      exact (show ∀ x, gkSitePhase 0 x - gkSitePhase x 0 = 0 by decide) _
    · simp
  rw [swap_word a, hd, phase_two, neg_one_smul]

private lemma diagonal_col (q : GkWord n) (h : ∀ i, ¬ gkXBit (q.2 i) = true) :
    gkPauliMat q * gkZeroCol n = gkPhase q.1 • gkZeroCol n := by
  have he : gkPauliString q.2 * gkZeroCol n = gkZeroCol n := by
    conv => rhs; rw [← one_mul (gkZeroCol n), ← gkTensor_one]
    ext a b
    by_cases hb : b = 0
    · subst b
      simp only [gkZeroCol, mul_single_apply_same, gkPauliString, gkTensor, Matrix.of_apply]
      congr 1
      apply prod_congr rfl
      intro i _
      change gkSigma (q.2 i) (a i) 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) (a i) 0
      generalize hx : q.2 i = x
      have hi := h i
      rw [hx] at hi
      generalize a i = u
      fin_cases x <;> fin_cases u <;> simp [gkXBit, gkSigma, Matrix.one_apply] at hi ⊢
    · simp only [gkZeroCol, mul_single_apply_of_ne (1 : ℂ) (0 : Fin n → Fin 2) 0 a b hb]
  rw [gkPauliMat, smul_mul_assoc, he]

private lemma with_bit (b : Bool) (q : GkWord n) :
    gkPauliMat (gkWithBit b q) = gkPhase (gkSignPhase b) • gkPauliMat q := by
  simp only [gkWithBit, gkPauliMat, gkPhase_add, mul_smul]

private lemma turn_intertwines (k a : GkWord n) (hk : gkPauliMat k * gkPauliMat k = -1) :
    gkPauliMat a * (1 + gkPauliMat k) =
      (1 + gkPauliMat k) * gkPauliMat (gkTurn k a) := by
  have hs := swap_word a k
  rcases delta_cases a k with h | h
  · rw [h, show gkPhase 0 = 1 by simp [gkPhase], one_smul] at hs
    rw [gkTurn, if_pos h, mul_add, add_mul, hs, one_mul, mul_one]
  · rw [h, phase_two, neg_one_smul] at hs
    rw [gkTurn, if_neg (by rw [h]; decide), gkTimes_mat, mul_add, add_mul,
      one_mul, mul_one, ← mul_assoc (gkPauliMat k), hs, neg_mul, mul_assoc, hk]
    simp [add_comm]

theorem gkBranch_start (C : List (GkGate n)) : GkBranch C [] (gkCircuitMat C)ᴴ 1 := by
  have hu := gkCircuitMat_unitary C
  refine ⟨one_pos, ?_, fun a => ?_⟩
  · simpa using (mul_eq_one_comm.mp hu)
  · change _ = _ * gkPauliMat (gkCircuitUpdate C a)
    rw [← gkCircuit_conj, ← mul_assoc, ← mul_assoc, hu, one_mul]

variable {C : List (GkGate n)} {hist : List (GkWord n)} {W : GkOp n} {w : ℝ}

private lemma pulled_signed (h : GkBranch C hist W w) (x : GkObs n) (b : Bool) :
    let Q := gkPauliMat (gkWithBit b (gkPull C hist (gkSigned x)))
    Q * Q = 1 ∧ Qᴴ = Q := by
  let A := gkPauliMat (gkSigned x)
  let B := gkPauliMat (gkPull C hist (gkSigned x))
  have he : A * W = W * B := h.2.2 _
  obtain ⟨hA, hH⟩ : A * A = 1 ∧ Aᴴ = A := gkSignedPauli_involution_hermitian x.1 x.2
  have cancel := smul_right_injective (GkOp n) (show (w : ℂ) ≠ 0 by exact_mod_cast h.1.ne')
  have hB : B * B = 1 := by
    apply cancel
    calc
      _ = (Wᴴ * W) * (B * B) := by rw [h.2.1, smul_mul_assoc, one_mul]
      _ = Wᴴ * W := by
        rw [mul_assoc, ← mul_assoc W, ← he, mul_assoc A, ← he, ← mul_assoc A, hA, one_mul]
      _ = _ := h.2.1
  have hBH : Bᴴ = B := by
    have e : Wᴴ * A * W = (w : ℂ) • B := by
      rw [mul_assoc, he, ← mul_assoc, h.2.1, smul_mul_assoc, one_mul]
    apply cancel
    have ee := congrArg Matrix.conjTranspose e
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH,
      ← mul_assoc, e, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at ee
    exact ee.symm
  dsimp only
  rw [with_bit, gkPhase_signPhase]
  unfold B at hB hBH
  cases b <;> simp [hB, hBH]

private lemma sign_col (q : GkWord n) (hp : gkPivot q = none)
    (hs : gkPauliMat q * gkPauliMat q = 1) (b : Bool) :
    gkPauliMat (gkWithBit b q) * gkZeroCol n =
      if b = decide (q.1 ≠ 0) then gkZeroCol n else -gkZeroCol n := by
  unfold gkPivot at hp
  have e := diagonal_col q (fun i => List.find?_eq_none.mp hp i (List.mem_finRange i))
  have hs' : (gkPhase q.1 * gkPhase q.1) • gkZeroCol n = gkZeroCol n := by
    rw [mul_smul, ← e, ← mul_smul_comm, ← e, ← mul_assoc, hs, one_mul]
  have hphase : gkPhase q.1 * gkPhase q.1 = 1 := by
    simpa [gkZeroCol, Matrix.smul_apply] using
      congrArg (fun M : GkOp n => M 0 0) hs'
  have hsign : gkPhase q.1 = if q.1 ≠ 0 then -1 else 1 := by
    generalize q.1 = k at hphase ⊢
    have hk := (show ∀ t : ZMod 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by decide) k
    have h3 : gkPhase 3 = -Complex.I := by
      rw [show (3 : ZMod 4) = 2 + 1 by decide, gkPhase_add, phase_two]
      simp [gkPhase, phase_val_one]
    rcases hk with rfl | rfl | rfl | rfl
    · simp [gkPhase]
    · rw [show gkPhase 1 = Complex.I by simp [gkPhase, phase_val_one], Complex.I_mul_I] at hphase
      norm_num at hphase
    · rw [phase_two, if_pos (by decide)]
    · rw [h3, neg_mul_neg, Complex.I_mul_I] at hphase
      norm_num at hphase
  rw [with_bit, smul_mul_assoc, e, hsign, gkPhase_signPhase]
  by_cases hz : q.1 = 0 <;> cases b <;> simp [hz]

private lemma branch_turn (h : GkBranch C hist W w) (k : GkWord n)
    (hk : gkPauliMat k * gkPauliMat k = -1) (ha : (gkPauliMat k)ᴴ = -gkPauliMat k) :
    GkBranch C (k :: hist) ((2 : ℂ)⁻¹ • (W * (1 + gkPauliMat k))) (w / 2) := by
  have hh : (1 + gkPauliMat k)ᴴ * (1 + gkPauliMat k) = (1 : GkOp n) + 1 := by
    rw [conjTranspose_add, conjTranspose_one, ha, add_mul, one_mul, neg_mul,
      mul_add, mul_one, hk]
    abel
  refine ⟨half_pos h.1, ?_, fun a => ?_⟩
  · rw [conjTranspose_smul, conjTranspose_mul, smul_mul_assoc, mul_smul_comm,
      mul_assoc, ← mul_assoc Wᴴ, h.2.1, smul_mul_assoc, one_mul, mul_smul_comm, hh]
    rw [← two_smul ℂ (1 : GkOp n)]
    simp only [star_inv₀, star_ofNat, Complex.ofReal_div, Complex.ofReal_ofNat, smul_smul]
    congr 1
    ring
  · rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, h.2.2, mul_assoc,
      turn_intertwines k _ hk, mul_assoc] <;> rfl

private lemma project_pull (h : GkBranch C hist W w) (x : GkObs n) (b : Bool) :
    gkProject x b * (W * gkZeroCol n) =
      (2 : ℂ)⁻¹ • (W * (gkZeroCol n +
        gkPauliMat (gkWithBit b (gkPull C hist (gkSigned x))) * gkZeroCol n)) := by
  simp only [gkProject, with_bit, smul_mul_assoc, add_mul, one_mul, mul_add,
    mul_smul_comm, ← mul_assoc, h.2.2]

/-- Two equally likely coins either agree, with the opposite projector zero,
or yield both signs with half the incoming weight. The returned history
represents the exact projected ket in either case. -/
theorem gkSample_spec (h : GkBranch C hist W w) (x : GkObs n) (coin : Bool) :
    let r := gkSample C hist x coin
    let fixed := (gkSample C hist x false).1 = (gkSample C hist x true).1
    ∃ V : GkOp n, GkBranch C r.2 V (if fixed then w else w / 2) ∧
      gkProject x r.1 * (W * gkZeroCol n) = V * gkZeroCol n ∧
      (fixed → gkProject x (!r.1) * (W * gkZeroCol n) = 0) := by
  let q := gkPull C hist (gkSigned x)
  cases hp : gkPivot q with
  | none =>
    have hs : gkPauliMat q * gkPauliMat q = 1 := by
      simpa [q, gkWithBit, gkSignPhase] using (pulled_signed h x false).1
    unfold q at hp
    simp only [gkSample, hp, eq_self_iff_true, if_true, true_implies]
    refine ⟨W, h, ?_, ?_⟩
    · rw [project_pull h, sign_col q hp hs, if_pos rfl, mul_add,
        ← two_smul ℂ, inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]
    · rw [project_pull h, sign_col q hp hs, if_neg ((show ∀ b : Bool, (!b) ≠ b by decide) _)]
      simp
  | some j =>
    have hj : gkXBit (q.2 j) = true :=
      List.find?_some (p := fun i => gkXBit (q.2 i)) hp
    let a := gkWithBit coin q
    let z := gkPivotZ j
    let k := gkTimes a z
    obtain ⟨ha, haH⟩ : gkPauliMat a * gkPauliMat a = 1 ∧ (gkPauliMat a)ᴴ = gkPauliMat a :=
      pulled_signed h x coin
    obtain ⟨hz, hzH⟩ : gkPauliMat z * gkPauliMat z = 1 ∧ (gkPauliMat z)ᴴ = gkPauliMat z :=
      gkSignedPauli_involution_hermitian false z.2
    have hanti : gkPauliMat z * gkPauliMat a = -(gkPauliMat a * gkPauliMat z) :=
      pivot_anti a j hj
    have hk : gkPauliMat k * gkPauliMat k = -1 := by
      rw [show k = gkTimes a z from rfl, gkTimes_mat, mul_assoc, ← mul_assoc (gkPauliMat z),
        hanti, neg_mul, mul_assoc, hz, mul_one, mul_neg, ha]
    have hkH : (gkPauliMat k)ᴴ = -gkPauliMat k := by
      rw [show k = gkTimes a z from rfl, gkTimes_mat, conjTranspose_mul, hzH, haH, hanti]
    have hzD : gkPauliMat z * gkZeroCol n = gkZeroCol n := by
      rw [diagonal_col z (by intro i; by_cases hi : i = j <;> simp [z, gkPivotZ, hi, gkXBit])]
      simp [z, gkPivotZ, gkPhase]
    unfold q at hp
    simp only [gkSample, hp, Bool.false_eq_true, if_false]
    refine ⟨_, branch_turn h k hk hkH, ?_, by simp⟩
    rw [project_pull h, smul_mul_assoc, mul_assoc, add_mul, one_mul,
      show k = gkTimes a z from rfl, gkTimes_mat, mul_assoc (gkPauliMat a), hzD]

/-- The zero-column Gram entry is the actual squared norm of the branch. -/
theorem gkBranch_weight (h : GkBranch C hist W w) :
    (∑ i, star (W i 0) * W i 0) = (w : ℂ) := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
    congrArg (fun M : GkOp n => M 0 0) h.2.1

/-- Per query, charge the decoder gates, two dense passes per history word
(commutation and possible multiplication), pivot scan and possible new word.
Unused passes are charged in full. -/
def gkCharge (C : List (GkGate n)) (hist : List (GkWord n)) (x : GkObs n) : ℕ :=
  (gkCountedPropagation C (fun _ : Fin 1 => gkSigned x)).2 + 2 * (hist.length + 1) * (n + 1)

def gkRun (C : List (GkGate n)) :
    List (GkWord n) → List (GkObs n × Bool) → List Bool × List (GkWord n) × ℕ
  | hist, [] => ([], hist, 0)
  | hist, (x, b) :: xs =>
    let r := gkSample C hist x b
    let tail := gkRun C r.2 xs
    (r.1 :: tail.1, tail.2.1, gkCharge C hist x + tail.2.2)

/-- At most one new word per measurement. The initial history is normally empty. -/
theorem gkRun_bound (C : List (GkGate n)) (hist : List (GkWord n)) (xs : List (GkObs n × Bool)) :
    (gkRun C hist xs).2.1.length ≤ hist.length + xs.length ∧
    (gkRun C hist xs).2.2 ≤ xs.length *
      (3 * C.length + 2 * (hist.length + xs.length) * (n + 1)) := by
  induction xs generalizing hist with
  | nil => simp [gkRun]
  | cons xb xs ih =>
    obtain ⟨x, b⟩ := xb
    have hlen : (gkSample C hist x b).2.length ≤ hist.length + 1 := by
      cases hp : gkPivot (gkPull C hist (gkSigned x)) <;> simp [gkSample, hp]
    obtain ⟨hl, hc⟩ := ih (gkSample C hist x b).2
    have hg := (gkCountedPropagation_spec C (fun _ : Fin 1 => gkSigned x)).2
    simp only [gkRun, List.length_cons, gkCharge]
    constructor
    · omega
    · rw [Nat.add_mul, one_mul, add_comm (xs.length * _)]
      apply Nat.add_le_add
      · apply Nat.add_le_add (by simpa using hg)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      · refine hc.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))


/-- Compile the inverse of a preparation circuit. S† = S³. -/
def gkUndo : GkGate n → List (GkGate n)
  | .s j => [.s j, .s j, .s j]
  | g => [g]

def gkDecoder (C : List (GkGate n)) := C.reverse.flatMap gkUndo

private lemma undo_mat (g : GkGate n) : gkCircuitMat (gkUndo g) = (gkGateMat g)ᴴ := by
  cases g with
  | h j =>
    simp only [gkUndo, gkCircuitMat, gkGateMat, one_mul, gkSingle, gkTensor_conjTranspose]
    congr 1
    funext i
    by_cases hi : i = j
    · subst i
      simp only [Function.update_self]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [gkHad, Matrix.conjTranspose_apply]
    · simp [Function.update_of_ne hi]
  | s j =>
    simp only [gkUndo, gkCircuitMat, gkGateMat, one_mul, gkSingle, gkTensor_mul,
      gkTensor_conjTranspose]
    congr 1
    funext i
    by_cases hi : i = j
    · subst i
      simp only [Function.update_self]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [gkPhaseGate, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · simp [Function.update_of_ne hi]
  | cnot j t hjt =>
    simp only [gkUndo, gkCircuitMat, gkGateMat, one_mul]
    ext a b
    have he : a = gkCnotFlip j t b ↔ b = gkCnotFlip j t a := by
      constructor <;> rintro rfl <;> rw [gkCnotFlip_flip j t hjt]
    simp [gkCnot, Matrix.conjTranspose_apply, he]

/-- Circuit matrices multiply with the later gates on the left. -/
lemma gkCircuitMat_append (A B : List (GkGate n)) :
    gkCircuitMat (A ++ B) = gkCircuitMat B * gkCircuitMat A := by
  induction A with
  | nil => simp [gkCircuitMat]
  | cons g gs ih => simp only [List.cons_append, gkCircuitMat, ih, mul_assoc]

theorem gkDecoder_spec (C : List (GkGate n)) :
    gkCircuitMat (gkDecoder C) = (gkCircuitMat C)ᴴ ∧ (gkDecoder C).length ≤ 3 * C.length := by
  induction C with
  | nil => simp [gkDecoder, gkCircuitMat]
  | cons g gs ih =>
    have h : gkDecoder (g :: gs) = gkDecoder gs ++ gkUndo g := by
      simp [gkDecoder]
    rw [h, gkCircuitMat_append, undo_mat, ih.1, gkCircuitMat, conjTranspose_mul]
    have hg : (gkUndo g).length ≤ 3 := by cases g <;> simp [gkUndo]
    simp only [List.length_append, List.length_cons]
    exact ⟨True.intro, by have := ih.2; omega⟩

/-- Physical projection in chronological order, independent of the code rules. -/
noncomputable def gkProjected : List (GkObs n × Bool) → List Bool → GkOp n → GkOp n
  | (x, _) :: xs, b :: bs, v => gkProjected xs bs (gkProject x b * v)
  | _, _, v => v

/-- Joint weight accumulates one factor of 1/2 for each fresh fair outcome. -/
noncomputable def gkPathWeight (C : List (GkGate n)) :
    List (GkWord n) → List (GkObs n × Bool) → ℝ → ℝ
  | _, [], w => w
  | hist, (x, b) :: xs, w =>
    gkPathWeight C (gkSample C hist x b).2 xs
      (if (gkSample C hist x false).1 = (gkSample C hist x true).1 then w else w / 2)

theorem gkRun_spec (h : GkBranch C hist W w) (xs : List (GkObs n × Bool)) :
    let r := gkRun C hist xs
    r.1.length = xs.length ∧ ∃ V : GkOp n,
      GkBranch C r.2.1 V (gkPathWeight C hist xs w) ∧
      gkProjected xs r.1 (W * gkZeroCol n) = V * gkZeroCol n := by
  induction xs generalizing hist W w with
  | nil => exact ⟨rfl, W, h, rfl⟩
  | cons xb xs ih =>
    obtain ⟨x, b⟩ := xb
    obtain ⟨U, hu, he, _⟩ := gkSample_spec h x b
    obtain ⟨hl, V, hv, hv'⟩ := ih hu
    simp only [gkRun, List.length_cons, gkProjected, gkPathWeight]
    exact ⟨congrArg Nat.succ hl, V, hv, by rw [he]; exact hv'⟩

/-- Start at |0…0⟩, prepare with a forward circuit and sample a list of observables.
Each supplied bit is interpreted as an independent fair coin when needed. -/
theorem gkPrepared_sampling (P : List (GkGate n)) (xs : List (GkObs n × Bool)) :
    let C := gkDecoder P
    let r := gkRun C [] xs
    r.1.length = xs.length ∧
    r.2.2 ≤ xs.length * (9 * P.length + 2 * xs.length * (n + 1)) ∧
    ∃ V : GkOp n, gkProjected xs r.1 (gkCircuitMat P * gkZeroCol n) = V * gkZeroCol n ∧
      (∑ i, star (V i 0) * V i 0) = (gkPathWeight C [] xs 1 : ℂ) := by
  have h := gkBranch_start (gkDecoder P)
  rw [(gkDecoder_spec P).1, conjTranspose_conjTranspose] at h
  obtain ⟨hl, V, hv, he⟩ := gkRun_spec h xs
  refine ⟨hl, ?_, V, he, gkBranch_weight hv⟩
  have hb := (gkRun_bound (gkDecoder P) [] xs).2
  simp only [List.length_nil, zero_add] at hb
  exact hb.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (by have := (gkDecoder_spec P).2; omega) _))

end Coelestis.QuantumInformation
