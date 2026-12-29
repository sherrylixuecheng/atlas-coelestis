import Coelestis.Thermodynamics.CoolingLadderWeight

/-!
# TH-35 · A ladder protocol that cools, and unnormalised weight states

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
Round 11 (`CoolingLadderWeight`) proved the counting floor for the integer-ladder weight with
exact energy conservation (arXiv v4 eqs. (4)–(6) on `ℤ`), but its test witness was the identity
protocol. This module shows that the floor is not vacuous for a protocol that actually cools.

**Permutation protocols on the ladder.** For a permutation `e` of system–bath levels and integer
weight displacements `δ`, `moPermLadder e δ d` is the block `V_d` with `V_d y x = 1` iff
`y = e x` and `δ x = d`. `mo_perm_ladder_unit` proves the block unitarity condition `hUnit` when
every `δ x` lies in `D`; `mo_perm_ladder_cons` proves exact conservation `hCons` from
`H (e x) − H x = −δ x ε_W`. With the weight sharp at one rung, the reduced map is
`M ↦ Σ_d V_d M V_d†` (`mo_ladder_sharp_reduced`), and the final excited population is the
permuted initial population (`mo_perm_ladder_final_excited`).

**Cooling witness** (`mo_ladder_cooling_witness`). System: a qubit with energies `0, 1`,
initially thermal at `T = 1`; bath: a qubit with energies `0, 2` at `β = 1`; weight: integer ladder
with `ε_W = 1`, sharp at rung `0`. The protocol swaps `|1,0⟩ ↔ |0,1⟩`, the weight descending one
rung when the system–bath energy rises by one, `D = {−1, 0, 1}`, cap `w = 1`. Every hypothesis of
the ladder floor (`mo_ladder_excited_population_floor`) is discharged; the floor at `X = 2`,
`2 λ_min e^{-2}/(1 + e^{-2})` with `λ_min = e^{-1}/(1 + e^{-1})`, is positive and respected, and the
excited population strictly decreases from `e^{-1}/(1 + e^{-1})` to `e^{-2}/(1 + e^{-2})`.

**Unnormalised weight states** (`mo_ladder_floor_unnormalised`): a finitely supported positive
semidefinite weight matrix of trace `t > 0` gives `t · L ≤ final excited population`. This is the
truncation step towards infinitely supported weight states on `ℤ`; the limit is not formalised.

Not covered: weight states with infinite support on `ℤ` (the convergence of the truncated outputs),
the real-line weight. The permutation construction and the witness are our own.

Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

section PermLadder

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Ladder blocks of a permutation protocol: `V_d y x = 1` exactly when `y = e x` and the input
level `x` moves the weight by `δ x = d`. -/
def moPermLadder (e : Y ≃ Y) (δ : Y → ℤ) (d : ℤ) : Matrix Y Y ℂ :=
  Matrix.of fun y x => if e.symm y = x ∧ δ x = d then 1 else 0

omit [Fintype Y] [DecidableEq Y] in
theorem mo_ite_one_star (p : Prop) [Decidable p] :
    star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

theorem mo_perm_ladder_gram (e : Y ≃ Y) (δ : Y → ℤ) (d d' : ℤ) :
    (moPermLadder e δ d)ᴴ * moPermLadder e δ d' =
      Matrix.diagonal fun x => if δ x = d ∧ δ x = d' then 1 else 0 := by
  ext x x'
  rw [Matrix.mul_apply, ← e.sum_comp]
  simp only [Matrix.conjTranspose_apply, moPermLadder, Matrix.of_apply, Equiv.symm_apply_apply,
    mo_ite_one_star]
  rw [Finset.sum_eq_single x]
  · by_cases hxx : x = x'
    · subst hxx
      by_cases h1 : δ x = d <;> by_cases h2 : δ x = d' <;> simp [h1, h2]
    · simp [hxx]
  · intro z _ hz
    simp [hz]
  · simp

/-- A permutation protocol is unitary in the block form `Σ_{d' − d = c} V_d† V_{d'} = δ_{c0} 1`,
provided every displacement `δ x` lies in `D`. -/
theorem mo_perm_ladder_unit (e : Y ≃ Y) (δ : Y → ℤ) (D : Finset ℤ) (hδ : ∀ x, δ x ∈ D) :
    ∀ c : ℤ, ∑ d ∈ D, ∑ d' ∈ D,
      (if d' - d = c then (moPermLadder e δ d)ᴴ * moPermLadder e δ d' else 0) =
        if c = 0 then 1 else 0 := by
  intro c
  simp only [mo_perm_ladder_gram]
  ext x x'
  have hent : ∀ (p : Prop) [Decidable p] (A : Matrix Y Y ℂ),
      (if p then A else 0) x x' = if p then A x x' else 0 := fun p _ A => by
    split_ifs <;> rfl
  simp only [Matrix.sum_apply, hent]
  rw [Finset.sum_eq_single (δ x), Finset.sum_eq_single (δ x)]
  · by_cases hxx : x = x' <;> by_cases hc : c = 0 <;>
      simp [hxx, hc, Matrix.one_apply, eq_comm]
  · intro b _ hb
    simp [Matrix.diagonal_apply, Ne.symm hb]
  · intro h
    exact absurd (hδ x) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun d' _ => ?_
    simp [Matrix.diagonal_apply, Ne.symm hb]
  · intro h
    exact absurd (hδ x) h

omit [Fintype Y] in
/-- Energy conservation of a permutation protocol: if `H (e x) − H x = −δ x ε_W` for every `x`,
then `V_d y x ≠ 0 → H y − H x = −d ε_W` (the form `hCons` of the ladder theorems). -/
theorem mo_perm_ladder_cons (e : Y ≃ Y) (δ : Y → ℤ) (D : Finset ℤ) (H : Y → ℝ) (εW : ℝ)
    (hE : ∀ x, H (e x) - H x = -(δ x * εW)) :
    ∀ d ∈ D, ∀ y x, moPermLadder e δ d y x ≠ 0 → H y - H x = -(d * εW) := by
  intro d _ y x hV
  simp only [moPermLadder, Matrix.of_apply] at hV
  split_ifs at hV with h
  · obtain ⟨hy, hd⟩ := h
    subst hy hd
    have := hE (e.symm y)
    rwa [Equiv.apply_symm_apply] at this
  · exact absurd rfl hV

omit [DecidableEq Y] in
/-- Sharp weight state `|n₀⟩⟨n₀|`: the reduced map is `M ↦ Σ_{d ∈ D} V_d M V_d†`. -/
theorem mo_ladder_sharp_reduced (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ) (S : Finset ℤ) (n₀ : ℤ)
    (hS : ∀ d ∈ D, n₀ + d ∈ S) (M : Matrix Y Y ℂ) :
    moPartialTrace (moLadderRestrict (moLadderOp D V) S (fun _ : Unit => n₀) *
        (M ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        (moLadderRestrict (moLadderOp D V) S (fun _ : Unit => n₀))ᴴ) =
      ∑ d ∈ D, V d * M * (V d)ᴴ := by
  rw [mo_ladder_reduced_kernel D V S (fun _ : Unit => n₀) (fun _ d hd => hS d hd)]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp [ite_smul, hd]

/-- Diagonal of the permuted state: `(Σ_d V_d M V_d†)_{yy} = M_{e⁻¹y, e⁻¹y}`. -/
theorem mo_perm_ladder_conj_diag (e : Y ≃ Y) (δ : Y → ℤ) (D : Finset ℤ) (hδ : ∀ x, δ x ∈ D)
    (M : Matrix Y Y ℂ) (y : Y) :
    (∑ d ∈ D, moPermLadder e δ d * M * (moPermLadder e δ d)ᴴ) y y =
      M (e.symm y) (e.symm y) := by
  rw [Matrix.sum_apply, Finset.sum_eq_single (δ (e.symm y))]
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, moPermLadder, Matrix.of_apply,
      mo_ite_one_star]
    simp [ite_and]
  · intro b _ hb
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x' _ => ?_
    simp only [Matrix.conjTranspose_apply, moPermLadder, Matrix.of_apply]
    by_cases h : e.symm y = x' ∧ δ x' = b
    · exact absurd (by rw [h.1]; exact h.2.symm) hb
    · rw [ite_eq_right_iff.2 fun h' => absurd h' h]
      simp
  · intro h
    exact absurd (hδ _) h

end PermLadder

section PermLadderFloor

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- A permutation ladder protocol with a sharp weight permutes the populations: the final excited
population is `Σ_{y.1 ∉ G} M_{e⁻¹y, e⁻¹y}`. -/
theorem mo_perm_ladder_final_excited (G : Finset σ) (e : (σ × ι) ≃ (σ × ι)) (δ : σ × ι → ℤ)
    (D : Finset ℤ) (hδ : ∀ x, δ x ∈ D) (S : Finset ℤ) (n₀ : ℤ) (hS : ∀ d ∈ D, n₀ + d ∈ S)
    (M : Matrix (σ × ι) (σ × ι) ℂ) :
    moQuantumExcited G (moPartialTrace
        (moLadderRestrict (moLadderOp D (moPermLadder e δ)) S (fun _ : Unit => n₀) *
          (M ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
          (moLadderRestrict (moLadderOp D (moPermLadder e δ)) S (fun _ : Unit => n₀))ᴴ)) =
      ∑ y ∈ univ.filter (fun y : σ × ι => y.1 ∉ G), (M (e.symm y) (e.symm y)).re := by
  rw [mo_ladder_sharp_reduced D _ S n₀ hS M, mo_quantum_excited_eq_sum]
  simp only [mo_perm_ladder_conj_diag e δ D hδ M]

end PermLadderFloor

section LadderTruncation

variable {σ ι K : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] [Fintype K]
  [DecidableEq K]

/-- **Unnormalised weight states (truncation step).** For a finitely supported positive
semidefinite weight matrix of trace `t > 0` (for instance the truncation of an infinitely
supported weight state to a finite window of rungs), the ladder floor holds scaled by `t`:
`t · L ≤ final excited population`. -/
theorem mo_ladder_floor_unnormalised [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (D : Finset ℤ) (V : ℤ → Matrix (σ × ι) (σ × ι) ℂ)
    (εW : ℝ) (S : Finset ℤ) (pos : K → ℤ) (ρW : Matrix K K ℂ) (N : ℕ)
    {β J w X lamMin t : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℤ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -(d * εW))
    (hDw : ∀ d ∈ D, -(d * εW) ≤ w) (hinj : Function.Injective pos) (hρW : ρW.PosSemidef)
    (ht : 0 < t) (hTr : Matrix.trace ρW = (t : ℂ)) (hS : ∀ k, ∀ d ∈ D, pos k + d ∈ S)
    (hN0 : 0 < N) (hN : ∀ k k', ∀ d ∈ D, ∀ d' ∈ D, |pos k + d - (pos k' + d')| < N)
    (hNw : ∀ k k', |pos k - pos k'| < N)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    t * moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moPartialTrace (moLadderRestrict (moLadderOp D V) S pos *
        ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * (moLadderRestrict (moLadderOp D V) S pos)ᴴ)) := by
  have hρ' : ((((t⁻¹ : ℝ) : ℂ)) • ρW).PosSemidef :=
    hρW.smul (Complex.zero_le_real.2 (inv_nonneg.2 ht.le))
  have hTr' : Matrix.trace ((((t⁻¹ : ℝ) : ℂ)) • ρW) = 1 := by
    rw [Matrix.trace_smul, hTr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne',
      Complex.ofReal_one]
  have h := mo_ladder_excited_population_floor ε E G ρS D V εW S pos _ N (X := X) hβ hlamMin
    hLoewner hUnit hCons hDw hinj hρ' hTr' hS hN0 hN hNw hGround hTop
  rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, mo_partial_trace_smul,
    mo_quantum_excited_smul] at h
  have h2 := mul_le_mul_of_nonneg_left h ht.le
  rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h2

end LadderTruncation

section CoolingWitness

/-- Qubit energies `0, 1` (ground `{0}`, gap `1`). -/
noncomputable def moLadderCoolEps : Fin 2 → ℝ := fun s => if s = 0 then 0 else 1

/-- Bath qubit energies `0, 2`. -/
noncomputable def moLadderCoolBath : Fin 2 → ℝ := fun b => if b = 0 then 0 else 2

/-- Displacement set `{−1, 0, 1}`. -/
def moLadderCoolD : Finset ℤ := {-1, 0, 1}

/-- The cooling swap `|1⟩_S|0⟩_B ↔ |0⟩_S|1⟩_B` of system–bath levels. -/
def moLadderCoolSwap : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) := Equiv.swap (1, 0) (0, 1)

/-- Weight displacement: the weight descends one rung when the system–bath energy rises by `1`
(`|1,0⟩ → |0,1⟩`) and climbs one rung in the reverse transition. -/
def moLadderCoolShift (x : Fin 2 × Fin 2) : ℤ :=
  if x = (1, 0) then -1 else if x = (0, 1) then 1 else 0

theorem mo_ladder_cool_shift_mem (x : Fin 2 × Fin 2) : moLadderCoolShift x ∈ moLadderCoolD := by
  unfold moLadderCoolShift moLadderCoolD
  split_ifs <;> simp

theorem mo_ladder_cool_energy (x : Fin 2 × Fin 2) :
    moJointEnergy moLadderCoolEps moLadderCoolBath (moLadderCoolSwap x) -
        moJointEnergy moLadderCoolEps moLadderCoolBath x = -(moLadderCoolShift x * 1) := by
  rcases x with ⟨s, b⟩
  fin_cases s <;> fin_cases b <;>
    simp [moJointEnergy, moLadderCoolSwap, moLadderCoolShift, moLadderCoolEps, moLadderCoolBath,
      Equiv.swap_apply_def] <;> norm_num

theorem mo_ladder_cool_count {X : ℝ} (hX : 2 ≤ X) : moBathCount moLadderCoolBath X = 2 := by
  unfold moBathCount
  rw [Finset.filter_true_of_mem]
  · simp
  · intro b _
    unfold moLadderCoolBath
    split_ifs <;> linarith

theorem mo_ladder_cool_partition :
    moBathPartition 1 moLadderCoolBath = 1 + Real.exp (-2) := by
  simp [moBathPartition, moLadderCoolBath, Fin.sum_univ_two]

theorem mo_ladder_cool_sys_partition :
    moBathPartition 1 moLadderCoolEps = 1 + Real.exp (-1) := by
  simp [moBathPartition, moLadderCoolEps, Fin.sum_univ_two]

/-- The thermal qubit at `T = 1` is above `λ_min • 1` with `λ_min = e^{-1}/(1 + e^{-1})`. -/
theorem mo_ladder_cool_loewner :
    ((Real.exp (-1) / (1 + Real.exp (-1)) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤
      moBathGibbs 1 moLadderCoolEps := by
  rw [Matrix.le_iff]
  have hd : moBathGibbs 1 moLadderCoolEps -
      ((Real.exp (-1) / (1 + Real.exp (-1)) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal fun s => ((Real.exp (-1 * moLadderCoolEps s) /
        moBathPartition 1 moLadderCoolEps - Real.exp (-1) / (1 + Real.exp (-1)) : ℝ) : ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [moBathGibbs]
    · simp [moBathGibbs, h]
  rw [hd]
  refine Matrix.PosSemidef.diagonal fun s => Complex.zero_le_real.2 ?_
  rw [mo_ladder_cool_sys_partition]
  have ha : 0 < Real.exp (-1) := Real.exp_pos _
  have ha1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  fin_cases s
  · simp only [moLadderCoolEps]
    simp
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) ha1
  · simp [moLadderCoolEps]

theorem mo_gibbs_kron_diag_re {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ]
    [DecidableEq ι] (β : ℝ) (ε : σ → ℝ) (E : ι → ℝ) (x : σ × ι) :
    ((moBathGibbs β ε ⊗ₖ moBathGibbs β E) x x).re =
      Real.exp (-β * ε x.1) / moBathPartition β ε * (Real.exp (-β * E x.2) / moBathPartition β E) := by
  simp only [moBathGibbs, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- Initial excited population of the thermal qubit: `e^{-1}/(1 + e^{-1})`. -/
theorem mo_ladder_cool_initial :
    moQuantumExcited ({0} : Finset (Fin 2))
        (moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath) =
      Real.exp (-1) / (1 + Real.exp (-1)) := by
  rw [mo_quantum_excited_eq_sum]
  simp only [mo_gibbs_kron_diag_re]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  simp [mo_ladder_cool_partition, mo_ladder_cool_sys_partition, moLadderCoolEps,
    moLadderCoolBath]
  field_simp

/-- Final excited population after the swap protocol with a sharp weight: `e^{-2}/(1 + e^{-2})`,
the bath qubit's thermal excited population. -/
theorem mo_ladder_cool_final :
    moQuantumExcited ({0} : Finset (Fin 2)) (moPartialTrace
        (moLadderRestrict (moLadderOp moLadderCoolD (moPermLadder moLadderCoolSwap
            moLadderCoolShift)) moLadderCoolD (fun _ : Unit => (0 : ℤ)) *
          ((moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath) ⊗ₖ
            (1 : Matrix Unit Unit ℂ)) *
          (moLadderRestrict (moLadderOp moLadderCoolD (moPermLadder moLadderCoolSwap
            moLadderCoolShift)) moLadderCoolD (fun _ : Unit => (0 : ℤ)))ᴴ)) =
      Real.exp (-2) / (1 + Real.exp (-2)) := by
  rw [mo_perm_ladder_final_excited _ _ _ _ mo_ladder_cool_shift_mem _ 0
    (fun d hd => by simpa using hd)]
  simp only [mo_gibbs_kron_diag_re]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  simp [moLadderCoolSwap, Equiv.symm_swap, Equiv.swap_apply_def, mo_ladder_cool_partition,
    mo_ladder_cool_sys_partition, moLadderCoolEps, moLadderCoolBath]
  field_simp

/-- Value of the counting floor at `β = 1`, `λ_min = e^{-1}/(1 + e^{-1})`, `J = 1`, `w = 1`,
`X = 2`: `2 λ_min e^{-2}/(1 + e^{-2})`. -/
theorem mo_ladder_cool_floor_value :
    moExcitedFloor 1 moLadderCoolBath ({0} : Finset (Fin 2))
        (Real.exp (-1) / (1 + Real.exp (-1))) 1 1 2 =
      2 * (Real.exp (-1) / (1 + Real.exp (-1))) * (Real.exp (-2) / (1 + Real.exp (-2))) := by
  rw [moExcitedFloor, mo_ladder_cool_count le_rfl, mo_ladder_cool_count (by norm_num),
    mo_ladder_cool_partition]
  simp
  ring

/-- **Cooling witness for the integer-ladder floor (`mo_ladder_excited_population_floor`).** System: a qubit with energies
`0, 1`, initially thermal at `T = 1`. Bath: a qubit with energies `0, 2` at `β = 1`. Weight: the
integer ladder with `ε_W = 1`, sharp at position `0`. Protocol: `U = Σ_{d ∈ {−1,0,1}} V_d ⊗ Δ_d`
implementing the swap `|1,0⟩ ↔ |0,1⟩` (weight down one rung as the system–bath energy rises by
one, up one rung in reverse); it is unitary (`hUnit`), conserves `H_S + H_B + n ε_W` exactly
(`hCons`) and draws at most `w = 1`. The ladder floor applies, is positive, and is respected,
while the system's excited population strictly decreases from `e^{-1}/(1 + e^{-1})` to
`e^{-2}/(1 + e^{-2})`. -/
theorem mo_ladder_cooling_witness :
    0 < moExcitedFloor 1 moLadderCoolBath ({0} : Finset (Fin 2))
        (Real.exp (-1) / (1 + Real.exp (-1))) 1 1 2 ∧
    moExcitedFloor 1 moLadderCoolBath ({0} : Finset (Fin 2))
        (Real.exp (-1) / (1 + Real.exp (-1))) 1 1 2 ≤
      moQuantumExcited ({0} : Finset (Fin 2)) (moPartialTrace
        (moLadderRestrict (moLadderOp moLadderCoolD (moPermLadder moLadderCoolSwap
            moLadderCoolShift)) moLadderCoolD (fun _ : Unit => (0 : ℤ)) *
          ((moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath) ⊗ₖ
            (1 : Matrix Unit Unit ℂ)) *
          (moLadderRestrict (moLadderOp moLadderCoolD (moPermLadder moLadderCoolSwap
            moLadderCoolShift)) moLadderCoolD (fun _ : Unit => (0 : ℤ)))ᴴ)) ∧
    moQuantumExcited ({0} : Finset (Fin 2)) (moPartialTrace
        (moLadderRestrict (moLadderOp moLadderCoolD (moPermLadder moLadderCoolSwap
            moLadderCoolShift)) moLadderCoolD (fun _ : Unit => (0 : ℤ)) *
          ((moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath) ⊗ₖ
            (1 : Matrix Unit Unit ℂ)) *
          (moLadderRestrict (moLadderOp moLadderCoolD (moPermLadder moLadderCoolSwap
            moLadderCoolShift)) moLadderCoolD (fun _ : Unit => (0 : ℤ)))ᴴ)) <
      moQuantumExcited ({0} : Finset (Fin 2))
        (moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath) := by
  have hmem : ∀ d ∈ moLadderCoolD, d = -1 ∨ d = 0 ∨ d = 1 := fun d hd => by
    simpa [moLadderCoolD] using hd
  have hfloor := mo_ladder_excited_population_floor moLadderCoolEps moLadderCoolBath
    ({0} : Finset (Fin 2)) (moBathGibbs 1 moLadderCoolEps) moLadderCoolD
    (moPermLadder moLadderCoolSwap moLadderCoolShift) 1 moLadderCoolD (fun _ : Unit => (0 : ℤ))
    (1 : Matrix Unit Unit ℂ) 3 (β := 1) (J := 1) (w := 1) (X := 2)
    (lamMin := Real.exp (-1) / (1 + Real.exp (-1))) zero_le_one (by positivity)
    mo_ladder_cool_loewner
    (mo_perm_ladder_unit _ _ _ mo_ladder_cool_shift_mem)
    (mo_perm_ladder_cons _ _ _ _ 1 mo_ladder_cool_energy)
    (fun d hd => by rcases hmem d hd with rfl | rfl | rfl <;> norm_num)
    (fun a b _ => Subsingleton.elim a b) Matrix.PosSemidef.one (by simp)
    (fun _ d hd => by simpa using hd) (by norm_num)
    (fun _ _ d hd d' hd' => by
      rcases hmem d hd with rfl | rfl | rfl <;> rcases hmem d' hd' with rfl | rfl | rfl <;>
        norm_num)
    (fun _ _ => by norm_num)
    (fun s hs => by simp [moLadderCoolEps, Finset.mem_singleton.1 hs])
    (fun s => by unfold moLadderCoolEps; split_ifs <;> norm_num)
  have ha : 0 < Real.exp (-1) := Real.exp_pos _
  have hb : 0 < Real.exp (-2) := Real.exp_pos _
  have hba : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.2 (by norm_num)
  refine ⟨?_, hfloor, ?_⟩
  · rw [mo_ladder_cool_floor_value]
    positivity
  · rw [mo_ladder_cool_final, mo_ladder_cool_initial, div_lt_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith

end CoolingWitness

end Coelestis.Thermodynamics
