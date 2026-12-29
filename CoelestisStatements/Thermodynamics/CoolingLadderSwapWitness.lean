import CoelestisStatements.Thermodynamics.CoolingLadderWeight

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
  sorry

theorem mo_perm_ladder_gram (e : Y ≃ Y) (δ : Y → ℤ) (d d' : ℤ) :
    (moPermLadder e δ d)ᴴ * moPermLadder e δ d' =
      Matrix.diagonal fun x => if δ x = d ∧ δ x = d' then 1 else 0 := by
  sorry

/-- A permutation protocol is unitary in the block form `Σ_{d' − d = c} V_d† V_{d'} = δ_{c0} 1`,
provided every displacement `δ x` lies in `D`. -/
theorem mo_perm_ladder_unit (e : Y ≃ Y) (δ : Y → ℤ) (D : Finset ℤ) (hδ : ∀ x, δ x ∈ D) :
    ∀ c : ℤ, ∑ d ∈ D, ∑ d' ∈ D,
      (if d' - d = c then (moPermLadder e δ d)ᴴ * moPermLadder e δ d' else 0) =
        if c = 0 then 1 else 0 := by
  sorry

omit [Fintype Y] in
/-- Energy conservation of a permutation protocol: if `H (e x) − H x = −δ x ε_W` for every `x`,
then `V_d y x ≠ 0 → H y − H x = −d ε_W` (the form `hCons` of the ladder theorems). -/
theorem mo_perm_ladder_cons (e : Y ≃ Y) (δ : Y → ℤ) (D : Finset ℤ) (H : Y → ℝ) (εW : ℝ)
    (hE : ∀ x, H (e x) - H x = -(δ x * εW)) :
    ∀ d ∈ D, ∀ y x, moPermLadder e δ d y x ≠ 0 → H y - H x = -(d * εW) := by
  sorry

omit [DecidableEq Y] in
/-- Sharp weight state `|n₀⟩⟨n₀|`: the reduced map is `M ↦ Σ_{d ∈ D} V_d M V_d†`. -/
theorem mo_ladder_sharp_reduced (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ) (S : Finset ℤ) (n₀ : ℤ)
    (hS : ∀ d ∈ D, n₀ + d ∈ S) (M : Matrix Y Y ℂ) :
    moPartialTrace (moLadderRestrict (moLadderOp D V) S (fun _ : Unit => n₀) *
        (M ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        (moLadderRestrict (moLadderOp D V) S (fun _ : Unit => n₀))ᴴ) =
      ∑ d ∈ D, V d * M * (V d)ᴴ := by
  sorry

/-- Diagonal of the permuted state: `(Σ_d V_d M V_d†)_{yy} = M_{e⁻¹y, e⁻¹y}`. -/
theorem mo_perm_ladder_conj_diag (e : Y ≃ Y) (δ : Y → ℤ) (D : Finset ℤ) (hδ : ∀ x, δ x ∈ D)
    (M : Matrix Y Y ℂ) (y : Y) :
    (∑ d ∈ D, moPermLadder e δ d * M * (moPermLadder e δ d)ᴴ) y y =
      M (e.symm y) (e.symm y) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem mo_ladder_cool_energy (x : Fin 2 × Fin 2) :
    moJointEnergy moLadderCoolEps moLadderCoolBath (moLadderCoolSwap x) -
        moJointEnergy moLadderCoolEps moLadderCoolBath x = -(moLadderCoolShift x * 1) := by
  sorry

theorem mo_ladder_cool_count {X : ℝ} (hX : 2 ≤ X) : moBathCount moLadderCoolBath X = 2 := by
  sorry

theorem mo_ladder_cool_partition :
    moBathPartition 1 moLadderCoolBath = 1 + Real.exp (-2) := by
  sorry

theorem mo_ladder_cool_sys_partition :
    moBathPartition 1 moLadderCoolEps = 1 + Real.exp (-1) := by
  sorry

/-- The thermal qubit at `T = 1` is above `λ_min • 1` with `λ_min = e^{-1}/(1 + e^{-1})`. -/
theorem mo_ladder_cool_loewner :
    ((Real.exp (-1) / (1 + Real.exp (-1)) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤
      moBathGibbs 1 moLadderCoolEps := by
  sorry

theorem mo_gibbs_kron_diag_re {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ]
    [DecidableEq ι] (β : ℝ) (ε : σ → ℝ) (E : ι → ℝ) (x : σ × ι) :
    ((moBathGibbs β ε ⊗ₖ moBathGibbs β E) x x).re =
      Real.exp (-β * ε x.1) / moBathPartition β ε * (Real.exp (-β * E x.2) / moBathPartition β E) := by
  sorry

/-- Initial excited population of the thermal qubit: `e^{-1}/(1 + e^{-1})`. -/
theorem mo_ladder_cool_initial :
    moQuantumExcited ({0} : Finset (Fin 2))
        (moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath) =
      Real.exp (-1) / (1 + Real.exp (-1)) := by
  sorry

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
  sorry

/-- Value of the counting floor at `β = 1`, `λ_min = e^{-1}/(1 + e^{-1})`, `J = 1`, `w = 1`,
`X = 2`: `2 λ_min e^{-2}/(1 + e^{-2})`. -/
theorem mo_ladder_cool_floor_value :
    moExcitedFloor 1 moLadderCoolBath ({0} : Finset (Fin 2))
        (Real.exp (-1) / (1 + Real.exp (-1))) 1 1 2 =
      2 * (Real.exp (-1) / (1 + Real.exp (-1))) * (Real.exp (-2) / (1 + Real.exp (-2))) := by
  sorry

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
  sorry

end CoolingWitness

end Coelestis.Thermodynamics
