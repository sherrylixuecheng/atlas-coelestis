import Coelestis.QuantumInformation.GottesmanKnill
import Mathlib

/-!
# QI-136 · A linear-size Clifford reduction of a Pauli row (part of QI-25)

Convert each nonidentity local Pauli to Z without changing the global
phase. Then choose one supported pivot and use each remaining supported
site as a CNOT control with the pivot as target. This clears the control
Z while preserving the pivot Z. The circuit has at most five gates per
qubit and reduces a supplied Pauli row to a single signed Z. Reduction
of all commuting independent rows while preserving prior pivots and
the full stabilizer synthesis complexity remain separate.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

/-- Local Pauli normalization with no sign change, including the Y case. -/
def gkDiagonalSite {n : ℕ} (j : Fin n) (a : Fin 4) : List (GkGate n) :=
  if a = 1 then [.h j] else if a = 2 then [.s j, .s j, .s j, .h j] else []

/-- One normalizing block preserves the phase and acts on a single coordinate. -/
theorem gk_diagonal_site_update {n : ℕ} (j : Fin n) (z : ZMod 4) (p : Fin n → Fin 4) :
    gkCircuitUpdate (gkDiagonalSite j (p j)) (z, p) =
      (z, Function.update p j (if p j = 0 then 0 else 3)) := by
  generalize ha : p j = a
  fin_cases a
  · have he : Function.update p j 0 = p := by
      change p j = 0 at ha
      rw [← ha]
      exact Function.update_eq_self _ _
    simpa [gkDiagonalSite, gkCircuitUpdate, he]
  · simp [gkDiagonalSite, gkCircuitUpdate, gkGateUpdate, gkHRule, gkXBit, gkZBit,
      gkOfBits, gkSignPhase, ha]
  · have hPhase : z + 2 + 2 = z := by
      rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]
    simp [gkDiagonalSite, gkCircuitUpdate, gkGateUpdate, gkHRule, gkSRule,
      gkXBit, gkZBit, gkOfBits, gkSignPhase, ha, hPhase, Function.update_idem]
  · have he : Function.update p j 3 = p := by
      change p j = 3 at ha
      rw [← ha]
      exact Function.update_eq_self _ _
    simpa [gkDiagonalSite, gkCircuitUpdate, he]

private theorem gk_row_append {n : ℕ} (A B : List (GkGate n)) (x : ZMod 4 × (Fin n → Fin 4)) :
    gkCircuitUpdate (A ++ B) x = gkCircuitUpdate B (gkCircuitUpdate A x) := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih => exact ih (gkGateUpdate a x)

private theorem gk_diagonal_row_from {n : ℕ} (sites : List (Fin n)) (hNodup : sites.Nodup)
    (p : Fin n → Fin 4) (z : ZMod 4) :
    gkCircuitUpdate (sites.flatMap fun j => gkDiagonalSite j (p j)) (z, p) =
      (z, fun i => if i ∈ sites then (if p i = 0 then 0 else 3) else p i) := by
  induction sites generalizing p with
  | nil => simp [gkCircuitUpdate]
  | cons j sites ih =>
    let p' := Function.update p j (if p j = 0 then 0 else 3)
    have hN := List.nodup_cons.mp hNodup
    have hEq : (sites.flatMap fun k => gkDiagonalSite k (p k)) =
        sites.flatMap fun k => gkDiagonalSite k (p' k) := by
      apply List.flatMap_congr
      intro k hk
      have hkj : k ≠ j := fun h => hN.1 (h ▸ hk)
      simp [p', Function.update_of_ne hkj]
    rw [List.flatMap_cons, gk_row_append, gk_diagonal_site_update, hEq, ih hN.2 p']
    congr 1
    funext i
    by_cases hij : i = j
    · subst i
      simp [p', hN.1]
    · simp [p', List.mem_cons, hij]

/-- The normalizing circuit transforms any phased Pauli to a diagonal Pauli. -/
theorem gk_diagonal_pauli_row {n : ℕ} (p : Fin n → Fin 4) (z : ZMod 4) :
    let G := (List.finRange n).flatMap fun j => gkDiagonalSite j (p j)
    gkCircuitUpdate G (z, p) = (z, fun j => if p j = 0 then 0 else 3) ∧
      G.length ≤ 4 * n := by
  dsimp only
  constructor
  · simpa using gk_diagonal_row_from (List.finRange n) (List.nodup_finRange n) p z
  · have hLen (sites : List (Fin n)) :
        (sites.flatMap fun j => gkDiagonalSite j (p j)).length ≤ 4 * sites.length := by
      induction sites with
      | nil => simp
      | cons j sites ih =>
        have hLocal : (gkDiagonalSite j (p j)).length ≤ 4 := by
          unfold gkDiagonalSite
          split <;> (first | (simp; done) | split <;> simp)
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        omega
    simpa using hLen (List.finRange n)

/-- A CNOT clears a Z at its control when the target also carries Z. -/
theorem gk_clear_Z_control {n : ℕ} (j k : Fin n) (hjk : j ≠ k)
    (p : Fin n → Fin 4) (z : ZMod 4) (hj : p j = 3) (hk : p k = 3) :
    gkGateUpdate (.cnot j k hjk) (z, p) = (z, Function.update p j 0) := by
  have he : Function.update (Function.update p j 0) k 3 = Function.update p j 0 := by
    funext i
    by_cases hik : i = k
    · subst i
      simp [Function.update_of_ne hjk.symm, hk]
    · simp [Function.update_of_ne hik]
  simp [gkGateUpdate, hj, hk, gkCnotRule, gkXBit, gkZBit, gkOfBits, gkSignPhase, he]

/-- A single control-to-pivot clearing gate, omitting coincident sites. -/
def gkPivotGate {n : ℕ} (pivot j : Fin n) : List (GkGate n) :=
  if h : j ≠ pivot then [.cnot j pivot h] else []

private theorem gk_clear_row_from {n : ℕ} (sites : List (Fin n)) (hNodup : sites.Nodup)
    (k : Fin n) (p : Fin n → Fin 4) (z : ZMod 4) (hk : p k = 3)
    (hSites : ∀ j ∈ sites, j ≠ k ∧ p j = 3) :
    gkCircuitUpdate (sites.flatMap (gkPivotGate k)) (z, p) =
      (z, fun i => if i ∈ sites then 0 else p i) := by
  induction sites generalizing p with
  | nil => simp [gkCircuitUpdate]
  | cons j sites ih =>
    have hN := List.nodup_cons.mp hNodup
    have hj := hSites j (List.mem_cons_self)
    have hp : Function.update p j 0 k = 3 := by
      rw [Function.update_of_ne hj.1.symm, hk]
    have hTail (i : Fin n) (hi : i ∈ sites) :
        i ≠ k ∧ Function.update p j 0 i = 3 := by
      have hi' := hSites i (List.mem_cons_of_mem _ hi)
      have hij : i ≠ j := by
        intro h
        exact hN.1 (h ▸ hi)
      exact ⟨hi'.1, by rw [Function.update_of_ne hij, hi'.2]⟩
    rw [List.flatMap_cons, gk_row_append, gkPivotGate, dif_pos hj.1, gkCircuitUpdate,
      gkCircuitUpdate, gk_clear_Z_control j k hj.1 p z hj.2 hk,
      ih hN.2 _ hp hTail]
    congr 1
    funext i
    by_cases hij : i = j
    · subst i
      simp [hN.1]
    · simp [List.mem_cons, hij]

/-- Any nonidentity phased Pauli row can be reduced to a chosen supported Z pivot. -/
theorem gk_single_pauli_pivot {n : ℕ} (p : Fin n → Fin 4) (z : ZMod 4)
    (k : Fin n) (hk : p k ≠ 0) :
    ∃ G : List (GkGate n), G.length ≤ 5 * n ∧
      gkCircuitUpdate G (z, p) = (z, fun j => if j = k then 3 else 0) := by
  let q : Fin n → Fin 4 := fun j => if p j = 0 then 0 else 3
  let diagG := (List.finRange n).flatMap fun j => gkDiagonalSite j (p j)
  let sites := (List.finRange n).filter (fun j => decide (j ≠ k ∧ q j = 3))
  let clearG := sites.flatMap (gkPivotGate k)
  have hSites (j : Fin n) : j ∈ sites ↔ j ≠ k ∧ q j = 3 := by simp [sites]
  have hN : sites.Nodup := (List.nodup_finRange n).filter _
  have hq : q k = 3 := if_neg hk
  have hDiag := gk_diagonal_pauli_row p z
  have hClear := gk_clear_row_from sites hN k q z hq (fun j hj => (hSites j).mp hj)
  have hBound (S : List (Fin n)) : (S.flatMap (gkPivotGate k)).length ≤ S.length := by
    induction S with
    | nil => rfl
    | cons j S ih =>
      have hj : (gkPivotGate k j).length ≤ 1 := by unfold gkPivotGate; split <;> simp
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have hLength : clearG.length ≤ n :=
    (hBound sites).trans (by
      simpa only [sites, List.length_finRange] using
        (List.length_filter_le (fun j => decide (j ≠ k ∧ q j = 3)) (List.finRange n)))
  refine ⟨diagG ++ clearG, ?_, ?_⟩
  · rw [List.length_append]
    have h : diagG.length ≤ 4 * n := hDiag.2
    omega
  · rw [gk_row_append, show gkCircuitUpdate diagG (z, p) = (z,q) from hDiag.1]
    change gkCircuitUpdate (sites.flatMap (gkPivotGate k)) (z,q) = _
    rw [hClear]
    congr 1
    funext j
    by_cases hj : j = k
    · subst j
      simp [hSites, hq]
    · by_cases hp : p j = 0 <;> simp [hSites, q, hp, hj]

end Coelestis.QuantumInformation
