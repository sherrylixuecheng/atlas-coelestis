import Coelestis.QuantumInformation.StabilizerPivotUnitary

/-!
# QI-125 · Conditional multi-generator pivot assembly

This module assembles independently supplied single-row pivot circuits.  The
preservation hypotheses are explicit: a later circuit must fix every earlier
pivot row.  Under those hypotheses, the concatenation reduces all generators
simultaneously and its gate count is the sum of the row costs.  Constructing
pivots and proving preservation for an arbitrary stabilizer tableau remain
separate algorithmic steps.
Human route: Gottesman--Knill tableau reduction, Gottesman (1998),
https://arxiv.org/abs/quant-ph/9807006.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

private theorem gk_multi_append {n : ℕ} (A B : List (GkGate n))
    (x : ZMod 4 × (Fin n → Fin 4)) :
    gkCircuitUpdate (A ++ B) x = gkCircuitUpdate B (gkCircuitUpdate A x) := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih => exact ih (gkGateUpdate a x)

/-- Concatenate row-pivot circuits when later circuits preserve earlier pivots. -/
theorem gk_multi_pauli_pivot_assembly {m n : ℕ}
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4))
    (pivots : Fin m → Fin n)
    (circuits : Fin m → List (GkGate n))
    (hstep : ∀ i,
      gkCircuitUpdate (circuits i) (gens i) =
        ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3))
    (hraw : ∀ i j, i ≠ j →
      gkCircuitUpdate (circuits j) (gens i) = gens i)
    (hpreserve : ∀ i j, i ≠ j →
      gkCircuitUpdate (circuits j)
        ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3) =
        ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3)) :
    let G := (List.finRange m).flatMap circuits
    (∀ i, gkCircuitUpdate G (gens i) =
      ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3)) ∧
      G.length = ∑ i, (circuits i).length := by
  dsimp only
  let rows : Fin m → ZMod 4 × (Fin n → Fin 4) := fun i =>
    ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3)
  have hrows : ∀ i, gkCircuitUpdate (circuits i) (gens i) = rows i := by
    intro i
    exact hstep i
  have hfix : ∀ i j, i ≠ j → gkCircuitUpdate (circuits j) (rows i) = rows i := by
    intro i j hij
    exact hpreserve i j hij
  have hmain : ∀ (S : List (Fin m)), S.Nodup → ∀ i : Fin m,
      gkCircuitUpdate (S.flatMap circuits) (gens i) =
        if i ∈ S then rows i else gens i := by
    intro S hnodup
    induction S with
    | nil =>
        intro i
        simp [gkCircuitUpdate]
    | cons j S ih =>
        have hparts := List.nodup_cons.mp hnodup
        have hS : S.Nodup := hparts.2
        have hjS : j ∉ S := hparts.1
        intro i
        rw [List.flatMap_cons, gk_multi_append]
        by_cases hij : i = j
        · subst i
          rw [hrows]
          have htail_aux : ∀ (R : List (Fin m)), j ∉ R →
              gkCircuitUpdate (R.flatMap circuits) (rows j) = rows j := by
            intro R hnot
            induction R with
            | nil => simp [gkCircuitUpdate]
            | cons k R ihR =>
                have hjk : j ≠ k := by
                  intro h
                  subst k
                  exact hnot (by simp)
                have hnotR : j ∉ R := by
                  intro h
                  exact hnot (by simp [h])
                rw [List.flatMap_cons, gk_multi_append, hfix j k hjk, ihR hnotR]
          have htail := htail_aux S hjS
          rw [htail]
          simp
        · have hraw' := hraw i j hij
          rw [hraw']
          simpa [List.mem_cons, hij] using ih hS i
  constructor
  · intro i
    simpa using hmain (List.finRange m) (List.nodup_finRange m) i
  · rw [List.length_flatMap]
    have hfin : ∀ (r : ℕ) (f : Fin r → ℕ), Fin.sum f = ∑ i, f i := by
      intro r
      induction r with
      | zero => intro f; simp [Fin.sum]
      | succ r ih =>
          intro f
          rw [Fin.sum_succ, Fin.sum_univ_succ]
          congr 1
          exact ih (fun i => f i.succ)
    calc
      (List.map (fun a => (circuits a).length) (List.finRange m)).sum =
          Fin.sum (fun i : Fin m => (circuits i).length) :=
        (Fin.sum_eq_sum_map_finRange (fun i : Fin m => (circuits i).length)).symm
      _ = ∑ i : Fin m, (circuits i).length := hfin m _

end Coelestis.QuantumInformation

namespace Coelestis.QuantumInformation

/-- A uniform per-row cost turns the simultaneous assembly into a linear-in-rows
bound.  The preservation hypotheses remain explicit, so this is a genuine
multi-row composition result rather than a restatement of the one-row pivot
lemma. -/
theorem gk_multi_pauli_pivot_assembly_length_le {m n b : ℕ}
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4))
    (pivots : Fin m → Fin n)
    (circuits : Fin m → List (GkGate n))
    (hstep : ∀ i,
      gkCircuitUpdate (circuits i) (gens i) =
        ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3))
    (hraw : ∀ i j, i ≠ j →
      gkCircuitUpdate (circuits j) (gens i) = gens i)
    (hpreserve : ∀ i j, i ≠ j →
      gkCircuitUpdate (circuits j)
        ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3) =
        ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3))
    (hcost : ∀ i, (circuits i).length ≤ b) :
    let G := (List.finRange m).flatMap circuits
    (∀ i, gkCircuitUpdate G (gens i) =
      ((gens i).1, Function.update (fun _ : Fin n => (0 : Fin 4)) (pivots i) 3)) ∧
      G.length ≤ m * b := by
  dsimp only
  obtain ⟨hrows, hlen⟩ := gk_multi_pauli_pivot_assembly
    gens pivots circuits hstep hraw hpreserve
  refine ⟨hrows, ?_⟩
  rw [hlen]
  calc
    (∑ i, (circuits i).length) ≤ ∑ _i : Fin m, b := by
      exact Finset.sum_le_sum (fun i _ => hcost i)
    _ = m * b := by simp

end Coelestis.QuantumInformation
