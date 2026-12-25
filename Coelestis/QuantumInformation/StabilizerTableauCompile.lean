import Coelestis.QuantumInformation.StabilizerTableauInput

/-!
# QI-125 · Gottesman–Knill with tableau input: a counted classical algorithm

**Theory.** Gottesman–Knill with the stabilizer input given as a tableau of `n` signed Pauli
generators on `n` qubits (QI-125). `StabilizerTableauInput` (QI-125.1–QI-125.3) shows that a
preparation circuit `Q` and a basis label `a` exist. This file gives an explicit computable
algorithm that outputs them from the tableau, proves it correct, and counts its operations;
it then composes it with the sampler of QI-25.1 into an end-to-end algorithm that, from the
tableau, a Clifford circuit `P` and signed Pauli measurements, returns the outcomes and the
exponent `k` of their joint Born probability `2^{-k}`.

**Setting.** As in QI-125.3: sign bits `s i`, Pauli labels `p i`, rows commuting (`hComm`) and
binary-independent (`hIndep`). The algorithm works on signed words `GkWord n`.

**Algorithm** (`gkElimStep`, `gkElimUpTo`, `gkSolveLabel`, `gkTableauCompile`). For rows
`R = 0, …, n-1`: find the first qubit `k` where row `R` is not the identity; emit the QI-136 row
circuit `gkRowCircuit` (local H/S normalization, then CNOTs into `k`), which sends row `R` to
`±Z_k` and acts only where row `R` is supported; conjugate every row by it (`gkCircuitUpdate`);
multiply row `R` into every other row whose Z-bit at `k` is set (`gkTimes`). After `n` rows every
row is a signed `Z` at its pivot and the pivots are a permutation; the label is `a_k = 1` iff the
row with pivot `k` has phase `-1`. Output `Q = gkDecoder C` (the inverse circuit).

**Cost model.** As in QI-25.1 (`gkCharge`), each step charges explicit operation counts: `n` for
the pivot scan, `|G|` for emitting the row circuit, `n |G|` for conjugating `n` rows gate by gate
(each gate touches at most two sites), and `n (n+1)` for the row products. The solver charges `n²`
(one scan per qubit), the inverse circuit `3|C|`, and the simulation adds `n` for the basis
preparation scan, `3` per gate for the decoder and the sampler's own count `gkRun`.

**Results.**
* `gk_tableau_compile` (QI-125.4): `Q` has at most `15 n²` gates, the compile count is at most
  `6 n³ + 23 n²`, `Q|a⟩` is stabilized by every generator and every stabilized vector is a
  multiple of `Q|a⟩`.
* `gkPathWeight_eq_two_pow` (QI-125.5): the sampler's path weight is `2^{-k}` with `k` the number
  of history words it creates (random outcomes).
* `gottesmanKnill_tableauAlgorithm` (QI-125.6): end-to-end, the algorithm returns one outcome per
  measurement and an exponent `k`, uses at most
  `6n³ + 23n² + n + 3(4n + 15n² + |P|) + |xs| (9 (4n + 15n² + |P|) + 2|xs|(n+1))` counted
  operations, and for every normalized state `ψ` stabilized by the tableau the projected state of
  the returned outcomes applied to `Pψ` has squared norm `2^{-k}`.

**Proof sketch.** The invariant after `r` rows (binary vectors linearly independent and
commuting, the first `r` rows equal to `Z` at distinct pivots, every other row zero at those
pivots, and every row stabilizing `U_C ψ`) is the QI-137.2 elimination invariant, preserved step
by step with the binary lemmas of `StabilizerTableauSynthesis` (opened with `open private`). At
`r = n` the rows are `i^{φ_j} Z_{π j}` with `π` a permutation; a vector stabilized by all of them
is supported on the single label `a` read off from the phases. The existence half uses
QI-125.2. The path weight identity is an induction along `gkRun`.

**Not covered.** A Turing-machine bit-complexity bound (the count is the operation model of
QI-25.1, with constant-size words per site); tableaux with fewer than `n` rows; the
Aaronson–Gottesman destabilizer tableau; qudits.

Catalogue id QI-125 (QI-125.4–QI-125.6). Builds on QI-125.1–QI-125.3, QI-136, QI-137.2, QI-25.1.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.QuantumInformation

open private gkCircLin gkCircLin_bits gkCircLin_bits' gkCircLin_injective gkSymp_circLin
  gkSymp_zvec_left gkSymp_add_left gkSymp_add_right gkSymp_smul_left gkSymp_smul_right
  gkCircLin_zvec_of_avoid gkCircLin_apply_of_avoid gkr_linearIndependent_add_smul gkr_zvec_self
  gkr_zvec_ne gkr_clear_pivot gkr_bits_zlabel gkr_clear_row_from gkr_diagonal_site_qubits
  gkr_pivot_gate_qubits gkr_row_append
  from Coelestis.QuantumInformation.StabilizerTableauSynthesis

open private gkStateCol_smul_basis gkProjected_smul gk_mulVec_basisVec
  from Coelestis.QuantumInformation.StabilizerTableauInput

variable {n : ℕ}

/-! ### The algorithm -/

/-- The QI-136 row circuit for a Pauli label `p` and pivot `k`: normalize every site to `Z`,
then clear every other `Z` by a CNOT into `k`. -/
def gkRowCircuit (p : Fin n → Fin 4) (k : Fin n) : List (GkGate n) :=
  (List.finRange n).flatMap (fun j => gkDiagonalSite j (p j)) ++
    ((List.finRange n).filter (fun j => decide (j ≠ k ∧ p j ≠ 0))).flatMap (gkPivotGate k)

/-- Elimination state: emitted circuit, current signed rows, pivots, operation count. -/
abbrev GkElimState (n : ℕ) := List (GkGate n) × (Fin n → GkWord n) × (Fin n → Fin n) × ℕ

/-- One elimination step on row `R`. -/
def gkElimStep (R : Fin n) (st : GkElimState n) : GkElimState n :=
  match (List.finRange n).find? (fun k => decide ((st.2.1 R).2 k ≠ 0)) with
  | none => st
  | some k =>
    let G := gkRowCircuit (st.2.1 R).2 k
    let w' : Fin n → GkWord n := fun i => gkCircuitUpdate G (st.2.1 i)
    (st.1 ++ G,
      fun i => if i ≠ R ∧ gkZb ((w' i).2 k) = 1 then gkTimes (w' i) (w' R) else w' i,
      Function.update st.2.2.1 R k,
      st.2.2.2 + (n + G.length + n * G.length + n * (n + 1)))

/-- Initial state: no gates, the tableau rows, identity pivots, zero count. -/
def gkElimInit (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4) : GkElimState n :=
  ([], fun i => (gkSignPhase (s i), p i), id, 0)

/-- The elimination after the first `r` rows. -/
def gkElimUpTo (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4) : ℕ → GkElimState n
  | 0 => gkElimInit s p
  | r + 1 => if h : r < n then gkElimStep ⟨r, h⟩ (gkElimUpTo s p r) else gkElimUpTo s p r

/-- Read the basis label from the final rows: `a_k = 1` iff the row with pivot `k` has phase
`-1`. -/
def gkSolveLabel (st : GkElimState n) : Fin n → Fin 2 := fun k =>
  match (List.finRange n).find? (fun j => decide (st.2.2.1 j = k)) with
  | some j => if (st.2.1 j).1 = 2 then 1 else 0
  | none => 0

/-- Compile a tableau into a preparation circuit `Q`, a basis label `a` and an operation count. -/
def gkTableauCompile (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4) :
    List (GkGate n) × (Fin n → Fin 2) × ℕ :=
  let st := gkElimUpTo s p n
  (gkDecoder st.1, gkSolveLabel st, st.2.2.2 + n * n + 3 * st.1.length)

/-- End-to-end tableau-input simulation: outcomes, number `k` of random outcomes (the Born
probability is `2^{-k}`), total operation count. -/
def gkTableauSimulate (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4) (P : List (GkGate n))
    (xs : List (GkObs n × Bool)) : List Bool × ℕ × ℕ :=
  let cq := gkTableauCompile s p
  let circ := gkBasisPrep cq.2.1 ++ (cq.1 ++ P)
  let r := gkRun (gkDecoder circ) [] xs
  (r.1, r.2.1.length, cq.2.2 + (n + 3 * circ.length) + r.2.2)

/-! ### Label and word lemmas -/

private lemma gkBits_site_zero (a : Fin 4) : (gkXb a, gkZb a) = 0 ↔ a = 0 := by
  revert a; decide

private lemma gkBits_injective {p p' : Fin n → Fin 4} (h : gkBits p = gkBits p') : p = p' := by
  funext i
  have hi := congrFun h i
  simp only [gkBits] at hi
  revert hi
  generalize p i = u
  generalize p' i = v
  revert u v
  decide

private lemma gkBits_times (a b : GkWord n) :
    gkBits (gkTimes a b).2 = gkBits a.2 + gkBits b.2 := by
  funext i
  simp only [gkTimes, gkBits, Pi.add_apply]
  generalize a.2 i = u
  generalize b.2 i = v
  revert u v
  decide

private lemma zmod2_eq_zero_of_ne_one (x : ZMod 2) (hx : x ≠ 1) : x = 0 := by
  revert x; decide

/-- QI-136 row circuit, explicitly: it reduces the row to `Z_k`, has at most `5 n` gates and acts
only where the row is supported. -/
private theorem gkRowCircuit_spec (p : Fin n → Fin 4) (k : Fin n) (hk : p k ≠ 0) :
    (gkRowCircuit p k).length ≤ 5 * n ∧
      gkCircuitUpdate (gkRowCircuit p k) ((0 : ZMod 4), p) =
        ((0 : ZMod 4), fun j => if j = k then 3 else 0) ∧
      ∀ g ∈ gkRowCircuit p k, ∀ i ∈ gkGateQubits g, p i ≠ 0 := by
  let q : Fin n → Fin 4 := fun j => if p j = 0 then 0 else 3
  have hq3 : ∀ j, q j = 3 ↔ p j ≠ 0 := fun j => by
    by_cases h : p j = 0 <;> simp [q, h]
  let diagG := (List.finRange n).flatMap fun j => gkDiagonalSite j (p j)
  let sites := (List.finRange n).filter (fun j => decide (j ≠ k ∧ p j ≠ 0))
  let clearG := sites.flatMap (gkPivotGate k)
  have hSites (j : Fin n) : j ∈ sites ↔ j ≠ k ∧ q j = 3 := by simp [sites, hq3]
  have hN : sites.Nodup := (List.nodup_finRange n).filter _
  have hq : q k = 3 := if_neg hk
  have hDiag := gk_diagonal_pauli_row p (0 : ZMod 4)
  have hClear := gkr_clear_row_from sites hN k q 0 hq (fun j hj => (hSites j).mp hj)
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
        (List.length_filter_le (fun j => decide (j ≠ k ∧ p j ≠ 0)) (List.finRange n)))
  change (diagG ++ clearG).length ≤ 5 * n ∧ gkCircuitUpdate (diagG ++ clearG) (0, p) = _ ∧
    ∀ g ∈ diagG ++ clearG, ∀ i ∈ gkGateQubits g, p i ≠ 0
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append]
    have h : diagG.length ≤ 4 * n := hDiag.2
    omega
  · rw [gkr_row_append, show gkCircuitUpdate diagG (0, p) = (0, q) from hDiag.1]
    change gkCircuitUpdate (sites.flatMap (gkPivotGate k)) (0, q) = _
    rw [hClear]
    congr 1
    funext j
    by_cases hj : j = k
    · subst j
      simp [hSites, hq]
    · by_cases hp : p j = 0 <;> simp [hSites, q, hp, hj]
  · intro g hg i hi
    rcases List.mem_append.mp hg with hgD | hgC
    · obtain ⟨j, -, hgj⟩ := List.mem_flatMap.mp hgD
      obtain ⟨hgq, hpj⟩ := gkr_diagonal_site_qubits j (p j) g hgj
      rw [hgq, Finset.mem_singleton] at hi
      rw [hi]
      exact hpj
    · obtain ⟨j, hjS, hgj⟩ := List.mem_flatMap.mp hgC
      have hpj : p j ≠ 0 := (hq3 j).mp ((hSites j).mp hjS).2
      rw [gkr_pivot_gate_qubits k j g hgj, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hij | hik
      · rw [hij]; exact hpj
      · rw [hik]; exact hk

/-! ### The elimination invariant -/

/-- Invariant after `r` rows. -/
private def GkElimInv (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4) (r : ℕ)
    (st : GkElimState n) : Prop :=
  st.1.length ≤ r * (5 * n) ∧ st.2.2.2 ≤ r * (6 * n ^ 2 + 7 * n) ∧
    LinearIndependent (ZMod 2) (fun i => gkBits (st.2.1 i).2) ∧
    (∀ i j, gkSymp (gkBits (st.2.1 i).2) (gkBits (st.2.1 j).2) = 0) ∧
    (∀ j : Fin n, j.val < r → gkBits (st.2.1 j).2 = gkZVec (st.2.2.1 j)) ∧
    (∀ i j : Fin n, j.val < r → i ≠ j → gkBits (st.2.1 i).2 (st.2.2.1 j) = 0) ∧
    (∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
      ∀ i, gkPauliMat (st.2.1 i) *ᵥ (gkCircuitMat st.1 *ᵥ ψ) = gkCircuitMat st.1 *ᵥ ψ)

private theorem gkElimStep_inv (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4) (r : ℕ)
    (hr : r < n) (st : GkElimState n) (hInv : GkElimInv s p r st) :
    GkElimInv s p (r + 1) (gkElimStep ⟨r, hr⟩ st) := by
  obtain ⟨C, w, piv, t⟩ := st
  obtain ⟨hlen, hcost, hind, hcomm, hpiv, hzero, hstab⟩ := hInv
  dsimp only at hlen hcost hind hcomm hpiv hzero hstab
  let R : Fin n := ⟨r, hr⟩
  have hRne : ∀ j : Fin n, j.val < r → R ≠ j := by
    intro j hj h
    rw [← h] at hj
    exact lt_irrefl r hj
  have hlt : ∀ j : Fin n, j.val < r + 1 → j ≠ R → j.val < r := by
    intro j hj hjR
    have hne : j.val ≠ r := fun h => hjR (Fin.ext h)
    omega
  let c : Fin n → Fin n → ZMod 2 × ZMod 2 := fun i => gkBits (w i).2
  have hcRpiv : ∀ j : Fin n, j.val < r → c R (piv j) = 0 :=
    fun j hj => hzero R j hj (hRne j hj)
  obtain ⟨k0, hk0⟩ : ∃ k, (w R).2 k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hind.ne_zero R
    funext i
    exact (gkBits_site_zero _).mpr (hcon i)
  cases hfind : (List.finRange n).find? (fun k => decide ((w R).2 k ≠ 0)) with
  | none =>
    exfalso
    have h := List.find?_eq_none.mp hfind k0 (List.mem_finRange k0)
    simp only [decide_eq_true_eq, not_not] at h
    exact hk0 h
  | some k =>
  have hk : (w R).2 k ≠ 0 := by simpa using List.find?_some hfind
  let G := gkRowCircuit (w R).2 k
  obtain ⟨hGlen, hGred, hGsupp⟩ := gkRowCircuit_spec (w R).2 k hk
  let w' : Fin n → GkWord n := fun i => gkCircuitUpdate G (w i)
  let w'' : Fin n → GkWord n :=
    fun i => if i ≠ R ∧ gkZb ((w' i).2 k) = 1 then gkTimes (w' i) (w' R) else w' i
  have hstep : gkElimStep R (C, w, piv, t) = (C ++ G, w'', Function.update piv R k,
      t + (n + G.length + n * G.length + n * (n + 1))) := by
    unfold gkElimStep
    rw [hfind]
  change GkElimInv s p (r + 1) (gkElimStep R (C, w, piv, t))
  rw [hstep]
  -- binary bookkeeping
  let c' : Fin n → Fin n → ZMod 2 × ZMod 2 := fun i => gkBits (w' i).2
  have hc'i : ∀ i, c' i = gkCircLin G (c i) := fun i => (gkCircLin_bits G (w i)).symm
  have hc'R : c' R = gkZVec k := by
    rw [hc'i]
    show gkCircLin G (gkBits (w R).2) = _
    rw [gkCircLin_bits' G 0, hGred]
    exact gkr_bits_zlabel k
  have hGavoid : ∀ j : Fin n, j.val < r → ∀ g ∈ G, piv j ∉ gkGateQubits g := by
    intro j hj g hg hmem
    exact hGsupp g hg (piv j) hmem ((gkBits_site_zero _).mp (hcRpiv j hj))
  have hkpiv : ∀ j : Fin n, j.val < r → k ≠ piv j := by
    intro j hj h
    apply hk
    rw [h]
    exact (gkBits_site_zero _).mp (hcRpiv j hj)
  have hc'piv : ∀ j : Fin n, j.val < r → c' j = gkZVec (piv j) := by
    intro j hj
    rw [hc'i]
    show gkCircLin G (gkBits (w j).2) = _
    rw [hpiv j hj]
    exact gkCircLin_zvec_of_avoid G (piv j) (hGavoid j hj)
  have hc'loc : ∀ i j : Fin n, j.val < r → c' i (piv j) = c i (piv j) := by
    intro i j hj
    rw [hc'i]
    exact gkCircLin_apply_of_avoid G (c i) (piv j) (hGavoid j hj)
  have hcomm' : ∀ i j, gkSymp (c' i) (c' j) = 0 := by
    intro i j
    rw [hc'i, hc'i, gkSymp_circLin]
    exact hcomm i j
  have hxk : ∀ i, (c' i k).1 = 0 := by
    intro i
    have h := hcomm' R i
    rwa [hc'R, gkSymp_zvec_left] at h
  let μ : Fin n → ZMod 2 := fun i => if i = R then 0 else (c' i k).2
  have hμR : μ R = 0 := if_pos rfl
  have hμne : ∀ i, i ≠ R → μ i = (c' i k).2 := fun i hi => if_neg hi
  let c'' : Fin n → Fin n → ZMod 2 × ZMod 2 := fun i => c' i + μ i • c' R
  have hc''R : c'' R = c' R := by
    show c' R + μ R • c' R = c' R
    rw [hμR, zero_smul, add_zero]
  have hw'' : ∀ i, gkBits (w'' i).2 = c'' i := by
    intro i
    by_cases hcond : i ≠ R ∧ gkZb ((w' i).2 k) = 1
    · have hμ : μ i = 1 := by rw [hμne i hcond.1]; exact hcond.2
      show gkBits (if i ≠ R ∧ gkZb ((w' i).2 k) = 1 then gkTimes (w' i) (w' R)
        else w' i).2 = c' i + μ i • c' R
      rw [if_pos hcond, gkBits_times, hμ, one_smul]
    · have hμ : μ i = 0 := by
        by_cases hiR : i = R
        · rw [hiR]; exact hμR
        · rw [hμne i hiR]
          exact zmod2_eq_zero_of_ne_one _ (fun h => hcond ⟨hiR, h⟩)
      show gkBits (if i ≠ R ∧ gkZb ((w' i).2 k) = 1 then gkTimes (w' i) (w' R)
        else w' i).2 = c' i + μ i • c' R
      rw [if_neg hcond, hμ, zero_smul, add_zero]
  have hbits : (fun i => gkBits (w'' i).2) = c'' := funext hw''
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- gate count
    show (C ++ G).length ≤ (r + 1) * (5 * n)
    rw [List.length_append, Nat.succ_mul]
    exact Nat.add_le_add hlen hGlen
  · -- operation count
    show t + (n + G.length + n * G.length + n * (n + 1)) ≤ (r + 1) * (6 * n ^ 2 + 7 * n)
    have h1 : n * G.length ≤ n * (5 * n) := Nat.mul_le_mul_left n hGlen
    have h2 : n + G.length + n * G.length + n * (n + 1) ≤ 6 * n ^ 2 + 7 * n := by nlinarith
    rw [Nat.succ_mul]
    exact Nat.add_le_add hcost h2
  · -- independence
    show LinearIndependent (ZMod 2) (fun i => gkBits (w'' i).2)
    rw [hbits]
    have hind' : LinearIndependent (ZMod 2) c' := by
      have h := hind.map' (gkCircLin G) (LinearMap.ker_eq_bot.mpr (gkCircLin_injective G))
      have he : (⇑(gkCircLin G) ∘ fun i => gkBits (w i).2) = c' := funext fun i => (hc'i i).symm
      rwa [he] at h
    exact gkr_linearIndependent_add_smul c' R μ hμR hind'
  · -- commutation
    intro i j
    show gkSymp (gkBits (w'' i).2) (gkBits (w'' j).2) = 0
    rw [hw'', hw'']
    show gkSymp (c' i + μ i • c' R) (c' j + μ j • c' R) = 0
    simp only [gkSymp_add_left, gkSymp_add_right, gkSymp_smul_left, gkSymp_smul_right, hcomm',
      mul_zero, add_zero]
  · -- pivot rows
    intro j hj
    show gkBits (w'' j).2 = gkZVec (Function.update piv R k j)
    rw [hw'']
    by_cases hjR : j = R
    · rw [hjR, Function.update_self, hc''R, hc'R]
    · have hjr := hlt j hj hjR
      have hμj : μ j = 0 := by
        rw [hμne j hjR, hc'piv j hjr, gkr_zvec_ne (piv j) k (hkpiv j hjr), Prod.snd_zero]
      rw [Function.update_of_ne hjR]
      show c' j + μ j • c' R = _
      rw [hμj, zero_smul, add_zero, hc'piv j hjr]
  · -- cleared pivot columns
    intro i j hj hij
    show gkBits (w'' i).2 (Function.update piv R k j) = 0
    rw [hw'']
    by_cases hjR : j = R
    · have hiR : i ≠ R := fun h => hij (h.trans hjR.symm)
      rw [hjR, Function.update_self]
      show c' i k + μ i • c' R k = 0
      rw [hc'R, gkr_zvec_self, hμne i hiR]
      exact gkr_clear_pivot _ (hxk i)
    · have hjr := hlt j hj hjR
      rw [Function.update_of_ne hjR]
      show c' i (piv j) + μ i • c' R (piv j) = 0
      have hz : c i (piv j) = 0 := hzero i j hjr hij
      rw [hc'loc i j hjr, hz, hc'R,
        gkr_zvec_ne k (piv j) (Ne.symm (hkpiv j hjr)), smul_zero, add_zero]
  · -- stabilization
    intro ψ hψ i
    show gkPauliMat (w'' i) *ᵥ (gkCircuitMat (C ++ G) *ᵥ ψ) = gkCircuitMat (C ++ G) *ᵥ ψ
    have hφ := gkStabilizer_tracking G (gkCircuitMat C *ᵥ ψ) w (hstab ψ hψ)
    rw [gkCircuitMat_append, ← Matrix.mulVec_mulVec]
    show gkPauliMat (if i ≠ R ∧ gkZb ((w' i).2 k) = 1 then gkTimes (w' i) (w' R) else w' i) *ᵥ _
      = _
    split_ifs
    · rw [gkTimes_mat, ← Matrix.mulVec_mulVec, hφ R, hφ i]
    · exact hφ i

private theorem gkElimUpTo_inv (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
    (hComm : ∀ i j, gkSymp (gkBits (p i)) (gkBits (p j)) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (p i)) :
    ∀ r, r ≤ n → GkElimInv s p r (gkElimUpTo s p r)
  | 0, _ => by
    refine ⟨by simp [gkElimUpTo, gkElimInit], by simp [gkElimUpTo, gkElimInit], hIndep, hComm,
      fun j hj => absurd hj (Nat.not_lt_zero _), fun _ j hj => absurd hj (Nat.not_lt_zero _),
      fun ψ hψ i => ?_⟩
    simpa [gkElimUpTo, gkElimInit, gkCircuitMat] using hψ i
  | r + 1, h => by
    have hr : r < n := by omega
    rw [gkElimUpTo, dif_pos hr]
    exact gkElimStep_inv s p r hr _ (gkElimUpTo_inv s p hComm hIndep r (by omega))

/-! ### Reading off the basis state -/

private lemma gk_pivotZ_mulVec (z : ZMod 4) (k : Fin n) (v : (Fin n → Fin 2) → ℂ)
    (b : Fin n → Fin 2) :
    (gkPauliMat (z, fun i => if i = k then (3 : Fin 4) else 0) *ᵥ v) b =
      gkPhase z * (if b k = 0 then 1 else -1) * v b := by
  have hoff : ∀ d, d ≠ b →
      gkPauliString (fun i => if i = k then (3 : Fin 4) else 0) b d = 0 := by
    intro d hd
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ d j := by
      by_contra hcon
      push Not at hcon
      exact hd (funext hcon).symm
    simp only [gkPauliString, gkTensor, Matrix.of_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    generalize b j = u at hj
    generalize d j = w at hj
    by_cases hjk : j = k <;> simp only [hjk, ite_true, ite_false] <;>
      fin_cases u <;> fin_cases w <;> simp_all [gkSigma]
  have hdiag : gkPauliString (fun i => if i = k then (3 : Fin 4) else 0) b b =
      if b k = 0 then 1 else -1 := by
    simp only [gkPauliString, gkTensor, Matrix.of_apply]
    rw [Fintype.prod_eq_single k]
    · simp only [ite_true]
      generalize b k = u
      fin_cases u <;> simp [gkSigma]
    · intro j hjk
      simp only [hjk, ite_false]
      generalize b j = u
      fin_cases u <;> simp [gkSigma]
  simp only [Matrix.mulVec, dotProduct, gkPauliMat, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b (fun d _ hd => by rw [hoff d hd]; ring) (by simp), hdiag]

private lemma gk_pivotZ_support (z : ZMod 4) (k : Fin n) (v : (Fin n → Fin 2) → ℂ)
    (hStab : gkPauliMat (z, fun i => if i = k then (3 : Fin 4) else 0) *ᵥ v = v)
    (b : Fin n → Fin 2) (hb : v b ≠ 0) : b k = if z = 2 then 1 else 0 := by
  have h := congrFun hStab b
  rw [gk_pivotZ_mulVec] at h
  have h1 : gkPhase z * (if b k = 0 then 1 else -1) = 1 :=
    mul_right_cancel₀ hb (by rw [h, one_mul])
  have hI : (Complex.I : ℂ) ≠ 1 ∧ (Complex.I : ℂ) ≠ -1 ∧ -Complex.I ≠ (1 : ℂ) ∧
      -Complex.I ≠ (-1 : ℂ) ∧ (-1 : ℂ) ≠ 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> norm_num [Complex.ext_iff] at h
  have hv : z.val < 4 := ZMod.val_lt z
  have hz : z = (z.val : ZMod 4) := (ZMod.natCast_zmod_val z).symm
  generalize b k = u at h1 ⊢
  unfold gkPhase at h1
  generalize z.val = m at h1 hv hz
  subst hz
  interval_cases m <;> fin_cases u <;> simp_all [pow_succ] <;> decide

/-! ### Main results -/

/-- **(QI-125.4) Counted compilation of a stabilizer tableau.** For `n` pairwise commuting,
binary-independent signed Pauli generators on `n` qubits, the computable compiler
`gkTableauCompile` returns a Clifford circuit `Q` of at most `15 n²` gates and a bit string `a`
using at most `6 n³ + 23 n²` counted operations, such that `Q|a⟩` is stabilized by every
generator and every vector stabilized by every generator is a multiple of `Q|a⟩`. -/
theorem gk_tableau_compile (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
    (hComm : ∀ i j, gkSymp (gkBits (p i)) (gkBits (p j)) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (p i)) :
    (gkTableauCompile s p).1.length ≤ 15 * n ^ 2 ∧
      (gkTableauCompile s p).2.2 ≤ 6 * n ^ 3 + 23 * n ^ 2 ∧
      (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ
          (gkCircuitMat (gkTableauCompile s p).1 *ᵥ gkBasisVec (gkTableauCompile s p).2.1) =
        gkCircuitMat (gkTableauCompile s p).1 *ᵥ gkBasisVec (gkTableauCompile s p).2.1) ∧
      ∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
        ∃ c : ℂ, ψ = c • (gkCircuitMat (gkTableauCompile s p).1 *ᵥ
          gkBasisVec (gkTableauCompile s p).2.1) := by
  obtain ⟨hlen, hcost, -, -, hpiv, hzero, hstab⟩ :=
    gkElimUpTo_inv s p hComm hIndep n le_rfl
  set st := gkElimUpTo s p n with hst
  obtain ⟨C, w, piv, t⟩ := st
  dsimp only at hlen hcost hpiv hzero hstab
  have hall : ∀ j, gkBits (w j).2 = gkZVec (piv j) := fun j => hpiv j j.2
  have hinj : Function.Injective piv := by
    intro i j hij
    by_contra hne
    have h0 := hzero i j j.2 hne
    rw [hall i, ← hij, gkr_zvec_self] at h0
    exact absurd h0 (by decide)
  have hlabel : ∀ j, w j = ((w j).1, fun i => if i = piv j then (3 : Fin 4) else 0) :=
    fun j => Prod.ext rfl (gkBits_injective (by rw [hall j, gkr_bits_zlabel]))
  let a := gkSolveLabel (C, w, piv, t)
  have hsol : ∀ k, ∃ j, piv j = k ∧ a k = if (w j).1 = 2 then 1 else 0 := by
    intro k
    obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hinj) k
    cases hf : (List.finRange n).find? (fun j => decide (piv j = k)) with
    | none =>
      exfalso
      have h := List.find?_eq_none.mp hf j (List.mem_finRange j)
      simp [hj] at h
    | some j' =>
      refine ⟨j', by simpa using List.find?_some hf, ?_⟩
      show gkSolveLabel (C, w, piv, t) k = _
      simp only [gkSolveLabel, hf]
  have hU : (gkCircuitMat C)ᴴ * gkCircuitMat C = 1 := gkCircuitMat_unitary C
  obtain ⟨hQ, hQlen⟩ := gkDecoder_spec C
  have hcompile : gkTableauCompile s p = (gkDecoder C, a, t + n * n + 3 * C.length) := by
    simp only [gkTableauCompile, ← hst]; rfl
  -- uniqueness
  have huniq : ∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
      ∃ c : ℂ, ψ = c • (gkCircuitMat (gkDecoder C) *ᵥ gkBasisVec a) := by
    intro ψ hψ
    have hφ := hstab ψ hψ
    have hrep : gkCircuitMat C *ᵥ ψ = (gkCircuitMat C *ᵥ ψ) a • gkBasisVec a := by
      funext b
      by_cases hb : (gkCircuitMat C *ᵥ ψ) b = 0
      · by_cases hba : b = a
        · subst hba; simp [gkBasisVec]
        · simp [gkBasisVec, hba, hb]
      · have hbA : b = a := by
          funext k
          obtain ⟨j, hj, hak⟩ := hsol k
          have hs := hφ j
          rw [hlabel j] at hs
          rw [hak, ← hj]
          exact gk_pivotZ_support _ _ _ hs b hb
        subst hbA
        simp [gkBasisVec]
    refine ⟨(gkCircuitMat C *ᵥ ψ) a, ?_⟩
    rw [hQ, ← Matrix.mulVec_smul, ← hrep, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [hcompile]
  refine ⟨?_, ?_, ?_, huniq⟩
  · calc (gkDecoder C).length ≤ 3 * C.length := hQlen
      _ ≤ 3 * (n * (5 * n)) := Nat.mul_le_mul_left 3 hlen
      _ = 15 * n ^ 2 := by ring
  · show t + n * n + 3 * C.length ≤ 6 * n ^ 3 + 23 * n ^ 2
    have h1 : 3 * C.length ≤ 3 * (n * (5 * n)) := Nat.mul_le_mul_left 3 hlen
    have h2 : t ≤ n * (6 * n ^ 2 + 7 * n) := hcost
    nlinarith
  · -- existence, from QI-125.2
    obtain ⟨Q0, a0, -, hQ0, -⟩ := gk_tableau_preparation s p hComm hIndep
    obtain ⟨c, hc⟩ := huniq _ hQ0
    have hne : gkCircuitMat Q0 *ᵥ gkBasisVec a0 ≠ 0 := by
      intro h0
      have h1 : ((gkCircuitMat Q0)ᴴ * gkCircuitMat Q0) a0 a0 = 1 := by
        rw [gkCircuitMat_unitary Q0, Matrix.one_apply_eq]
      rw [Matrix.mul_apply] at h1
      have h2 : ∀ b, gkCircuitMat Q0 b a0 = 0 := fun b => by
        have := congrFun h0 b
        rwa [gk_mulVec_basisVec] at this
      simp [h2] at h1
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hne hc
    have hrep : gkCircuitMat (gkDecoder C) *ᵥ gkBasisVec a =
        c⁻¹ • (gkCircuitMat Q0 *ᵥ gkBasisVec a0) := by
      rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    intro i
    rw [hrep, Matrix.mulVec_smul, hQ0 i]

/-- **(QI-125.5) Path weight from the sampler's history.** The path weight of the sequential
sampler, started from history `hist` with weight `w`, satisfies
`weight · 2^{|final history|} = w · 2^{|hist|}`: each random outcome adds one history word and
halves the weight, each deterministic one does neither. -/
theorem gkPathWeight_eq_two_pow (C : List (GkGate n)) (hist : List (GkWord n))
    (xs : List (GkObs n × Bool)) (w : ℝ) :
    gkPathWeight C hist xs w * 2 ^ (gkRun C hist xs).2.1.length = w * 2 ^ hist.length := by
  induction xs generalizing hist w with
  | nil => simp [gkPathWeight, gkRun]
  | cons xb xs ih =>
    obtain ⟨x, b⟩ := xb
    simp only [gkPathWeight, gkRun]
    cases hp : gkPivot (gkPull C hist (gkSigned x)) with
    | none =>
      have hs : ∀ coin, gkSample C hist x coin =
          (decide ((gkPull C hist (gkSigned x)).1 ≠ 0), hist) := fun coin => by
        simp [gkSample, hp]
      rw [hs, hs, hs, if_pos rfl]
      exact ih hist w
    | some j =>
      have hs : ∀ coin, gkSample C hist x coin =
          (coin, gkTimes (gkWithBit coin (gkPull C hist (gkSigned x))) (gkPivotZ j) :: hist) :=
        fun coin => by simp [gkSample, hp]
      rw [hs, hs, hs, if_neg (by simp), ih, List.length_cons, pow_succ]
      ring

/-- **(QI-125.6) Gottesman–Knill with tableau input, as a counted algorithm.** For `n` pairwise
commuting, binary-independent signed Pauli generators on `n` qubits, a Clifford circuit `P` and
signed Pauli measurements `xs` (with fair coins), the computable procedure `gkTableauSimulate`
returns one outcome per measurement and an exponent `k`, uses at most
`6n³ + 23n² + n + 3(4n + 15n² + |P|) + |xs| (9 (4n + 15n² + |P|) + 2|xs|(n+1))` counted
operations, and for every normalized state `ψ` stabilized by the tableau the projected state of
the returned outcomes applied to `Pψ` has squared norm `2^{-k}` (the joint Born probability). -/
theorem gottesmanKnill_tableauAlgorithm (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
    (hComm : ∀ i j, gkSymp (gkBits (p i)) (gkBits (p j)) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (p i))
    (P : List (GkGate n)) (xs : List (GkObs n × Bool)) :
    (gkTableauSimulate s p P xs).1.length = xs.length ∧
      (gkTableauSimulate s p P xs).2.2 ≤ 6 * n ^ 3 + 23 * n ^ 2 + n +
        3 * (4 * n + 15 * n ^ 2 + P.length) +
        xs.length * (9 * (4 * n + 15 * n ^ 2 + P.length) + 2 * xs.length * (n + 1)) ∧
      ∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
        (∑ b, star (ψ b) * ψ b) = 1 →
        ∃ W : GkOp n,
          gkProjected xs (gkTableauSimulate s p P xs).1 (gkCircuitMat P * gkStateCol ψ) =
            W * gkZeroCol n ∧
          (∑ i, star (W i 0) * W i 0) = 1 / 2 ^ (gkTableauSimulate s p P xs).2.1 := by
  obtain ⟨hQlen, hcost, -, huniq⟩ := gk_tableau_compile s p hComm hIndep
  set Q := (gkTableauCompile s p).1 with hQdef
  set a := (gkTableauCompile s p).2.1 with hadef
  obtain ⟨hl, hrun, V, hV, hw⟩ := gottesmanKnill_cliffordPrepared a Q P xs
  set Cd := gkDecoder (gkBasisPrep a ++ (Q ++ P)) with hCd
  have hsim : gkTableauSimulate s p P xs = ((gkRun Cd [] xs).1, (gkRun Cd [] xs).2.1.length,
      (gkTableauCompile s p).2.2 + (n + 3 * (gkBasisPrep a ++ (Q ++ P)).length) +
        (gkRun Cd [] xs).2.2) := rfl
  rw [hsim]
  refine ⟨hl, ?_, ?_⟩
  · have hprep := (gk_basis_preparation a).2
    have hcirc : (gkBasisPrep a ++ (Q ++ P)).length ≤ 4 * n + 15 * n ^ 2 + P.length := by
      simp only [List.length_append]
      omega
    have hrun' : (gkRun Cd [] xs).2.2 ≤
        xs.length * (9 * (4 * n + 15 * n ^ 2 + P.length) + 2 * xs.length * (n + 1)) :=
      hrun.trans (by gcongr)
    dsimp only
    omega
  · intro ψ hψ hnorm
    obtain ⟨c, hc⟩ := huniq ψ hψ
    have hcc : star c * c = 1 := by
      have hUQ : ((gkCircuitMat Q)ᴴ * gkCircuitMat Q) a a = 1 := by
        rw [gkCircuitMat_unitary Q, Matrix.one_apply_eq]
      rw [← hnorm, hc, ← mul_one (star c * c), ← hUQ, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, gk_mulVec_basisVec, Matrix.conjTranspose_apply,
        star_mul']
      ring
    have hpw : (gkPathWeight Cd [] xs 1 : ℂ) = 1 / 2 ^ (gkRun Cd [] xs).2.1.length := by
      have h := gkPathWeight_eq_two_pow Cd [] xs 1
      simp only [List.length_nil, pow_zero, mul_one] at h
      have h2 : (2 : ℝ) ^ (gkRun Cd [] xs).2.1.length ≠ 0 := by positivity
      rw [eq_div_iff (by exact_mod_cast h2)]
      exact_mod_cast h
    refine ⟨c • V, ?_, ?_⟩
    · rw [hc, gkStateCol_smul_basis, Matrix.mul_smul, gkProjected_smul, hV, Matrix.smul_mul]
    · rw [← hpw, ← hw, ← one_mul (∑ i, star (V i 0) * V i 0), ← hcc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, star_mul']
      ring

end Coelestis.QuantumInformation
