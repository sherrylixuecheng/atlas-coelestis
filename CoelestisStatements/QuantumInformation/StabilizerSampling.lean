import CoelestisStatements.QuantumInformation.StabilizerUpdateCost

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

theorem gkTimes_mat (a b : GkWord n) :
    gkPauliMat (gkTimes a b) = gkPauliMat a * gkPauliMat b := by
  sorry

theorem gkBranch_start (C : List (GkGate n)) : GkBranch C [] (gkCircuitMat C)ᴴ 1 := by
  sorry

variable {C : List (GkGate n)} {hist : List (GkWord n)} {W : GkOp n} {w : ℝ}

/-- Two equally likely coins either agree, with the opposite projector zero,
or yield both signs with half the incoming weight. The returned history
represents the exact projected ket in either case. -/
theorem gkSample_spec (h : GkBranch C hist W w) (x : GkObs n) (coin : Bool) :
    let r := gkSample C hist x coin
    let fixed := (gkSample C hist x false).1 = (gkSample C hist x true).1
    ∃ V : GkOp n, GkBranch C r.2 V (if fixed then w else w / 2) ∧
      gkProject x r.1 * (W * gkZeroCol n) = V * gkZeroCol n ∧
      (fixed → gkProject x (!r.1) * (W * gkZeroCol n) = 0) := by
  sorry

/-- The zero-column Gram entry is the actual squared norm of the branch. -/
theorem gkBranch_weight (h : GkBranch C hist W w) :
    (∑ i, star (W i 0) * W i 0) = (w : ℂ) := by
  sorry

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
  sorry


/-- Compile the inverse of a preparation circuit. S† = S³. -/
def gkUndo : GkGate n → List (GkGate n)
  | .s j => [.s j, .s j, .s j]
  | g => [g]

def gkDecoder (C : List (GkGate n)) := C.reverse.flatMap gkUndo

theorem gkDecoder_spec (C : List (GkGate n)) :
    gkCircuitMat (gkDecoder C) = (gkCircuitMat C)ᴴ ∧ (gkDecoder C).length ≤ 3 * C.length := by
  sorry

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
  sorry

/-- Start at |0…0⟩, prepare with a forward circuit and sample a list of observables.
Each supplied bit is interpreted as an independent fair coin when needed. -/
theorem gkPrepared_sampling (P : List (GkGate n)) (xs : List (GkObs n × Bool)) :
    let C := gkDecoder P
    let r := gkRun C [] xs
    r.1.length = xs.length ∧
    r.2.2 ≤ xs.length * (9 * P.length + 2 * xs.length * (n + 1)) ∧
    ∃ V : GkOp n, gkProjected xs r.1 (gkCircuitMat P * gkZeroCol n) = V * gkZeroCol n ∧
      (∑ i, star (V i 0) * V i 0) = (gkPathWeight C [] xs 1 : ℂ) := by
  sorry

end Coelestis.QuantumInformation
