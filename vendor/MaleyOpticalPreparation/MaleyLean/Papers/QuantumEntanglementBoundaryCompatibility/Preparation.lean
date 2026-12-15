/- Opposite-port preparation in the calibrated real phase convention.
   Optical order EE, EL, LE, LL. Spin order up/up, up/down, down/up, down/down.
   Scales in names are denominators. Only the accepted output patterns
   are needed here. Each has distinct modes and unit Fock norm. -/
import Std

namespace MaleyLean.Papers.QuantumEntanglementBoundaryCompatibility.Preparation

abbrev Index := Fin 4

def sum4 (f : Index → Int) : Int := f 0 + f 1 + f 2 + f 3

/-- Site order A, B. A true bit means late for bins and down for spins. -/
def siteA (i : Index) : Bool := decide (2 ≤ i.val)
def siteB (i : Index) : Bool := decide (i.val % 2 = 1)

/-- A bright (up) component emits early. The pi pulse interchanges the
    spin states and the second excitation addresses the new bright state. -/
def emitsEarly (initialDown : Bool) : Bool := !initialDown
def finalDown (initialDown : Bool) : Bool := !initialDown
def emitsLate (initialDown : Bool) : Bool := !(finalDown initialDown)

theorem local_emission (d : Bool) :
    emitsEarly d = !(emitsLate d) ∧
    finalDown d = !(emitsLate d) := by
  cases d <;> decide

/-- The two local input amplitudes are both 1/sqrt(2) after dropping
    the common phase on the opposite-bin subspace. -/
def localEntry (late down : Bool) : Int :=
  (if emitsLate false = late ∧ finalDown false = down then 1 else 0) +
  (if emitsLate true = late ∧ finalDown true = down then 1 else 0)

theorem bin_to_spin (late down : Bool) :
    localEntry late down = if down = !late then 1 else 0 := by
  cases late <;> cases down <;> decide

def productInput2 (i s : Index) : Int :=
  localEntry (siteA i) (siteA s) * localEntry (siteB i) (siteB s)

/-- Splitter coefficient with the 1/sqrt(2) suppressed.
    The minus occurs only from input B to output d. -/
def splitter (fromB outputD : Bool) : Int :=
  if fromB && outputD then -1 else 1

/-- Port denotes the early output (false for c, true for d).
    Each late photon must take the other port. -/
def acceptedRow (port : Bool) : Fin 4 → Int := fun i =>
  if siteA i = siteB i then 0
  else splitter false (if siteA i then !port else port) *
       splitter true (if siteB i then !port else port)

theorem accepted_rows :
    (acceptedRow false 0, acceptedRow false 1, acceptedRow false 2, acceptedRow false 3) =
      (0,-1,1,0) ∧
    (acceptedRow true 0, acceptedRow true 1, acceptedRow true 2, acceptedRow true 3) =
      (0,1,-1,0) := by decide

theorem accepted_flip :
    ∀ i : Index, acceptedRow true i = -acceptedRow false i := by
  decide

/-- Numerators of the optical effect on the coherent two-bin space. -/
def effect4 (i j : Index) : Int :=
  acceptedRow false i * acceptedRow false j + acceptedRow true i * acceptedRow true j

theorem optical_effect :
    ∀ i j : Index, effect4 i j = 2 * acceptedRow false i * acceptedRow false j := by
  decide

/-- Contract the optical bra against the product source. -/
def branch4 (port : Bool) (s : Index) : Int :=
  sum4 fun i => acceptedRow port i * productInput2 i s

def singlet (s : Index) : Int := if s = 1 then 1 else if s = 2 then -1 else 0

theorem spin_branches :
    ∀ s : Index, branch4 false s = singlet s ∧ branch4 true s = -singlet s := by
  decide

/-- With an orthogonal emitter record, the marker bit identifies whether
    A supplied the late photon. Otherwise both alternatives use mode false. -/
def taggedRow (marked port mode : Bool) (i : Index) : Int :=
  if (marked && siteA i) = mode then acceptedRow port i else 0

def taggedBranch4 (marked port mode : Bool) (s : Index) : Int :=
  sum4 fun i => taggedRow marked port mode i * productInput2 i s

theorem common_mode :
    ∀ (port : Bool) (s : Index), taggedBranch4 false port false s = branch4 port s ∧
      taggedBranch4 false port true s = 0 := by
  decide

/-- Trace the orthogonal marker components for one fixed record. -/
def pattern16 (marked port : Bool) (s t : Index) : Int :=
  taggedBranch4 marked port false s * taggedBranch4 marked port false t +
  taggedBranch4 marked port true s * taggedBranch4 marked port true t

def patternWeight16 (marked port : Bool) : Int :=
  sum4 fun s => pattern16 marked port s s

/-- The two resolved records are distinct, so their matrices add. -/
def accepted16 (marked : Bool) (s t : Index) : Int :=
  pattern16 marked false s t + pattern16 marked true s t

def total16 (marked : Bool) : Int := sum4 fun s => accepted16 marked s s

theorem pattern_and_total_weights :
    ∀ (marked : Bool), patternWeight16 marked false = 2 ∧
      patternWeight16 marked true = 2 ∧ total16 marked = 4 := by
  decide

/-- Numerator of the normalized spin density over denominator two. -/
def density2 (marked : Bool) (s t : Index) : Int :=
  if marked && decide (s ≠ t) then 0 else singlet s * singlet t

theorem normalized_spin :
    ∀ (marked : Bool) (s t : Index),
      2 * accepted16 marked s t = total16 marked * density2 marked s t := by
  decide

theorem normalized_singlet (s t : Index) :
    2 * accepted16 false s t = total16 false * (singlet s * singlet t) :=
  normalized_spin false s t

theorem orthogonal_marker :
    ∀ (s t : Index), density2 true s t =
      if s = t ∧ (s = 1 ∨ s = 2) then 1 else 0 := by
  decide

/-- Matrix entries of twice a signed Pauli effect, in up/down order.
    Outcome false means plus and true means minus. -/
inductive Axis where | X | Y | Z deriving DecidableEq

def sign (negative : Bool) : Int := if negative then -1 else 1

def effectRe2 (axis : Axis) (negative row col : Bool) : Int :=
  (if row = col then 1 else 0) + sign negative *
  match axis with
  | .X => if row = col then 0 else 1
  | .Y => 0
  | .Z => if row = col then sign row else 0

def effectIm2 (axis : Axis) (negative row col : Bool) : Int :=
  match axis with
  | .Y => if row = col then 0 else sign negative * sign col
  | _ => 0

/-- Real and imaginary parts of the trace against the two local effects.
    One factor two comes from the state and one from each effect. -/
def spinCell8 (marked : Bool) (x y : Axis) (a b : Bool) : Int × Int :=
  let ar := fun s t => effectRe2 x a (siteA t) (siteA s)
  let ai := fun s t => effectIm2 x a (siteA t) (siteA s)
  let br := fun s t => effectRe2 y b (siteB t) (siteB s)
  let bi := fun s t => effectIm2 y b (siteB t) (siteB s)
  (sum4 fun s => sum4 fun t =>
      density2 marked s t * (ar s t * br s t - ai s t * bi s t),
   sum4 fun s => sum4 fun t =>
      density2 marked s t * (ar s t * bi s t + ai s t * br s t))

theorem pauli_cells (marked : Bool) (x y : Axis) (a b : Bool) :
    spinCell8 marked x y a b =
      (2 * (1 - sign a * sign b * (if x = y ∧ (marked = false ∨ x = .Z) then 1 else 0)), 0) := by
  cases marked <;> cases x <;> cases y <;> cases a <;> cases b <;> decide

theorem local_marginals (marked : Bool) (x y : Axis) (a : Bool) :
    (spinCell8 marked x y a false).1 + (spinCell8 marked x y a true).1 = 4 ∧
    (spinCell8 marked x y false a).1 + (spinCell8 marked x y true a).1 = 4 := by
  simp only [pauli_cells]
  cases marked <;> cases x <;> cases y <;> cases a <;> decide

def equalSigns8 (marked : Bool) (axis : Axis) : Int :=
  (spinCell8 marked axis axis false false).1 + (spinCell8 marked axis axis true true).1

theorem marker_control :
    equalSigns8 false .Z = 0 ∧ equalSigns8 true .Z = 0 ∧
    equalSigns8 false .X = 0 ∧ equalSigns8 true .X = 4 := by
  decide

/-- Optical calibration uses known bin inputs with no spins. -/
def opticalWeight4 (marked : Bool) (v : Index → Int) : Int :=
  let amp := fun port mode => sum4 fun i => taggedRow marked port mode i * v i
  let weight := fun port => amp port false * amp port false + amp port true * amp port true
  weight false + weight true

def basis (j : Index) (i : Index) : Int := if i = j then 1 else 0

theorem basis_rates :
    ∀ marked : Bool, (opticalWeight4 marked (basis 0), opticalWeight4 marked (basis 1),
      opticalWeight4 marked (basis 2), opticalWeight4 marked (basis 3)) = (0,2,2,0) := by
  decide

/-- The product plus input has four entries 1/2. For its all-ones
    numerator vector the probability denominator is 4 times 2^2 = 16. -/
theorem plus_probe :
    opticalWeight4 false (fun _ => 1) = 0 ∧ opticalWeight4 true (fun _ => 1) = 4 := by
  decide

end MaleyLean.Papers.QuantumEntanglementBoundaryCompatibility.Preparation
