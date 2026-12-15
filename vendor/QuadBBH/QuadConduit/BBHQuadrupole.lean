/-
Copyright (c) 2026 Alexander Stephen Donahue.
SPDX-License-Identifier: Apache-2.0
-/
module

/-!
# Exact Algebraic Theory of the Quadirectional BBH Topological Quadrupole Conduit

100% constructive, zero-Mathlib, ZERO-`Classical.choice` Lean 4.35.0 formalization of the
4-band Benalcazar-Bernevig-Hughes (BBH, *Science* 2017) second-order topological
quadrupole insulator extruded into a non-circular 4-hinge quantum waveguide conduit.
-/

@[expose] public section

namespace QuadConduit.BBH

/-- Exact Gaussian integers `ℤ[i]` represented as pairs `(re, im) : Int × Int`. -/
structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def negOne : GInt := ⟨-1, 0⟩
def imUnit : GInt := ⟨0, 1⟩
def negImUnit : GInt := ⟨0, -1⟩
def ofInt (x : Int) : GInt := ⟨x, 0⟩

def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def smul (c : Int) (a : GInt) : GInt := ⟨c * a.re, c * a.im⟩

end GInt

abbrev Mat4 := Fin 4 → Fin 4 → GInt

def matAdd (A B : Mat4) : Mat4 := fun i j => GInt.add (A i j) (B i j)
def matSmul (c : Int) (A : Mat4) : Mat4 := fun i j => GInt.smul c (A i j)
def matId : Mat4 := fun i j => if i = j then GInt.one else GInt.zero
def matZero : Mat4 := fun _ _ => GInt.zero
def matDag (A : Mat4) : Mat4 := fun i j => GInt.conj (A j i)
def matTrans (A : Mat4) : Mat4 := fun i j => A j i

def matMul (A B : Mat4) : Mat4 := fun i j =>
  GInt.add
    (GInt.add (GInt.mul (A i 0) (B 0 j)) (GInt.mul (A i 1) (B 1 j)))
    (GInt.add (GInt.mul (A i 2) (B 2 j)) (GInt.mul (A i 3) (B 3 j)))

def antiComm (A B : Mat4) : Mat4 := matAdd (matMul A B) (matMul B A)

def gamma1 : Mat4
  | 0, 3 => GInt.imUnit | 1, 2 => GInt.imUnit
  | 2, 1 => GInt.negImUnit | 3, 0 => GInt.negImUnit
  | _, _ => GInt.zero

def gamma2 : Mat4
  | 0, 3 => GInt.one | 1, 2 => GInt.negOne
  | 2, 1 => GInt.negOne | 3, 0 => GInt.one
  | _, _ => GInt.zero

def gamma3 : Mat4
  | 0, 2 => GInt.imUnit | 1, 3 => GInt.negImUnit
  | 2, 0 => GInt.negImUnit | 3, 1 => GInt.imUnit
  | _, _ => GInt.zero

def gamma4 : Mat4
  | 0, 2 => GInt.one | 1, 3 => GInt.one
  | 2, 0 => GInt.one | 3, 1 => GInt.one
  | _, _ => GInt.zero

def gamma5 : Mat4
  | 0, 0 => GInt.one | 1, 1 => GInt.one
  | 2, 2 => GInt.negOne | 3, 3 => GInt.negOne
  | _, _ => GInt.zero

def gammaMat : Fin 5 → Mat4
  | ⟨0, _⟩ => gamma1
  | ⟨1, _⟩ => gamma2
  | ⟨2, _⟩ => gamma3
  | ⟨3, _⟩ => gamma4
  | ⟨4, _⟩ => gamma5

/-- **Theorem 3.1 (Exact 5-Generator BBH Clifford Algebra — ZERO `Classical.choice`!):** -/
theorem bbh_clifford_hermitian_and_anticomm :
    (∀ a : Fin 5, ∀ i j : Fin 4, matDag (gammaMat a) i j = gammaMat a i j) ∧
    (∀ a b : Fin 5, ∀ i j : Fin 4,
      antiComm (gammaMat a) (gammaMat b) i j =
      if a = b then matSmul 2 matId i j else matZero i j) := by
  decide

def hBBH (d1 d2 d3 d4 : Int) : Mat4 :=
  matAdd
    (matAdd (matSmul d1 gamma1) (matSmul d2 gamma2))
    (matAdd (matSmul d3 gamma3) (matSmul d4 gamma4))

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

/-- **Theorem 3.2 (Exact Chiral Symmetry — ZERO `Classical.choice`!):** -/
theorem bbh_chiral_anticommutation (d1 d2 d3 d4 : Int) (i j : Fin 4) :
    antiComm gamma5 (hBBH d1 d2 d3 d4) i j = GInt.zero := by
  revert j; revert i
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [antiComm, matAdd, matMul, matSmul, hBBH, gamma1, gamma2, gamma3, gamma4, gamma5,
          GInt.add, GInt.mul, GInt.smul, GInt.zero, GInt.one, GInt.negOne,
          GInt.imUnit, GInt.negImUnit] <;>
    (try constructor) <;> omega

/-- **Theorem 3.3 (Exact Symbolic Dirac Squaring / Band Dispersion Identity — ZERO `Classical.choice`!):**
    `H_BBH(d₁, d₂, d₃, d₄)² = (d₁² + d₂² + d₃² + d₄²) · I_4` identically for ALL integers. -/
theorem bbh_hamiltonian_sq_exact (d1 d2 d3 d4 : Int) (i j : Fin 4) :
    matMul (hBBH d1 d2 d3 d4) (hBBH d1 d2 d3 d4) i j =
    matSmul (d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4) matId i j := by
  revert j; revert i
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [matMul, matAdd, matSmul, matId, hBBH, gamma1, gamma2, gamma3, gamma4,
          GInt.add, GInt.mul, GInt.smul, GInt.zero, GInt.one, GInt.negOne,
          GInt.imUnit, GInt.negImUnit, Int.neg_mul, Int.mul_neg, Int.neg_neg] <;>
    (try constructor) <;>
    (try rw [Int.mul_comm d4 d3]) <;>
    (try rw [Int.mul_comm d4 d2]) <;>
    (try rw [Int.mul_comm d4 d1]) <;>
    (try rw [Int.mul_comm d3 d2]) <;>
    (try rw [Int.mul_comm d3 d1]) <;>
    (try rw [Int.mul_comm d2 d1]) <;>
    omega

private theorem int_sq_nonneg (s : Int) : 0 ≤ s * s := by
  cases Int.le_total 0 s with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
      have h' : 0 ≤ -s := by omega
      have hp : 0 ≤ (-s) * (-s) := Int.mul_nonneg h' h'
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
      exact hp

private theorem int_diff_sq_identity (a b : Int) :
    (a - b) * (a + b) = a * a - b * b := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

private theorem ssh_expand_identity (γ lam c s S : Int) :
    ((γ * S + lam * c) * (γ * S + lam * c) + (lam * s) * (lam * s)) -
    ((lam - γ) * (lam - γ) * (S * S)) =
    lam * lam * (c * c + s * s - S * S) + (2 * γ * lam * S) * (c + S) := by
  have h1 : (γ * S + lam * c) * (γ * S + lam * c) =
      γ * γ * (S * S) + 2 * (γ * lam * (S * c)) + lam * lam * (c * c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have ha : (γ * S) * (γ * S) = γ * γ * (S * S) := by
      rw [Int.mul_assoc, ← Int.mul_assoc S γ S, Int.mul_comm S γ, Int.mul_assoc γ S S, ← Int.mul_assoc]
    have hb : (lam * c) * (lam * c) = lam * lam * (c * c) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c lam c, Int.mul_comm c lam, Int.mul_assoc lam c c, ← Int.mul_assoc]
    have hc : (γ * S) * (lam * c) = γ * lam * (S * c) := by
      rw [Int.mul_assoc, ← Int.mul_assoc S lam c, Int.mul_comm S lam, Int.mul_assoc lam S c, ← Int.mul_assoc]
    have hd : (lam * c) * (γ * S) = γ * lam * (S * c) := by
      rw [Int.mul_comm (lam * c) (γ * S), hc]
    rw [ha, hb, hc, hd]
    omega
  have h2 : (lam * s) * (lam * s) = lam * lam * (s * s) := by
    rw [Int.mul_assoc, ← Int.mul_assoc s lam s, Int.mul_comm s lam, Int.mul_assoc lam s s, ← Int.mul_assoc]
  have h3 : (lam - γ) * (lam - γ) * (S * S) =
      lam * lam * (S * S) - 2 * (γ * lam * (S * S)) + γ * γ * (S * S) := by
    have hsq : (lam - γ) * (lam - γ) = lam * lam - 2 * (γ * lam) + γ * γ := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm lam γ]
      omega
    rw [hsq, Int.add_mul, Int.sub_mul]
    have hm : 2 * (γ * lam) * (S * S) = 2 * (γ * lam * (S * S)) := Int.mul_assoc 2 (γ * lam) (S * S)
    rw [hm]
  have h4 : lam * lam * (c * c + s * s - S * S) =
      lam * lam * (c * c) + lam * lam * (s * s) - lam * lam * (S * S) := by
    rw [Int.mul_sub, Int.mul_add]
  have h5 : (2 * γ * lam * S) * (c + S) =
      2 * (γ * lam * (S * c)) + 2 * (γ * lam * (S * S)) := by
    rw [Int.mul_add]
    have ha : 2 * γ * lam * S * c = 2 * (γ * lam * (S * c)) := by
      rw [Int.mul_assoc 2 γ lam, Int.mul_assoc 2 (γ * lam) S, Int.mul_assoc 2 ((γ * lam) * S) c,
          Int.mul_assoc (γ * lam) S c]
    have hb : 2 * γ * lam * S * S = 2 * (γ * lam * (S * S)) := by
      rw [Int.mul_assoc 2 γ lam, Int.mul_assoc 2 (γ * lam) S, Int.mul_assoc 2 ((γ * lam) * S) S,
          Int.mul_assoc (γ * lam) S S]
    rw [ha, hb]
  rw [h1, h2, h3, h4, h5]
  omega

/-- Helper algebraic identity for 1D SSH/BBH channel squared dispersion (ZERO `Classical.choice`!). -/
theorem ssh_channel_lower_bound (γ lam c s S : Int)
    (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hS : 0 ≤ S)
    (hTrig : c * c + s * s = S * S) :
    (lam - γ) * (lam - γ) * (S * S) ≤
      (γ * S + lam * c) * (γ * S + lam * c) + (lam * s) * (lam * s) := by
  have hc_le : -S ≤ c := by
    have hsq : c * c ≤ S * S := by
      have hs0 : 0 ≤ s * s := int_sq_nonneg s
      omega
    by_cases hneg : c < -S
    · have hpos : 0 < (-c) - S := by omega
      have hsum : 0 < (-c) + S := by omega
      have hprod : 0 < ((-c) - S) * ((-c) + S) := Int.mul_pos hpos hsum
      have hid := int_diff_sq_identity (-c) S
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hid
      omega
    · omega
  have h2gl : 0 ≤ 2 * γ * lam * S := by
    have h1 : 0 ≤ 2 * γ := by omega
    have h2 : 0 ≤ 2 * γ * lam := Int.mul_nonneg h1 hlam
    exact Int.mul_nonneg h2 hS
  have hcs : 0 ≤ c + S := by omega
  have hprod : 0 ≤ (2 * γ * lam * S) * (c + S) := Int.mul_nonneg h2gl hcs
  have hexpand := ssh_expand_identity γ lam c s S
  rw [hTrig] at hexpand
  have hzero : S * S - S * S = 0 := by omega
  rw [hzero, Int.mul_zero, Int.zero_add] at hexpand
  omega

/-- **Theorem 3.4 (Exact 2D Brillouin-Zone Bulk Band-Gap Lower Bound — ZERO `Classical.choice`!):** -/
theorem bbh_bulk_gap_lower_bound (γ lam cx sx cy sy S : Int)
    (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hS : 0 ≤ S)
    (hTx : cx * cx + sx * sx = S * S)
    (hTy : cy * cy + sy * sy = S * S) :
    2 * ((lam - γ) * (lam - γ) * (S * S)) ≤
      (lam * sy) * (lam * sy) + (γ * S + lam * cy) * (γ * S + lam * cy) +
      (lam * sx) * (lam * sx) + (γ * S + lam * cx) * (γ * S + lam * cx) := by
  have hx := ssh_channel_lower_bound γ lam cx sx S hγ hlam hS hTx
  have hy := ssh_channel_lower_bound γ lam cy sy S hγ hlam hS hTy
  omega

/-- Exact rescaled integer topological corner/hinge wavefunction on the open non-circular
    BBH quadrant `(x, y) ∈ ℕ × ℕ`. -/
def cornerWave (γ lam : Int) (M x y : Nat) : Int :=
  (-γ) ^ (x + y) * lam ^ (M - (x + y))

/-- **Theorem 3.5 (Exact Zero-Energy Topological Corner/Hinge Eigenstate — ZERO `Classical.choice`!):** -/
theorem bbh_exact_corner_hinge_zero_mode (γ lam : Int) (M x y : Nat) (h : x + y + 1 ≤ M) :
    (γ * cornerWave γ lam M x y + lam * cornerWave γ lam M (x + 1) y = 0) ∧
    (γ * cornerWave γ lam M x y + lam * cornerWave γ lam M x (y + 1) = 0) := by
  unfold cornerWave
  have hxy1 : x + 1 + y = (x + y) + 1 := by omega
  have hxy2 : x + (y + 1) = (x + y) + 1 := by omega
  have hsub : M - (x + y) = (M - ((x + y) + 1)) + 1 := by omega
  rw [hxy1, hxy2, hsub]
  have hp1 : (-γ) ^ (x + y + 1) = (-γ) ^ (x + y) * (-γ) := Int.pow_succ (-γ) (x + y)
  have hp2 : lam ^ (M - (x + y + 1) + 1) = lam ^ (M - (x + y + 1)) * lam :=
    Int.pow_succ lam (M - (x + y + 1))
  rw [hp1, hp2]
  have hcore : ∀ A B : Int, γ * (A * (B * lam)) + lam * (A * (-γ) * B) = 0 := by
    intro A B
    have hL : γ * (A * (B * lam)) = A * B * (γ * lam) := by
      rw [← Int.mul_assoc A B lam, Int.mul_comm γ (A * B * lam), Int.mul_assoc (A * B) lam γ,
          Int.mul_comm lam γ]
    have hR : lam * (A * (-γ) * B) = -(A * B * (γ * lam)) := by
      rw [Int.mul_neg, Int.neg_mul, Int.mul_neg]
      have hpos : lam * (A * γ * B) = A * B * (γ * lam) := by
        rw [Int.mul_assoc A γ B, Int.mul_comm γ B, ← Int.mul_assoc A B γ,
            Int.mul_comm lam (A * B * γ), Int.mul_assoc (A * B) γ lam]
      rw [hpos]
    rw [hL, hR]
    omega
  exact ⟨hcore _ _, hcore _ _⟩

/-- **Theorem 3.6 (Exponential Topological Isolation Beats Classical Algebraic Crosstalk —
    ZERO `Classical.choice`!):** -/
theorem bbh_exponential_beats_algebraic_all_N :
    ∀ N : Nat, 3 ≤ N → N * N < 4 ^ (N - 1) := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
      by_cases hk : k < 3
      · have hk2 : k = 2 := by omega
        subst hk2
        decide
      · have hk3 : 3 ≤ k := by omega
        have hprev : k * k < 4 ^ (k - 1) := ih hk3
        have heq : k = (k - 1) + 1 := by omega
        have hpow : 4 ^ k = 4 * 4 ^ (k - 1) := by
          have hstep : 4 ^ k = 4 ^ ((k - 1) + 1) := congrArg (4 ^ ·) heq
          rw [hstep, Nat.pow_succ, Nat.mul_comm]
        have hstep : (k + 1) * (k + 1) ≤ 4 * (k * k) := by
          have hexp : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
          have hsq : 3 * k ≤ k * k := by
            have := Nat.mul_le_mul_right k hk3
            exact this
          omega
        have hstrict : 4 * (k * k) < 4 * 4 ^ (k - 1) :=
          Nat.mul_lt_mul_of_pos_left hprev (by decide)
        simpa [Nat.succ_sub_one, hpow] using Nat.lt_of_le_of_lt hstep hstrict

/-- Exact 4×4 non-reciprocal quadirectional chiral circulator scattering matrix `S_quad ∈ U(4)`. -/
def sQuad : Mat4
  | 0, 1 => GInt.one
  | 1, 2 => GInt.imUnit
  | 2, 3 => GInt.one
  | 3, 0 => GInt.negImUnit
  | _, _ => GInt.zero

/-- **Theorem 3.7 (Exact Quadirectional Unitary, Zero-Backscattering, Non-Reciprocal Order-4
    Topological Scattering Matrix — ZERO `Classical.choice`!):** -/
theorem quadirectional_scattering_unitary_zero_backscatter :
    (∀ i j : Fin 4, matMul (matDag sQuad) sQuad i j = matId i j) ∧
    (∀ i j : Fin 4, matMul sQuad (matDag sQuad) i j = matId i j) ∧
    (∀ j : Fin 4, sQuad j j = GInt.zero) ∧
    (∀ i j : Fin 4, matMul (matMul sQuad sQuad) (matMul sQuad sQuad) i j = matId i j) ∧
    (∃ i j : Fin 4, matMul sQuad sQuad i j ≠ matId i j) ∧
    (∃ i j : Fin 4, matTrans sQuad i j ≠ sQuad i j) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 1, by decide⟩

end QuadConduit.BBH
