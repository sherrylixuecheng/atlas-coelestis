import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# PP-26 · Charge quantization and anomaly cancellation in SU(5) grand unification

Georgi–Glashow SU(5) places one generation of Standard Model fermions in the representations
`5̄ ⊕ 10` of SU(5). This file proves the charge-quantization statements that follow from the
electric charge being a generator of SU(5), and the cancellation of the gauge anomaly of
`5̄ ⊕ 10` on diagonal generators.

## Setting and conventions

* The fundamental `5` has basis indices `Fin 5`. The standard embedding
  `SU(3) × SU(2) × U(1) ⊂ SU(5)` puts colour on the slots `0, 1, 2` and the weak doublet on the
  slots `3, 4`.
* The electric charge acts on the `5` as the real diagonal matrix `Q = diagonal q`. Being a
  generator of SU(5) means `trace Q = 0` (hypothesis `hTraceless`). Commuting with colour SU(3)
  means `q 0 = q 1 = q 2` (hypothesis `hColourBlind`; PP-26.1 derives it from commutation with
  the embedded symmetric colour generators, such as the Gell-Mann `λ₁`, `λ₄`, `λ₆`).
* The `5̄` is the dual of the `5`, so its charges are `-q i`. Its fields are assigned as
  `5̄ = (d^c, d^c, d^c, e, ν)`: the anti-down triplet on the colour slots, the electron on slot 3
  and the neutrino on slot 4.
* The `10 = Λ²5` has charges `q i + q j` for `i < j`. Its fields are assigned as
  `u^c` on colour–colour pairs, the up quark on (colour, 3), the down quark on (colour, 4) and
  the positron `e^c` on the pair (3, 4).
* The down quark is the antiparticle of `d^c`, so `Q(d) = -Q(d^c)`. The proton is `uud` and the
  neutron `udd`, with distinct colours, and their charges are the constituent sums.
* The neutrino is neutral (hypothesis `hNeutral : Q(ν) = 0`).

With these conventions the known answer is `q = (-1/3, -1/3, -1/3, 1, 0)` (the charges of
`(d, d, d, e⁺, ν̄)` in the `5`).

## Results

* PP-26.1: a diagonal charge commuting with the embedded symmetric colour generators is
  colour blind.
* PP-26.2: tracelessness gives `3 Q(d^c) + Q(e) + Q(ν) = 0` in the `5̄`.
* PP-26.3: with a neutral neutrino, `Q(d) = Q(e) / 3`.
* PP-26.4: the `10` then carries `Q(u) = -2 Q(e) / 3`, `Q(u^c) = -Q(u)`, `Q(e^c) = -Q(e)` and the
  down quark with the same charge `Q(e) / 3` as obtained from the `5̄`; in particular
  `Q(u) - Q(d) = Q(ν) - Q(e)` as in the weak doublet.
* PP-26.5: `Q(p) = -Q(e)` and `Q(n) = 0`.
* PP-26.6: for traceless diagonal generators `a, b, c` of `su(n)`, the symmetric cubic anomaly
  coefficient `Σ_R a b c` (trace over the weights of `R`) satisfies `A_{Λ²}(a,b,c) = (n - 4) A_n(a,b,c)`.
* PP-26.7: hence `A_{5̄} + A_{10} = 0` for all traceless diagonal generators of `su(5)`.

Proof sketch: the charge statements are linear algebra on five numbers. For the anomaly, the sum
over pairs `i < j` of a symmetric function is half the full double sum minus the diagonal; the
full double sum of `(a_i + a_j)(b_i + b_j)(c_i + c_j)` equals `2n Σ a b c` plus terms containing
a trace, which vanish.

## Not covered

Spontaneous symmetry breaking, proton decay, coupling unification, the derivation of the field
assignments (they are hypotheses of the model, not consequences), and the anomaly for
non-diagonal generators (every generator is unitarily conjugate to a diagonal one, but the
trace on `Λ²5` of a general generator is not formalized here). The anomaly coefficient is the
group-theoretic trace, not derived from triangle diagrams.

Catalogue propositions PP-26.1 to PP-26.7.
-/

namespace Coelestis.ParticlePhysics

open Matrix

/-! ### Field assignments -/

/-- The colour slot `c` of the `5` of SU(5) (slots `0, 1, 2`). -/
def gutColourSlot (c : Fin 3) : Fin 5 := Fin.castLE (by decide : 3 ≤ 5) c

/-- Charge of the `5̄` weight dual to slot `i` of the `5`, for the charge `diagonal q` on the `5`. -/
def gutFiveBarCharge (q : Fin 5 → ℝ) (i : Fin 5) : ℝ := -q i

/-- Charge of the `10 = Λ²5` weight on the pair of slots `i, j`. -/
def gutTenCharge (q : Fin 5 → ℝ) (i j : Fin 5) : ℝ := q i + q j

/-- Charge of the anti-down quark `d^c` of colour `c` (colour slot of the `5̄`). -/
def gutChargeAntiDown (q : Fin 5 → ℝ) (c : Fin 3) : ℝ := gutFiveBarCharge q (gutColourSlot c)

/-- Charge of the electron (slot 3 of the `5̄`). -/
def gutChargeElectron (q : Fin 5 → ℝ) : ℝ := gutFiveBarCharge q 3

/-- Charge of the neutrino (slot 4 of the `5̄`). -/
def gutChargeNeutrino (q : Fin 5 → ℝ) : ℝ := gutFiveBarCharge q 4

/-- Charge of the down quark of colour `c`, the antiparticle of `d^c`. -/
def gutChargeDown (q : Fin 5 → ℝ) (c : Fin 3) : ℝ := -gutChargeAntiDown q c

/-- Charge of the up quark of colour `c` (pair (colour `c`, 3) of the `10`). -/
def gutChargeUp (q : Fin 5 → ℝ) (c : Fin 3) : ℝ := gutTenCharge q (gutColourSlot c) 3

/-- Charge of the down quark of colour `c` as it appears in the `10` (pair (colour `c`, 4)). -/
def gutChargeDownInTen (q : Fin 5 → ℝ) (c : Fin 3) : ℝ := gutTenCharge q (gutColourSlot c) 4

/-- Charge of the anti-up quark `u^c` on the colour pair `c, c'` of the `10`. -/
def gutChargeAntiUp (q : Fin 5 → ℝ) (c c' : Fin 3) : ℝ :=
  gutTenCharge q (gutColourSlot c) (gutColourSlot c')

/-- Charge of the positron `e^c` (pair (3, 4) of the `10`). -/
def gutChargePositron (q : Fin 5 → ℝ) : ℝ := gutTenCharge q 3 4

/-- Charge of the proton `uud`, with colours 0, 1, 2. -/
def gutChargeProton (q : Fin 5 → ℝ) : ℝ := gutChargeUp q 0 + gutChargeUp q 1 + gutChargeDown q 2

/-- Charge of the neutron `udd`, with colours 0, 1, 2. -/
def gutChargeNeutron (q : Fin 5 → ℝ) : ℝ := gutChargeUp q 0 + gutChargeDown q 1 + gutChargeDown q 2

/-! ### Anomaly coefficients on diagonal generators -/

/-- The weights of `Λ²(n)`: pairs of slots `i < j`. -/
def antisymSqPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

/-- Symmetric cubic anomaly coefficient `tr_n(A {B, C}) / 2` of the fundamental for diagonal
generators `A = diagonal a`, `B = diagonal b`, `C = diagonal c`. -/
def fundAnomaly {n : ℕ} (a b c : Fin n → ℝ) : ℝ := ∑ i, a i * b i * c i

/-- The same coefficient for the antifundamental (weights `-a i`). -/
def antiFundAnomaly {n : ℕ} (a b c : Fin n → ℝ) : ℝ := ∑ i, (-a i) * (-b i) * (-c i)

/-- The same coefficient for `Λ²(n)` (weights `a i + a j`, `i < j`). -/
def antisymSqAnomaly {n : ℕ} (a b c : Fin n → ℝ) : ℝ :=
  ∑ p ∈ antisymSqPairs n, (a p.1 + a p.2) * (b p.1 + b p.2) * (c p.1 + c p.2)

/-! ### Charge quantization -/

/-- PP-26.1. A diagonal charge on the `5` that commutes with every embedded colour generator
(a real symmetric traceless matrix supported on the colour block, such as the Gell-Mann
`λ₁`, `λ₄`, `λ₆`) is colour blind. -/
theorem colourBlind_of_commute (q : Fin 5 → ℝ)
    (hCommute : ∀ A : Matrix (Fin 5) (Fin 5) ℝ,
      (∀ i j, A i j ≠ 0 → i.val < 3 ∧ j.val < 3) → Aᵀ = A → A.trace = 0 →
        Commute (diagonal q) A) :
    ∀ c c' : Fin 3, q (gutColourSlot c) = q (gutColourSlot c') := by
  intro c c'
  by_cases hEq : c = c'
  · rw [hEq]
  set i := gutColourSlot c
  set j := gutColourSlot c'
  have hi : i.val < 3 := c.isLt
  have hj : j.val < 3 := c'.isLt
  have hij : i ≠ j := by
    intro h
    apply hEq
    exact Fin.ext (by simpa [i, j, gutColourSlot] using congrArg Fin.val h)
  set G : Matrix (Fin 5) (Fin 5) ℝ := single i j 1 + single j i 1 with hG
  have hSupp : ∀ k l, G k l ≠ 0 → k.val < 3 ∧ l.val < 3 := by
    intro k l hkl
    simp only [hG] at hkl
    by_cases h1 : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h1; exact ⟨hi, hj⟩
    · by_cases h2 : j = k ∧ i = l
      · obtain ⟨rfl, rfl⟩ := h2; exact ⟨hj, hi⟩
      · simp [h1, h2] at hkl
  have hSymm : Gᵀ = G := by
    rw [hG, transpose_add, transpose_single, transpose_single, add_comm]
  have hTrace : G.trace = 0 := by
    rw [hG, trace_add, trace_single_eq_of_ne _ _ _ hij, trace_single_eq_of_ne _ _ _ hij.symm,
      add_zero]
  have hComm := (hCommute _ hSupp hSymm hTrace).eq
  have hEntry := congrFun (congrFun hComm i) j
  simpa [hG, diagonal_mul, mul_diagonal, add_apply, single_apply, hij, hij.symm] using hEntry

/-- PP-26.2. Tracelessness of the charge: the charges of the `5̄` (anti-down triplet plus lepton
doublet) sum to zero, `3 Q(d^c) + Q(e) + Q(ν) = 0`. -/
theorem fiveBar_charge_sum (q : Fin 5 → ℝ) (hTraceless : (diagonal q).trace = 0)
    (hColourBlind : ∀ c c' : Fin 3, q (gutColourSlot c) = q (gutColourSlot c')) (c : Fin 3) :
    3 * gutChargeAntiDown q c + gutChargeElectron q + gutChargeNeutrino q = 0 := by
  rw [trace_diagonal, Fin.sum_univ_five] at hTraceless
  have h0 := hColourBlind c 0
  have h1 := hColourBlind c 1
  have h2 := hColourBlind c 2
  simp only [gutColourSlot] at h0 h1 h2
  simp only [gutChargeAntiDown, gutChargeElectron, gutChargeNeutrino, gutFiveBarCharge,
    gutColourSlot]
  have e0 : (Fin.castLE (by norm_num) (0 : Fin 3) : Fin 5) = 0 := rfl
  have e1 : (Fin.castLE (by norm_num) (1 : Fin 3) : Fin 5) = 1 := rfl
  have e2 : (Fin.castLE (by norm_num) (2 : Fin 3) : Fin 5) = 2 := rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  linear_combination -hTraceless - h0 - h1 - h2

/-- PP-26.3. Charge quantization: with a neutral neutrino, `Q(d) = Q(e) / 3`. -/
theorem down_charge_eq_third_electron (q : Fin 5 → ℝ) (hTraceless : (diagonal q).trace = 0)
    (hColourBlind : ∀ c c' : Fin 3, q (gutColourSlot c) = q (gutColourSlot c'))
    (hNeutral : gutChargeNeutrino q = 0) (c : Fin 3) :
    gutChargeDown q c = gutChargeElectron q / 3 := by
  have hSum := fiveBar_charge_sum q hTraceless hColourBlind c
  simp only [gutChargeDown]
  linear_combination -hSum / 3 + hNeutral / 3

/-- PP-26.4. Charges in the `10 = Λ²5`: `Q(u) = -2 Q(e) / 3`, `Q(u^c) = -Q(u)` for distinct
colours, `Q(e^c) = -Q(e)`, the down quark in the `10` has the charge `Q(e) / 3` found in the
`5̄`, and `Q(u) - Q(d) = Q(ν) - Q(e)` as in the weak doublet. -/
theorem ten_charges (q : Fin 5 → ℝ) (hTraceless : (diagonal q).trace = 0)
    (hColourBlind : ∀ c c' : Fin 3, q (gutColourSlot c) = q (gutColourSlot c'))
    (hNeutral : gutChargeNeutrino q = 0) (c c' : Fin 3) :
    gutChargeUp q c = -2 * gutChargeElectron q / 3 ∧
      gutChargeAntiUp q c c' = -gutChargeUp q c ∧
      gutChargePositron q = -gutChargeElectron q ∧
      gutChargeDownInTen q c = gutChargeDown q c ∧
      gutChargeUp q c - gutChargeDown q c = gutChargeNeutrino q - gutChargeElectron q := by
  have hDown := down_charge_eq_third_electron q hTraceless hColourBlind hNeutral c
  have hcc' := hColourBlind c c'
  simp only [gutChargeUp, gutChargeAntiUp, gutChargePositron, gutChargeDownInTen, gutChargeDown,
    gutChargeAntiDown, gutChargeElectron, gutChargeNeutrino, gutFiveBarCharge,
    gutTenCharge] at hDown hNeutral ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hDown
  · linear_combination 3 * hDown - hcc'
  · linear_combination -hNeutral
  · linear_combination -hNeutral
  · linear_combination -hNeutral

/-- PP-26.5. The proton has the opposite charge of the electron and the neutron is neutral. -/
theorem proton_charge (q : Fin 5 → ℝ) (hTraceless : (diagonal q).trace = 0)
    (hColourBlind : ∀ c c' : Fin 3, q (gutColourSlot c) = q (gutColourSlot c'))
    (hNeutral : gutChargeNeutrino q = 0) :
    gutChargeProton q = -gutChargeElectron q ∧ gutChargeNeutron q = 0 := by
  have hu0 := (ten_charges q hTraceless hColourBlind hNeutral 0 0).1
  have hu1 := (ten_charges q hTraceless hColourBlind hNeutral 1 1).1
  have hd1 := down_charge_eq_third_electron q hTraceless hColourBlind hNeutral 1
  have hd2 := down_charge_eq_third_electron q hTraceless hColourBlind hNeutral 2
  simp only [gutChargeProton, gutChargeNeutron]
  constructor
  · linear_combination hu0 + hu1 + hd2
  · linear_combination hu0 + hd1 + hd2

/-! ### Anomaly cancellation -/

/-- Sum over pairs `i < j` of a symmetric function: half the double sum minus the diagonal. -/
private lemma two_mul_sum_antisymSqPairs {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hSymm : ∀ i j, g i j = g j i) :
    2 * ∑ p ∈ antisymSqPairs n, g p.1 p.2 = ∑ i, ∑ j, g i j - ∑ i, g i i := by
  have hPairs : ∑ p ∈ antisymSqPairs n, g p.1 p.2 = ∑ i, ∑ j, if i < j then g i j else 0 := by
    rw [antisymSqPairs, Finset.sum_filter, Fintype.sum_prod_type]
  have hSplit : ∀ i j, g i j = (if i < j then g i j else 0) + (if j < i then g j i else 0) +
      (if i = j then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le, hSymm i j]
  have hSwap : ∑ i, ∑ j, (if j < i then g j i else 0) = ∑ i, ∑ j, if i < j then g i j else 0 :=
    Finset.sum_comm
  have hDiag : ∑ i, ∑ j, (if i = j then g i j else 0) = ∑ i, g i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  calc 2 * ∑ p ∈ antisymSqPairs n, g p.1 p.2
      = (∑ i, ∑ j, if i < j then g i j else 0) + (∑ i, ∑ j, if j < i then g j i else 0) := by
        rw [hPairs, hSwap]; ring
    _ = ∑ i, ∑ j, g i j - ∑ i, g i i := by
        rw [← hDiag, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => (hSplit i j).symm

/-- PP-26.6. For traceless diagonal generators of `su(n)`, the cubic anomaly coefficient of the
antisymmetric square is `n - 4` times that of the fundamental. -/
theorem antisymSqAnomaly_eq (n : ℕ) (a b c : Fin n → ℝ)
    (hTracelessA : (diagonal a).trace = 0) (hTracelessB : (diagonal b).trace = 0)
    (hTracelessC : (diagonal c).trace = 0) :
    antisymSqAnomaly a b c = ((n : ℝ) - 4) * fundAnomaly a b c := by
  rw [trace_diagonal] at hTracelessA hTracelessB hTracelessC
  have hTwo := two_mul_sum_antisymSqPairs
    (fun i j => (a i + a j) * (b i + b j) * (c i + c j)) (fun i j => by ring)
  have hExpand : ∀ i j : Fin n, (a i + a j) * (b i + b j) * (c i + c j) =
      a i * b i * c i + a j * b j * c j + (a i * b i) * c j + (a i * c i) * b j +
        (b i * c i) * a j + a i * (b j * c j) + b i * (a j * c j) + c i * (a j * b j) := by
    intro i j; ring
  have hDouble : ∑ i, ∑ j, (a i + a j) * (b i + b j) * (c i + c j) =
      2 * (n : ℝ) * ∑ i, a i * b i * c i := by
    simp only [hExpand, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hTracelessA, hTracelessB, hTracelessC, mul_zero, zero_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
    rw [show ∑ x, a x * b x * ((n : ℝ) * c x) = (n : ℝ) * ∑ x, a x * b x * c x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
    ring
  have hDiag : ∑ i, (a i + a i) * (b i + b i) * (c i + c i) = 8 * ∑ i, a i * b i * c i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hDouble, hDiag] at hTwo
  unfold antisymSqAnomaly fundAnomaly
  linear_combination hTwo / 2

/-- PP-26.7. Anomaly cancellation in one SU(5) generation: for traceless diagonal generators of
`su(5)`, the cubic anomaly coefficients of `5̄` and `10 = Λ²5` cancel. -/
theorem su5_anomaly_cancels (a b c : Fin 5 → ℝ)
    (hTracelessA : (diagonal a).trace = 0) (hTracelessB : (diagonal b).trace = 0)
    (hTracelessC : (diagonal c).trace = 0) :
    antiFundAnomaly a b c + antisymSqAnomaly a b c = 0 := by
  rw [antisymSqAnomaly_eq 5 a b c hTracelessA hTracelessB hTracelessC]
  unfold antiFundAnomaly fundAnomaly
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  push_cast
  ring

end Coelestis.ParticlePhysics
