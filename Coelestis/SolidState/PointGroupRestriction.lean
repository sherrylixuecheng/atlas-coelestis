import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.GroupAction.CardCommute
import Coelestis.SolidState.PointGroupSigns

/-!
# SS-12 · Restrictions before choosing any representative

An integral trace and the identity tr(R²) = tr(R)² − 2 tr(R) for proper rotations
give the five possible traces. The matrix identities below do not assume that R
is one of the listed matrices. The orbit calculation is conditional on the
pole-counting identity and the orders of the pole stabilizers.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Coelestis.SolidState
open scoped Matrix
local notation "RM" => Matrix (Fin 3) (Fin 3) ℝ

namespace RotationCheck

private theorem trace_bound (R : RM) (hu : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    R.trace ≤ 3 ∧ (R.trace = 3 → R = 1) := by
  have h (j : Fin 3) : R 0 j ^ 2 + R 1 j ^ 2 + R 2 j ^ 2 = 1 := by
    have he := congrArg (fun A : RM => A j j) ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hu)
    simpa only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.one_apply_eq, pow_two] using he
  have hd (j : Fin 3) : R j j ≤ 1 := by
    have hj := h j
    have hs := sq_nonneg (R j j - 1)
    fin_cases j <;> norm_num at hj hs ⊢ <;>
      nlinarith [sq_nonneg (R 0 0), sq_nonneg (R 1 0), sq_nonneg (R 2 0),
        sq_nonneg (R 0 1), sq_nonneg (R 1 1), sq_nonneg (R 2 1),
        sq_nonneg (R 0 2), sq_nonneg (R 1 2), sq_nonneg (R 2 2)]
  rw [Matrix.trace_fin_three]
  constructor
  · linarith [hd 0, hd 1, hd 2]
  · intro he
    have ha : R 0 0 = 1 := by linarith [hd 0, hd 1, hd 2]
    have hb : R 1 1 = 1 := by linarith [hd 0, hd 1, hd 2]
    have hc : R 2 2 = 1 := by linarith [hd 0, hd 1, hd 2]
    have hx := h 0
    have hy := h 1
    have hz := h 2
    rw [ha] at hx
    rw [hb] at hy
    rw [hc] at hz
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, ha, hb, hc] <;>
      apply sq_eq_zero_iff.mp <;>
      nlinarith [sq_nonneg (R 1 0), sq_nonneg (R 2 0), sq_nonneg (R 0 1),
        sq_nonneg (R 2 1), sq_nonneg (R 0 2), sq_nonneg (R 1 2)]

private theorem quadratic (R : RM) (hu : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : R.det = 1) : R ^ 2 = Rᵀ + R.trace • R - R.trace • (1 : RM) := by
  have h : R.adjugate = Rᵀ := by
    calc
      R.adjugate = R.adjugate * (R * Rᵀ) := by
        rw [(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hu, mul_one]
      _ = Rᵀ := by rw [← mul_assoc, Matrix.adjugate_mul, hd, one_smul, one_mul]
  have ht : R.adjugate.trace = R.trace := by rw [h, Matrix.trace_transpose]
  calc
    R ^ 2 = R.adjugate + R.trace • R - R.adjugate.trace • (1 : RM) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three, Matrix.adjugate_fin_three,
          Matrix.trace_fin_three, Matrix.one_apply] <;> ring
    _ = _ := by rw [ht, h]

end RotationCheck

/-- The lattice makes the trace integral even in a nonorthonormal lattice basis. -/
theorem cpg_integral_trace (G : Set RM) (hl : CpgPreservesLattice G)
    (R : RM) (hr : R ∈ G) : ∃ z : ℤ, R.trace = (z : ℝ) := by
  obtain ⟨B, hb, h⟩ := hl
  obtain ⟨A, ha⟩ := h R hr
  change B⁻¹ * R * B = cpgCast A at ha
  refine ⟨A.trace, ?_⟩
  rw [← cpgCast_trace, ← ha, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hb, one_mul]

/-- Three-dimensional proper crystallographic rotations, by trace.
The powers are annihilating powers, with the trace included to distinguish the rows. -/
theorem cpg_rotation_powers (R : RM) (hu : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : R.det = 1) (hz : ∃ z : ℤ, R.trace = (z : ℝ)) :
    (R.trace = 3 ∧ R = 1) ∨ (R.trace = -1 ∧ R ^ 2 = 1) ∨
    (R.trace = 0 ∧ R ^ 3 = 1) ∨ (R.trace = 1 ∧ R ^ 4 = 1) ∨
    (R.trace = 2 ∧ R ^ 6 = 1) := by
  have hq := RotationCheck.quadratic R hu hd
  have ht : (R ^ 2).trace = R.trace ^ 2 - 2 * R.trace := by
    rw [hq, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_transpose,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    norm_num <;> ring
  have h1 := RotationCheck.trace_bound R hu
  have h2 := RotationCheck.trace_bound (R ^ 2) ((Matrix.orthogonalGroup (Fin 3) ℝ).pow_mem hu 2)
  have hlo : -1 ≤ R.trace := by nlinarith [h2.1, sq_nonneg (R.trace + 1)]
  have hc : R ^ 3 = 1 + R.trace • R ^ 2 - R.trace • R := by
    calc
      R ^ 3 = (Rᵀ + R.trace • R - R.trace • (1 : RM)) * R := by rw [← hq, pow_succ]
      _ = _ := by
        rw [sub_mul, add_mul, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hu, smul_mul_assoc,
          smul_mul_assoc, one_mul, pow_two]
  obtain ⟨z, he⟩ := hz
  have hl : -1 ≤ z := by exact_mod_cast (show (-1 : ℝ) ≤ z by rw [← he]; exact hlo)
  have hh : z ≤ 3 := by exact_mod_cast (show (z : ℝ) ≤ 3 by rw [← he]; exact h1.1)
  interval_cases z <;> norm_num at he
  · exact .inr (.inl ⟨he, h2.2 (by rw [ht, he]; norm_num)⟩)
  · exact .inr (.inr (.inl ⟨he, by simpa [he] using hc⟩))
  · refine .inr (.inr (.inr (.inl ⟨he, ?_⟩)))
    simp only [he, one_smul] at hc
    calc
      R ^ 4 = (R ^ 3 - (1 + R ^ 2 - R)) * (R + 1) + 1 := by noncomm_ring
      _ = 1 := by rw [hc, sub_self, zero_mul, zero_add]
  · refine .inr (.inr (.inr (.inr ⟨he, ?_⟩)))
    simp only [he, show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul] at hc
    calc
      R ^ 6 = (R ^ 3 - (1 + (R ^ 2 + R ^ 2) - (R + R))) *
          (R ^ 3 + (R ^ 2 + R ^ 2) + (R + R) + 1) + 1 := by noncomm_ring
      _ = 1 := by rw [hc, sub_self, zero_mul, zero_add]
  · exact .inl ⟨he, h1.2 he⟩

/-- Counts of pole orbits with stabilizers of orders 2, 3, 4 and 6, respectively.
The rows follow cpgRotationIndex. The first coordinate is the group order. -/
def cpgPoleRows : Fin 11 → ℕ × ℕ × ℕ × ℕ × ℕ :=
  ![(1,0,0,0,0), (2,2,0,0,0), (4,3,0,0,0), (4,0,0,2,0),
    (8,2,0,1,0), (3,0,2,0,0), (6,2,1,0,0), (6,0,0,0,2),
    (12,2,0,0,1), (12,1,2,0,0), (24,1,1,1,0)]

/-- Exhaust the arithmetic of the pole-counting identity, scaled by twelve.
The size bound for order-six stabilizers excludes the spurious pair (2,6) at order 3.
This lemma does not infer conjugacy from orbit counts. -/
theorem cpg_pole_rows (n a b c d : ℕ)
    (hcount : n * (6*a + 8*b + 9*c + 10*d) + 24 = 24*n)
    (hsize : d ≠ 0 → 6 ≤ n) :
    ∃ i : Fin 11, cpgPoleRows i = (n,a,b,c,d) := by
  have hlt : 6*a + 8*b + 9*c + 10*d < 24 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left n h
    rw [Nat.mul_comm n 24] at hle
    omega
  have hdiv : n ∣ 24 := by
    refine ⟨24 - (6*a + 8*b + 9*c + 10*d), ?_⟩
    rw [Nat.mul_sub, Nat.mul_comm n 24]
    omega
  have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 12 ∨ n = 24 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 24) hdiv
    interval_cases n <;> first | omega | norm_num at hdiv
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp [cpgPoleRows] <;> omega⟩
  · exact ⟨1, by simp [cpgPoleRows] <;> omega⟩
  · exact ⟨5, by simp [cpgPoleRows] <;> omega⟩
  · by_cases hc : c = 0
    · exact ⟨2, by simp [cpgPoleRows] <;> omega⟩
    · exact ⟨3, by simp [cpgPoleRows] <;> omega⟩
  · by_cases hd : d = 0
    · exact ⟨6, by simp [cpgPoleRows] <;> omega⟩
    · exact ⟨7, by simp [cpgPoleRows] <;> omega⟩
  · exact ⟨4, by simp [cpgPoleRows] <;> omega⟩
  · by_cases hd : d = 0
    · exact ⟨9, by simp [cpgPoleRows] <;> omega⟩
    · exact ⟨8, by simp [cpgPoleRows] <;> omega⟩
  · exact ⟨10, by simp [cpgPoleRows] <;> omega⟩

section PoleAction
open MulAction Fintype
variable (K X : Type*) [Group K] [Fintype K] [Fintype X] [MulAction K X]
local notation "Ω" => Quotient (orbitRel K X)

/-- Number of pole orbits whose stabilizer has order m. -/
noncomputable def cpgOrbitCount [Fintype Ω] [∀ x : X, Fintype (stabilizer K x)] (m : ℕ) : ℕ :=
  ∑ w : Ω, if card (stabilizer K w.out) = m then 1 else 0

variable [∀ x : X, Fintype (stabilizer K x)] [∀ g : K, Fintype (fixedBy X g)]

/-- Burnside counting and orbit-stabilizer leave exactly the eleven numerical possibilities
for any finite pole action satisfying the two stated geometric conditions. -/
theorem cpg_pole_action [Fintype Ω]
    (hfix : ∀ g : K, g ≠ 1 → card (fixedBy X g) = 2)
    (hst : ∀ x : X, card (stabilizer K x) = 2 ∨ card (stabilizer K x) = 3 ∨
      card (stabilizer K x) = 4 ∨ card (stabilizer K x) = 6) :
    ∃ i : Fin 11, cpgPoleRows i = (card K, cpgOrbitCount K X 2, cpgOrbitCount K X 3,
      cpgOrbitCount K X 4, cpgOrbitCount K X 6) := by
  classical
  have hunit : card (fixedBy X (1 : K)) = card X := by
    exact card_congr (Equiv.ofBijective (fun x : fixedBy X (1 : K) => x.val)
      ⟨Subtype.val_injective, fun x => ⟨⟨x, by rw [fixedBy_one_eq_univ]; trivial⟩, rfl⟩⟩)
  have burn : card Ω * card K + 2 = 2 * card K + card X := by
    have h (g : K) : card (fixedBy X g) + (if g = 1 then 2 else 0) =
        2 + (if g = 1 then card X else 0) := by
      by_cases hg : g = 1
      · rw [hg, hunit, if_pos rfl, if_pos rfl, add_comm]
      · simp [hg, hfix g hg]
    have he := congrArg (fun f : K → ℕ => ∑ g, f g) (funext h)
    change (∑ g : K, (card (fixedBy X g) + (if g = 1 then 2 else 0))) =
      ∑ g : K, (2 + (if g = 1 then card X else 0)) at he
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_card_fixedBy_eq_card_orbits_mul_card_group K X] at he
    simpa [Nat.mul_comm] using he
  let k := fun w : Ω => card (stabilizer K w.out)
  let t : ℕ → Ω → ℕ := fun m w => if k w = m then 1 else 0
  have hd (w : Ω) : k w ∣ card K := by
    refine ⟨card (orbit K w.out), ?_⟩
    rw [Nat.mul_comm]
    exact (card_orbit_mul_card_stabilizer_eq_card_group K w.out).symm
  have localCount (w : Ω) :
      12 * (card K / k w) + card K * (6*t 2 w + 8*t 3 w + 9*t 4 w + 10*t 6 w) =
      12 * card K := by
    have hv := hd w
    have hs : k w = 2 ∨ k w = 3 ∨ k w = 4 ∨ k w = 6 := hst w.out
    rcases hs with h | h | h | h <;> rw [h] at hv <;> norm_num [t, h] <;> omega
  have total := congrArg (fun f : Ω → ℕ => ∑ w, f w) (funext localCount)
  change (∑ w : Ω, (12 * (card K / k w) + card K *
      (6*t 2 w + 8*t 3 w + 9*t 4 w + 10*t 6 w))) = ∑ _w : Ω, 12 * card K at total
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at total
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at total
  have hclass : card X = ∑ w : Ω, card K / k w :=
    card_eq_sum_card_group_div_card_stabilizer K X
  rw [← hclass] at total
  apply cpg_pole_rows
  · change card K * (6*(∑ w : Ω, t 2 w) + 8*(∑ w : Ω, t 3 w) +
      9*(∑ w : Ω, t 4 w) + 10*(∑ w : Ω, t 6 w)) + 24 = 24 * card K
    nlinarith [burn, total]
  · contrapose!
    intro hsmall
    apply Finset.sum_eq_zero
    intro w _
    have hne : k w ≠ 6 := by
      intro he
      have hh := Nat.le_of_dvd (Fintype.card_pos (α := K)) (hd w)
      omega
    exact if_neg hne

/-- A nontrivial cyclic group acting faithfully by lattice-preserving rotations
has one of the four allowed nontrivial orders. -/
theorem cpg_cyclic_order {K : Type*} [Group K] [Fintype K] (ρ : K →* RM)
    (hinj : Function.Injective ρ) (hu : ∀ g, ρ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : ∀ g, (ρ g).det = 1) (hl : CpgPreservesLattice (Set.range ρ))
    (hc : IsCyclic K) (hnt : 1 < Fintype.card K) :
    Fintype.card K = 2 ∨ Fintype.card K = 3 ∨ Fintype.card K = 4 ∨ Fintype.card K = 6 := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  rw [Nat.card_eq_fintype_card] at hg
  have ho := (orderOf_injective ρ hinj g).trans hg
  have hpow := cpg_rotation_powers (ρ g) (hu g) (hd g)
    (cpg_integral_trace _ hl _ ⟨g, rfl⟩)
  have hv : Fintype.card K ∣ 4 ∨ Fintype.card K ∣ 6 := by
    rw [← ho]
    rcases hpow with h | h | h | h | h
    · exact Or.inl (orderOf_dvd_of_pow_eq_one (by rw [h.2, one_pow]))
    · exact Or.inl (dvd_trans (orderOf_dvd_of_pow_eq_one h.2) (by decide))
    · exact Or.inr (dvd_trans (orderOf_dvd_of_pow_eq_one h.2) (by decide))
    · exact Or.inl (orderOf_dvd_of_pow_eq_one h.2)
    · exact Or.inr (orderOf_dvd_of_pow_eq_one h.2)
  have hle : Fintype.card K ≤ 6 := by
    rcases hv with h | h
    · exact (Nat.le_of_dvd (by decide : 0 < 4) h).trans (by decide)
    · exact Nat.le_of_dvd (by decide : 0 < 6) h
  by_cases h5 : Fintype.card K = 5
  · rw [h5] at hv
    norm_num at hv
  · omega

/-- Apply the trace restriction to each pole stabilizer before counting orbits.
The geometric hypotheses concern fixed points and cyclicity, not group orders. -/
theorem cpg_rotation_action [Fintype Ω] (ρ : K →* RM) (hinj : Function.Injective ρ)
    (hu : ∀ g, ρ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : ∀ g, (ρ g).det = 1) (hl : CpgPreservesLattice (Set.range ρ))
    (hfix : ∀ g : K, g ≠ 1 → card (fixedBy X g) = 2)
    (hcyc : ∀ x : X, IsCyclic (stabilizer K x))
    (hnt : ∀ x : X, 1 < card (stabilizer K x)) :
    ∃ i : Fin 11, cpgPoleRows i = (card K, cpgOrbitCount K X 2, cpgOrbitCount K X 3,
      cpgOrbitCount K X 4, cpgOrbitCount K X 6) := by
  apply cpg_pole_action K X hfix
  intro x
  refine cpg_cyclic_order (ρ.comp (stabilizer K x).subtype)
    (hinj.comp Subtype.val_injective) (fun g => hu g.val) (fun g => hd g.val) ?_
    (hcyc x) (hnt x)
  obtain ⟨B, hb, h⟩ := hl
  refine ⟨B, hb, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact h _ ⟨g.val, rfl⟩
end PoleAction

end Coelestis.SolidState
