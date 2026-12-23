import Coelestis.DFT.GilbertGroundRay
import Mathlib.Tactic.NormNum

/-! # Tests for DF-27: one fermion on two sites with two different on-site potentials.

`h = diag(0, 1)` and `h' = diag(0, 2)` (no interaction) have the same nondegenerate ground
configuration `{0}`. Taking `ψ' = -ψ` exercises the sign branch of `gilbert_ground_ray`. -/
namespace CoelestisTest.DFT

open Coelestis.DFT DFT.Lattice.Fermions DFT.Lattice.RDMFT QM.Finite QM.ManyBody Matrix

section Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem qf_diagonal (d : V → ℝ) (φ : V → ℝ) :
    qf (diagonal d) φ = ∑ s, d s * φ s ^ 2 := by
  simp only [qf, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private theorem qf_diagonal_single (d : V → ℝ) (s₀ : V) (h₀ : d s₀ = 0) (c : ℝ) :
    qf (diagonal d) (Pi.single s₀ c) = 0 := by
  rw [qf_diagonal]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hs : s = s₀
  · subst hs; simp [h₀]
  · simp [Pi.single_apply, hs]

/-- A basis vector at a zero of a nonnegative diagonal is a ground state. -/
private theorem diagonal_ground (d : V → ℝ) (s₀ : V) (hNonneg : ∀ s, 0 ≤ d s)
    (h₀ : d s₀ = 0) {c : ℝ} (hc : c ≠ 0) : IsGroundState (diagonal d) (Pi.single s₀ c) := by
  refine ⟨fun h ↦ hc (by simpa using congrFun h s₀), fun φ ↦ ?_⟩
  rw [qf_diagonal_single d s₀ h₀, zero_mul, qf_diagonal]
  refine mul_nonneg (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hNonneg s) (sq_nonneg _)) ?_
  simp only [dotProduct]
  exact Finset.sum_nonneg fun s _ ↦ mul_self_nonneg _

/-- If the zero of the diagonal is strict, every ground state lies on that basis ray. -/
private theorem diagonal_simple (d : V → ℝ) (s₀ : V) (hPos : ∀ s, s ≠ s₀ → 0 < d s)
    (h₀ : d s₀ = 0) (φ : V → ℝ) (hφ : IsGroundState (diagonal d) φ) :
    φ = φ s₀ • Pi.single s₀ 1 := by
  have hNonneg : ∀ s, 0 ≤ d s := fun s ↦ by
    by_cases hs : s = s₀
    · rw [hs, h₀]
    · exact (hPos s hs).le
  have hle := hφ.2 (Pi.single s₀ 1)
  simp only [qf_diagonal_single d s₀ h₀, zero_mul, dotProduct_single, Pi.single_eq_same,
    mul_one, qf_diagonal] at hle
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
    mul_nonneg (hNonneg s) (sq_nonneg (φ s))).1
    (le_antisymm hle (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hNonneg s) (sq_nonneg _)))
  funext s
  by_cases hs : s = s₀
  · subst hs; simp
  · have hsq : φ s ^ 2 = 0 :=
      (mul_eq_zero.1 (hz s (Finset.mem_univ _))).resolve_left (hPos s hs).ne'
    rw [Pi.smul_apply, Pi.single_apply, if_neg hs, smul_zero]
    simpa using hsq

end Diagonal

/-- Configuration with the particle on site 0, and the one with it on site 1. -/
private def s₀ : Conf 2 1 := ⟨{0}, Finset.card_singleton 0⟩
private def s₁ : Conf 2 1 := ⟨{1}, Finset.card_singleton 1⟩

private def v : Fin 2 → ℝ := ![0, 1]
private def v' : Fin 2 → ℝ := ![0, 2]

/-- Known answer: `Γ(diag(0, 1))` gives energy 1 to the configuration `{1}`. -/
example : (Γ (diagonal v) : Matrix (Conf 2 1) (Conf 2 1) ℝ) s₁ s₁ = 1 := by
  rw [gamma_diagonal]
  simp [diagonal_apply, Fin.sum_univ_two, occF, s₁, v]

/-- Known answer: `Γ(diag(0, 1))` gives energy 0 to the configuration `{0}`. -/
example : (Γ (diagonal v) : Matrix (Conf 2 1) (Conf 2 1) ℝ) s₀ s₀ = 0 := by
  rw [gamma_diagonal]
  simp [diagonal_apply, Fin.sum_univ_two, occF, s₀, v]

/-- On two sites, a one-particle configuration other than `{0}` has site 1 occupied. -/
private theorem occF_one_of_ne {s : Conf 2 1} (hs : s ≠ s₀) : occF 1 s = 1 := by
  have h0 : (0 : Fin 2) ∉ s.1 := by
    intro hmem
    apply hs
    apply Subtype.ext
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 s.2
    rw [ha, Finset.mem_singleton] at hmem
    rw [ha, ← hmem]
    rfl
  have hsum := sum_occF s
  rw [Fin.sum_univ_two] at hsum
  have hocc0 : occF 0 s = 0 := by simp [occF, h0]
  push_cast at hsum
  linarith

private theorem hamR_diag (w : Fin 2 → ℝ) (hw0 : w 0 = 0) :
    hamR (0 : Matrix (Conf 2 1) (Conf 2 1) ℝ) (diagonal w) =
      diagonal (fun s ↦ w 1 * occF 1 s) := by
  rw [hamR, gamma_diagonal, add_zero]
  congr 1
  funext s
  simp only [Fin.sum_univ_two, hw0, zero_mul, zero_add]

/-- The 1-RDM does not see the global sign. -/
private theorem rdm_neg (ψ : Conf 2 1 → ℝ) : rdm (-ψ) = rdm ψ := by
  funext i j
  simp only [rdm, qf, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

private theorem occF_one_s₀ : occF 1 s₀ = 0 := by simp [occF, s₀]

private theorem ground (w : Fin 2 → ℝ) (hw0 : w 0 = 0) (hw1 : 0 < w 1) {c : ℝ} (hc : c ≠ 0) :
    IsGroundState (hamR 0 (diagonal w)) (Pi.single s₀ c) := by
  rw [hamR_diag w hw0]
  refine diagonal_ground _ s₀ (fun s ↦ ?_) (by simp [occF_one_s₀]) hc
  exact mul_nonneg hw1.le (by unfold occF; split_ifs <;> norm_num)

/-- Witness for `gilbert_ground_ray`: distinct one-body operators, a nondegenerate ground state
and the opposite-sign normalized ground state of the second Hamiltonian. -/
example : (Pi.single s₀ (-1) : Conf 2 1 → ℝ) = Pi.single s₀ 1 ∨
    (Pi.single s₀ (-1) : Conf 2 1 → ℝ) = -Pi.single s₀ 1 := by
  have hv0 : v 0 = 0 := by simp [v]
  have hv1 : v 1 = 1 := by simp [v]
  have hv'0 : v' 0 = 0 := by simp [v']
  have hv'1 : v' 1 = 2 := by simp [v']
  refine gilbert_ground_ray (W := 0) (h := diagonal v) (h' := diagonal v')
    (ground v hv0 (by rw [hv1]; norm_num) one_ne_zero)
    (ground v' hv'0 (by rw [hv'1]; norm_num) (by norm_num))
    (by simp) (by simp) ?_ ?_
  · rw [Pi.single_neg, rdm_neg]
  · intro φ hφ
    rw [hamR_diag v hv0, hv1] at hφ
    refine ⟨φ s₀, diagonal_simple _ s₀ (fun s hs ↦ ?_) (by simp [occF_one_s₀]) φ hφ⟩
    show 0 < 1 * occF 1 s
    rw [occF_one_of_ne hs]
    norm_num

end CoelestisTest.DFT
