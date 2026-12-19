module
public import Envelope4D.Core

/-!
# Single-vertex unitary polygon-closure inequality

For unitary plaquettes and equator products satisfying the stated
orientation identity, the shifted Frobenius norm bounds the cross terms
in the square of a plaquette sum at one vertex.
-/

@[expose] public noncomputable section

namespace Envelope5
open Envelope4D

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Exact Frobenius Cauchy-Schwarz inequality `⟪x, y⟫ ≤ √(ns x) * √(ns y)`. -/
theorem dot_le_sqrt_mul_sqrt (x y : M ι) :
    ⟪x, y⟫ ≤ Real.sqrt (ns x) * Real.sqrt (ns y) := by
  by_cases hx : ns x = 0
  · have hx0 : x = 0 := (ns_eq_zero_iff x).mp hx
    subst hx0
    simp [dot, tr, ns]
  · by_cases hy : ns y = 0
    · have hy0 : y = 0 := (ns_eq_zero_iff y).mp hy
      subst hy0
      simp [dot, tr, ns]
    · have hxp : 0 < ns x := lt_of_le_of_ne (ns_nonneg x) (Ne.symm hx)
      have hyp : 0 < ns y := lt_of_le_of_ne (ns_nonneg y) (Ne.symm hy)
      have hsx : 0 < Real.sqrt (ns x) := Real.sqrt_pos.mpr hxp
      have hsy : 0 < Real.sqrt (ns y) := Real.sqrt_pos.mpr hyp
      let t : ℝ := Real.sqrt (ns y) / Real.sqrt (ns x)
      have h0 : 0 ≤ ns (t • x - y) := ns_nonneg _
      rw [ns_sub, ns_smul, dot_smul_left] at h0
      have htsq : t ^ 2 * ns x = ns y := by
        dsimp [t]
        rw [div_pow, Real.sq_sqrt (le_of_lt hyp), Real.sq_sqrt (le_of_lt hxp)]
        field_simp [ne_of_gt hxp]
      have hlin : 2 * t * ⟪x, y⟫ ≤ 2 * ns y := by linarith
      have hmul : ⟪x, y⟫ * Real.sqrt (ns y) ≤ ns y * Real.sqrt (ns x) := by
        have h1 : t * ⟪x, y⟫ ≤ ns y := by linarith
        dsimp [t] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hsx)
        have h3 : Real.sqrt (ns y) / Real.sqrt (ns x) * ⟪x, y⟫ * Real.sqrt (ns x) =
            ⟪x, y⟫ * Real.sqrt (ns y) := by
          field_simp [ne_of_gt hsx]
        linarith
      have hsqy : ns y = Real.sqrt (ns y) * Real.sqrt (ns y) :=
        (Real.mul_self_sqrt (le_of_lt hyp)).symm
      nlinarith

/-- Squared Frobenius norm of the identity matrix equals `dim ι`. -/
theorem ns_one : ns (1 : M ι) = dim ι := by
  simp [ns, dot, tr, dim]

/-- Exact shifted squared Frobenius norm of a unitary `W + lam • 1`. -/
theorem ns_unit_add_smul_one (W : G ι) (lam : ℝ) :
    ns ((W : M ι) + lam • (1 : M ι)) =
      (1 - lam) ^ 2 * dim ι + 2 * lam * (dim ι + tr (W : M ι)) := by
  rw [ns_add, unit_sq, ns_smul, ns_one, dot_smul_right, dot_one_right]
  ring

/-- **Exact Non-Abelian Trading Lemma (all `U(N)`, all `lam : ℝ`):**
    If `W = Pac * Pbc⁻¹ * Pab⁻¹` (the 6-link skew-hexagon equator associated to the three
    corner plaquettes `Pab, Pac, Pbc`), then
      `tr (Pab * star Pac) ≤ -lam * tr Pbc + √(dim ι) * √(ns (W + lam • 1))`. -/
theorem trading_lemma_lambda (Pab Pac Pbc W : G ι) (lam : ℝ)
    (hW : W = Pac * Pbc⁻¹ * Pab⁻¹) :
    tr ((Pab : M ι) * star (Pac : M ι)) ≤
      -lam * tr (Pbc : M ι) + Real.sqrt (dim ι) * Real.sqrt (ns ((W : M ι) + lam • (1 : M ι))) := by
  let Q : G ι := Pab * Pbc⁻¹ * Pab⁻¹
  have hQW : (Q : M ι) * star (W : M ι) = (Pab : M ι) * star (Pac : M ι) := by
    have hmul : Q * W⁻¹ = Pab * Pac⁻¹ := by
      dsimp [Q]
      rw [hW]
      group
    have hcoe := congrArg (fun g : G ι => (g : M ι)) hmul
    simpa [mul_coe, inv_coe] using hcoe
  have hsplit : (Q : M ι) * star (W : M ι) =
      -(lam • (Q : M ι)) + (Q : M ι) * (star (W : M ι) + lam • (1 : M ι)) := by
    rw [mul_add, mul_smul_comm, mul_one]
    abel
  have htrQ : tr (Q : M ι) = tr (Pbc : M ι) := by
    change tr (((Pab * Pbc⁻¹ * Pab⁻¹ : G ι) : M ι)) = tr (Pbc : M ι)
    rw [mul_coe, mul_coe, inv_coe, inv_coe]
    rw [re_cyc, ← Matrix.mul_assoc, unit_star_mul, one_mul, tr_star]
  have hdot_eq : tr ((Q : M ι) * (star (W : M ι) + lam • (1 : M ι))) =
      ⟪(Q : M ι), (W : M ι) + lam • (1 : M ι)⟫ := by
    unfold dot
    congr 1
    ext i j
    simp [Matrix.star_eq_conjTranspose]
  have hcs : ⟪(Q : M ι), (W : M ι) + lam • (1 : M ι)⟫ ≤
      Real.sqrt (ns (Q : M ι)) * Real.sqrt (ns ((W : M ι) + lam • (1 : M ι))) :=
    dot_le_sqrt_mul_sqrt _ _
  rw [unit_sq] at hcs
  rw [← hQW, hsplit, tr_add, tr_neg, tr_smul, htrQ, hdot_eq]
  linarith

omit [DecidableEq ι] in
/-- Helper: trace of a finite sum of matrices. -/
theorem tr_sum {α : Type*} (s : Finset α) (f : α → M ι) :
    tr (∑ x ∈ s, f x) = ∑ x ∈ s, tr (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tr]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tr_add, ih]

omit [DecidableEq ι] in
/-- Helper: squared norm of a finite sum of matrices expands into diagonal and off-diagonal terms. -/
theorem ns_sum_eq {α : Type*} [DecidableEq α] (s : Finset α) (f : α → M ι) :
    ns (∑ x ∈ s, f x) =
      ∑ x ∈ s, ns (f x) + ∑ x ∈ s, ∑ y ∈ s.erase x, tr (f x * star (f y)) := by
  unfold ns dot
  rw [star_sum, Finset.sum_mul, tr_sum]
  have hsplit : ∀ x ∈ s,
      tr (f x * ∑ y ∈ s, star (f y)) =
        tr (f x * star (f x)) + ∑ y ∈ s.erase x, tr (f x * star (f y)) := by
    intro x hx
    rw [Finset.mul_sum, tr_sum, ← Finset.add_sum_erase s _ hx]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]

/-- **Exact Single-Vertex Non-Abelian Polygon-Closure Inequality (ALL `D`, ALL `U(N)`, ALL `c, lam : ℝ`):**
    At any vertex and sign orthant with oriented plaquettes `P a b : G ι` (`a ≠ b`) and
    skew-hexagon equators `W a b b' = P a b' * (P b b')⁻¹ * (P a b)⁻¹`, expanding
    `0 ≤ ns (c • 1 - ∑_{b ≠ a} P a b)` and applying `trading_lemma_lambda` yields
      `0 ≤ c^2 * N - 2c * ∑_{b ≠ a} tr(P a b) + (D - 1) * N
           - lam * ∑_{b ≠ b' ≠ a} tr(P b b') + √N * ∑_{b ≠ b' ≠ a} √(ns (W a b b' + lam • 1))`. -/
theorem polygon_closure_vertex_lambda (D : ℕ) (a : Fin D) (c lam : ℝ)
    (P : Fin D → Fin D → G ι) (W : Fin D → Fin D → Fin D → G ι)
    (hW : ∀ b b', b ≠ a → b' ≠ a → b' ≠ b → W a b b' = P a b' * (P b b')⁻¹ * (P a b)⁻¹) :
    0 ≤ c ^ 2 * dim ι - 2 * c * (∑ b ∈ Finset.univ.erase a, tr (P a b : M ι))
        + ((D - 1 : ℕ) : ℝ) * dim ι
        - lam * (∑ b ∈ Finset.univ.erase a, ∑ b' ∈ (Finset.univ.erase a).erase b, tr (P b b' : M ι))
        + Real.sqrt (dim ι) *
            (∑ b ∈ Finset.univ.erase a, ∑ b' ∈ (Finset.univ.erase a).erase b,
              Real.sqrt (ns ((W a b b' : M ι) + lam • (1 : M ι)))) := by
  let S : M ι := ∑ b ∈ Finset.univ.erase a, (P a b : M ι)
  have h0 : 0 ≤ ns (c • (1 : M ι) - S) := ns_nonneg _
  rw [ns_sub, ns_smul, ns_one, dot_smul_left] at h0
  have hdot : ⟪(1 : M ι), S⟫ = ∑ b ∈ Finset.univ.erase a, tr (P a b : M ι) := by
    unfold dot
    rw [one_mul, tr_star]
    exact tr_sum _ _
  have hS : ns S = ((D - 1 : ℕ) : ℝ) * dim ι +
      ∑ b ∈ Finset.univ.erase a, ∑ b' ∈ (Finset.univ.erase a).erase b,
        tr ((P a b : M ι) * star (P a b' : M ι)) := by
    rw [ns_sum_eq]
    congr 1
    have hdiag : ∑ b ∈ Finset.univ.erase a, ns (P a b : M ι) =
        ∑ _b ∈ Finset.univ.erase a, dim ι :=
      Finset.sum_congr rfl fun b _ => unit_sq (P a b)
    rw [hdiag, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  have hoff :
      ∑ b ∈ Finset.univ.erase a, ∑ b' ∈ (Finset.univ.erase a).erase b,
        tr ((P a b : M ι) * star (P a b' : M ι)) ≤
      -lam * (∑ b ∈ Finset.univ.erase a, ∑ b' ∈ (Finset.univ.erase a).erase b, tr (P b b' : M ι))
      + Real.sqrt (dim ι) *
          (∑ b ∈ Finset.univ.erase a, ∑ b' ∈ (Finset.univ.erase a).erase b,
            Real.sqrt (ns ((W a b b' : M ι) + lam • (1 : M ι)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b' hb' => ?_
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hb'b : b' ≠ b := (Finset.mem_erase.mp hb').1
    have hb'a : b' ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb').2).1
    exact trading_lemma_lambda (P a b) (P a b') (P b b') (W a b b') lam (hW b b' hba hb'a hb'b)
  rw [hdot, hS] at h0
  linarith

end Envelope5
