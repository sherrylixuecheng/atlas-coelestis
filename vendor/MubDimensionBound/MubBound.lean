import Mathlib

namespace QuantumMubAme
open scoped ComplexConjugate
open Finset
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def pairing (u v : ι → ℂ) : ℂ := ∑ i, conj (u i) * v i

private theorem pairing_sum_l (f : κ → ι → ℂ) (v : ι → ℂ) :
    pairing (fun i => ∑ k, f k i) v = ∑ k, pairing (f k) v := by
  simp only [pairing, map_sum, sum_mul]
  exact sum_comm

private theorem pairing_sum_r (f : κ → ι → ℂ) (v : ι → ℂ) :
    pairing v (fun i => ∑ k, f k i) = ∑ k, pairing v (f k) := by
  simp only [pairing, mul_sum]
  exact sum_comm

def tensor (u : ι → ℂ) (v : κ → ℂ) (p : ι × κ) := u p.1 * v p.2

private theorem pairing_tensor (a b : ι → ℂ) (c e : κ → ℂ) :
    pairing (tensor a c) (tensor b e) = pairing a b * pairing c e := by
  simp [pairing,tensor,Fintype.sum_prod_type,mul_sum,mul_comm,mul_left_comm,mul_assoc]
  exact sum_comm

private theorem pairing_conj (u v : ι → ℂ) :
    pairing (fun i => conj (u i)) (fun i => conj (v i)) = conj (pairing u v) := by
  simp [pairing]

def atom (v : ι → ℂ) :=
  tensor (tensor v v) (fun i => conj (tensor v v i))

private theorem atom_gram (v w : ι → ℂ) : pairing (atom v) (atom w) =
    (pairing v w * conj (pairing v w)) ^ 2 := by
  simp [atom,pairing_tensor,pairing_conj]
  ring

/-- Orthonormality within each row basis and flat transition probabilities. -/
def IsMUB {m d : ℕ} (B : Fin m → Fin d → Fin d → ℂ) : Prop :=
  (∀ a i j, pairing (B a i) (B a j) = if i = j then 1 else 0) ∧
  ∀ a b, a ≠ b → ∀ i j,
    pairing (B a i) (B b j) * conj (pairing (B a i) (B b j)) = (d : ℂ)⁻¹

/-- Matrix entries of the sum of tensor squares of rank-one projectors. -/
def moment {m d : ℕ} (B : Fin m → Fin d → Fin d → ℂ) (p) :=
  ∑ a, ∑ i, atom (B a i) p

def symKernel (d : ℕ) (p : (Fin d × Fin d) × (Fin d × Fin d)) : ℂ :=
  (if p.1 = p.2 then 1 else 0) + (if p.1.swap = p.2 then 1 else 0)

private theorem pair_sym (d : ℕ) (u : ((Fin d × Fin d) × (Fin d × Fin d)) → ℂ) :
    pairing u (symKernel d) = ∑ p, (conj (u (p,p)) + conj (u (p,p.swap))) := by
  classical
  simp [pairing,symKernel,Fintype.sum_prod_type,mul_add,sum_add_distrib,mul_ite]

private theorem atom_sym {d : ℕ} (v : Fin d → ℂ) (hv : pairing v v = 1) :
    pairing (atom v) (symKernel d) = 2 := by
  rw [pair_sym]
  have e : ∀ p : Fin d × Fin d, conj (atom v (p,p)) + conj (atom v (p,p.swap)) =
      2 * (conj (v p.1) * v p.1) * (conj (v p.2) * v p.2) := by
    intro p
    simp [atom,tensor]
    ring
  simp_rw [e]
  unfold pairing at hv
  simp [Fintype.sum_prod_type, ← mul_sum,hv]

private theorem conj_two : conj (2 : ℂ) = 2 := map_ofNat _ _

private theorem sym_gram (d : ℕ) : pairing (symKernel d) (symKernel d) =
    2 * d * (d+1) := by
  rw [pair_sym]
  classical
  have diag (i j : Fin d) : conj (symKernel d ((i,j),(i,j))) +
      conj (symKernel d ((i,j),(j,i))) = 2 + (if i=j then 2 else 0) := by
    by_cases h : i=j <;> norm_num [symKernel,h,Ne.symm,Prod.ext_iff,conj_two]
  rw [Fintype.sum_prod_type]
  simp only [Prod.swap_prod_mk,diag,sum_add_distrib]
  simp
  ring

theorem frame_potential {m d : ℕ} (hd : 2 ≤ d) {B : Fin m → Fin d → Fin d → ℂ}
    (h : IsMUB B) : pairing (moment B) (moment B) = (m : ℂ) * (d + m - 1) := by
  classical
  have dz : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have block (a b : Fin m) : (∑ i, ∑ j, pairing (atom (B a i)) (atom (B b j))) =
      if a = b then (d : ℂ) else 1 := by
    split_ifs with hab
    · subst b
      simp [atom_gram,h.1,apply_ite]
    · simp [atom_gram,h.2 a b hab]
      field_simp
  unfold moment
  simp_rw [pairing_sum_l,pairing_sum_r]
  calc
    _ = ∑ a, ∑ b, ∑ i, ∑ j, pairing (atom (B a i)) (atom (B b j)) := by
      congr 1
      funext a
      exact sum_comm
    _ = _ := by
      simp_rw [block]
      have e (a b : Fin m) : (if a = b then (d : ℂ) else 1) =
          1 + (if a = b then (d : ℂ)-1 else 0) := by split_ifs <;> ring
      simp [e,sum_add_distrib]
      ring

private theorem pairing_swap (u v : ι → ℂ) : pairing v u = conj (pairing u v) := by
  simp [pairing,mul_comm]

private theorem pairing_pos (u : ι → ℂ) : 0 ≤ (pairing u u).re := by
  simp only [pairing,Complex.re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  exact sum_nonneg fun i _ => by nlinarith [sq_nonneg (u i).re,sq_nonneg (u i).im]


def defect {m d : ℕ} (B : Fin m → Fin d → Fin d → ℂ) (p) :=
  ((d : ℂ)+1) * moment B p - m * symKernel d p

theorem welch_identity {m d : ℕ} (hd : 2 ≤ d) {B : Fin m → Fin d → Fin d → ℂ}
    (h : IsMUB B) : pairing (defect B) (defect B) =
    (m : ℂ)*(d+1)*(d-1)*(d+1-m) := by
  have cross : pairing (moment B) (symKernel d) = 2 * m * d := by
    have ev (a i) := atom_sym (B a i) (by simp [h.1])
    unfold moment
    simp [pairing_sum_l,ev]
    ring
  have rev := pairing_swap (moment B) (symKernel d)
  rw [cross] at rev
  norm_num [conj_two] at rev
  have expand (p) : conj (defect B p) * defect B p =
      ((d : ℂ)+1)^2 * (conj (moment B p) * moment B p) -
      ((d : ℂ)+1)*m * (conj (moment B p) * symKernel d p) -
      ((d : ℂ)+1)*m * (conj (symKernel d p) * moment B p) +
      (m : ℂ)^2 * (conj (symKernel d p) * symKernel d p) := by simp [defect]; ring
  unfold pairing
  simp_rw [expand]
  simp only [sum_add_distrib,sum_sub_distrib, ← mul_sum]
  change _^2 * pairing (moment B) (moment B) - _ * pairing (moment B) (symKernel d) - _ * pairing (symKernel d) (moment B) + _ * pairing (symKernel d) (symKernel d) = _
  rw [frame_potential hd h,cross,rev,sym_gram]
  ring

theorem mub_bound {m d : ℕ} (hd : 2 ≤ d) {B : Fin m → Fin d → Fin d → ℂ}
    (h : IsMUB B) : m ≤ d+1 := by
  have hp := pairing_pos (defect B)
  rw [welch_identity hd h] at hp
  simp at hp
  by_contra! hn
  have h1 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have h3 : (d : ℝ)+1 < m := by exact_mod_cast hn
  have := mul_neg_of_pos_of_neg (show 0 < (m : ℝ)*(d+1)*(d-1) by positivity) (sub_neg.mpr h3)
  linarith

end
end QuantumMubAme
