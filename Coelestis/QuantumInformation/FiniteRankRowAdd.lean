import Mathlib

/-!
# QI-125 · Finite rank row addition

An elementary row addition preserves linear independence over a division ring.
This finite rank step follows the elementary-operator treatment in Axler,
*Linear Algebra Done Right*, §3.B, and the binary tableau route of Gottesman
(1998), https://arxiv.org/abs/quant-ph/9807006.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

def rowAdd {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {m : ℕ} (i j : Fin m) (c : 𝕜) (rows : Fin m → V) : Fin m → V :=
  fun k => if k = j then rows k + c • rows i else rows k

theorem rowAdd_involutive {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : 𝕜) (rows : Fin m → V) :
    rowAdd i j (-c) (rowAdd i j c rows) = rows := by
  funext k
  by_cases hkj : k = j
  · subst k
    simp [rowAdd, hij]
  · simp [rowAdd, hkj]

theorem rowAdd_linearIndependent {𝕜 V : Type*} [DivisionRing 𝕜] [AddCommGroup V]
    [Module 𝕜 V] {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : 𝕜)
    {rows : Fin m → V} (hrows : LinearIndependent 𝕜 rows) :
    LinearIndependent 𝕜 (rowAdd i j c rows) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hbase : ∀ a : Fin m, (if a = i then (g a + g j * c) • rows a else g a • rows a) =
      g a • rows a + (if a = i then (g j * c) • rows a else 0) := by
    intro a
    by_cases ha : a = i <;> simp [ha, add_smul]
  have hbase' : ∀ a : Fin m, (if a = j then g a • rows a + (g a * c) • rows i else g a • rows a) =
      g a • rows a + (if a = j then (g a * c) • rows i else 0) := by
    intro a
    by_cases ha : a = j <;> simp [ha]
  have hsum : ∑ x : Fin m, (if x = i then (g x + g j * c) else g x) • rows x = 0 := by
    have hg' := hg
    simp_rw [rowAdd, smul_ite, smul_add, smul_smul] at hg'
    calc
      ∑ x, (if x = i then (g x + g j * c) else g x) • rows x =
          ∑ x, g x • rows x + ∑ x, (if x = i then (g j * c) • rows x else 0) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x hx
            by_cases hx_i : x = i <;> simp [hx_i, add_smul]
      _ = ∑ x, g x • rows x + (g j * c) • rows i := by
            congr 1
            simp [Finset.sum_ite_eq', hij]
      _ = ∑ x, g x • rows x + ∑ x, (if x = j then (g x * c) • rows i else 0) := by
            congr 1
            simp [Finset.sum_ite_eq']
      _ = ∑ x, (if x = j then g x • rows x + (g x * c) • rows i else g x • rows x) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x hx
            exact (hbase' x).symm
      _ = 0 := hg'
  have hh := Fintype.linearIndependent_iff.mp hrows
    (fun x => if x = i then g x + g j * c else g x) hsum
  by_cases hki : k = i
  · subst k
    have hj : g j = 0 := by
      have h := hh j
      simpa [Ne.symm hij] using h
    simpa [hj] using hh i
  · have hk := hh k
    simpa [hki] using hk

end Coelestis.QuantumInformation
