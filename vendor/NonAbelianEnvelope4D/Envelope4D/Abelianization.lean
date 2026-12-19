module
public import Envelope4D.Core

/-!
# Local equator saturation and vertex abelianization

When all four equator holonomies of a unitary-link three-cube are minus
the identity, its corner plaquettes obey a signed product relation and
commute. Vertex abelianization extends these hypotheses to all oriented
triangles at one vertex with at least three directions.
-/

@[expose] public noncomputable section

namespace Envelope4D

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Hex

variable (h : Hex ι)

/-- **3-Cube Commutator Lemma (All U(N), N >= 1):**
    If all 4 equators of a unit 3-cube equal `-1`, then:
    1. `d = -a`, `e = -b`, `f = -c`;
    2. Opposite faces satisfy `P12_opp = star P12`, `P01_opp = star P01`, `P02_opp = P02`;
    3. `P02 = -(P01 * P12)`;
    4. `P01, P02, P12` pairwise commute! -/
theorem equators_neg_one_commute
    (had : (h.a : M ι) * star (h.d : M ι) = -1)
    (hbe : (h.b : M ι) * star (h.e : M ι) = -1)
    (hcf : (h.c : M ι) * star (h.f : M ι) = -1)
    (hW : (h.W : M ι) = -1) :
    ((h.d : M ι) = -(h.a : M ι)) ∧
    ((h.e : M ι) = -(h.b : M ι)) ∧
    ((h.f : M ι) = -(h.c : M ι)) ∧
    ((h.P12_opp : M ι) = star (h.P12 : M ι)) ∧
    ((h.P01_opp : M ι) = star (h.P01 : M ι)) ∧
    ((h.P02_opp : M ι) = (h.P02 : M ι)) ∧
    ((h.P02 : M ι) = -((h.P01 : M ι) * (h.P12 : M ι))) ∧
    ((h.P01 : M ι) * (h.P12 : M ι) = (h.P12 : M ι) * (h.P01 : M ι)) ∧
    ((h.P01 : M ι) * (h.P02 : M ι) = (h.P02 : M ι) * (h.P01 : M ι)) ∧
    ((h.P12 : M ι) * (h.P02 : M ι) = (h.P02 : M ι) * (h.P12 : M ι)) := by
  have hd : (h.d : M ι) = -(h.a : M ι) := by
    have h1 := congrArg (fun X => star (h.a : M ι) * X) had
    simp only [← mul_assoc, unit_star_mul, one_mul, mul_neg, mul_one] at h1
    have h2 := congrArg star h1
    simp only [star_star, star_neg] at h2
    exact h2
  have he : (h.e : M ι) = -(h.b : M ι) := by
    have h1 := congrArg (fun X => star (h.b : M ι) * X) hbe
    simp only [← mul_assoc, unit_star_mul, one_mul, mul_neg, mul_one] at h1
    have h2 := congrArg star h1
    simp only [star_star, star_neg] at h2
    exact h2
  have hf : (h.f : M ι) = -(h.c : M ι) := by
    have h1 := congrArg (fun X => star (h.c : M ι) * X) hcf
    simp only [← mul_assoc, unit_star_mul, one_mul, mul_neg, mul_one] at h1
    have h2 := congrArg star h1
    simp only [star_star, star_neg] at h2
    exact h2
  -- Express P01, P02, P12 in terms of a, b, c
  have hP01 : (h.P01 : M ι) = -((h.a : M ι) * star (h.c : M ι)) := by
    simp [P01, hf]
  have hP02 : (h.P02 : M ι) = (h.b : M ι) * star (h.c : M ι) := by
    simp [P02]
  have hP12 : (h.P12 : M ι) = (h.b : M ι) * star (h.a : M ι) := by
    simp [P12, hd, he]
  -- Opposite faces
  have hopp12 : (h.P12_opp : M ι) = star (h.P12 : M ι) := by
    simp [P12_opp, hP12]
  have hopp01 : (h.P01_opp : M ι) = star (h.P01 : M ι) := by
    simp [P01_opp, hd, hP01]
  have hopp02 : (h.P02_opp : M ι) = (h.P02 : M ι) := by
    simp [P02_opp, he, hf, hP02]
  -- Product relation P12 * P01 = -P02 (holds unconditionally from d=-a, e=-b, f=-c!)
  have hprod_rev : (h.P12 : M ι) * (h.P01 : M ι) = -(h.P02 : M ι) := by
    rw [hP12, hP01]
    simp only [mul_neg, mul_assoc]
    rw [← mul_assoc (star (h.a : M ι)), unit_star_mul, one_mul, hP02]
  have hW_clean : (h.W : M ι) = (h.P02 : M ι) * star (h.P12 : M ι) * star (h.P01 : M ι) :=
    h.W_eq_corner_plaqs
  have hprod : (h.P02 : M ι) = -((h.P01 : M ι) * (h.P12 : M ι)) := by
    have h1 := congrArg (fun X => X * ((h.P01 : M ι) * (h.P12 : M ι))) (hW_clean.symm.trans hW)
    simp only [mul_assoc, neg_mul, one_mul] at h1
    rw [← mul_assoc (star (h.P01 : M ι)), unit_star_mul, one_mul,
        unit_star_mul, mul_one] at h1
    exact h1
  have hcomm1 : (h.P01 : M ι) * (h.P12 : M ι) = (h.P12 : M ι) * (h.P01 : M ι) := by
    have h1 : -((h.P01 : M ι) * (h.P12 : M ι)) = -((h.P12 : M ι) * (h.P01 : M ι)) := by
      rw [← hprod, hprod_rev, neg_neg]
    exact neg_inj.mp h1
  have hcomm2 : (h.P01 : M ι) * (h.P02 : M ι) = (h.P02 : M ι) * (h.P01 : M ι) := by
    rw [hprod]; simp only [mul_neg, neg_mul, ← mul_assoc, hcomm1]
  have hcomm3 : (h.P12 : M ι) * (h.P02 : M ι) = (h.P02 : M ι) * (h.P12 : M ι) := by
    rw [hprod]; simp only [mul_neg, neg_mul, mul_assoc]
    rw [← mul_assoc (h.P12 : M ι), ← hcomm1, mul_assoc]
  exact ⟨hd, he, hf, hopp12, hopp01, hopp02, hprod, hcomm1, hcomm2, hcomm3⟩

end Hex

/-- **Theorem 2(a): Universal Non-Abelian Vertex Abelianization & Matrix Cocycle Representation (ALL D >= 3, ALL U(N)).**
    If the corner plaquettes `P i j` (`i < j`) at a vertex satisfy the 3-cube commutator relation
    `P i k = -(P i j * P j k)` and `[P i j, P j k] = 0` for all `i < j < k`, then:
    1. Defining `w 0 = 1` and `w k = -(P 0 k)` (unitary!), we have `P i j = -(star (w i)) * (w j)`
       for ALL `0 ≤ i < j < D`;
    2. ALL `C(D, 2)` corner plaquettes `P i j` pairwise commute! -/
theorem vertex_abelianization_cocycle {D : ℕ} (hD : 3 ≤ D)
    (P : (i j : Fin D) → i < j → G ι)
    (hrel : ∀ (i j k : Fin D) (hij : i < j) (hjk : j < k),
      ((P i k (lt_trans hij hjk) : M ι) = -((P i j hij : M ι) * (P j k hjk : M ι))) ∧
      ((P i j hij : M ι) * (P j k hjk : M ι) = (P j k hjk : M ι) * (P i j hij : M ι))) :
    ∃ w : Fin D → G ι,
      (∀ (i j : Fin D) (hij : i < j),
        (P i j hij : M ι) = -(star (w i : M ι) * (w j : M ι))) ∧
      (∀ (i j : Fin D), (w i : M ι) * (w j : M ι) = (w j : M ι) * (w i : M ι)) ∧
      (∀ (i j a b : Fin D) (hij : i < j) (hab : a < b),
        (P i j hij : M ι) * (P a b hab : M ι) = (P a b hab : M ι) * (P i j hij : M ι)) := by
  let z0 : Fin D := ⟨0, by omega⟩
  -- Define unitary w : Fin D → G ι by w 0 = 1, w k = - P 0 k
  let negUnit : G ι → G ι := fun u => ⟨-(u : M ι), by
    constructor
    · simp
    · simp⟩
  let w : Fin D → G ι := fun k =>
    if hk : z0 < k then negUnit (P z0 k hk) else 1
  have hw0 : (w z0 : M ι) = 1 := by simp [w]
  have hwk : ∀ (k : Fin D) (hk : z0 < k), (w k : M ι) = -(P z0 k hk : M ι) := by
    intro k hk; simp [w, hk, negUnit]
  -- First prove the cocycle identity P i j = - star (w i) * (w j) for all i < j
  have hcoc : ∀ (i j : Fin D) (hij : i < j),
      (P i j hij : M ι) = -(star (w i : M ι) * (w j : M ι)) := by
    intro i j hij
    by_cases hi : z0 < i
    · have hj : z0 < j := lt_trans hi hij
      have hr := (hrel z0 i j hi hij).1
      -- P 0 j = -(P 0 i * P i j) => P i j = -(star (P 0 i) * P 0 j)
      have h1 := congrArg (fun X => star (P z0 i hi : M ι) * X) hr
      simp only [mul_neg, ← mul_assoc, unit_star_mul, one_mul] at h1
      rw [hwk i hi, hwk j hj, star_neg, neg_mul, mul_neg, neg_neg]
      exact neg_eq_iff_eq_neg.mp h1.symm
    · have hi0 : i = z0 := Fin.ext (by change i.val = 0; change ¬(0 < i.val) at hi; omega)
      subst hi0
      rw [hw0, hwk j hij]
      simp
  -- Second prove all w_i pairwise commute!
  have hw_comm : ∀ (i j : Fin D), (w i : M ι) * (w j : M ι) = (w j : M ι) * (w i : M ι) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · by_cases hi : z0 < i
      · have hj : z0 < j := lt_trans hi hij
        have hr := hrel z0 i j hi hij
        rw [hwk i hi, hwk j hj, hr.1]
        simp only [neg_mul, mul_neg, neg_neg, ← mul_assoc, hr.2]
      · have hi0 : i = z0 := Fin.ext (by change i.val = 0; change ¬(0 < i.val) at hi; omega)
        subst hi0; rw [hw0]; simp
    · rfl
    · by_cases hj : z0 < j
      · have hi : z0 < i := lt_trans hj hji
        have hr := hrel z0 j i hj hji
        rw [hwk i hi, hwk j hj, hr.1]
        simp only [neg_mul, mul_neg, neg_neg, mul_assoc, ← hr.2]
      · have hj0 : j = z0 := Fin.ext (by change j.val = 0; change ¬(0 < j.val) at hj; omega)
        subst hj0; rw [hw0]; simp
  -- Also star (w i) commutes with w j (since w i is unitary!)
  have hw_star_comm : ∀ (i j : Fin D), star (w i : M ι) * (w j : M ι) = (w j : M ι) * star (w i : M ι) := by
    intro i j
    have h1 := congrArg (fun X => star (w i : M ι) * X * star (w i : M ι)) (hw_comm i j)
    simp only [← mul_assoc, unit_star_mul, one_mul] at h1
    simp only [mul_assoc, unit_mul_star, mul_one] at h1
    exact h1.symm
  -- Third prove all corner plaquettes pairwise commute!
  have hP_comm : ∀ (i j a b : Fin D) (hij : i < j) (hab : a < b),
      (P i j hij : M ι) * (P a b hab : M ι) = (P a b hab : M ι) * (P i j hij : M ι) := by
    intro i j a b hij hab
    rw [hcoc i j hij, hcoc a b hab]
    simp only [neg_mul, mul_neg, neg_neg]
    calc star (w i : M ι) * (w j : M ι) * (star (w a : M ι) * (w b : M ι))
        = star (w i : M ι) * ((w j : M ι) * star (w a : M ι)) * (w b : M ι) := by simp [mul_assoc]
      _ = star (w i : M ι) * (star (w a : M ι) * (w j : M ι)) * (w b : M ι) := by rw [← hw_star_comm a j]
      _ = (star (w i : M ι) * star (w a : M ι)) * ((w j : M ι) * (w b : M ι)) := by simp [mul_assoc]
      _ = (star (w a : M ι) * star (w i : M ι)) * ((w b : M ι) * (w j : M ι)) := by
            rw [← star_mul, ← star_mul, hw_comm a i, hw_comm j b]
      _ = star (w a : M ι) * (star (w i : M ι) * (w b : M ι)) * (w j : M ι) := by simp [mul_assoc]
      _ = star (w a : M ι) * ((w b : M ι) * star (w i : M ι)) * (w j : M ι) := by rw [hw_star_comm i b]
      _ = star (w a : M ι) * (w b : M ι) * (star (w i : M ι) * (w j : M ι)) := by simp [mul_assoc]
  exact ⟨w, hcoc, hw_comm, hP_comm⟩

end Envelope4D
