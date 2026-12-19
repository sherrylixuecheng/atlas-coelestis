module
public import Envelope4D.Abelianization

/-!
# Local U(N) three-cube equality conditions and determinant obstruction

Simultaneous saturation of two three-cube cost bounds forces a quadratic
identity for a corner plaquette. Matrices obeying this identity and having
determinant one have even rank.
-/

@[expose] public noncomputable section

namespace Envelope4D

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Hex

/-- **Theorem 3(a): Local 3D Floor Equality Rigidity (ALL U(N), N >= 1):**
    Saturating `Sh = 8 * dim ι` and `3 * Sh = 8 * Sf` forces `d = -a`, `e = -b`, `f = -c`,
    `W = -1`, `P01 = P12`, `P02 = star P01`, `P01^2 - P01 + 1 = 0`, and conjugate opposite faces. -/
theorem floor_rigidity (h : Hex ι)
    (hSh : h.Sh = 8 * dim ι) (hlin : 3 * h.Sh = 8 * h.Sf) :
    ((h.P01 : M ι) = (h.P12 : M ι)) ∧
    ((h.P02 : M ι) = star (h.P01 : M ι)) ∧
    ((h.P01 : M ι) ^ 2 - (h.P01 : M ι) + 1 = 0) ∧
    ((h.P12_opp : M ι) = star (h.P12 : M ι)) ∧
    ((h.P01_opp : M ι) = star (h.P01 : M ι)) ∧
    ((h.P02_opp : M ι) = (h.P02 : M ι)) := by
  have hsos := h.cube_sos_identity
  have hzero : (2 / 3 : ℝ) * (ns h.z + h.q)
      + (1 / 3 : ℝ) * (ns h.u1 + ns h.u2 + ns h.u3)
      + ns ((h.W : M ι) + 1) = 0 := by linarith
  have hz : h.z = 0 := (ns_eq_zero_iff _).mp (by
    linarith [ns_nonneg h.z, h.q_nonneg, ns_nonneg h.u1, ns_nonneg h.u2, ns_nonneg h.u3,
      ns_nonneg ((h.W : M ι) + 1)])
  have hu1 : h.u1 = 0 := (ns_eq_zero_iff _).mp (by
    linarith [ns_nonneg h.z, h.q_nonneg, ns_nonneg h.u1, ns_nonneg h.u2, ns_nonneg h.u3,
      ns_nonneg ((h.W : M ι) + 1)])
  have hu2 : h.u2 = 0 := (ns_eq_zero_iff _).mp (by
    linarith [ns_nonneg h.z, h.q_nonneg, ns_nonneg h.u1, ns_nonneg h.u2, ns_nonneg h.u3,
      ns_nonneg ((h.W : M ι) + 1)])
  have hu3 : h.u3 = 0 := (ns_eq_zero_iff _).mp (by
    linarith [ns_nonneg h.z, h.q_nonneg, ns_nonneg h.u1, ns_nonneg h.u2, ns_nonneg h.u3,
      ns_nonneg ((h.W : M ι) + 1)])
  have hW1 : (h.W : M ι) + 1 = 0 := (ns_eq_zero_iff _).mp (by
    linarith [ns_nonneg h.z, h.q_nonneg, ns_nonneg h.u1, ns_nonneg h.u2, ns_nonneg h.u3,
      ns_nonneg ((h.W : M ι) + 1)])
  have hv1 : h.v1 = 0 := by rw [h.v1_eq, hz, hu1, hu2, hu3]; simp
  have hv2 : h.v2 = 0 := by rw [h.v2_eq, hz, hu1, hu2, hu3]; simp
  have hv3 : h.v3 = 0 := by rw [h.v3_eq, hz, hu1, hu2, hu3]; simp
  have he1 : (h.P01 : M ι) + (h.P02 : M ι) - 1 = 0 := by
    change h.e1 = 0; rw [h.e1_eq, hv1, hu3]; simp
  have he2 : (h.P12 : M ι) + (h.P02 : M ι) - 1 = 0 := by
    change h.e2 = 0
    have hs : star h.e2 = 0 := by rw [h.e2_star_eq, hv2, hu2]; simp
    have := congrArg star hs; simpa using this
  have he3 : (h.P12 : M ι) + star (h.P01 : M ι) - 1 = 0 := by
    change h.e3 = 0; rw [h.e3_eq, hv3, hu1]; simp
  have h12 : (h.P01 : M ι) = (h.P12 : M ι) := by
    have hsub := congrArg₂ (· - ·) he1 he2
    simp only [sub_zero] at hsub
    have hlin : ((h.P01 : M ι) + (h.P02 : M ι) - 1) - ((h.P12 : M ι) + (h.P02 : M ι) - 1) =
        (h.P01 : M ι) - (h.P12 : M ι) := by abel
    rw [hlin] at hsub
    exact sub_eq_zero.mp hsub
  have h02 : (h.P02 : M ι) = star (h.P01 : M ι) := by
    have hsub := congrArg₂ (· - ·) he2 he3
    simp only [sub_zero] at hsub
    have hlin : ((h.P12 : M ι) + (h.P02 : M ι) - 1) - ((h.P12 : M ι) + star (h.P01 : M ι) - 1) =
        (h.P02 : M ι) - star (h.P01 : M ι) := by abel
    rw [hlin] at hsub
    exact sub_eq_zero.mp hsub
  have hsum_star : (h.P01 : M ι) + star (h.P01 : M ι) = 1 := by
    rw [h02] at he1
    exact sub_eq_zero.mp he1
  have hquad : (h.P01 : M ι) ^ 2 - (h.P01 : M ι) + 1 = 0 := by
    have hmul := congrArg (fun X => (h.P01 : M ι) * X) hsum_star
    simp only [mul_add, unit_mul_star, mul_one] at hmul
    rw [← sq] at hmul
    calc (h.P01 : M ι) ^ 2 - (h.P01 : M ι) + 1
        = ((h.P01 : M ι) ^ 2 + 1) - (h.P01 : M ι) := by abel
      _ = (h.P01 : M ι) - (h.P01 : M ι) := by rw [hmul]
      _ = 0 := sub_self _
  have hd : (h.d : M ι) = -(h.a : M ι) := eq_neg_of_add_eq_zero_right hu1
  have he : (h.e : M ι) = -(h.b : M ι) := eq_neg_of_add_eq_zero_right hu2
  have hf : (h.f : M ι) = -(h.c : M ι) := eq_neg_of_add_eq_zero_right hu3
  have hW : (h.W : M ι) = -1 := eq_neg_of_add_eq_zero_left hW1
  have had : (h.a : M ι) * star (h.d : M ι) = -1 := by
    rw [hd, star_neg, mul_neg, unit_mul_star]
  have hbe : (h.b : M ι) * star (h.e : M ι) = -1 := by
    rw [he, star_neg, mul_neg, unit_mul_star]
  have hcf : (h.c : M ι) * star (h.f : M ι) = -1 := by
    rw [hf, star_neg, mul_neg, unit_mul_star]
  have hcomm := h.equators_neg_one_commute had hbe hcf hW
  exact ⟨h12, h02, hquad, hcomm.2.2.2.1, hcomm.2.2.2.2.1, hcomm.2.2.2.2.2.1⟩

end Hex

/-- **Theorem 3(b) Odd-Rank `SU(N)` Impossibility (2-Line Determinant Proof!):**
    If `Q : M (Fin N)` satisfies `Q^2 - Q + 1 = 0` and `Q.det = 1`, then `Even N`.
    Hence NO odd-rank `SU(N)` field (including QCD `SU(3)`) can attain `Δ_3 / |Λ| = -9/2`! -/
theorem su_odd_rank_impossible_3d {N : ℕ} (Q : M (Fin N))
    (hQ : Q ^ 2 - Q + 1 = 0) (hdet : Q.det = 1) : Even N := by
  have hcube : Q ^ 3 = -1 := by
    have hmul := congrArg (fun X => (Q + 1) * X) hQ
    have hexp : (Q + 1) * (Q ^ 2 - Q + 1) = Q ^ 3 + 1 := by
      calc (Q + 1) * (Q ^ 2 - Q + 1)
          = Q * (Q ^ 2) - Q * Q + Q + Q ^ 2 - Q + 1 := by noncomm_ring
        _ = Q ^ 3 + 1 := by rw [← pow_succ', ← sq]; abel
    rw [hexp, mul_zero] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hdet3 : (Q ^ 3).det = (-1 : M (Fin N)).det := congrArg Matrix.det hcube
  rw [Matrix.det_pow, hdet, one_pow, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one] at hdet3
  rcases Nat.even_or_odd N with hev | ⟨k, hk⟩
  · exact hev
  · rw [hk] at hdet3
    have hodd : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hodd] at hdet3
    norm_num at hdet3

end Envelope4D
