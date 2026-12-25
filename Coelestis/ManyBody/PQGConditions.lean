import QM.ManyBody.RDM2

/-!
# MB-09 · P, Q, G positivity conditions for the 2-RDM (proof)

Proofs of the statements in `CoelestisStatements/ManyBody/PQGConditions.lean`, under the same
names, on top of the vendored `lean_dft` library (`QM.ManyBody.RDM`, `QM.ManyBody.RDM2`).

**Proof sketch.** Most of the content is already in `lean_dft`: `rdm2_posSemidef`,
`qMat_posSemidef`, `gMat_posSemidef` (pure states, via `quad_rdm2`, `quad_qMat`, `quad_gMat`:
`x† A x = ‖Σ_q x_q A_q Ψ‖²`), `qMat_eq_inner`, `gMat_eq_inner` (normal ordering with the
anticommutation relation `c_a c_b† = δ_ab - c_b† c_a`), `rdm2_eq_inner`, `qMat_eq_inner'`,
`inner_creOp`/`inner_annOp` (Gram forms), and the ensemble versions `rdm2Ens_posSemidef`,
`qMatEns_posSemidef`, `gMatEns_posSemidef`; `qMat_gMat_eq_expectation` and `pqg_eq_gram` (formerly
MB-09.2 and MB-09.3, retired as upstream restatements) package these. MB-09.5 is new: by
`sum_rdm2Ens_contract`, `Σ_k D_{ik,jk} = (N - 1) γ_ij`; for `N ≥ 2` the factor `N - 1` is nonzero,
so `γ = (N - 1)⁻¹ Σ_k D_{ik,jk}`, and this identity turns the ensemble P, Q, G conditions into
conditions on `D` alone. MB-09.6 (covariance form `G - g g† ⪰ 0`, `g_(i,j) = γ_ij`): with
`e_(k,l) = δ_kl`, antisymmetry (`rdm2Ens_swap`) and the contraction give `G e = N g`, and
`trace_rdm1Ens` gives `e† G e = N²`. For `y = x - t e`, `t = e† G x / N²`, Hermiticity of `G` gives
`x† (G - g g†) x = y† G y ≥ 0`, a Cauchy–Schwarz step written out.
-/

namespace Coelestis.ManyBody

open Matrix QM.ManyBody
open scoped ComplexOrder

/-- **P, Q, G conditions, pure state (MB-05.4, MB-05.13, MB-05.14).** For a normalized state `Ψ` (in particular any
`N`-electron state), the two-particle matrix `D`, the two-hole matrix `Q(γ, D)` and the
particle–hole matrix `G(γ, D)` are all positive semidefinite. -/
theorem pqg_posSemidef {M : ℕ} {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) :
    (rdm2 Ψ).PosSemidef ∧ (qMat (rdm1 Ψ) (rdm2 Ψ)).PosSemidef ∧
      (gMat (rdm1 Ψ) (rdm2 Ψ)).PosSemidef :=
  ⟨rdm2_posSemidef Ψ, qMat_posSemidef hΨ, gMat_posSemidef Ψ⟩

/-- **Q and G as expectation values (upstream `qMat_eq_inner`, `gMat_eq_inner`; formerly MB-09.2,
retired).** For a normalized state the affine expressions
`qMat γ D` and `gMat γ D` are exactly the two-hole and particle–hole expectation values:
`Q_{ij,kl} = ⟨Ψ, c_i c_j c_l† c_k† Ψ⟩` and `G_{ij,kl} = ⟨Ψ, c_i† c_j c_l† c_k Ψ⟩`
(the linear relations follow from the anticommutation relations; `Q` needs `⟨Ψ, Ψ⟩ = 1`). -/
theorem qMat_gMat_eq_expectation {M : ℕ} {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) (p q : Fin M × Fin M) :
    qMat (rdm1 Ψ) (rdm2 Ψ) p q = inner ℂ Ψ (annOp p.1 (annOp p.2 (creOp q.2 (creOp q.1 Ψ)))) ∧
      gMat (rdm1 Ψ) (rdm2 Ψ) p q = inner ℂ Ψ (creOp p.1 (annOp p.2 (creOp q.2 (annOp q.1 Ψ)))) :=
  ⟨qMat_eq_inner hΨ p q, gMat_eq_inner Ψ p q⟩

/-- **Gram form (upstream `rdm2_eq_inner`, `qMat_eq_inner'`, and `gMat_eq_inner` rewritten with
`inner_creOp`, `inner_annOp`; formerly MB-09.3, retired).** For a normalized state, `D`, `Q` and `G` are Gram matrices:
`D_{ij,kl} = ⟨c_j c_i Ψ, c_l c_k Ψ⟩`, `Q_{ij,kl} = ⟨c_j† c_i† Ψ, c_l† c_k† Ψ⟩`,
`G_{ij,kl} = ⟨c_j† c_i Ψ, c_l† c_k Ψ⟩`. This is why each is positive semidefinite. -/
theorem pqg_eq_gram {M : ℕ} {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) (p q : Fin M × Fin M) :
    rdm2 Ψ p q = inner ℂ (annOp p.2 (annOp p.1 Ψ)) (annOp q.2 (annOp q.1 Ψ)) ∧
      qMat (rdm1 Ψ) (rdm2 Ψ) p q = inner ℂ (creOp p.2 (creOp p.1 Ψ)) (creOp q.2 (creOp q.1 Ψ)) ∧
      gMat (rdm1 Ψ) (rdm2 Ψ) p q = inner ℂ (creOp p.2 (annOp p.1 Ψ)) (creOp q.2 (annOp q.1 Ψ)) := by
  refine ⟨rdm2_eq_inner Ψ p q, qMat_eq_inner' hΨ p q, ?_⟩
  rw [gMat_eq_inner, inner_creOp, inner_annOp]

/-- **P, Q, G conditions, ensembles (MB-05.5, MB-05.6, MB-05.21).** For an `N`-electron ensemble (convex combination
of normalized `N`-electron states), the ensemble `D`, `Q(γ, D)` and `G(γ, D)` are positive
semidefinite. -/
theorem pqg_posSemidef_ens {M N : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℝ} {Ψ : ι → Fock M}
    (h : IsNEnsemble N w Ψ) :
    (rdm2Ens w Ψ).PosSemidef ∧ (qMat (rdm1Ens w Ψ) (rdm2Ens w Ψ)).PosSemidef ∧
      (gMat (rdm1Ens w Ψ) (rdm2Ens w Ψ)).PosSemidef :=
  ⟨rdm2Ens_posSemidef h.1 Ψ, qMatEns_posSemidef h, gMatEns_posSemidef h.1 Ψ⟩

/-- **MB-09.5 (Garrod–Percus conditions on `D` alone).** Let `D` be the two-particle matrix of an
`N`-electron ensemble with `N ≥ 2`, and let `γ_D = (N - 1)⁻¹ Σ_k D_{ik,jk}` be its contraction.
Then `γ_D` is the ensemble's one-particle density matrix, and `D ⪰ 0`, `Q(γ_D, D) ⪰ 0` and
`G(γ_D, D) ⪰ 0`: three positivity conditions that refer to `D` only. -/
theorem pqg_conditions_of_rdm2 {M N : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℝ} {Ψ : ι → Fock M}
    (hN : 2 ≤ N) (h : IsNEnsemble N w Ψ) :
    rdm1Ens w Ψ = ((N : ℂ) - 1)⁻¹ • Matrix.of (fun i j => ∑ k, rdm2Ens w Ψ (i, k) (j, k)) ∧
      (rdm2Ens w Ψ).PosSemidef ∧
      (qMat (((N : ℂ) - 1)⁻¹ • Matrix.of (fun i j => ∑ k, rdm2Ens w Ψ (i, k) (j, k)))
        (rdm2Ens w Ψ)).PosSemidef ∧
      (gMat (((N : ℂ) - 1)⁻¹ • Matrix.of (fun i j => ∑ k, rdm2Ens w Ψ (i, k) (j, k)))
        (rdm2Ens w Ψ)).PosSemidef := by
  have hN1 : ((N : ℂ) - 1) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (show N ≠ 1 by omega)
  have hγ : rdm1Ens w Ψ =
      ((N : ℂ) - 1)⁻¹ • Matrix.of (fun i j => ∑ k, rdm2Ens w Ψ (i, k) (j, k)) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.of_apply, sum_rdm2Ens_contract h, smul_eq_mul,
      inv_mul_cancel_left₀ hN1]
  rw [← hγ]
  exact ⟨rfl, pqg_posSemidef_ens h⟩

/-- **MB-09.6 (Garrod–Percus covariance form of the G condition).** For an `N`-electron ensemble
with `N ≥ 1`, the particle–hole matrix with the `γγ` term subtracted,
`G_{ij,kl} - γ_ij conj(γ_kl)`, i.e. `G - g g†` with `g_(i,j) = γ_ij`, is positive semidefinite.
This is the form printed by Garrod and Percus (1964); for fixed `N` it follows from `G ⪰ 0`: with
`e_(k,l) = δ_kl`, antisymmetry and the contraction give `G e = N g` and `e† G e = N²`, and
`x† (G - g g†) x = y† G y` for `y = x - (e† G x / N²) e`. -/
theorem gMat_sub_outer_posSemidef {M N : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℝ}
    {Ψ : ι → Fock M} (hN : 1 ≤ N) (h : IsNEnsemble N w Ψ) :
    (gMat (rdm1Ens w Ψ) (rdm2Ens w Ψ) -
      vecMulVec (fun p : Fin M × Fin M => rdm1Ens w Ψ p.1 p.2)
        (star fun p : Fin M × Fin M => rdm1Ens w Ψ p.1 p.2)).PosSemidef := by
  set G := gMat (rdm1Ens w Ψ) (rdm2Ens w Ψ) with hGdef
  set g : Fin M × Fin M → ℂ := fun p => rdm1Ens w Ψ p.1 p.2 with hgdef
  have hG : G.PosSemidef := gMatEns_posSemidef h.1 Ψ
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  set e : Fin M × Fin M → ℂ := fun p => kd p.1 p.2 with hedef
  -- Contraction: `G e = N g`.
  have hGe : G *ᵥ e = (N : ℂ) • g := by
    funext p
    have h1 : (G *ᵥ e) p = ∑ k, G p (k, k) := by
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, hedef, kd, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h2 : ∀ k, G p (k, k) = kd p.2 k * rdm1Ens w Ψ p.1 k + rdm2Ens w Ψ (p.1, k) (p.2, k) := by
      intro k
      rw [hGdef, gMat, (rdm2Ens_swap w Ψ p.1 k p.2 k).2, sub_neg_eq_add]
    rw [h1, Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_add_distrib,
      sum_rdm2Ens_contract h]
    simp only [kd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Pi.smul_apply, smul_eq_mul, hgdef]
    ring
  -- Trace: `e† g = tr γ = N`.
  have htr : star e ⬝ᵥ g = N := by
    have : star e ⬝ᵥ g = ∑ i, rdm1Ens w Ψ i i := by
      simp [dotProduct, Fintype.sum_prod_type, hedef, hgdef, kd, apply_ite (star : ℂ → ℂ)]
    rw [this]
    exact trace_rdm1Ens h
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hG.isHermitian.sub
    (posSemidef_vecMulVec_self_star g).isHermitian, fun x => ?_⟩
  set c := star e ⬝ᵥ (G *ᵥ x) with hc
  -- `N (g† x) = e† G x`, since `G` is Hermitian.
  have hgx : (N : ℂ) * (star g ⬝ᵥ x) = c := by
    have hs : star ((N : ℂ) • g) = (N : ℂ) • star g := by
      rw [star_smul]; simp
    rw [← smul_eq_mul, ← smul_dotProduct, ← hs, ← hGe, star_mulVec, hG.isHermitian.eq,
      ← dotProduct_mulVec]
  have hxg : (N : ℂ) * (star x ⬝ᵥ g) = star c := by
    rw [star_dotProduct, ← hgx, star_mul']
    simp
  have hxGe : star x ⬝ᵥ (G *ᵥ e) = star c := by
    rw [hGe, dotProduct_smul, smul_eq_mul, hxg]
  have heGe : star e ⬝ᵥ (G *ᵥ e) = (N : ℂ) * N := by
    rw [hGe, dotProduct_smul, smul_eq_mul, htr]
  have houter : star x ⬝ᵥ (vecMulVec g (star g) *ᵥ x) = (star x ⬝ᵥ g) * (star g ⬝ᵥ x) := by
    simp only [dotProduct, mulVec, vecMulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  -- Shift `x` along `e`: `y = x - t e` with `t = e† G x / N²`.
  set t : ℂ := c / ((N : ℂ) * N) with ht
  have hst : star t = star c / ((N : ℂ) * N) := by
    rw [ht, star_div₀]; simp
  have key : star x ⬝ᵥ ((G - vecMulVec g (star g)) *ᵥ x) =
      star (x - t • e) ⬝ᵥ (G *ᵥ (x - t • e)) := by
    rw [sub_mulVec, dotProduct_sub, houter, mulVec_sub, mulVec_smul, star_sub, star_smul,
      dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, hxGe, heGe, hst, ← hc]
    have hx1 : star x ⬝ᵥ g = star c / N := by
      rw [← hxg]; field_simp
    have hx2 : star g ⬝ᵥ x = c / N := by
      rw [← hgx]; field_simp
    rw [hx1, hx2, ht]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [key]
  exact hG.dotProduct_mulVec_nonneg _

end Coelestis.ManyBody
