import Coelestis.GeneralRelativity.LovelockGeneralJetEinstein
import CoelestisTest.GeneralRelativity.LovelockFourDimEinstein

/-!
# Tests for `LovelockGeneralJetEinstein`

* Known answers: the jet at the origin of the hyperbolic metric `dx² + e^{2x} dy²`
  (`g = δ`, `g_{11,0} = 2`, `g_{11,00} = 4`) has `R_0101 = −1` (Gauss curvature `−1`; the
  Christoffel-squared term contributes `+1`) and scalar curvature `−2`; the flat jet has
  zero curvature, and so does its image under every quadratic change (`lovelockJetRiemann_quadJet_unit`); the jet
  of the quadratic change of the flat metric with `Γ^0_{00} = 1` in one dimension.
* Witness for every hypothesis of GR-15.28: the symmetrised metric `½(g_ij + g_ji)`.
  It is smooth (linear), symmetric, natural under cubic, quadratic and invertible
  linear changes, and covariantly divergence-free along cubic metrics; GR-15.28 applies.
-/

set_option autoImplicit false

open scoped Matrix ContDiff

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity

/-! ### Known answers -/

/-- The second-order jet of `dx² + e^{2x} dy²` at the origin. -/
noncomputable def hypJet : LovelockJet (Fin 2) :=
  (fun a b => if a = b then 1 else 0,
    fun a b e => if a = 1 ∧ b = 1 ∧ e = 0 then 2 else 0,
    fun a b e f => if a = 1 ∧ b = 1 ∧ e = 0 ∧ f = 0 then 4 else 0)

example : lovelockJetRiemann hypJet 0 1 0 1 = -1 := by
  simp only [lovelockJetRiemann, hypJet, lovelock_of_unit, inv_one, lovelock_sum_one_mul,
    lovelockRiemannJet, lovelockJetChristoffel]
  norm_num [Fin.sum_univ_two]

example : lovelockJetScalar hypJet = -2 := by
  simp only [lovelockJetScalar, lovelockJetRicci, lovelockJetRiemann, hypJet, lovelock_of_unit,
    inv_one, lovelock_sum_one_mul, lovelockRiemannJet, lovelockJetChristoffel]
  norm_num [Fin.sum_univ_two]

example (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (hΓ : ∀ c e f, Γ c e f = Γ c f e) :
    lovelockJetRiemann (lovelockQuadJet Γ ((fun a b => if a = b then 1 else 0), 0, 0)) = 0 := by
  rw [lovelockJetRiemann_quadJet_unit Γ hΓ 0 (fun _ _ _ => rfl) 0 (fun _ _ _ _ => rfl)]
  funext a b c d
  simp [lovelockJetRiemann, lovelockRiemannJet, lovelockJetChristoffel]

/-- One dimension, `x = y + ½ y²`: the flat metric pulls back to `(1 + y)²`, with jet
`(1, 2, 2)`. -/
example : lovelockQuadJet (fun _ _ _ => 1) ((fun _ _ => 1), 0, 0) =
    ((fun _ _ : Fin 1 => 1), (fun _ _ _ => 2), (fun _ _ _ _ => 2)) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext a b e
    simp [lovelockQuadJet]
    norm_num
  · funext a b e f
    simp [lovelockQuadJet]
    norm_num

/-! ### Witness: the symmetrised metric -/

noncomputable def metSymLin (i j : Fin 4) : LovelockJet (Fin 4) →ₗ[ℝ] ℝ where
  toFun J := (J.1 i j + J.1 j i) / 2
  map_add' J K := by
    simp only [Prod.fst_add, Pi.add_apply]
    ring
  map_smul' x J := by
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

noncomputable def metSym (i j : Fin 4) : LovelockJet (Fin 4) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (metSymLin i j)

theorem metSym_apply (i j : Fin 4) (J : LovelockJet (Fin 4)) :
    metSym i j J = (J.1 i j + J.1 j i) / 2 := rfl

theorem metSym_natural (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : Fin 4) :
    metSym i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
      ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
        fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
        metSym k l (lovelockMetricJet (lovelockPolyMetric q 0)) := by
  rw [lovelockMetricJet_cubicPullback q c h23 h34, lovelockMetricJet_polyMetric]
  simp [(lovelockJet2_cubicChange_zero c _).2.2.1, Finset.sum_ite_eq', metSym_apply,
    lovelockCoordChangeJet]

theorem metSym_covDiv (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (_ht : ∀ a b c d j, t a b c d j = t b a c d j)
    (i : Fin 4) :
    lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => metSym a b (lovelockPolyJet q t y)) 0 i = 0 := by
  rw [← lovelockPolyDivergence_eq_covDiv (fun i j => ⇑(metSym i j)) q t i,
    lovelockPolyDivergence_eq (fun i j => ⇑(metSym i j)) (fun i j => metSym i j) q
      (fun i j => (metSym i j).hasFDerivAt)]
  simp [metSym_apply, lovelockPolyJetVelocity, lovelockPolyFirst]

theorem metSym_natGL (L : Matrix (Fin 4) (Fin 4) ℝ) (J : LovelockJet (Fin 4)) (i j : Fin 4) :
    metSym i j (lovelockLinearJet L J) = ∑ k, ∑ l, L k i * L l j * metSym k l J := by
  have hsw : ∑ k, ∑ l, L k j * L l i * J.1 k l = ∑ k, ∑ l, L k i * L l j * J.1 l k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [metSym_apply, lovelockLinearJet, lovelockPull2]
  rw [hsw, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem metSym_natQuad (J : LovelockJet (Fin 4)) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hΓ : ∀ c e f, Γ c e f = Γ c f e) (i j : Fin 4) :
    metSym i j (lovelockMetricJet (lovelockPullback (lovelockQuadMetric J) (lovelockQuadChange Γ))) =
      ∑ k, ∑ l, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) *
        fderiv ℝ (fun y => lovelockQuadChange Γ y l) 0 (Pi.single j 1) *
        metSym k l (lovelockMetricJet (lovelockQuadMetric J)) := by
  have hjac : ∀ k i, fderiv ℝ (fun y => lovelockQuadChange Γ y k) 0 (Pi.single i 1) =
      if k = i then 1 else 0 := by
    intro k i
    rw [(lovelockJet2_quadChange Γ k 0).2.2.1 i]
    simp
  rw [lovelockMetricJet_quadPullback Γ hΓ J, lovelockMetricJet_quadMetric]
  simp only [hjac, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, metSym_apply]
  rfl

/-- GR-15.28 applied to the symmetrised metric: the hypotheses hold together. -/
example : ∃ Λ α : ℝ, ∀ J : LovelockJet (Fin 4), (Matrix.of J.1).PosDef →
    (∀ a b e, J.2.1 a b e = J.2.1 b a e) → (∀ a b e f, J.2.2 a b e f = J.2.2 b a e f) →
    (∀ a b e f, J.2.2 a b e f = J.2.2 a b f e) → ∀ i j,
    metSym i j J = Λ * J.1 i j + α * lovelockJetEinstein J i j :=
  lovelock_four_dim_einstein_general (fun i j => ⇑(metSym i j))
    (fun i j => (metSym i j).contDiff.contDiffOn)
    (fun i j J _ => by simp only [metSym_apply]; ring)
    metSym_natural metSym_covDiv (fun L _ J _ i j => metSym_natGL L J i j)
    (fun J Γ _ _ _ _ hΓ i j => metSym_natQuad J Γ hΓ i j)

end Coelestis.GeneralRelativity.Test
