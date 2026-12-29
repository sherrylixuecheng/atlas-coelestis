import Coelestis.GeneralRelativity.LovelockFourDimEinstein
import CoelestisTest.GeneralRelativity.LovelockNormalSliceReconstruction

/-!
# Tests for `LovelockFourDimEinstein`

* Known answers: the curvature of the coordinate plane `01` in four dimensions has
  `Ric_00 = 1`, `Scal = 2`; the probe jet `g_{00,11} = 1` has Einstein components
  `G_11 = 0`, `G_22 = 1/2`; a coordinate swap fixes the flat jet (`lovelock_linearJet_polyJet`).
* Witness for GR-15.21 (`δ` is invariant) and GR-15.23 (the Ricci map is linear and
  `O(4)`-equivariant: `ricci_pull4`).
* Non-degenerate witness for every hypothesis of GR-15.25 and GR-15.26: the
  symmetrised linearised Einstein tensor `½(G_ij + G_ji)` of the second jet. It is
  smooth (linear), symmetric, natural under cubic changes (its curvature ignores the
  coordinate-change jets, `lovelockRiemannJet_coordChange`), natural under orthogonal linear changes
  (`einstein_pull4`), and covariantly divergence-free along cubic metrics (linearised
  contracted Bianchi identity, `einstein_thirdJet_div`). Its value at the probe jet is
  not constant (`1/2`), so the curvature part is exercised.
-/

set_option autoImplicit false

open scoped Matrix ContDiff

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity

/-! ### Known answers -/

/-- The curvature of the coordinate plane `01` in four dimensions: `Ric = diag(1,1,0,0)`, `Scal = 2`. -/
example : lovelockRicci (fun p q r s : Fin 4 =>
    ((if p = 0 then 1 else 0) * (if q = 1 then 1 else 0) - (if q = 0 then 1 else 0) * (if p = 1 then 1 else 0)) *
    ((if r = 0 then 1 else 0) * (if s = 1 then 1 else 0) - (if s = 0 then 1 else 0) * (if r = 1 then 1 else 0)))
      0 0 = 1 := by
  norm_num [lovelockRicci, Fin.sum_univ_four]

example : lovelockScalar (fun p q r s : Fin 4 =>
    ((if p = 0 then 1 else 0) * (if q = 1 then 1 else 0) - (if q = 0 then 1 else 0) * (if p = 1 then 1 else 0)) *
    ((if r = 0 then 1 else 0) * (if s = 1 then 1 else 0) - (if s = 0 then 1 else 0) * (if r = 1 then 1 else 0))) = 2 := by
  norm_num [lovelockScalar, lovelockRicci, Fin.sum_univ_four]

/-- The probe jet `g_{00,11} = 1` (the one used for `β = -α/2`): `Ric_11 = -1/2`, `Scal = -1`,
and Einstein component `G_11 = 0`, `G_00 = 0`, `G_22 = 1`. -/
noncomputable def probeW : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b e f =>
  (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) * (if e = 1 then 1 else 0) * (if f = 1 then 1 else 0)

example : lovelockEinstein (lovelockRiemannJet probeW) 1 1 = 0 := by
  norm_num [lovelockEinstein, lovelockScalar, lovelockRicci, lovelockRiemannJet, probeW, Fin.sum_univ_four]

example : lovelockEinstein (lovelockRiemannJet probeW) 2 2 = 1 / 2 := by
  norm_num [lovelockEinstein, lovelockScalar, lovelockRicci, lovelockRiemannJet, probeW, Fin.sum_univ_four]

/-- A coordinate swap maps the flat jet to itself (`lovelock_linearJet_polyJet` with `Q = 0`). -/
example : lovelockLinearJet (lovelockPermMat (Equiv.swap (0 : Fin 2) 1)) (lovelockPolyJet 0 0 0) =
    lovelockPolyJet 0 0 0 := by
  rw [lovelock_linearJet_polyJet _ (lovelockPermMat_orth _) 0 (fun _ _ _ _ => rfl)]
  congr 1
  funext a b c d
  simp [lovelockPull4]

/-! ### Naturality of Ricci, scalar and Einstein tensors under orthogonal changes -/

theorem ricci_pull4 {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hLL : L * Lᵀ = 1)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (b d : Fin n) :
    lovelockRicci (lovelockPull4 L R) b d = lovelockPull2 L (lovelockRicci R) b d := by
  have hδ : ∀ p r, ∑ a, L p a * L r a = if p = r then 1 else 0 := fun p r => by
    have h := congrFun (congrFun hLL p) r
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp only [lovelockRicci, lovelockPull2, lovelockPull4_eq_tuple]
  rw [Finset.sum_comm]
  have hx : ∀ x : Fin n × Fin n × Fin n × Fin n, ∑ a, L x.1 a * L x.2.1 b * L x.2.2.1 a * L x.2.2.2 d *
      R x.1 x.2.1 x.2.2.1 x.2.2.2 =
      (if x.1 = x.2.2.1 then 1 else 0) * (L x.2.1 b * L x.2.2.2 d * R x.1 x.2.1 x.2.2.1 x.2.2.2) :=
    fun x => by
      rw [← hδ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
  simp only [hx, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [Finset.sum_comm]

theorem scalar_pull4 {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hLL : L * Lᵀ = 1)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) :
    lovelockScalar (lovelockPull4 L R) = lovelockScalar R := by
  have hδ : ∀ p r, ∑ a, L p a * L r a = if p = r then 1 else 0 := fun p r => by
    have h := congrFun (congrFun hLL p) r
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp only [lovelockScalar, ricci_pull4 L hLL, lovelockPull2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ l, ∑ b, L k b * L l b * lovelockRicci R k l =
      (if k = l then 1 else 0) * lovelockRicci R k l := fun l => by
    rw [← hδ, Finset.sum_mul]
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem einstein_pull4 {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : Lᵀ * L = 1)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (i j : Fin n) :
    lovelockEinstein (lovelockPull4 L R) i j = lovelockPull2 L (lovelockEinstein R) i j := by
  have hLL : L * Lᵀ = 1 := mul_eq_one_comm.mp hL
  simp only [lovelockEinstein]
  rw [ricci_pull4 L hLL, scalar_pull4 L hLL, ← lovelockPull2_one L hL i j]
  simp only [lovelockPull2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    simp only [lovelockEinstein]; ring

/-- Witness for GR-15.23: the Ricci map is linear and equivariant. -/
noncomputable def ricciLin (i j : Fin 4) : (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun R := lovelockRicci R i j
  map_add' R S := by simp [lovelockRicci, Finset.sum_add_distrib]
  map_smul' c R := by simp [lovelockRicci, Finset.mul_sum]

example : ∃ α β : ℝ, ∀ R, LovelockCurvatureTensor R → ∀ i j,
    ricciLin i j R = α * lovelockRicci R i j + β * lovelockScalar R * (if i = j then 1 else 0) :=
  lovelock_curvature_classification ricciLin fun L hL R _ i j =>
    ricci_pull4 L (mul_eq_one_comm.mp hL) R i j

/-- Witness for GR-15.21: `δ` is invariant. -/
example : ∃ Λ : ℝ, ∀ i j : Fin 3, (if i = j then (1 : ℝ) else 0) = Λ * (if i = j then 1 else 0) :=
  lovelock_invariant_two_tensor _ fun L hL i j => lovelockPull2_one L hL i j

/-! ### The linearised Einstein tensor satisfies every hypothesis -/

theorem riemannJet_add {n : ℕ} (Q Q' : Fin n → Fin n → Fin n → Fin n → ℝ) :
    lovelockRiemannJet (Q + Q') = lovelockRiemannJet Q + lovelockRiemannJet Q' := by
  funext a b c d
  simp only [lovelockRiemannJet, Pi.add_apply]
  ring

theorem riemannJet_smul {n : ℕ} (x : ℝ) (Q : Fin n → Fin n → Fin n → Fin n → ℝ) :
    lovelockRiemannJet (x • Q) = x • lovelockRiemannJet Q := by
  funext a b c d
  simp only [lovelockRiemannJet, Pi.smul_apply, smul_eq_mul]
  ring

theorem einstein_add {n : ℕ} (R R' : Fin n → Fin n → Fin n → Fin n → ℝ) (i j : Fin n) :
    lovelockEinstein (R + R') i j = lovelockEinstein R i j + lovelockEinstein R' i j := by
  simp only [lovelockEinstein, lovelockScalar, lovelockRicci, Pi.add_apply, Finset.sum_add_distrib]
  ring

theorem einstein_smul {n : ℕ} (x : ℝ) (R : Fin n → Fin n → Fin n → Fin n → ℝ) (i j : Fin n) :
    lovelockEinstein (x • R) i j = x * lovelockEinstein R i j := by
  simp only [lovelockEinstein, lovelockScalar, lovelockRicci, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- The symmetrised linearised Einstein tensor `½(G_ij + G_ji)` of the second jet. -/
noncomputable def einSymLin (i j : Fin 4) : LovelockJet (Fin 4) →ₗ[ℝ] ℝ where
  toFun J := (lovelockEinstein (lovelockRiemannJet J.2.2) i j +
    lovelockEinstein (lovelockRiemannJet J.2.2) j i) / 2
  map_add' J K := by
    simp only [Prod.snd_add, riemannJet_add, einstein_add]
    ring
  map_smul' x J := by
    simp only [Prod.smul_snd, riemannJet_smul, einstein_smul, smul_eq_mul, RingHom.id_apply]
    ring

noncomputable def einSym (i j : Fin 4) : LovelockJet (Fin 4) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (einSymLin i j)

theorem einSym_apply (i j : Fin 4) (J : LovelockJet (Fin 4)) :
    einSym i j J = (lovelockEinstein (lovelockRiemannJet J.2.2) i j +
      lovelockEinstein (lovelockRiemannJet J.2.2) j i) / 2 := rfl

theorem einSym_symm (i j : Fin 4) :
    (⇑(einSym i j) : LovelockJet (Fin 4) → ℝ) = ⇑(einSym j i) := by
  funext J
  simp only [einSym_apply]
  ring

theorem einSym_nat (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : Fin 4) :
    einSym i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) = einSym i j (lovelockPolyJet q 0 0) := by
  have h0 : einSym i j (lovelockCoordChangeJet c) = 0 := by
    rw [einSym_apply, lovelockRiemannJet_coordChange c h23 h34]
    simp [lovelockEinstein, lovelockScalar, lovelockRicci]
  rw [map_add, h0, add_zero]

theorem einSym_natural (q c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h23 : ∀ a b e f, c a b e f = c a e b f) (h34 : ∀ a b e f, c a b e f = c a b f e) (i j : Fin 4) :
    einSym i j (lovelockMetricJet (lovelockPullback (lovelockPolyMetric q 0) (lovelockCubicChange c))) =
      ∑ k, ∑ l, fderiv ℝ (fun y => lovelockCubicChange c y k) 0 (Pi.single i 1) *
        fderiv ℝ (fun y => lovelockCubicChange c y l) 0 (Pi.single j 1) *
        einSym k l (lovelockMetricJet (lovelockPolyMetric q 0)) := by
  rw [lovelockMetricJet_cubicPullback q c h23 h34, lovelockMetricJet_polyMetric, einSym_nat q c h23 h34]
  simp [(lovelockJet2_cubicChange_zero c _).2.2.1, Finset.sum_ite_eq']

theorem einSym_natLin (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : Lᵀ * L = 1) (J : LovelockJet (Fin 4))
    (i j : Fin 4) :
    einSym i j (lovelockLinearJet L J) = ∑ k, ∑ l, L k i * L l j * einSym k l J := by
  have hsw : ∑ k, ∑ l, L k j * L l i * lovelockEinstein (lovelockRiemannJet J.2.2) k l =
      ∑ k, ∑ l, L k i * L l j * lovelockEinstein (lovelockRiemannJet J.2.2) l k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [einSym_apply, lovelockLinearJet, lovelockRiemannJet_pull4, einstein_pull4 L hL,
    lovelockPull2]
  rw [hsw, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The contracted Bianchi identity, linearised: for a third jet `P_{ab,efg}` symmetric in
`efg`, `∑_j Ric_ij(R(P_{·,·j})) = ½ Scal(R(P_{·,·i}))`. -/
theorem ricci_thirdJet_div (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i : Fin 4) :
    ∑ j, lovelockRicci (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) i j =
      1 / 2 * lovelockScalar (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f i) := by
  have p12 : ∀ a b e f g, lovelockPolyThird t a b e f g = lovelockPolyThird t a b f e g :=
    fun a b e f g => by simp only [lovelockPolyThird]; ring
  have p23 : ∀ a b e f g, lovelockPolyThird t a b e f g = lovelockPolyThird t a b e g f :=
    fun a b e f g => by simp only [lovelockPolyThird]; ring
  have e1 : ∀ a j, lovelockPolyThird t a j i a j = lovelockPolyThird t a j a j i := fun a j => by
    rw [p12, p23]
  have e2 : ∀ a j, lovelockPolyThird t a a i j j = lovelockPolyThird t a a j j i := fun a j => by
    rw [p12, p23]
  have e3 : ∀ a b, lovelockPolyThird t a b b a i = lovelockPolyThird t a b a b i := fun a b => by
    rw [p12]
  have hcancel : ∑ j, ∑ a, lovelockPolyThird t i j a a j = ∑ j, ∑ a, lovelockPolyThird t i a a j j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [p23, p12]
  have hbb : ∑ b, ∑ a, lovelockPolyThird t b b a a i = ∑ b, ∑ a, lovelockPolyThird t a a b b i :=
    Finset.sum_comm
  have hba : ∑ b, ∑ a, lovelockPolyThird t b a b a i = ∑ b, ∑ a, lovelockPolyThird t a b a b i :=
    Finset.sum_comm
  simp only [lovelockScalar, lovelockRicci, lovelockRiemannJet, e1, e2, e3]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hab2 : ∑ b, ∑ a, lovelockPolyThird t a b b a i = ∑ b, ∑ a, lovelockPolyThird t a b a b i :=
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => e3 a b
  rw [hcancel, hbb, hba, hab2]
  ring

theorem einstein_thirdJet_div (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i : Fin 4) :
    ∑ j, lovelockEinstein (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) i j = 0 := by
  simp only [lovelockEinstein, Finset.sum_sub_distrib, ricci_thirdJet_div t i, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem einSym_covDiv (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (ht : ∀ a b c d j, t a b c d j = t b a c d j)
    (i : Fin 4) :
    lovelockCovDiv (lovelockPolyMetric q t) (fun y a b => einSym a b (lovelockPolyJet q t y)) 0 i = 0 := by
  rw [← lovelockPolyDivergence_eq_covDiv (fun i j => ⇑(einSym i j)) q t i,
    lovelockPolyDivergence_eq (fun i j => ⇑(einSym i j)) (fun i j => einSym i j) q
      (fun i j => (einSym i j).hasFDerivAt)]
  have hsym : ∀ j, lovelockEinstein (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) j i =
      lovelockEinstein (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) i j := by
    intro j
    have hC := lovelockCurv_riemannJet (fun a b e f => lovelockPolyThird t a b e f j)
      (fun a b e f => by simp only [lovelockPolyThird, ht a b])
      (fun a b e f => by simp only [lovelockPolyThird]; ring)
    obtain ⟨-, -, r3, -⟩ := hC
    simp only [lovelockEinstein, lovelockRicci]
    rw [Finset.sum_congr rfl fun a _ => r3 a i a j]
    by_cases h : i = j
    · subst h
      rfl
    · simp [h, Ne.symm h]
  have hv : ∀ j, einSym i j (lovelockPolyJetVelocity q t j) =
      lovelockEinstein (lovelockRiemannJet fun a b e f => lovelockPolyThird t a b e f j) i j := by
    intro j
    rw [einSym_apply]
    simp only [lovelockPolyJetVelocity]
    rw [hsym j]
    ring
  simp only [hv]
  exact einstein_thirdJet_div t i

/-- GR-15.25 applied to the linearised Einstein tensor: a non-degenerate witness for every
hypothesis (genuine curvature part). -/
example : ∃ Λ α β : ℝ, ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, Q a b e f = Q b a e f) →
    (∀ a b e f, Q a b e f = Q a b f e) → ∀ i j,
    einSym i j (lovelockPolyJet Q 0 0) = Λ * (if i = j then 1 else 0) +
      α * lovelockRicci (lovelockRiemannJet Q) i j +
        β * lovelockScalar (lovelockRiemannJet Q) * (if i = j then 1 else 0) :=
  lovelock_four_dim_ricci_scalar (fun i j => ⇑(einSym i j)) (fun i j => (einSym i j).contDiff)
    einSym_symm einSym_natural einSym_covDiv einSym_natLin

/-- GR-15.26 applied to the linearised Einstein tensor. -/
example : ∃ Λ α : ℝ, ∀ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b e f, Q a b e f = Q b a e f) →
    (∀ a b e f, Q a b e f = Q a b f e) → ∀ i j,
    einSym i j (lovelockPolyJet Q 0 0) = Λ * (if i = j then 1 else 0) +
      α * lovelockEinstein (lovelockRiemannJet Q) i j :=
  lovelock_four_dim_einstein (fun i j => ⇑(einSym i j)) (fun i j => (einSym i j).contDiff)
    einSym_symm einSym_natural einSym_covDiv einSym_natLin

/-- The witness is not constant on the normal slice: at the probe jet its `22` component is `1/2`. -/
example : einSym 2 2 (lovelockPolyJet probeW 0 0) = 1 / 2 := by
  rw [einSym_apply]
  norm_num [lovelockPolyJet, lovelockPolySecond, lovelockEinstein, lovelockScalar, lovelockRicci,
    lovelockRiemannJet, probeW, Fin.sum_univ_four]

end Coelestis.GeneralRelativity.Test
