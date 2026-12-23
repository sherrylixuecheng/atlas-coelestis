import CoelestisShared.Physlib.Relativity
import Mathlib.Tactic

/-!
# Little group at a massive rest momentum (QF-68, supporting QF-02)

For a positive mass, fixing the rest four-momentum is equivalent to fixing
the unit time vector. In the restricted Lorentz group this picks out the
rotation subgroup, which Physlib identifies with SO(3). Its preimage under
the spin map is SU(2): the Hermitian matrix representing the unit time
vector is the identity, so its stabilizer consists of unitary spin matrices.
Induced representations and the classification of the other momentum
orbits are outside this result.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Matrix MatrixGroups Lorentz Lorentz.SL2C

/-- The Lorentz action commutes with real scalar multiplication: in components both sides are
`m (Λ v)`, by linearity of the matrix-vector product. -/
private lemma lorentz_smul_real_smul (Λ : LorentzGroup 3) (m : ℝ) (v : Vector 3) :
    Λ • (m • v) = m • (Λ • v) := by
  rw [Vector.smul_eq_mulVec, Vector.smul_eq_mulVec]
  refine Vector.ext_of_apply fun μ => ?_
  change (Λ.1 *ᵥ (m • v.val)) μ = m * (Λ.1 *ᵥ v.val) μ
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Two Lorentz vectors are equal exactly when all their components agree. -/
private lemma vector_eq_iff_components (v w : Vector 3) : v = w ↔ ∀ μ, v μ = w μ :=
  ⟨fun hvw μ => by rw [hvw], Vector.ext_of_apply⟩

/-- A restricted Lorentz transformation fixes the rest momentum exactly when it is a rotation. -/
theorem massive_rest_stabilizer_iff (m : ℝ) (hm : 0 < m)
    (Λ : LorentzGroup.restricted 3) :
    (Λ.1 • (m • Vector.basis (d := 3) (Sum.inl 0)) = m • Vector.basis (d := 3) (Sum.inl 0)) ↔
      Λ.1 ∈ LorentzGroup.Rotations 3 := by
  rw [lorentz_smul_real_smul]
  refine (smul_right_inj hm.ne').trans ?_
  change LorentzGroup.toVector Λ.1 = Vector.basis (d := 3) (Sum.inl 0) ↔ _
  rw [LorentzGroup.toVector_eq_basis_iff_timeComponent_eq_one,
    LorentzGroup.mem_rotations_iff]
  exact (and_iff_left Λ.2.1).symm

/-- The spin lifts that fix a positive-mass rest momentum are exactly the SU(2) matrices. -/
theorem massive_rest_spin_stabilizer_iff (m : ℝ) (hm : 0 < m) (A : SL(2, ℂ)) :
    ((toRestrictedLorentzGroup A).1 • (m • Vector.basis (d := 3) (Sum.inl 0)) =
      m • Vector.basis (d := 3) (Sum.inl 0)) ↔
      A.1 ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [lorentz_smul_real_smul]
  refine (smul_right_inj hm.ne').trans ?_
  change LorentzGroup.toVector (toLorentzGroup A) = Vector.basis (d := 3) (Sum.inl 0) ↔ _
  have hPauli :
      LorentzGroup.toVector (toLorentzGroup A) = Vector.basis (d := 3) (Sum.inl 0) ↔
        toSelfAdjointMap A (PauliMatrix.pauliBasis' (Sum.inl 0)) =
          PauliMatrix.pauliBasis' (Sum.inl 0) := by
    rw [vector_eq_iff_components, ← PauliMatrix.pauliBasis'.repr.injective.eq_iff,
      Finsupp.ext_iff]
    simp only [LorentzGroup.toVector_apply]
    change (∀ i, (LinearMap.toMatrix PauliMatrix.pauliBasis' PauliMatrix.pauliBasis'
      (toSelfAdjointMap A)) i (Sum.inl 0) = Vector.basis (d := 3) (Sum.inl 0) i) ↔ _
    simp [LinearMap.toMatrix_apply, Vector.basis_apply, eq_comm]
  rw [hPauli, mem_specialUnitaryGroup_iff, and_iff_left (SpecialLinearGroup.det_coe A),
    mem_unitaryGroup_iff]
  constructor <;> intro h
  · simpa [PauliMatrix.pauliBasis', PauliMatrix.pauliSelfAdjoint', PauliMatrix.pauliMatrix,
      star_eq_conjTranspose] using congrArg Subtype.val h
  · apply Subtype.ext
    simpa [PauliMatrix.pauliBasis', PauliMatrix.pauliSelfAdjoint', PauliMatrix.pauliMatrix,
      star_eq_conjTranspose] using h

end Coelestis.QuantumFieldTheory

/-!
## Momentum orbits of the restricted Lorentz group (QF-02)

Wigner's classification starts by sorting four-momenta into orbits of the
restricted Lorentz group `SO⁺(1,3)`. This file proves that classification for
nonzero momenta in `ℝ^{1,3}` with the mostly-minus Minkowski product of Physlib
(`⟪p, p⟫ₘ = p⁰² - |p⃗|²`). Two nonzero momenta `p` and `q` lie in one orbit
exactly when `⟪p, p⟫ₘ = ⟪q, q⟫ₘ` and, when `p` is timelike or lightlike, their
time components have the same sign (written `0 < p⁰ ↔ 0 < q⁰`; for a nonzero
non-spacelike vector `p⁰ ≠ 0`, so this is `sign p⁰ = sign q⁰`).

Setting and assumptions: `Lorentz.Vector 3`, the restricted group
`LorentzGroup.restricted 3` (proper and orthochronous) acting by matrix
multiplication, as in QF-68 (`MassiveLittleGroup`). No physical assumption is
hidden in a definition; the file introduces no definitions.

Results.
* `restricted_timeComponent_pos_of_causal`: an orthochronous transformation
  keeps a future-directed causal vector future-directed (necessity of the sign).
* `restricted_orbit_timelike` (any spatial dimension `d`): equal positive
  mass squared and equal time sign give a restricted transformation, the
  Physlib generalized boost from `p / m` to `q / m` (or from `-p / m` to `-q / m`).
* `restricted_orbit_null_representative`: every future null momentum is the
  image of `e₀ + e₃` (Cayley–Klein rotation of the axis, then a boost in the
  null plane that rescales the null vector).
* `restricted_orbit_spacelike_representative`: every momentum with
  `⟪p, p⟫ₘ = -m²` is the image of `m e₃` (boost to the rest frame of a unit
  timelike vector orthogonal to `p`, then a rotation).
* `momentum_orbit_iff`: the orbit criterion above.
* `momentum_orbit_representative`: every nonzero momentum is carried to one of
  `m e₀`, `-m e₀`, `e₀ + e₃`, `-(e₀ + e₃)` or `m e₃` with `m > 0`; by
  `momentum_orbit_iff` these representatives lie in distinct orbits for
  distinct data, giving the orbit list `H⁺_m`, `H⁻_m`, `C⁺`, `C⁻` and the
  spacelike hyperboloids. The zero momentum is its own orbit.

Proof sketch: the invariant part uses `minkowskiProduct_invariant` and a
Cauchy–Schwarz estimate for the time component of `Λ⁻¹ e₀`. The transitive
part builds explicit elements from `LorentzGroup.generalizedBoost` and
`Lorentz.SL2C.cayleyKleinRotation` (both proved restricted upstream).

Not covered: the induced unitary representations, little groups of the null
and spacelike orbits (QF-100, QF-103, QF-104 cover pieces), measures on the
orbits and the identification of `SO⁺(1,3)` orbits with `SL(2,ℂ)` orbits.
Catalogue ids: QF-68.3–QF-68.8 (toward QF-02). Written by Claude Opus 5.5 medium.
-/

open Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- Real scalars commute with the Lorentz action on vectors. -/
private lemma act_smul {d : ℕ} (Λ : LorentzGroup d) (c : ℝ) (p : Lorentz.Vector d) :
    Λ • (c • p) = c • (Λ • p) := by
  ext i
  simp only [Lorentz.Vector.smul_eq_sum, Lorentz.Vector.apply_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma minkowskiProduct_neg_self {d : ℕ} (x : Lorentz.Vector d) :
    ⟪-x, -x⟫ₘ = ⟪x, x⟫ₘ := by
  have h := minkowskiProduct_smul_self (-1 : ℝ) x
  rw [neg_one_smul] at h
  rw [h]
  norm_num

/-- If `Λ₁` and `Λ₂` carry a common vector to `p` and `q`, then `p` and `q` share an orbit. -/
private lemma orbit_of_common_source {d : ℕ} {x p q : Lorentz.Vector d}
    {Λ₁ Λ₂ : LorentzGroup.restricted d} (h₁ : Λ₁.1 • x = p) (h₂ : Λ₂.1 • x = q) :
    ∃ Λ : LorentzGroup.restricted d, Λ.1 • p = q := by
  refine ⟨Λ₂ * Λ₁⁻¹, ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_inv, ← smul_smul, ← h₁, inv_smul_smul, h₂]

private lemma inv_apply_of_apply {d : ℕ} {x p : Lorentz.Vector d}
    {Λ : LorentzGroup.restricted d} (h : Λ.1 • x = p) : (Λ⁻¹).1 • p = x := by
  rw [Subgroup.coe_inv, ← h, inv_smul_smul]

/-- A nonzero causal vector has a nonzero time component. -/
private lemma timeComponent_ne_zero_of_causal {d : ℕ} (p : Lorentz.Vector d) (hp : p ≠ 0)
    (hCausal : 0 ≤ ⟪p, p⟫ₘ) : p.timeComponent ≠ 0 := by
  intro h0
  apply hp
  rw [minkowskiProduct_self_eq_sq_sub, h0] at hCausal
  have hs : p.spatialPart = 0 := by
    rw [← norm_eq_zero]
    exact le_antisymm (by nlinarith [norm_nonneg p.spatialPart]) (norm_nonneg _)
  apply Lorentz.Vector.eq_of_apply_eq
  intro μ
  rcases μ with i | i
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact h0
  · have hi := congrArg (fun s : EuclideanSpace ℝ (Fin d) => s i) hs
    simpa using hi

/-- A unit future four-velocity obtained by normalizing a future timelike vector. -/
private lemma inv_smul_mem_velocity {d : ℕ} (p : Lorentz.Vector d) (m : ℝ) (hm : 0 < m)
    (hpp : ⟪p, p⟫ₘ = m ^ 2) (hp0 : 0 < p.timeComponent) :
    m⁻¹ • p ∈ Lorentz.Velocity d := by
  rw [Lorentz.Velocity.mem_iff]
  constructor
  · rw [minkowskiProduct_smul_self, hpp, ← mul_pow, inv_mul_cancel₀ hm.ne', one_pow]
  · change 0 < m⁻¹ * p.timeComponent
    exact mul_pos (inv_pos.mpr hm) hp0

/-- An orthochronous transformation keeps a future-directed causal vector future-directed. -/
theorem restricted_timeComponent_pos_of_causal {d : ℕ} (Λ : LorentzGroup.restricted d)
    (p : Lorentz.Vector d) (hCausal : 0 ≤ ⟪p, p⟫ₘ) (hFuture : 0 < p.timeComponent) :
    0 < (Λ.1 • p).timeComponent := by
  rw [LorentzGroup.smul_timeComponent_eq_toVector_minkowskiProduct,
    minkowskiProduct_eq_timeComponent_spatialPart]
  have hw1 : ⟪LorentzGroup.toVector Λ.1⁻¹, LorentzGroup.toVector Λ.1⁻¹⟫ₘ = 1 :=
    LorentzGroup.toVector_minkowskiProduct_self _
  have hw0 : 0 ≤ (LorentzGroup.toVector Λ.1⁻¹).timeComponent := by
    rw [LorentzGroup.toVector_timeComponent]
    exact (LorentzGroup.isOrthochronous_inv_iff (Λ := Λ.1)).mpr
      (LorentzGroup.isOrthochronous_of_restricted Λ)
  rw [minkowskiProduct_self_eq_sq_sub] at hw1 hCausal
  have hcs := real_inner_le_norm (LorentzGroup.toVector Λ.1⁻¹).spatialPart p.spatialPart
  have hb := norm_nonneg (LorentzGroup.toVector Λ.1⁻¹).spatialPart
  have he := norm_nonneg p.spatialPart
  have hba : ‖(LorentzGroup.toVector Λ.1⁻¹).spatialPart‖ <
      (LorentzGroup.toVector Λ.1⁻¹).timeComponent := by nlinarith
  have hec : ‖p.spatialPart‖ ≤ p.timeComponent := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hec hb]

/-- For a nonzero causal vector the restricted action preserves the sign of the time component. -/
private lemma restricted_timeComponent_pos_iff {d : ℕ} (Λ : LorentzGroup.restricted d)
    (p : Lorentz.Vector d) (hp : p ≠ 0) (hCausal : 0 ≤ ⟪p, p⟫ₘ) :
    0 < p.timeComponent ↔ 0 < (Λ.1 • p).timeComponent := by
  constructor
  · exact restricted_timeComponent_pos_of_causal Λ p hCausal
  · intro h
    by_contra hn
    have hneg : p.timeComponent < 0 :=
      lt_of_le_of_ne (not_lt.mp hn) (timeComponent_ne_zero_of_causal p hp hCausal)
    have hpast := restricted_timeComponent_pos_of_causal Λ (-p)
      (by rw [minkowskiProduct_neg_self]; exact hCausal)
      (by change 0 < -p.timeComponent; linarith)
    rw [Lorentz.Vector.smul_neg] at hpast
    change 0 < -(Λ.1 • p) (Sum.inl 0) at hpast
    change 0 < (Λ.1 • p) (Sum.inl 0) at h
    linarith

/-- Future timelike momenta of equal mass are related by a generalized boost. -/
private lemma timelike_future_orbit {d : ℕ} (p q : Lorentz.Vector d) (m : ℝ) (hm : 0 < m)
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hq : ⟪q, q⟫ₘ = m ^ 2)
    (hp0 : 0 < p.timeComponent) (hq0 : 0 < q.timeComponent) :
    ∃ Λ : LorentzGroup.restricted d, Λ.1 • p = q := by
  let u : Lorentz.Velocity d := ⟨m⁻¹ • p, inv_smul_mem_velocity p m hm hp hp0⟩
  let v : Lorentz.Velocity d := ⟨m⁻¹ • q, inv_smul_mem_velocity q m hm hq hq0⟩
  refine ⟨⟨LorentzGroup.generalizedBoost u v, LorentzGroup.generalizedBoost_mem_restricted u v⟩,
    ?_⟩
  have hu : m • u.1 = p := by
    change m • (m⁻¹ • p) = p
    rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  have hv : m • v.1 = q := by
    change m • (m⁻¹ • q) = q
    rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  change LorentzGroup.generalizedBoost u v • p = q
  calc LorentzGroup.generalizedBoost u v • p
      = LorentzGroup.generalizedBoost u v • (m • u.1) := by rw [hu]
    _ = m • (LorentzGroup.generalizedBoost u v • u.1) := act_smul _ _ _
    _ = m • v.1 := by rw [LorentzGroup.generalizedBoost_apply_fst]
    _ = q := hv

/-- Timelike momenta with equal mass squared and equal time sign lie in one orbit. -/
theorem restricted_orbit_timelike {d : ℕ} (p q : Lorentz.Vector d)
    (hTime : 0 < ⟪p, p⟫ₘ) (hMass : ⟪p, p⟫ₘ = ⟪q, q⟫ₘ)
    (hSign : 0 < p.timeComponent ↔ 0 < q.timeComponent) :
    ∃ Λ : LorentzGroup.restricted d, Λ.1 • p = q := by
  obtain ⟨m, hm, hp⟩ : ∃ m : ℝ, 0 < m ∧ ⟪p, p⟫ₘ = m ^ 2 :=
    ⟨Real.sqrt ⟪p, p⟫ₘ, Real.sqrt_pos.mpr hTime, (Real.sq_sqrt hTime.le).symm⟩
  have hq : ⟪q, q⟫ₘ = m ^ 2 := by rw [← hMass, hp]
  have hp0 : p.timeComponent ≠ 0 := by
    intro h0
    have hle := minkowskiProduct_self_le_timeComponent_sq p
    rw [h0] at hle
    nlinarith
  have hq0 : q.timeComponent ≠ 0 := by
    intro h0
    have hle := minkowskiProduct_self_le_timeComponent_sq q
    rw [h0] at hle
    nlinarith
  rcases lt_or_gt_of_ne hp0 with hpneg | hppos
  · have hqneg : q.timeComponent < 0 := by
      refine lt_of_le_of_ne (not_lt.mp fun h => ?_) hq0
      have := hSign.mpr h
      linarith
    obtain ⟨Λ, hΛ⟩ := timelike_future_orbit (-p) (-q) m hm
      (by rw [minkowskiProduct_neg_self, hp]) (by rw [minkowskiProduct_neg_self, hq])
      (by change 0 < -p.timeComponent; linarith) (by change 0 < -q.timeComponent; linarith)
    exact ⟨Λ, neg_injective (by rw [← Lorentz.Vector.smul_neg]; exact hΛ)⟩
  · exact timelike_future_orbit p q m hm hp hq hppos (hSign.mp hppos)

/-- Writing a vector with spatial length `r` as a rotation of `x⁰ e₀ + r e₃`. -/
private lemma exists_rotation_axis (x : Lorentz.Vector 3) (r : ℝ) (hr : 0 < r)
    (hx : x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2 + x (Sum.inr 2) ^ 2 = r ^ 2) :
    ∃ Λ : LorentzGroup.restricted 3,
      Λ.1 • (x (Sum.inl 0) • Lorentz.Vector.basis (d := 3) (Sum.inl 0) +
        r • Lorentz.Vector.basis (d := 3) (Sum.inr 2)) = x := by
  obtain ⟨a, b, h, hR⟩ := Lorentz.SL2C.exists_cayleyKleinRotation_apply_two
    (fun i => x (Sum.inr i) / r)
    (by
      simp only [div_pow]
      rw [← add_div, ← add_div, hx, div_self (pow_ne_zero 2 hr.ne')])
  let R := Lorentz.SL2C.cayleyKleinRotation a b h
  have hR' : ∀ i : Fin 3, R.1.1 (Sum.inr i) (Sum.inr 2) = x (Sum.inr i) / r := hR
  refine ⟨⟨R.1, LorentzGroup.rotations_subset_restricted 3 R.2⟩, ?_⟩
  change R.1 • (x (Sum.inl 0) • Lorentz.Vector.basis (d := 3) (Sum.inl 0) +
    r • Lorentz.Vector.basis (d := 3) (Sum.inr 2)) = x
  have he0 : R.1 • Lorentz.Vector.basis (d := 3) (Sum.inl 0) =
      Lorentz.Vector.basis (d := 3) (Sum.inl 0) :=
    LorentzGroup.toVector_rotation R
  have hcol : ∀ μ, (R.1 • Lorentz.Vector.basis (d := 3) (Sum.inr 2)) μ = R.1.1 μ (Sum.inr 2) := by
    intro μ
    simp [Lorentz.Vector.smul_eq_sum, Lorentz.Vector.basis_apply]
  have h00 : R.1.1 (Sum.inl 0) (Sum.inr 2) = 0 := by
    have hinv := minkowskiProduct_invariant (Lorentz.Vector.basis (d := 3) (Sum.inl 0))
      (Lorentz.Vector.basis (d := 3) (Sum.inr 2)) R.1
    rw [he0, minkowskiProduct_basis_left, minkowskiProduct_basis_left, hcol] at hinv
    simpa using hinv
  rw [Lorentz.Vector.smul_add, act_smul, act_smul, he0]
  apply Lorentz.Vector.eq_of_apply_eq
  intro μ
  rcases μ with i | i
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [Lorentz.Vector.apply_add, Lorentz.Vector.apply_smul, Lorentz.Vector.apply_smul, hcol, h00]
    simp
  · have hb : (Lorentz.Vector.basis (d := 3) (Sum.inl 0)) (Sum.inr i) = 0 := by
      simp [Lorentz.Vector.basis_apply]
    rw [Lorentz.Vector.apply_add, Lorentz.Vector.apply_smul, Lorentz.Vector.apply_smul, hcol, hR',
      hb, mul_zero, zero_add, mul_div_cancel₀ _ hr.ne']

/-- A boost in the plane of `e₀` and a null vector `ℓ` with `ℓ⁰ = 1` rescales `ℓ` by `E > 0`. -/
private lemma null_scale {d : ℕ} (ℓ : Lorentz.Vector d) (hNull : ⟪ℓ, ℓ⟫ₘ = 0)
    (hTime : ℓ.timeComponent = 1) (E : ℝ) (hE : 0 < E) :
    ∃ Λ : LorentzGroup.restricted d, Λ.1 • ℓ = E • ℓ := by
  have hE0 : E ≠ 0 := hE.ne'
  let u : Lorentz.Velocity d := 0
  have huu : ⟪u.1, u.1⟫ₘ = 1 := Lorentz.Velocity.minkowskiProduct_self_eq_one u
  have hℓu : ⟪ℓ, u.1⟫ₘ = 1 := by
    change ⟪ℓ, Lorentz.Vector.basis (Sum.inl 0)⟫ₘ = 1
    rw [minkowskiProduct_basis_right, minkowskiMatrix.inl_0_inl_0, one_mul]
    exact hTime
  have huℓ : ⟪u.1, ℓ⟫ₘ = 1 := by rw [minkowskiProduct_symm]; exact hℓu
  have hvmem : E⁻¹ • u.1 + ((E ^ 2 - 1) / (2 * E)) • ℓ ∈ Lorentz.Velocity d := by
    rw [Lorentz.Velocity.mem_iff]
    constructor
    · rw [minkowskiProduct_add_self, minkowskiProduct_smul_self, minkowskiProduct_smul_self, huu,
        hNull]
      simp only [map_smul, smul_apply, smul_eq_mul, huℓ]
      field_simp <;> ring
    · have hu0 : u.1 (Sum.inl 0) = 1 := Lorentz.Velocity.zero_timeComponent
      have hℓ0 : ℓ (Sum.inl 0) = 1 := hTime
      change 0 < E⁻¹ * u.1 (Sum.inl 0) + (E ^ 2 - 1) / (2 * E) * ℓ (Sum.inl 0)
      rw [hu0, hℓ0]
      have hsum : E⁻¹ * 1 + (E ^ 2 - 1) / (2 * E) * 1 = (E ^ 2 + 1) / (2 * E) := by
        field_simp <;> ring
      rw [hsum]
      exact div_pos (by positivity) (by linarith)
  let v : Lorentz.Velocity d := ⟨_, hvmem⟩
  have hv : v.1 = E⁻¹ • u.1 + ((E ^ 2 - 1) / (2 * E)) • ℓ := rfl
  have huv : ⟪u.1, v.1⟫ₘ = E⁻¹ + (E ^ 2 - 1) / (2 * E) := by
    rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, huu, huℓ]
    ring
  have hℓuv : ⟪ℓ, u.1 + v.1⟫ₘ = 1 + E⁻¹ := by
    rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, hℓu, hNull]
    ring
  refine ⟨⟨LorentzGroup.generalizedBoost u v, LorentzGroup.generalizedBoost_mem_restricted u v⟩,
    ?_⟩
  change LorentzGroup.generalizedBoost u v • ℓ = E • ℓ
  apply (smul_right_inj (Lorentz.Velocity.one_add_minkowskiProduct_ne_zero u v)).mp
  rw [LorentzGroup.generalizedBoost_apply_mul_one_plus_contr, huv, hℓuv, hℓu, hv]
  match_scalars <;> field_simp <;> ring

/-- Every future null momentum is a restricted Lorentz image of `e₀ + e₃`. -/
theorem restricted_orbit_null_representative (p : Lorentz.Vector 3)
    (hNull : ⟪p, p⟫ₘ = 0) (hFuture : 0 < p.timeComponent) :
    ∃ Λ : LorentzGroup.restricted 3,
      Λ.1 • (Lorentz.Vector.basis (d := 3) (Sum.inl 0) +
        Lorentz.Vector.basis (d := 3) (Sum.inr 2)) = p := by
  have hx : p (Sum.inr 0) ^ 2 + p (Sum.inr 1) ^ 2 + p (Sum.inr 2) ^ 2 = p (Sum.inl 0) ^ 2 := by
    have h := hNull
    rw [minkowskiProduct_toCoord, Fin.sum_univ_three] at h
    linear_combination (-1 : ℝ) * h
  obtain ⟨R, hR⟩ := exists_rotation_axis p (p (Sum.inl 0)) hFuture hx
  have hℓNull : ⟪Lorentz.Vector.basis (d := 3) (Sum.inl 0) + Lorentz.Vector.basis (d := 3) (Sum.inr 2),
      Lorentz.Vector.basis (d := 3) (Sum.inl 0) + Lorentz.Vector.basis (d := 3) (Sum.inr 2)⟫ₘ = 0 := by
    rw [minkowskiProduct_toCoord, Fin.sum_univ_three]
    norm_num [Lorentz.Vector.basis_apply]
  have hℓTime : (Lorentz.Vector.basis (d := 3) (Sum.inl 0) +
      Lorentz.Vector.basis (d := 3) (Sum.inr 2)).timeComponent = 1 := by
    change (Lorentz.Vector.basis (d := 3) (Sum.inl 0) +
      Lorentz.Vector.basis (d := 3) (Sum.inr 2)) (Sum.inl 0) = 1
    simp [Lorentz.Vector.basis_apply]
  obtain ⟨S, hS⟩ := null_scale _ hℓNull hℓTime (p (Sum.inl 0)) hFuture
  refine ⟨R * S, ?_⟩
  rw [Subgroup.coe_mul, ← smul_smul, hS, _root_.smul_add]
  exact hR

/-- Every momentum with `⟪p, p⟫ₘ = -m²`, `m > 0`, is a restricted Lorentz image of `m e₃`. -/
theorem restricted_orbit_spacelike_representative (p : Lorentz.Vector 3) (m : ℝ) (hm : 0 < m)
    (hSpace : ⟪p, p⟫ₘ = -m ^ 2) :
    ∃ Λ : LorentzGroup.restricted 3,
      Λ.1 • (m • Lorentz.Vector.basis (d := 3) (Sum.inr 2)) = p := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p (Sum.inl 0) / m ^ 2 := ⟨_, rfl⟩
  have htm : t * m ^ 2 = p (Sum.inl 0) := by rw [ht, div_mul_cancel₀ _ hm2]
  have htp : 0 ≤ t * p (Sum.inl 0) := by
    rw [ht, div_mul_eq_mul_div]
    exact div_nonneg (mul_self_nonneg _) (sq_nonneg _)
  have hpe0 : ⟪Lorentz.Vector.basis (d := 3) (Sum.inl 0), p⟫ₘ = p (Sum.inl 0) := by
    rw [minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0, one_mul]
  have he0e0 : ⟪Lorentz.Vector.basis (d := 3) (Sum.inl 0), Lorentz.Vector.basis (d := 3) (Sum.inl 0)⟫ₘ =
      1 := by
    rw [minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0, one_mul,
      Lorentz.Vector.basis_apply, if_pos rfl]
  -- A unit timelike vector orthogonal to `p`.
  let w : Lorentz.Vector 3 := Lorentz.Vector.basis (d := 3) (Sum.inl 0) + t • p
  have hwp : ⟪w, p⟫ₘ = 0 := by
    change ⟪Lorentz.Vector.basis (d := 3) (Sum.inl 0) + t • p, p⟫ₘ = 0
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hpe0, hSpace]
    linear_combination (-1 : ℝ) * htm
  have hww : ⟪w, w⟫ₘ = 1 + t * p (Sum.inl 0) := by
    change ⟪Lorentz.Vector.basis (d := 3) (Sum.inl 0) + t • p,
      Lorentz.Vector.basis (d := 3) (Sum.inl 0) + t • p⟫ₘ = _
    rw [minkowskiProduct_add_self, minkowskiProduct_smul_self, hSpace, he0e0]
    simp only [map_smul, smul_eq_mul, hpe0]
    linear_combination (-t) * htm
  have hK : 0 < 1 + t * p (Sum.inl 0) := by linarith
  obtain ⟨s, hs, hss⟩ : ∃ s : ℝ, 0 < s ∧ ⟪w, w⟫ₘ = s ^ 2 :=
    ⟨Real.sqrt (1 + t * p (Sum.inl 0)), Real.sqrt_pos.mpr hK,
      by rw [hww, Real.sq_sqrt hK.le]⟩
  have hw0 : 0 < w.timeComponent := by
    change 0 < (Lorentz.Vector.basis (d := 3) (Sum.inl 0)) (Sum.inl 0) + t * p (Sum.inl 0)
    rw [Lorentz.Vector.basis_apply, if_pos rfl]
    linarith
  let u : Lorentz.Velocity 3 := ⟨s⁻¹ • w, inv_smul_mem_velocity w s hs hss hw0⟩
  -- The boost `generalizedBoost u 0` to the rest frame of `u` makes `p` purely spatial.
  have hp'0 : (LorentzGroup.generalizedBoost u 0 • p) (Sum.inl 0) = 0 := by
    have h1 : ⟪LorentzGroup.generalizedBoost u 0 • u.1, LorentzGroup.generalizedBoost u 0 • p⟫ₘ =
        ⟪u.1, p⟫ₘ :=
      minkowskiProduct_invariant _ _ _
    rw [LorentzGroup.generalizedBoost_apply_fst] at h1
    have h2 : ((0 : Lorentz.Velocity 3) : Lorentz.Vector 3) = Lorentz.Vector.basis (d := 3) (Sum.inl 0) :=
      rfl
    rw [h2, minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0, one_mul] at h1
    have h3 : ⟪u.1, p⟫ₘ = 0 := by
      change ⟪s⁻¹ • w, p⟫ₘ = 0
      simp only [map_smul, smul_apply, hwp, smul_eq_mul, mul_zero]
    rw [h1, h3]
  have hp'sq : ⟪LorentzGroup.generalizedBoost u 0 • p, LorentzGroup.generalizedBoost u 0 • p⟫ₘ =
      -m ^ 2 := by
    rw [minkowskiProduct_invariant, hSpace]
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three, hp'0] at hp'sq
  have hx : (LorentzGroup.generalizedBoost u 0 • p) (Sum.inr 0) ^ 2 +
      (LorentzGroup.generalizedBoost u 0 • p) (Sum.inr 1) ^ 2 +
      (LorentzGroup.generalizedBoost u 0 • p) (Sum.inr 2) ^ 2 = m ^ 2 := by
    linear_combination (-1 : ℝ) * hp'sq
  obtain ⟨R, hR⟩ := exists_rotation_axis (LorentzGroup.generalizedBoost u 0 • p) m hm hx
  rw [hp'0, zero_smul, zero_add] at hR
  refine ⟨⟨LorentzGroup.generalizedBoost u 0,
    LorentzGroup.generalizedBoost_mem_restricted u 0⟩⁻¹ * R, ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_inv, ← smul_smul, hR]
  exact inv_smul_smul (LorentzGroup.generalizedBoost u 0) p

/-- **Momentum orbits of `SO⁺(1,3)` (QF-02).** Two nonzero momenta lie in one restricted
Lorentz orbit iff they have the same Minkowski square and, when non-spacelike, time
components of the same sign. -/
theorem momentum_orbit_iff (p q : Lorentz.Vector 3) (hp : p ≠ 0) (hq : q ≠ 0) :
    (∃ Λ : LorentzGroup.restricted 3, Λ.1 • p = q) ↔
      ⟪p, p⟫ₘ = ⟪q, q⟫ₘ ∧
        (0 ≤ ⟪p, p⟫ₘ → (0 < p.timeComponent ↔ 0 < q.timeComponent)) := by
  constructor
  · rintro ⟨Λ, rfl⟩
    exact ⟨(minkowskiProduct_invariant p p Λ.1).symm,
      fun hCausal => restricted_timeComponent_pos_iff Λ p hp hCausal⟩
  · rintro ⟨hMass, hSign⟩
    rcases lt_trichotomy ⟪p, p⟫ₘ 0 with hneg | hzero | hpos
    · obtain ⟨m, hm, hpm⟩ : ∃ m : ℝ, 0 < m ∧ ⟪p, p⟫ₘ = -m ^ 2 :=
        ⟨Real.sqrt (-⟪p, p⟫ₘ), Real.sqrt_pos.mpr (neg_pos.mpr hneg),
          by rw [Real.sq_sqrt (neg_nonneg.mpr hneg.le), neg_neg]⟩
      have hqm : ⟪q, q⟫ₘ = -m ^ 2 := by rw [← hMass, hpm]
      obtain ⟨Λ₁, h₁⟩ := restricted_orbit_spacelike_representative p m hm hpm
      obtain ⟨Λ₂, h₂⟩ := restricted_orbit_spacelike_representative q m hm hqm
      exact orbit_of_common_source h₁ h₂
    · have hqNull : ⟪q, q⟫ₘ = 0 := by rw [← hMass]; exact hzero
      have hs := hSign hzero.ge
      have hq0 : q.timeComponent ≠ 0 := timeComponent_ne_zero_of_causal q hq hqNull.ge
      rcases lt_or_gt_of_ne (timeComponent_ne_zero_of_causal p hp hzero.ge) with hpneg | hppos
      · have hqneg : q.timeComponent < 0 := by
          refine lt_of_le_of_ne (not_lt.mp fun h => ?_) hq0
          have := hs.mpr h
          linarith
        obtain ⟨Λ₁, h₁⟩ := restricted_orbit_null_representative (-p)
          (by rw [minkowskiProduct_neg_self]; exact hzero)
          (by change 0 < -p.timeComponent; linarith)
        obtain ⟨Λ₂, h₂⟩ := restricted_orbit_null_representative (-q)
          (by rw [minkowskiProduct_neg_self]; exact hqNull)
          (by change 0 < -q.timeComponent; linarith)
        obtain ⟨Λ, hΛ⟩ := orbit_of_common_source h₁ h₂
        exact ⟨Λ, neg_injective (by rw [← Lorentz.Vector.smul_neg]; exact hΛ)⟩
      · obtain ⟨Λ₁, h₁⟩ := restricted_orbit_null_representative p hzero hppos
        obtain ⟨Λ₂, h₂⟩ := restricted_orbit_null_representative q hqNull (hs.mp hppos)
        exact orbit_of_common_source h₁ h₂
    · exact restricted_orbit_timelike p q hpos hMass (hSign hpos.le)

/-- **Orbit representatives.** Every nonzero momentum is carried by a restricted Lorentz
transformation to `m e₀`, `-(m e₀)`, `e₀ + e₃`, `-(e₀ + e₃)` or `m e₃` for some `m > 0`. -/
theorem momentum_orbit_representative (p : Lorentz.Vector 3) (hp : p ≠ 0) :
    ∃ Λ : LorentzGroup.restricted 3, ∃ m : ℝ, 0 < m ∧
      (Λ.1 • p = m • Lorentz.Vector.basis (d := 3) (Sum.inl 0) ∨
        Λ.1 • p = -(m • Lorentz.Vector.basis (d := 3) (Sum.inl 0)) ∨
        Λ.1 • p = Lorentz.Vector.basis (d := 3) (Sum.inl 0) +
          Lorentz.Vector.basis (d := 3) (Sum.inr 2) ∨
        Λ.1 • p = -(Lorentz.Vector.basis (d := 3) (Sum.inl 0) +
          Lorentz.Vector.basis (d := 3) (Sum.inr 2)) ∨
        Λ.1 • p = m • Lorentz.Vector.basis (d := 3) (Sum.inr 2)) := by
  have he0e0 : ⟪Lorentz.Vector.basis (d := 3) (Sum.inl 0), Lorentz.Vector.basis (d := 3) (Sum.inl 0)⟫ₘ =
      1 := by
    rw [minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0, one_mul,
      Lorentz.Vector.basis_apply, if_pos rfl]
  have he00 : (Lorentz.Vector.basis (d := 3) (Sum.inl 0)) (Sum.inl 0) = 1 := by
    rw [Lorentz.Vector.basis_apply, if_pos rfl]
  rcases lt_trichotomy ⟪p, p⟫ₘ 0 with hneg | hzero | hpos
  · obtain ⟨m, hm, hpm⟩ : ∃ m : ℝ, 0 < m ∧ ⟪p, p⟫ₘ = -m ^ 2 :=
      ⟨Real.sqrt (-⟪p, p⟫ₘ), Real.sqrt_pos.mpr (neg_pos.mpr hneg),
        by rw [Real.sq_sqrt (neg_nonneg.mpr hneg.le), neg_neg]⟩
    obtain ⟨Λ, hΛ⟩ := restricted_orbit_spacelike_representative p m hm hpm
    exact ⟨Λ⁻¹, m, hm, Or.inr (Or.inr (Or.inr (Or.inr (inv_apply_of_apply hΛ))))⟩
  · rcases lt_or_gt_of_ne (timeComponent_ne_zero_of_causal p hp hzero.ge) with hpneg | hppos
    · obtain ⟨Λ, hΛ⟩ := restricted_orbit_null_representative (-p)
        (by rw [minkowskiProduct_neg_self]; exact hzero)
        (by change 0 < -p.timeComponent; linarith)
      refine ⟨Λ⁻¹, 1, one_pos, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
      have h := inv_apply_of_apply hΛ
      rw [Lorentz.Vector.smul_neg] at h
      rw [← h, neg_neg]
    · obtain ⟨Λ, hΛ⟩ := restricted_orbit_null_representative p hzero hppos
      exact ⟨Λ⁻¹, 1, one_pos, Or.inr (Or.inr (Or.inl (inv_apply_of_apply hΛ)))⟩
  · obtain ⟨m, hm, hpm⟩ : ∃ m : ℝ, 0 < m ∧ ⟪p, p⟫ₘ = m ^ 2 :=
      ⟨Real.sqrt ⟪p, p⟫ₘ, Real.sqrt_pos.mpr hpos, (Real.sq_sqrt hpos.le).symm⟩
    have hp0 : p.timeComponent ≠ 0 := timeComponent_ne_zero_of_causal p hp hpos.le
    rcases lt_or_gt_of_ne hp0 with hpneg | hppos
    · obtain ⟨Λ, hΛ⟩ := restricted_orbit_timelike p (-(m • Lorentz.Vector.basis (d := 3) (Sum.inl 0))) hpos
        (by rw [minkowskiProduct_neg_self, minkowskiProduct_smul_self, he0e0, hpm, mul_one])
        (by
          constructor
          · intro h
            linarith
          · intro h
            change 0 < -(m * (Lorentz.Vector.basis (d := 3) (Sum.inl 0)) (Sum.inl 0)) at h
            rw [he00] at h
            linarith)
      exact ⟨Λ, m, hm, Or.inr (Or.inl hΛ)⟩
    · obtain ⟨Λ, hΛ⟩ := restricted_orbit_timelike p (m • Lorentz.Vector.basis (d := 3) (Sum.inl 0)) hpos
        (by rw [minkowskiProduct_smul_self, he0e0, hpm, mul_one])
        (by
          constructor
          · intro _
            change 0 < m * (Lorentz.Vector.basis (d := 3) (Sum.inl 0)) (Sum.inl 0)
            rw [he00, mul_one]
            exact hm
          · intro _
            exact hppos)
      exact ⟨Λ, m, hm, Or.inl hΛ⟩

end Coelestis.QuantumFieldTheory
