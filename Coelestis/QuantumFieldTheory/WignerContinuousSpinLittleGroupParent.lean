import Coelestis.QuantumFieldTheory.WignerContinuousSpinCircleParent

/-!
# QF-02 · A null little-group representation with nontrivial translations

The physical lower-triangular spin stabilizer acts through its planar
motion coordinates. Its unit diagonal entry gives a squared rotation,
and its unipotent subgroup gives the translations of the positive-radius
circle model.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MatrixGroups MeasureTheory
open scoped ComplexConjugate

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {p : V3 // p ≠ 0}
local notation "Spin" => SL(2, ℂ)

open private shell_chart_leftInverse from
  Coelestis.QuantumFieldTheory.WeinbergWittenMasslessOrbitParent

set_option maxHeartbeats 1500000 in
/-- The physical null little group at the unit axial momentum admits a
strongly continuous unitary representation in which a unipotent
translation acts nontrivially. -/
theorem wigner_null_little_group_nontrivial_translation_representation
    [MulAction Spin X] (o : X)
    (hBase : weinbergWittenMasslessShell o.val = weinbergWittenAxialMomentum 1)
    (hOrbit : ∀ (g : Spin) (p : X), weinbergWittenMasslessShell (g • p).val =
      weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell p.val)
    (r : ℝ) (hr : 0 < r) :
    ∃ ρ : MulAction.stabilizer Spin o →*
        (Lp ℂ 2 wignerCircleMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 wignerCircleMeasure),
      (∀ f, Continuous fun g : MulAction.stabilizer Spin o => ρ g f) ∧
      ∃ g : MulAction.stabilizer Spin o, g.val.val 1 1 = 1 ∧ ρ g ≠ 1 := by
  let H := MulAction.stabilizer Spin o
  have hFix (g : Spin) : g • o = o ↔
      weinbergWittenSpinLorentz g *ᵥ weinbergWittenAxialMomentum 1 = weinbergWittenAxialMomentum 1 := by
    rw [← hBase, ← hOrbit g o]
    constructor
    · intro hg
      rw [hg]
    · intro hg
      exact Subtype.ext (shell_chart_leftInverse.injective hg)
  have hTri (g : H) := (weinberg_witten_null_spin_stabilizer_iff g.val).mp
    ((hFix g.val).mp g.property)
  let u (g : H) : Circle :=
    ⟨g.val.val 1 1, mem_sphere_zero_iff_norm.2 (by
      have h := (hTri g).2.1
      change g.val.val 1 1 * conj (g.val.val 1 1) = 1 at h
      rw [Complex.mul_conj] at h
      have hSq : Complex.normSq (g.val.val 1 1) = 1 := by exact_mod_cast h
      rw [Complex.normSq_eq_norm_sq] at hSq
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hSq))⟩
  let a (g : H) : ℂ := g.val.val 1 0 * g.val.val 1 1
  have huMul (g h : H) : u (g * h) = u g * u h := by
    apply Circle.ext
    change (g.val.val * h.val.val) 1 1 = g.val.val 1 1 * h.val.val 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, (hTri h).1]
  have haMul (g h : H) : a (g * h) = a g + ((u g : ℂ) ^ 2) * a h := by
    have hUnit : h.val.val 0 0 * h.val.val 1 1 = 1 := by
      rw [(hTri h).2.2, mul_comm]
      exact (hTri h).2.1
    change (g.val.val * h.val.val) 1 0 * (g.val.val * h.val.val) 1 1 = _
    rw [show (g.val.val * h.val.val) 1 1 = g.val.val 1 1 * h.val.val 1 1 from
      congrArg (fun z : Circle => (z : ℂ)) (huMul g h)]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, a, u]
    calc
      _ = g.val.val 1 0 * g.val.val 1 1 * (h.val.val 0 0 * h.val.val 1 1) +
          g.val.val 1 1 ^ 2 * (h.val.val 1 0 * h.val.val 1 1) := by ring
      _ = _ := by rw [hUnit, mul_one]
  let J : H →* WignerCircleMotion :=
    { toFun g := ⟨Multiplicative.ofAdd (a g), u g ^ 2⟩
      map_one' := by
        apply SemidirectProduct.ext
        · change a 1 = 0
          simp [a]
        · change u 1 ^ 2 = 1
          have hu : u 1 = 1 := Circle.ext (by simp [u])
          simp [hu]
      map_mul' g h := by
        apply SemidirectProduct.ext
        · change a (g * h) = a g + ((u g : ℂ) ^ 2) * a h
          exact haMul g h
        · change u (g * h) ^ 2 = u g ^ 2 * u h ^ 2
          rw [huMul, mul_pow] }
  letI : TopologicalSpace WignerCircleMotion :=
    TopologicalSpace.induced (fun k : WignerCircleMotion => (k.left.toAdd, k.right)) inferInstance
  have hMat : Continuous (fun g : H => (g.val.val : Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have hu : Continuous u := (hMat.matrix_elem 1 1).subtype_mk _
  have ha : Continuous a := (hMat.matrix_elem 1 0).mul (hMat.matrix_elem 1 1)
  have hJ : Continuous J := continuous_induced_rng.mpr (ha.prodMk (hu.pow 2))
  obtain ⟨W, _, hCont, t, ht⟩ := wigner_circle_motion_positive_radius r hr
  refine ⟨W.comp J, fun f => (hCont f).comp hJ, ?_⟩
  let g : Spin := ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩
  have hg : g • o = o := (hFix g).mpr ((weinberg_witten_null_spin_stabilizer_iff g).mpr (by simp [g]))
  let k : H := ⟨g, hg⟩
  have hk : J k = SemidirectProduct.inl (Multiplicative.ofAdd t) := by
    apply SemidirectProduct.ext
    · change a k = t
      simp [a, k, g]
    · change u k ^ 2 = 1
      have hUnit : u k = 1 := Circle.ext (by simp [u, k, g])
      simp [hUnit]
  refine ⟨k, by simp [k, g], ?_⟩
  change W (J k) ≠ 1
  rw [hk]
  exact ht

end Coelestis.QuantumFieldTheory
