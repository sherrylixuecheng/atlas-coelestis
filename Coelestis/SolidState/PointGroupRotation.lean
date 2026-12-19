import Coelestis.SolidState.CrystallographicPointGroups

/-!
# SS-12 · Reduction to rotations

Adjoin inversion and retain the proper rotations. In dimension three exactly one of
R and -R is proper for orthogonal R. The lattice is unchanged. Both signs occur
above each rotation if inversion belongs to the original group, otherwise exactly
one occurs. This does not enumerate the rotation groups or their possible lifts.
-/

set_option autoImplicit false
namespace Coelestis.SolidState
open scoped Matrix
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- Proper part after adjoining central inversion. -/
def cpgRotations (G : Set Mat₃) : Set Mat₃ :=
  {R | R.det = 1 ∧ (R ∈ G ∨ -R ∈ G)}

/-- Every original element lies over a rotation, including improper elements. -/
theorem cpg_rotation_cover (G : Set Mat₃)
    (hOrth : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (R : Mat₃) (hR : R ∈ G) :
    R ∈ cpgRotations G ∨ -R ∈ cpgRotations G := by
  have h : Rᵀ * R = 1 := by
    simpa only [Matrix.mem_orthogonalGroup_iff'] using hOrth R hR
  have hd : R.det ^ 2 = 1 := by
    simpa only [pow_two, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one]
      using congrArg Matrix.det h
  rcases sq_eq_one_iff.mp hd with hp | hn
  · exact Or.inl ⟨hp, Or.inl hR⟩
  · exact Or.inr ⟨by norm_num [Matrix.det_neg, hn], Or.inr (by rwa [neg_neg])⟩

/-- The rotation image is a finite multiplicatively closed set in SO(3) preserving
the same lattice. The determinant condition is part of membership. -/
theorem cpg_rotation_reduction (G : Set Mat₃) (hFinite : G.Finite) (hOne : (1 : Mat₃) ∈ G)
    (hMul : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hOrth : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hLattice : CpgPreservesLattice G) :
    (cpgRotations G).Finite ∧ (1 : Mat₃) ∈ cpgRotations G ∧
    (∀ R ∈ cpgRotations G, ∀ S ∈ cpgRotations G, R * S ∈ cpgRotations G) ∧
    (∀ R ∈ cpgRotations G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) ∧
    CpgPreservesLattice (cpgRotations G) := by
  refine ⟨?_, ⟨Matrix.det_one, Or.inl hOne⟩, ?_, ?_, ?_⟩
  · apply (hFinite.union (hFinite.image (fun R => -R))).subset
    rintro R ⟨_, hR | hn⟩
    · exact Or.inl hR
    · exact Or.inr ⟨-R, hn, neg_neg R⟩
  · rintro R ⟨hd, hR⟩ S ⟨he, hS⟩
    refine ⟨by rw [Matrix.det_mul, hd, he, one_mul], ?_⟩
    rcases hR with hr | hr <;> rcases hS with hs | hs
    · exact Or.inl (hMul _ hr _ hs)
    · exact Or.inr (by simpa only [mul_neg] using hMul _ hr _ hs)
    · exact Or.inr (by simpa only [neg_mul] using hMul _ hr _ hs)
    · exact Or.inl (by simpa only [neg_mul_neg] using hMul _ hr _ hs)
  · rintro R ⟨_, hr | hr⟩
    · exact hOrth R hr
    · simpa [Matrix.mem_orthogonalGroup_iff'] using hOrth (-R) hr
  · obtain ⟨B, hB, hInt⟩ := hLattice
    refine ⟨B, hB, ?_⟩
    rintro R ⟨_, hr | hr⟩
    · exact hInt R hr
    · obtain ⟨n, hn⟩ := hInt (-R) hr
      refine ⟨-n, ?_⟩
      change B⁻¹ * (-R) * B = cpgCast n at hn
      change B⁻¹ * R * B = cpgCast (-n)
      rw [map_neg, ← hn, mul_neg, neg_mul, neg_neg]

/-- For each rotation both lifts occur exactly when the original group contains
inversion. Otherwise membership in the rotation image guarantees a single lift. -/
theorem cpg_rotation_both_iff (G : Set Mat₃) (hFinite : G.Finite) (hOne : (1 : Mat₃) ∈ G)
    (hMul : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hOrth : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (R : Mat₃) (hR : R ∈ cpgRotations G) :
    (R ∈ G ∧ -R ∈ G) ↔ (-1 : Mat₃) ∈ G := by
  constructor
  · rintro ⟨hr, hn⟩
    letI : Finite ↥G := hFinite.to_subtype
    let f : G → G := fun S => ⟨R * S.val, hMul _ hr _ S.property⟩
    have hinj : Function.Injective f := by
      intro S T heq
      have h : R * S.val = R * T.val := congrArg Subtype.val heq
      have hleft : Rᵀ * R = 1 := by
        simpa only [Matrix.mem_orthogonalGroup_iff'] using hOrth R hr
      apply Subtype.ext
      simpa only [← mul_assoc, hleft, one_mul] using congrArg (fun A => Rᵀ * A) h
    obtain ⟨S, hs⟩ := Finite.surjective_of_injective hinj ⟨1, hOne⟩
    have hinv : R * S.val = 1 := congrArg Subtype.val hs
    simpa only [neg_mul, hinv] using hMul _ hn _ S.property
  · intro hi
    rcases hR.2 with hr | hn
    · exact ⟨hr, by simpa only [neg_one_mul] using hMul _ hi _ hr⟩
    · exact ⟨by simpa only [neg_one_mul, neg_neg] using hMul _ hi _ hn, hn⟩

end Coelestis.SolidState
