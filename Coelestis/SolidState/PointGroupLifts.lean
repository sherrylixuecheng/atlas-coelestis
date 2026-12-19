import Coelestis.SolidState.PointGroupRotation

/-!
# SS-12 · Lifting the rotation image

If inversion is absent the sign of the unique lift is multiplicative. If it is
present the lift contains both signs. For each of the eleven standard rotation
images the latter lift is identified with its listed centrosymmetric class.
The identification of an arbitrary rotation image with a standard one, and
the classification of nontrivial signs up to conjugation, are separate problems.
-/

set_option autoImplicit false
namespace Coelestis.SolidState
open scoped Matrix
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- Add the negatives of all matrices. -/
def cpgDouble (H : Set Mat₃) : Set Mat₃ := {R | R ∈ H ∨ -R ∈ H}

/-- A negative sign is encoded by true. Only values on the rotation image matter. -/
def cpgSignedLift (H : Set Mat₃) (s : Mat₃ → Bool) : Set Mat₃ :=
  (fun R => if s R then -R else R) '' H

/-- Without inversion the group is the graph of a sign character over its rotation image. -/
theorem cpg_signed_lift (G : Set Mat₃) (hf : G.Finite) (ho : (1 : Mat₃) ∈ G)
    (hm : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hu : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hi : (-1 : Mat₃) ∉ G) :
    ∃ s : Mat₃ → Bool, s 1 = false ∧
      (∀ R ∈ cpgRotations G, ∀ S ∈ cpgRotations G, s (R * S) = (s R != s S)) ∧
      G = cpgSignedLift (cpgRotations G) s := by
  classical
  let s : Mat₃ → Bool := fun R => decide (R ∉ G)
  have pos : ∀ R ∈ G, s R = false := fun R h => by simp [s, h]
  have negativeLift : ∀ R : Mat₃, -R ∈ G → s R = true := by
    intro R hn
    have hr : R ∉ G := by
      intro h
      have hd : R.det = 1 ∨ (-R).det = 1 :=
        (cpg_rotation_cover G hu R h).imp (fun a => a.1) (fun a => a.1)
      rcases hd with hd | hd
      · exact hi ((cpg_rotation_both_iff G hf ho hm hu R ⟨hd, Or.inl h⟩).mp ⟨h, hn⟩)
      · exact hi ((cpg_rotation_both_iff G hf ho hm hu (-R) ⟨hd, Or.inl hn⟩).mp
          ⟨hn, by rwa [neg_neg]⟩)
    simp [s, hr]
  refine ⟨s, pos 1 ho, ?_, ?_⟩
  · rintro R ⟨_, hr | hr⟩ S ⟨_, hs | hs⟩
    · rw [pos _ hr, pos _ hs, pos _ (hm _ hr _ hs)] <;> rfl
    · rw [pos _ hr, negativeLift _ hs, negativeLift (R * S) (by simpa only [mul_neg] using hm _ hr _ hs)] <;> rfl
    · rw [negativeLift _ hr, pos _ hs, negativeLift (R * S) (by simpa only [neg_mul] using hm _ hr _ hs)] <;> rfl
    · rw [negativeLift _ hr, negativeLift _ hs, pos (R * S) (by simpa only [neg_mul_neg] using hm _ hr _ hs)] <;> rfl
  · ext R
    constructor
    · intro h
      rcases cpg_rotation_cover G hu R h with hr | hr
      · exact ⟨R, hr, by simp [pos _ h]⟩
      · exact ⟨-R, hr, by simp [negativeLift (-R) (by rwa [neg_neg])]⟩
    · rintro ⟨S, ⟨_, hs | hs⟩, rfl⟩
      · simpa only [pos S hs, Bool.false_eq_true, if_false] using hs
      · simpa only [negativeLift S hs, if_true] using hs

/-- Central inversion recovers both signs over the entire rotation image. -/
theorem cpg_double_lift (G : Set Mat₃) (hm : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hu : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hi : (-1 : Mat₃) ∈ G) :
    G = cpgDouble (cpgRotations G) := by
  have hn : ∀ R ∈ G, -R ∈ G := fun R h => by simpa using hm _ hi _ h
  ext R
  refine ⟨cpg_rotation_cover G hu R, ?_⟩
  rintro (⟨_, h | h⟩ | ⟨_, h | h⟩)
  · exact h
  · simpa using hn _ h
  · simpa using hn _ h
  · simpa using h

/-- Indices in the existing International Tables order, paired by adjoining inversion. -/
def cpgRotationIndex : Fin 11 → Fin 32 := ![0, 2, 5, 8, 11, 15, 17, 20, 23, 27, 29]
def cpgCentricIndex : Fin 11 → Fin 32 := ![1, 4, 7, 10, 14, 16, 19, 22, 26, 28, 31]

set_option maxHeartbeats 8000000 in
private theorem doubleTable : ∀ i : Fin 11,
    cpgIsHex (cpgCentricIndex i) = cpgIsHex (cpgRotationIndex i) ∧
    ((cpgElems (cpgCentricIndex i)).all fun A =>
      cpgMemB A (cpgElems (cpgRotationIndex i)) ||
      cpgMemB (-A) (cpgElems (cpgRotationIndex i))) = true ∧
    ((cpgElems (cpgRotationIndex i)).all fun A =>
      cpgMemB A (cpgElems (cpgCentricIndex i)) &&
      cpgMemB (-A) (cpgElems (cpgCentricIndex i))) = true := by
  decide +kernel

private theorem memReal (k : Fin 32) (R : Mat₃) :
    R ∈ cpgRealSet k ↔ ∃ A ∈ cpgElems k, cpgEmbed (cpgIsHex k) A = R := by
  simp [cpgRealSet, cpgRealFinset]

private theorem embedNeg (b : Bool) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    cpgEmbed b (-A) = -cpgEmbed b A := by
  simp only [cpgEmbed, map_neg, mul_neg, neg_mul]

/-- Exact matrix-set correspondence for every row of the eleven-pair table. -/
theorem cpg_double_table (i : Fin 11) :
    cpgRealSet (cpgCentricIndex i) = cpgDouble (cpgRealSet (cpgRotationIndex i)) := by
  obtain ⟨hb, hf, hr⟩ := doubleTable i
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, cpgMemB_iff] at hf hr
  ext R
  change R ∈ cpgRealSet (cpgCentricIndex i) ↔
    R ∈ cpgRealSet (cpgRotationIndex i) ∨ -R ∈ cpgRealSet (cpgRotationIndex i)
  simp only [memReal, hb]
  constructor
  · rintro ⟨A, hA, rfl⟩
    rcases hf A hA with h | h
    · exact Or.inl ⟨A, h, rfl⟩
    · exact Or.inr ⟨-A, h, embedNeg _ _⟩
  · rintro (⟨A, hA, he⟩ | ⟨A, hA, he⟩)
    · exact ⟨A, (hr A hA).1, he⟩
    · exact ⟨-A, (hr A hA).2, by rw [embedNeg, he, neg_neg]⟩

/-- Classification for a centrosymmetric group once its rotation image is identified. -/
theorem cpg_centric_classification (G : Set Mat₃)
    (hm : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hu : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hi : (-1 : Mat₃) ∈ G)
    (i : Fin 11) (hr : CpgConj (cpgRotations G) (cpgRealSet (cpgRotationIndex i))) :
    ∃! k : Fin 32, CpgConj G (cpgRealSet k) := by
  obtain ⟨P, hP, he⟩ := hr
  have hc : CpgConj G (cpgRealSet (cpgCentricIndex i)) := by
    refine ⟨P, hP, ?_⟩
    rw [cpg_double_table, he]
    conv_rhs => rw [cpg_double_lift G hm hu hi]
    ext R
    constructor
    · rintro (⟨S, hS, rfl⟩ | ⟨S, hS, heq⟩)
      · exact ⟨S, Or.inl hS, rfl⟩
      · refine ⟨-S, Or.inr (by rwa [neg_neg]), ?_⟩
        change P * S * Pᵀ = -R at heq
        change P * (-S) * Pᵀ = R
        rw [mul_neg, neg_mul, heq, neg_neg]
    · rintro ⟨S, hS | hS, rfl⟩
      · exact Or.inl ⟨S, hS, rfl⟩
      · refine Or.inr ⟨-S, hS, ?_⟩
        change P * (-S) * Pᵀ = -(P * S * Pᵀ)
        rw [mul_neg, neg_mul]
  exact ⟨_, hc, fun _ h => cpg_classification_unique G h hc⟩

end Coelestis.SolidState
