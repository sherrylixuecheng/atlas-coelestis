import CoelestisStatements.SolidState.PointGroupRotation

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
  sorry

/-- Central inversion recovers both signs over the entire rotation image. -/
theorem cpg_double_lift (G : Set Mat₃) (hm : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hu : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hi : (-1 : Mat₃) ∈ G) :
    G = cpgDouble (cpgRotations G) := by
  sorry

/-- Indices in the existing International Tables order, paired by adjoining inversion. -/
def cpgRotationIndex : Fin 11 → Fin 32 := ![0, 2, 5, 8, 11, 15, 17, 20, 23, 27, 29]
def cpgCentricIndex : Fin 11 → Fin 32 := ![1, 4, 7, 10, 14, 16, 19, 22, 26, 28, 31]

/-- Exact matrix-set correspondence for every row of the eleven-pair table. -/
theorem cpg_double_table (i : Fin 11) :
    cpgRealSet (cpgCentricIndex i) = cpgDouble (cpgRealSet (cpgRotationIndex i)) := by
  sorry

/-- Classification for a centrosymmetric group once its rotation image is identified. -/
theorem cpg_centric_classification (G : Set Mat₃)
    (hm : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hu : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hi : (-1 : Mat₃) ∈ G)
    (i : Fin 11) (hr : CpgConj (cpgRotations G) (cpgRealSet (cpgRotationIndex i))) :
    ∃! k : Fin 32, CpgConj G (cpgRealSet k) := by
  sorry

end Coelestis.SolidState
