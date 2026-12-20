import LeanSolid.LinearElasticity.SmallStrain
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Saint-Venant compatibility of a small strain in three dimensions

**Theory.** If a displacement field `u : ℝ³ → ℝ³` is of class `C³`, its small strain
`ε_ij = ½ (∂_j u_i + ∂_i u_j)` satisfies the Saint-Venant compatibility identities
`ε_ij,kl + ε_kl,ij − ε_ik,jl − ε_jl,ik = 0`, equivalently the incompatibility tensor
`(inc ε)_ij = e_ikl e_jmn ∂_k ∂_m ε_ln` (the double curl `∇ × ε × ∇`) vanishes.

**Setting and assumptions** (explicit hypotheses):
* Coordinates: `Vector 3 = Fin 3 → ℝ` from the vendored LeanSolid library (the same coordinates as
  the plane case in `Elasticity.AiryStressFunction`, EA-57.2), not `EuclideanSpace ℝ (Fin 3)`.
  Partial derivatives are LeanSolid's `partialDeriv f j x = fderiv ℝ f x (Pi.single j 1)`, and the
  strain is LeanSolid's `strainField u x i j`, reused verbatim.
* The strain component `ε_ij` is the scalar field `fun y => strainField u y i j`, and `ε_ij,kl` is
  written `partialDeriv (partialDeriv ε_ij k) l`.
* Regularity: every displacement component `fun x => u x i` is `C³` on all of `ℝ³` (hypothesis
  `hu`); this gives symmetry of all third partials.
* Index form: the identity is proved for **all 81** index choices `i j k l : Fin 3`; the six
  classical independent equations are instances.
* Incompatibility form: the Levi-Civita symbol is `leviCivita3 a b c = (b − a)(c − a)(c − b)/2` on
  the index values `0, 1, 2`, which is `+1` on even permutations of `(0,1,2)`, `−1` on odd ones and
  `0` on repeated indices. The sign convention `e_ikl e_jmn ε_ln,km` is one of several in the
  literature; vanishing does not depend on it.

Version: necessity of compatibility for smooth displacements on the whole space.

Proof sketch: each second partial of the strain is half the sum of two third partials of the
displacement components; third partials of a `C³` function are symmetric in all three directions
(two applications of LeanSolid's `partial_partial_comm`), so the four strain terms cancel in pairs.
For `inc ε`, one half is a contraction of the symbol `e_jmn` (antisymmetric in `m n`) with a tensor
symmetric in `m n`, the other a contraction of `e_ikl` with a tensor symmetric in `k l`.

Not covered: the converse (a `C²` symmetric field with `inc ε = 0` on a simply connected domain is
the strain of some displacement, unique up to rigid motion); multiply connected domains and the
Cesàro–Volterra path integral; strains defined only on open subsets; finite (Green–Lagrange)
strain and the Riemann-curvature form of compatibility. Sources to be checked.

Catalogue id: EA-61 (extension of EA-57). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity

/-- Levi-Civita symbol on `Fin 3`, `e_abc = (b − a)(c − a)(c − b)/2` on the index values. -/
noncomputable def leviCivita3 (a b c : Fin 3) : ℝ :=
  (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) * (((c : ℕ) : ℝ) - ((a : ℕ) : ℝ)) *
    (((c : ℕ) : ℝ) - ((b : ℕ) : ℝ)) / 2

/-- Incompatibility tensor `(inc ε)_ij = Σ e_ikl e_jmn ∂_m ∂_k ε_ln` of a symmetric-tensor field
given by its components `ε a b : LeanSolid.Math.Vector 3 → ℝ`. -/
noncomputable def incompatibility3 (ε : Fin 3 → Fin 3 → LeanSolid.Math.Vector 3 → ℝ)
    (i j : Fin 3) (x : LeanSolid.Math.Vector 3) : ℝ :=
  ∑ k, ∑ l, ∑ m, ∑ n, leviCivita3 i k l * leviCivita3 j m n *
    partialDeriv (partialDeriv (ε l n) k) m x

private lemma leviCivita3_swap (a b c : Fin 3) : leviCivita3 a b c = -leviCivita3 a c b := by
  unfold leviCivita3
  ring

/-- Exchange of the first two directions of a third partial of a `C³` function. -/
private lemma third_swap12 {n : ℕ} {f : LeanSolid.Math.Vector n → ℝ} (hf : ContDiff ℝ 3 f)
    (b c d : Fin n)
    (x : LeanSolid.Math.Vector n) :
    partialDeriv (partialDeriv (partialDeriv f b) c) d x =
      partialDeriv (partialDeriv (partialDeriv f c) b) d x := by
  rw [partial_partial_comm (hf.of_le (by norm_num) : ContDiff ℝ 2 f) b c]

/-- Exchange of the last two directions of a third partial of a `C³` function. -/
private lemma third_swap23 {n : ℕ} {f : LeanSolid.Math.Vector n → ℝ} (hf : ContDiff ℝ 3 f)
    (b c d : Fin n)
    (x : LeanSolid.Math.Vector n) :
    partialDeriv (partialDeriv (partialDeriv f b) c) d x =
      partialDeriv (partialDeriv (partialDeriv f b) d) c x :=
  partial_partial_comm_at
    ((contDiff_partial hf (k := 2) (by norm_num) b).contDiffAt) c d

/-- A second partial of the small strain is half the sum of two third partials of the
displacement components. -/
private lemma strain_second_partial {n : ℕ}
    (u : LeanSolid.Math.Vector n → LeanSolid.Math.Vector n)
    (hu : ∀ i, ContDiff ℝ 3 (fun x => u x i)) (a b c d : Fin n) (x : LeanSolid.Math.Vector n) :
    partialDeriv (partialDeriv (fun y => strainField u y a b) c) d x =
      (1 / 2 : ℝ) * (partialDeriv (partialDeriv (partialDeriv (fun y => u y a) b) c) d x +
        partialDeriv (partialDeriv (partialDeriv (fun y => u y b) a) c) d x) := by
  have hA : ContDiff ℝ 2 (partialDeriv (fun y => u y a) b) :=
    contDiff_partial (hu a) (by norm_num) b
  have hB : ContDiff ℝ 2 (partialDeriv (fun y => u y b) a) :=
    contDiff_partial (hu b) (by norm_num) a
  have hA₁ : Differentiable ℝ (partialDeriv (fun y => u y a) b) :=
    hA.differentiable (by norm_num)
  have hB₁ : Differentiable ℝ (partialDeriv (fun y => u y b) a) :=
    hB.differentiable (by norm_num)
  have hA₂ : Differentiable ℝ (partialDeriv (partialDeriv (fun y => u y a) b) c) :=
    (contDiff_partial hA (k := 1) (by norm_num) c).differentiable (by norm_num)
  have hB₂ : Differentiable ℝ (partialDeriv (partialDeriv (fun y => u y b) a) c) :=
    (contDiff_partial hB (k := 1) (by norm_num) c).differentiable (by norm_num)
  have he : Differentiable ℝ (fun y =>
      partialDeriv (fun z => u z a) b y + partialDeriv (fun z => u z b) a y) :=
    hA₁.add hB₁
  have hf : Differentiable ℝ (fun y =>
      partialDeriv (partialDeriv (fun z => u z a) b) c y +
        partialDeriv (partialDeriv (fun z => u z b) a) c y) :=
    hA₂.add hB₂
  have hε : (fun y => strainField u y a b) = fun y => (1 / 2 : ℝ) *
      (partialDeriv (fun z => u z a) b y + partialDeriv (fun z => u z b) a y) :=
    funext fun y => strainField_apply u y a b
  have h₁ : partialDeriv (fun y => strainField u y a b) c = fun y => (1 / 2 : ℝ) *
      (partialDeriv (partialDeriv (fun z => u z a) b) c y +
        partialDeriv (partialDeriv (fun z => u z b) a) c y) := by
    funext y
    rw [hε, partial_const_mul_at _ (he y) c, partial_add_at (hA₁ y) (hB₁ y) c]
  rw [h₁, partial_const_mul_at _ (hf x) d, partial_add_at (hA₂ x) (hB₂ x) d]

/-- **Saint-Venant compatibility, component form.** For a `C³` displacement of `ℝ³`, the small
strain satisfies `ε_ij,kl + ε_kl,ij − ε_ik,jl − ε_jl,ik = 0` for all 81 index choices. -/
theorem saintVenant_compatibility_3d (u : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3)
    (hu : ∀ i, ContDiff ℝ 3 (fun x => u x i)) (i j k l : Fin 3) (x : LeanSolid.Math.Vector 3) :
    partialDeriv (partialDeriv (fun y => strainField u y i j) k) l x +
        partialDeriv (partialDeriv (fun y => strainField u y k l) i) j x -
        partialDeriv (partialDeriv (fun y => strainField u y i k) j) l x -
        partialDeriv (partialDeriv (fun y => strainField u y j l) i) k x = 0 := by
  rw [strain_second_partial u hu i j k l x, strain_second_partial u hu k l i j x,
    strain_second_partial u hu i k j l x, strain_second_partial u hu j l i k x]
  linarith [third_swap12 (hu i) j k l x,
    third_swap23 (hu j) i k l x, third_swap12 (hu j) i l k x,
    third_swap12 (hu k) l i j x, third_swap23 (hu k) i l j x,
    third_swap12 (hu l) k i j x, third_swap23 (hu l) i k j x, third_swap12 (hu l) i j k x]

/-- Contraction of an antisymmetric with a symmetric two-index array vanishes. -/
private lemma sum_antisymm_symm (e T : Fin 3 → Fin 3 → ℝ)
    (he : ∀ a b, e a b = -e b a) (hT : ∀ a b, T a b = T b a) :
    ∑ a, ∑ b, e a b * T a b = 0 := by
  have hswap : ∑ a, ∑ b, e a b * T a b = ∑ a, ∑ b, e b a * T b a := Finset.sum_comm
  have hneg : ∑ a, ∑ b, e b a * T b a = ∑ a, ∑ b, -(e a b * T a b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [he b a, hT b a, neg_mul]
  simp only [Finset.sum_neg_distrib] at hneg
  linarith

/-- A double Levi-Civita contraction vanishes on a sum of a tensor symmetric in its last two
indices and a tensor symmetric in its first two indices. -/
private lemma levi_sum_split (e₁ e₂ : Fin 3 → Fin 3 → ℝ)
    (he₁ : ∀ a b, e₁ a b = -e₁ b a) (he₂ : ∀ a b, e₂ a b = -e₂ b a)
    (A B : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hA : ∀ k l m n, A k l m n = A k l n m) (hB : ∀ k l m n, B k l m n = B l k m n) :
    ∑ k, ∑ l, ∑ m, ∑ n, e₁ k l * e₂ m n * (A k l m n + B k l m n) = 0 := by
  have hSplit : ∑ k, ∑ l, ∑ m, ∑ n, e₁ k l * e₂ m n * (A k l m n + B k l m n) =
      ∑ k, ∑ l, e₁ k l * (∑ m, ∑ n, e₂ m n * A k l m n) +
        ∑ k, ∑ l, e₁ k l * (∑ m, ∑ n, e₂ m n * B k l m n) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hA0 : ∀ k l, ∑ m, ∑ n, e₂ m n * A k l m n = 0 := fun k l =>
    sum_antisymm_symm e₂ (A k l) he₂ (hA k l)
  have hB0 : ∑ k, ∑ l, e₁ k l * (∑ m, ∑ n, e₂ m n * B k l m n) = 0 :=
    sum_antisymm_symm e₁ (fun k l => ∑ m, ∑ n, e₂ m n * B k l m n) he₁
      (fun k l => by simp only [hB k l])
  rw [hSplit, hB0, add_zero]
  exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by rw [hA0 k l, mul_zero]

/-- **Saint-Venant compatibility, incompatibility form.** For a `C³` displacement of `ℝ³`, the
incompatibility `inc ε = ∇ × ε × ∇` of its small strain vanishes identically. -/
theorem saintVenant_incompatibility_3d (u : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3)
    (hu : ∀ i, ContDiff ℝ 3 (fun x => u x i)) (i j : Fin 3) (x : LeanSolid.Math.Vector 3) :
    incompatibility3 (fun a b y => strainField u y a b) i j x = 0 := by
  have hExp : ∀ k l m n : Fin 3,
      partialDeriv (partialDeriv (fun y => strainField u y l n) k) m x =
        (1 / 2 : ℝ) * partialDeriv (partialDeriv (partialDeriv (fun y => u y l) n) k) m x +
          (1 / 2 : ℝ) * partialDeriv (partialDeriv (partialDeriv (fun y => u y n) l) k) m x := by
    intro k l m n
    rw [strain_second_partial u hu l n k m x, mul_add]
  have hA : ∀ k l m n : Fin 3,
      (1 / 2 : ℝ) * partialDeriv (partialDeriv (partialDeriv (fun y => u y l) n) k) m x =
        (1 / 2 : ℝ) * partialDeriv (partialDeriv (partialDeriv (fun y => u y l) m) k) n x := by
    intro k l m n
    linarith [third_swap12 (hu l) n k m x, third_swap23 (hu l) k n m x,
      third_swap12 (hu l) k m n x]
  have hB : ∀ k l m n : Fin 3,
      (1 / 2 : ℝ) * partialDeriv (partialDeriv (partialDeriv (fun y => u y n) l) k) m x =
        (1 / 2 : ℝ) * partialDeriv (partialDeriv (partialDeriv (fun y => u y n) k) l) m x := by
    intro k l m n
    rw [third_swap12 (hu n) l k m x]
  simp only [incompatibility3, hExp]
  exact levi_sum_split (leviCivita3 i) (leviCivita3 j) (fun b c => leviCivita3_swap i b c)
    (fun b c => leviCivita3_swap j b c)
    (fun k l m n =>
      (1 / 2 : ℝ) * partialDeriv (partialDeriv (partialDeriv (fun y => u y l) n) k) m x)
    (fun k l m n =>
      (1 / 2 : ℝ) * partialDeriv (partialDeriv (partialDeriv (fun y => u y n) l) k) m x)
    hA hB

end Coelestis.Elasticity
