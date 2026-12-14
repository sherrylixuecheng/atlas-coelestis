import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic

/-!
# MF-01 · Hartree self-consistent field on a finite lattice

Real orbitals on a finite orthonormal site basis are independently normalized.
The one-body matrix is real symmetric and the pair interaction is a real symmetric
site density–density kernel. The product energy uses one term per unordered pair
of distinct particle labels. The field acting on an orbital uses the densities of
the other orbitals, with its own density omitted.

Freezing the other orbitals makes the energy a quadratic form plus a constant.
Its derivative along tangent directions gives the coupled Hartree eigenvalue
equations, and conversely those equations give constrained stationarity. This
product ansatz imposes no inter-orbital orthogonality or exchange, and the theorem
concerns first-order stationarity without a claim of minimization or iteration
convergence. The continuum Coulomb problem is outside this setting.
-/

namespace Coelestis.MeanField

open Matrix

set_option autoImplicit false

variable {site particle : Type*} [Fintype site] [Fintype particle]
variable [DecidableEq site] [DecidableEq particle]

/-- Direct density–density interaction between two distinct factors of the product state. -/
noncomputable def hartreePair (W : Matrix site site ℝ) (u v : site → ℝ) : ℝ :=
  ∑ x, ∑ y, (u x)^2 * W x y * (v y)^2

/-- Energy expectation of the normalized product state, extended polynomially off the
normalization constraint. The factor one half compensates for the ordered pair sum. -/
noncomputable def hartreeEnergy (H W : Matrix site site ℝ) (u : particle → site → ℝ) : ℝ :=
  (∑ i, u i ⬝ᵥ (H *ᵥ u i)) +
    (1 / 2 : ℝ) * ∑ i, ∑ j, if i = j then 0 else hartreePair W (u i) (u j)

/-- One-body matrix in the direct field of the other orbitals. -/
noncomputable def hartreeField (H W : Matrix site site ℝ) (u : particle → site → ℝ)
    (i : particle) : Matrix site site ℝ :=
  H + diagonal (fun x => ∑ j ∈ Finset.univ.erase i, ∑ y, W x y * (u j y)^2)

omit [DecidableEq site] in
private theorem hartreePair_comm (W : Matrix site site ℝ) (hW : W.IsSymm)
    (u v : site → ℝ) : hartreePair W u v = hartreePair W v u := by
  unfold hartreePair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hW.apply y x]
  ring

omit [DecidableEq site] in
private theorem hartreePair_replace (W : Matrix site site ℝ) (hW : W.IsSymm)
    (u : particle → site → ℝ) (i : particle) (v : site → ℝ) :
    (∑ p, ∑ q, if p = q then 0 else hartreePair W (Function.update u i v p)
      (Function.update u i v q)) -
    (∑ p, ∑ q, if p = q then 0 else hartreePair W (u p) (u q)) =
      2 * ∑ j ∈ Finset.univ.erase i, (hartreePair W v (u j) - hartreePair W (u i) (u j)) := by
  let B (p q : particle) :=
    (if p = q then 0 else hartreePair W (Function.update u i v p) (Function.update u i v q)) -
    (if p = q then 0 else hartreePair W (u p) (u q))
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  change (∑ p, ∑ q, B p q) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrow : (∑ q, B i q) =
      ∑ j ∈ Finset.univ.erase i, (hartreePair W v (u j) - hartreePair W (u i) (u j)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [B, ↓reduceIte, sub_self, add_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hn := (Finset.mem_erase.mp hq).1
    simp [Function.update_of_ne hn, hn.symm]
  have hcol : (∑ p ∈ Finset.univ.erase i, ∑ q, B p q) =
      ∑ j ∈ Finset.univ.erase i, (hartreePair W v (u j) - hartreePair W (u i) (u j)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hn := (Finset.mem_erase.mp hp).1
    rw [Finset.sum_eq_single i (fun q _ hq => ?_) (by simp)]
    · simp [B, hn, hartreePair_comm W hW (u p)]
    · simp [B, Function.update_of_ne hn, Function.update_of_ne hq]
  rw [hrow, hcol]
  ring

private theorem hartreeField_quadratic (H W : Matrix site site ℝ)
    (u : particle → site → ℝ) (i : particle) (v : site → ℝ) :
    v ⬝ᵥ (hartreeField H W u i *ᵥ v) =
      v ⬝ᵥ (H *ᵥ v) + ∑ j ∈ Finset.univ.erase i, hartreePair W v (u j) := by
  simp only [hartreeField, add_mulVec, dotProduct_add, add_right_inj]
  unfold dotProduct hartreePair
  rw [Finset.sum_comm]
  simp only [mulVec_diagonal, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **MF-01.1.** Varying one orbital changes the energy by the change of its direct-field
quadratic form. The normalization constraint is needed only for stationarity. -/
theorem hartreeEnergy_update (H W : Matrix site site ℝ) (hW : W.IsSymm)
    (u : particle → site → ℝ) (i : particle) (v : site → ℝ) :
    hartreeEnergy H W (Function.update u i v) - hartreeEnergy H W u =
      v ⬝ᵥ (hartreeField H W u i *ᵥ v) - u i ⬝ᵥ (hartreeField H W u i *ᵥ u i) := by
  have hone : (∑ p, Function.update u i v p ⬝ᵥ (H *ᵥ Function.update u i v p)) -
      (∑ p, u p ⬝ᵥ (H *ᵥ u p)) = v ⬝ᵥ (H *ᵥ v) - u i ⬝ᵥ (H *ᵥ u i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · simp
    · simp [Function.update_of_ne hj]
  rw [hartreeField_quadratic, hartreeField_quadratic]
  unfold hartreeEnergy
  have hpair := hartreePair_replace W hW u i v
  rw [Finset.sum_sub_distrib] at hpair
  linarith only [hone, hpair]

/-- First-order stationarity for each orbital in every direction tangent to its unit sphere. -/
def hartreeStationary (H W : Matrix site site ℝ) (u : particle → site → ℝ) : Prop :=
  ∀ i d, u i ⬝ᵥ d = 0 →
    HasDerivAt (fun t : ℝ => hartreeEnergy H W (Function.update u i (u i + t • d))) 0 0

omit [DecidableEq site] in
private theorem quadratic_derivative (F : Matrix site site ℝ) (hF : F.IsSymm)
    (v d : site → ℝ) :
    HasDerivAt (fun t : ℝ => (v + t • d) ⬝ᵥ (F *ᵥ (v + t • d)))
      (2 * (d ⬝ᵥ (F *ᵥ v))) 0 := by
  have hsym : v ⬝ᵥ (F *ᵥ d) = d ⬝ᵥ (F *ᵥ v) := by
    simpa only [show Fᵀ = F from hF] using dotProduct_transpose_mulVec F v d
  have hid := hasDerivAt_id (0 : ℝ)
  have hlinear := hid.mul_const (2 * (d ⬝ᵥ (F *ᵥ v)))
  have hquad := (hid.mul hid).mul_const (d ⬝ᵥ (F *ᵥ d))
  have h := ((hasDerivAt_const (0 : ℝ) (v ⬝ᵥ (F *ᵥ v))).add hlinear).add hquad
  simp only [id, one_mul, zero_mul, mul_zero, add_zero, zero_add] at h
  convert h using 1
  funext t
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym, Pi.add_apply, Pi.mul_apply, id]
  ring

private theorem hartreeEnergy_derivative (H W : Matrix site site ℝ)
    (hH : H.IsSymm) (hW : W.IsSymm) (u : particle → site → ℝ) (i : particle) (d : site → ℝ) :
    HasDerivAt (fun t : ℝ => hartreeEnergy H W (Function.update u i (u i + t • d)))
      (2 * (d ⬝ᵥ (hartreeField H W u i *ᵥ u i))) 0 := by
  have hF : (hartreeField H W u i).IsSymm := hH.add (isSymm_diagonal _)
  convert (quadratic_derivative _ hF (u i) d).add_const
      (hartreeEnergy H W u - u i ⬝ᵥ (hartreeField H W u i *ᵥ u i)) using 1
  funext t
  have h := hartreeEnergy_update H W hW u i (u i + t • d)
  linarith only [h]

/-- **MF-01.2.** Independently normalized real product orbitals are stationary for the product
energy exactly when each is an eigenvector of its own direct-field matrix. -/
theorem hartreeStationary_iff (H W : Matrix site site ℝ) (hH : H.IsSymm) (hW : W.IsSymm)
    (u : particle → site → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1) :
    hartreeStationary H W u ↔
      ∀ i, ∃ ε : ℝ, hartreeField H W u i *ᵥ u i = ε • u i := by
  constructor
  · intro h i
    let f := hartreeField H W u i *ᵥ u i
    let ε := u i ⬝ᵥ f
    let r := f - ε • u i
    have htangent : u i ⬝ᵥ r = 0 := by
      simp [r, dotProduct_sub, dotProduct_smul, hu, ε]
    have hz := (hartreeEnergy_derivative H W hH hW u i r).unique (h i r htangent)
    have hr : r ⬝ᵥ r = 0 := by
      have horth : r ⬝ᵥ u i = 0 := by rwa [dotProduct_comm]
      simp only [r, dotProduct_sub, dotProduct_smul] at ⊢
      change r ⬝ᵥ f - ε • (r ⬝ᵥ u i) = 0
      rw [horth, smul_zero, sub_zero]
      linarith only [hz]
    have hzero := dotProduct_self_eq_zero.mp hr
    exact ⟨ε, sub_eq_zero.mp hzero⟩
  · intro h i d hd
    obtain ⟨ε, hε⟩ := h i
    have hd' : d ⬝ᵥ u i = 0 := by rwa [dotProduct_comm]
    simpa [hε, dotProduct_smul, hd'] using hartreeEnergy_derivative H W hH hW u i d

end Coelestis.MeanField
