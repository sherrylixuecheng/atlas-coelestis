import Coelestis.Response.CoupledPerturbedHF
import Coelestis.MeanField.RoothaanHall

/-!
# RS-09 / RS-08 · Linearization of the real-integral closed-shell TDHF field

Use MF-03's complex closed-shell Fock contraction with real spatial
two-electron integrals in a fixed canonical orthonormal basis. At the
reference occupied projector the derivative of the electronic commutator
field along a Hermitian occupied–virtual tangent has real and imaginary
blocks given by the difference and sum of the two TDHF blocks. The sum
equals the real CPHF matrix of RS-08.

The proof uses the entrywise matrix product rule and expands the two
off-diagonal density blocks in the actual Fock contraction. The chosen
finite commutator field is the starting point.
-/

set_option autoImplicit false

open Matrix Coelestis.MeanField
open scoped Matrix

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- The canonical resonant block of the real-integral closed-shell linearization. -/
def closedShellTDHFBlockA (ε : o ⊕ v → ℝ) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    Matrix (v × o) (v × o) ℝ :=
  diagonal (fun ai => ε (Sum.inr ai.1) - ε (Sum.inl ai.2)) +
    Matrix.of fun ai bj => 2 * g (Sum.inr ai.1) (Sum.inl ai.2) (Sum.inr bj.1) (Sum.inl bj.2) -
      g (Sum.inr ai.1) (Sum.inr bj.1) (Sum.inl ai.2) (Sum.inl bj.2)

/-- The complementary block coupling excitation and de-excitation amplitudes. -/
def closedShellTDHFBlockB (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    Matrix (v × o) (v × o) ℝ :=
  Matrix.of fun ai bj => 2 * g (Sum.inr ai.1) (Sum.inl ai.2) (Sum.inr bj.1) (Sum.inl bj.2) -
    g (Sum.inr ai.1) (Sum.inl bj.2) (Sum.inl ai.2) (Sum.inr bj.1)

/-- Hermitian occupied–virtual density tangent with virtual–occupied block x + i y. -/
def closedShellTDHFTangent (x y : v × o → ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℂ :=
  fromBlocks 0 (Matrix.of fun i a => star (Complex.mk (x (a, i)) (y (a, i))))
    (Matrix.of fun a i => Complex.mk (x (a, i)) (y (a, i))) 0

/-- Electronic closed-shell TDHF commutator field in the MF-03 density convention. -/
noncomputable def closedShellTDHFField (h : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (D : Matrix (o ⊕ v) (o ⊕ v) ℂ) :
    Matrix (o ⊕ v) (o ⊕ v) ℂ :=
  let F := closedShellFock h (fun p q r s => (g p q r s : ℂ)) D
  (-Complex.I) • (F * D - D * F)

/-- The sum of the two closed-shell linearization blocks is the canonical CPHF matrix. -/
theorem closedShellTDHF_block_sum_eq_cphf (ε : o ⊕ v → ℝ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    closedShellTDHFBlockA ε g + closedShellTDHFBlockB g = cphfMatrix ε g := by
  ext ai bj
  simp only [closedShellTDHFBlockA, closedShellTDHFBlockB, cphfMatrix, Matrix.add_apply, Matrix.of_apply]
  ring

private lemma closedShellTDHF_eri_vo
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (hERI : IsRealERI g)
    (x y : v × o → ℝ) (a : v) (i : o) :
    closedShellTwoElectron (fun p q r s => (g p q r s : ℂ))
      (closedShellTDHFTangent x y) (Sum.inr a) (Sum.inl i) =
    ∑ b, ∑ j, Complex.mk
      (x (b, j) * (4 * g (Sum.inr a) (Sum.inl i) (Sum.inr b) (Sum.inl j) -
        g (Sum.inr a) (Sum.inr b) (Sum.inl i) (Sum.inl j) -
        g (Sum.inr a) (Sum.inl j) (Sum.inl i) (Sum.inr b)))
      (y (b, j) * (g (Sum.inr a) (Sum.inl j) (Sum.inl i) (Sum.inr b) -
        g (Sum.inr a) (Sum.inr b) (Sum.inl i) (Sum.inl j))) := by
  simp only [closedShellTwoElectron, closedShellTDHFTangent, Matrix.of_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset o)) (t := (Finset.univ : Finset v))]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hERI.swap34 (Sum.inr a) (Sum.inl i) (Sum.inl j) (Sum.inr b),
    hERI.swap34 (Sum.inr a) (Sum.inr b) (Sum.inl j) (Sum.inl i),
    hERI.swap34 (Sum.inr a) (Sum.inl j) (Sum.inr b) (Sum.inl i)]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat] <;> ring

private lemma closedShellTDHF_commutator_coeff
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (hERI : IsRealERI g)
    (ε : o ⊕ v → ℝ) (x y : v × o → ℝ) (a : v) (i : o) :
    closedShellTwoElectron (fun p q r s => (g p q r s : ℂ))
        (closedShellTDHFTangent x y) (Sum.inr a) (Sum.inl i) +
      (↑(ε (Sum.inr a) - ε (Sum.inl i)) : ℂ) * Complex.mk (x (a, i)) (y (a, i)) =
      Complex.mk (((closedShellTDHFBlockA ε g + closedShellTDHFBlockB g) *ᵥ x) (a, i))
        (((closedShellTDHFBlockA ε g - closedShellTDHFBlockB g) *ᵥ y) (a, i)) := by
  let c (b : v) (j : o) := g (Sum.inr a) (Sum.inl i) (Sum.inr b) (Sum.inl j)
  let k (b : v) (j : o) := g (Sum.inr a) (Sum.inr b) (Sum.inl i) (Sum.inl j)
  let l (b : v) (j : o) := g (Sum.inr a) (Sum.inl j) (Sum.inl i) (Sum.inr b)
  have hG : closedShellTwoElectron (fun p q r s => (g p q r s : ℂ))
      (closedShellTDHFTangent x y) (Sum.inr a) (Sum.inl i) =
      ∑ b, ∑ j, Complex.mk (x (b, j) * (4 * c b j - k b j - l b j))
        (y (b, j) * (l b j - k b j)) := closedShellTDHF_eri_vo g hERI x y a i
  have hPlus : ((closedShellTDHFBlockA ε g + closedShellTDHFBlockB g) *ᵥ x) (a, i) =
      (ε (Sum.inr a) - ε (Sum.inl i)) * x (a, i) +
        (∑ b, ∑ j, (2 * c b j - k b j) * x (b, j)) +
        ∑ b, ∑ j, (2 * c b j - l b j) * x (b, j) := by
    simp only [closedShellTDHFBlockA, closedShellTDHFBlockB, Matrix.add_mulVec,
      Pi.add_apply, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, c, k, l]
  have hMinus : ((closedShellTDHFBlockA ε g - closedShellTDHFBlockB g) *ᵥ y) (a, i) =
      (ε (Sum.inr a) - ε (Sum.inl i)) * y (a, i) +
        (∑ b, ∑ j, (2 * c b j - k b j) * y (b, j)) -
        ∑ b, ∑ j, (2 * c b j - l b j) * y (b, j) := by
    simp only [closedShellTDHFBlockA, closedShellTDHFBlockB, Matrix.add_mulVec, Matrix.sub_mulVec,
      Pi.add_apply, Pi.sub_apply, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, c, k, l]
  have hRealSum : (∑ b, ∑ j, x (b, j) * (4 * c b j - k b j - l b j)) =
      (∑ b, ∑ j, (2 * c b j - k b j) * x (b, j)) +
      ∑ b, ∑ j, (2 * c b j - l b j) * x (b, j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hImagSum : (∑ b, ∑ j, y (b, j) * (l b j - k b j)) =
      (∑ b, ∑ j, (2 * c b j - k b j) * y (b, j)) -
      ∑ b, ∑ j, (2 * c b j - l b j) * y (b, j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hG, hPlus, hMinus]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_sum, mul_zero, sub_zero]
    rw [hRealSum]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.im_sum, zero_mul, add_zero]
    rw [hImagSum]
    ring

private lemma tdhf_matrix_mul_hasDerivAt {a b c : Type*} [Fintype b]
    {A : ℝ → Matrix a b ℂ} {B : ℝ → Matrix b c ℂ} {dA : Matrix a b ℂ} {dB : Matrix b c ℂ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (dA i j) 0)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (dB i j) 0) (i : a) (j : c) :
    HasDerivAt (fun t => (A t * B t) i j) ((dA * B 0 + A 0 * dB) i j) 0 := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      (hA i k).fun_mul (hB k j))

private lemma tdhf_ref_mul_vo (Z : Matrix (o ⊕ v) (o ⊕ v) ℂ) (a : v) (i : o) :
    ((fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ) * Z) (Sum.inr a) (Sum.inl i) = 0 := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma tdhf_mul_ref_vo (Z : Matrix (o ⊕ v) (o ⊕ v) ℂ) (a : v) (i : o) :
    (Z * (fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)) (Sum.inr a) (Sum.inl i) =
      Z (Sum.inr a) (Sum.inl i) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- The derivative of the actual commutator field in an occupied–virtual
direction gives the difference block in its real part and the negative
sum block in its imaginary part. -/
theorem closedShellTDHF_derivative_vo
    (h : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ)
    (D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ) (x y : v × o → ℝ) (hERI : IsRealERI g)
    (hD0 : D 0 = fromBlocks (1 : Matrix o o ℂ) 0 0 0)
    (hCanon : closedShellFock h (fun p q r s => (g p q r s : ℂ)) (D 0) =
      diagonal (fun p => (ε p : ℂ)))
    (hD : ∀ p q, HasDerivAt (fun t => D t p q) (closedShellTDHFTangent x y p q) 0) :
    ∀ a i, HasDerivAt (fun t => closedShellTDHFField h g (D t) (Sum.inr a) (Sum.inl i))
      (Complex.mk (((closedShellTDHFBlockA ε g - closedShellTDHFBlockB g) *ᵥ y) (a, i))
        (-((closedShellTDHFBlockA ε g + closedShellTDHFBlockB g) *ᵥ x) (a, i))) 0 := by
  intro a i
  let gC : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℂ := fun p q r s => (g p q r s : ℂ)
  let δ := closedShellTDHFTangent x y
  let F (t : ℝ) := closedShellFock h gC (D t)
  let dF := closedShellTwoElectron gC δ
  have hF (p q : o ⊕ v) : HasDerivAt (fun t => F t p q) (dF p q) 0 := by
    have hG := HasDerivAt.fun_sum (u := Finset.univ) fun r (_ : r ∈ Finset.univ) =>
      HasDerivAt.fun_sum (u := Finset.univ) fun s (_ : s ∈ Finset.univ) =>
        (hD r s).mul_const (2 * gC p q s r - gC p r s q)
    exact hG.const_add (h p q)
  have hComm := (tdhf_matrix_mul_hasDerivAt hF hD (Sum.inr a) (Sum.inl i)).fun_sub
    (tdhf_matrix_mul_hasDerivAt hD hF (Sum.inr a) (Sum.inl i))
  have hField := hComm.const_mul (-Complex.I)
  refine hField.congr_deriv ?_
  have hF0 : F 0 = diagonal (fun p => (ε p : ℂ)) := hCanon
  change (-Complex.I) * ((dF * D 0 + F 0 * δ) (Sum.inr a) (Sum.inl i) -
    (δ * F 0 + D 0 * dF) (Sum.inr a) (Sum.inl i)) = _
  rw [hF0, hD0]
  simp only [Matrix.add_apply, tdhf_ref_mul_vo, tdhf_mul_ref_vo, Matrix.diagonal_mul,
    Matrix.mul_diagonal, add_zero]
  have hEntry : δ (Sum.inr a) (Sum.inl i) = Complex.mk (x (a, i)) (y (a, i)) := rfl
  rw [hEntry]
  have hCoeff := closedShellTDHF_commutator_coeff g hERI ε x y a i
  change dF (Sum.inr a) (Sum.inl i) + _ = _ at hCoeff
  rw [show dF (Sum.inr a) (Sum.inl i) + (ε (Sum.inr a) : ℂ) * Complex.mk (x (a, i)) (y (a, i)) -
      Complex.mk (x (a, i)) (y (a, i)) * (ε (Sum.inl i) : ℂ) =
    dF (Sum.inr a) (Sum.inl i) +
      (↑(ε (Sum.inr a) - ε (Sum.inl i)) : ℂ) * Complex.mk (x (a, i)) (y (a, i)) by
        rw [Complex.ofReal_sub]; ring,
    hCoeff]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im]


end Coelestis.Response
