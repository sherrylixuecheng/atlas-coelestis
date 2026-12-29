import CoelestisStatements.Response.CoupledPerturbedHF
import CoelestisStatements.MeanField.RoothaanHall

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
  sorry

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
  sorry

end Coelestis.Response
