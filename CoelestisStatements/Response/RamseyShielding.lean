import CoelestisStatements.Response.Polarizability

/-!
# RS-13 · Finite-dimensional Ramsey shielding

Fix one Cartesian component each of the applied field and nuclear magnetic moment.
In the unperturbed orthonormal eigenbasis, write the electronic Hamiltonian as
`diag(e) + x A + y B + x y C` through the mixed order of interest. The Hermitian
matrices `A`, `B` and `C` are the signed coefficient matrices in this convention.
The bare nuclear Zeeman energy is excluded. At a simple ground level `g`, the mixed
coefficient of the formal electronic energy is the diamagnetic expectation of `C`
plus the paramagnetic sum with denominators `e(g) − e(n)`. We reuse QM-06's
intermediate-normalized first-order response. The molecular magnetic operators and
differentiability of the exact energy are outside this coefficient calculation.

Catalogue id RS-13.
-/

namespace Coelestis.Response

open Matrix FQChem.StatePrep.PerturbationTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One real shielding component: the direct matrix element plus the two perturbation orders
combined by Hermiticity. -/
noncomputable def ramseyShielding (e : ι → ℝ) (A B C : Matrix ι ι ℂ) (g : ι) : ℝ :=
  (C g g).re + 2 * ∑ n ∈ Finset.univ.erase g, (A g n * B n g).re / (e g - e n)

/-- The projected mixed coefficient equation in intermediate normalization.
The ground-state components of the two first-order state corrections and the mixed correction
vanish. The surviving terms in the ground-state row are the direct mixed coupling and the
two first-order couplings to the opposite first-order response, so this equation determines
the formal mixed energy coefficient. -/
theorem ramsey_mixedEnergy_coefficient (e : ι → ℝ) (A B C : Matrix ι ι ℂ) (g : ι)
    (_hGround : IsSimpleGround e g) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) :
    C g g + (∑ n, A g n * firstResponse e B g n) +
      (∑ n, B g n * firstResponse e A g n) = (ramseyShielding e A B C g : ℂ) := by
  sorry

/-- The mixed state coefficient exists and the intermediate-normalized mixed equation
determines its energy coefficient uniquely. -/
theorem ramsey_mixedEnergy_exists_unique (e : ι → ℝ) (A B C : Matrix ι ι ℂ) (g : ι)
    (hGround : IsSimpleGround e g) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) :
    ∃! σ : ℂ, ∃ z : ι → ℂ, z g = 0 ∧ ∀ i,
      ((e i - e g : ℝ) : ℂ) * z i + C i g +
        (A *ᵥ firstResponse e B g) i + (B *ᵥ firstResponse e A g) i =
      (if i = g then σ else 0) + A g g * firstResponse e B g i +
        B g g * firstResponse e A g i := by
  sorry

end Coelestis.Response
