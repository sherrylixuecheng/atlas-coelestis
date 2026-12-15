import Coelestis.Response.Polarizability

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
  have hdiag : ((C g g).re : ℂ) = C g g := by
    have h := hC.apply g g
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im h
      simp at him
      simp
      linarith
  rw [ramseyShielding, Complex.ofReal_add, hdiag, Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [Complex.ofReal_ofNat]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g),
    ← Finset.sum_erase_add _ (fun n => B g n * firstResponse e A g n) (Finset.mem_univ g)]
  simp only [firstResponse, ite_true, mul_zero, add_zero]
  rw [add_assoc, add_right_inj, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [ite_eq_right (Finset.ne_of_mem_erase hn)]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, Complex.ofReal_div, ← mul_div_assoc]
  congr 1
  have hconj : (starRingEnd ℂ) (A g n * B n g) = B g n * A n g := by
    rw [map_mul]
    change star (A g n) * star (B n g) = B g n * A n g
    rw [hA.apply n g, hB.apply g n, mul_comm]
  rw [← hconj]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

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
  let S := (ramseyShielding e A B C g : ℂ)
  let coupling (i : ι) := C i g + (A *ᵥ firstResponse e B g) i + (B *ᵥ firstResponse e A g) i
  let lower (i : ι) := A g g * firstResponse e B g i + B g g * firstResponse e A g i
  have hcoeff : coupling g = S := by
    simpa [coupling, S, mulVec, dotProduct] using
      ramsey_mixedEnergy_coefficient e A B C g hGround hA hB hC
  refine ⟨S, ?_, ?_⟩
  · refine ⟨fun i => if i = g then 0 else (lower i - coupling i) / ((e i - e g : ℝ) : ℂ),
      by simp, ?_⟩
    intro i
    by_cases hi : i = g
    · subst i
      simpa [lower, coupling, firstResponse] using hcoeff
    · have hgap : ((e i - e g : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (sub_ne_zero.mpr (ne_of_gt (hGround i hi)))
      simp only [ite_eq_right hi, zero_add]
      have hcancel : ((e i - e g : ℝ) : ℂ) *
          ((lower i - coupling i) / ((e i - e g : ℝ) : ℂ)) = lower i - coupling i := by
        field_simp
      rw [hcancel]
      simp only [lower, coupling]
      ring
  · rintro σ ⟨z, _, hz⟩
    have hg := hz g
    simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, ite_true,
      firstResponse, mul_zero, add_zero] at hg
    exact hg.symm.trans hcoeff

end Coelestis.Response
