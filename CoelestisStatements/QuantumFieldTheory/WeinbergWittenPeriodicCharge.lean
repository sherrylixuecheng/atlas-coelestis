import Mathlib.Analysis.Fourier.AddCircle

/-!
# QF-22 · Charge sum rule from spatial integration in a periodic box

For finite Fourier packets on the spatial circle, translation phases in
the local density eliminate all off-diagonal momentum matrix elements
under spatial integration. If the diagonal current is the charge-generator
eigenvalue in each participating mode, the spatially integrated charge of
a normalized packet is exactly that eigenvalue. This proves the
finite-volume extraction step. The infinite-volume and Lorentz-covariant
identification of the diagonal operator are separate.
-/

set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Coelestis.QuantumFieldTheory

variable {T : ℝ} [Fact (0 < T)]

/-- Orthonormal translation phases give the diagonal kernel exactly on the circle. -/
theorem periodic_charge_phase_integral (i j : ℤ) :
    (∫ x : AddCircle T, AddCircle.fourier j x * conj (AddCircle.fourier i x)
      ∂AddCircle.haarAddCircle) = if i = j then (1 : ℂ) else 0 := by
  rw [← ContinuousMap.inner_toLp AddCircle.haarAddCircle (AddCircle.fourier i) (AddCircle.fourier j)]
  exact (orthonormal_iff_ite.mp AddCircle.orthonormal_fourier) i j

/-- Integrating the Fourier-packet density retains precisely the diagonal weights. -/
theorem periodic_packet_charge_diagonal (s : Finset ℤ) (a : ℤ → ℂ) (J : ℤ → ℤ → ℂ) :
    (∫ x : AddCircle T, ∑ i ∈ s, ∑ j ∈ s,
      (conj (a i) * a j * J i j) * (AddCircle.fourier j x * conj (AddCircle.fourier i x))
      ∂AddCircle.haarAddCircle) = ∑ i ∈ s, conj (a i) * a i * J i i := by
  let f (i j : ℤ) (x : AddCircle T) :=
    (conj (a i) * a j * J i j) * (AddCircle.fourier j x * conj (AddCircle.fourier i x))
  have hCont (i j : ℤ) : Continuous (f i j) :=
    ((AddCircle.fourier j).continuous.mul
      (Complex.continuous_conj.comp (AddCircle.fourier i).continuous)).const_mul _
  have hInt (i j : ℤ) : Integrable (f i j) AddCircle.haarAddCircle :=
    (hCont i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, ∑ i ∈ s, ∑ j ∈ s, f i j x ∂AddCircle.haarAddCircle) = _
  rw [integral_finsetSum s (fun i _ => integrable_finsetSum s fun j _ => hInt i j)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum s (fun j _ => hInt i j)]
  calc
    _ = ∑ j ∈ s, if j = i then conj (a i) * a i * J i i else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      rw [integral_const_mul, periodic_charge_phase_integral]
      by_cases h : j = i
      · subst j
        simp
      · simp [h, Ne.symm h]
    _ = _ := by simp [hi]

/-- A fixed one-particle diagonal charge yields the normalized packet charge. -/
theorem periodic_normalized_packet_charge (s : Finset ℤ) (a : ℤ → ℂ) (J : ℤ → ℤ → ℂ)
    (q : ℂ) (hDiag : ∀ i ∈ s, J i i = q) (hNorm : (∑ i ∈ s, conj (a i) * a i) = 1) :
    (∫ x : AddCircle T, ∑ i ∈ s, ∑ j ∈ s,
      (conj (a i) * a j * J i j) * (AddCircle.fourier j x * conj (AddCircle.fourier i x))
      ∂AddCircle.haarAddCircle) = q := by
  rw [periodic_packet_charge_diagonal]
  calc
    _ = ∑ i ∈ s, conj (a i) * a i * q := Finset.sum_congr rfl (fun i hi => by rw [hDiag i hi])
    _ = q := by rw [← Finset.sum_mul, hNorm, one_mul]

end Coelestis.QuantumFieldTheory
