import Coelestis.QuantumFieldTheory.WeinbergWittenHelicityCovariance
set_option autoImplicit false
open Complex Matrix
open scoped ComplexConjugate
namespace Coelestis.QuantumFieldTheory
/-- Human reference: Weinberg and Witten, Phys. Lett. B 96 (1980), 59,
https://doi.org/10.1016/0370-2693(80)90212-9.  This assembly is the explicit
back-to-back phase mismatch implication, under the displayed covariance input. -/
theorem weinberg_witten_parent_assembly {r : ℕ} (m : ℤ)
    (A : (Fin r → Fin 4) → ℂ)
    (hCov : ∀ θ a,
      (conj (axialRotationPhase m (-θ / 2)) * axialRotationPhase m (θ / 2)) * A a =
        (∏ j, axialRotationPhase (if a j = 2 then 1 else if a j = 3 then -1 else 0) θ) * A a)
    (a : Fin r → Fin 4) (hMismatch : m ≠ axialTensorWeight a) : A a = 0 :=
  weinberg_witten_vanish_of_bra_ket_covariance m A hCov a hMismatch
end Coelestis.QuantumFieldTheory
