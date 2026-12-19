import Mathlib

/-!
# Closed-shell spin-component scaling of MP2 (CR-19)

Finite real RHF spatial orbitals, with both spin labels for each occupied or virtual orbital.
The input is the spin-independent integral table `g i j a b = (ia|jb)` and a strictly
positive excitation denominator `d i j a b = εa + εb - εi - εj`. Denominators are taken
as input to the spin reduction, which does not require constructing orbitals or their integrals.

The ordered spin-orbital MP2 formula uses the square of the antisymmetrized integral and
a factor of one quarter. Summing the sixteen spin assignments gives the opposite-spin
direct and exchange squares and the same-spin exchange-difference square. In the opposite-spin
sum, exchanging the virtual labels identifies the direct and exchange contributions. Unit weights
give ordinary MP2. For a single occupied spatial orbital, Coulomb pair interchange makes
direct and exchange equal, so Grimme's weights give 6/5 times the ordinary MP2 correction.
The empirical fit and its accuracy are outside this scope.
-/

open scoped BigOperators
set_option autoImplicit false

namespace Coelestis.Correlation

/-- Antisymmetrized integral for fixed spatial indices, with the spin Kronecker factors. -/
noncomputable def mp2SpinIntegral (direct exchange : ℝ) (s t u v : Fin 2) : ℝ :=
  (if s = u ∧ t = v then direct else 0) - (if s = v ∧ t = u then exchange else 0)

variable {O V : Type*} [Fintype O] [Fintype V]

/-- Ordered spin-orbital energy, weighted according to the two occupied spin labels. -/
noncomputable def scsMP2SpinOrbitals (g d : O → O → V → V → ℝ) (cOS cSS : ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, ∑ s : Fin 2, ∑ t : Fin 2, ∑ u : Fin 2, ∑ v : Fin 2,
    -(if s = t then cSS else cOS) *
      (mp2SpinIntegral (g i j a b) (g i j b a) s t u v)^2 / (4 * d i j a b)

/-- Opposite-spin energy in spatial orbitals. -/
noncomputable def mp2OppositeSpin (g d : O → O → V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, -(g i j a b)^2 / d i j a b

/-- Same-spin energy in spatial orbitals, in the symmetrized squared-difference form. -/
noncomputable def mp2SameSpin (g d : O → O → V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, -(g i j a b - g i j b a)^2 / (2 * d i j a b)

/-- Spin summation reduces weighted MP2 to its spatial-orbital components.
The unweighted ordered formula is the specialization to `cOS = cSS = 1`. -/
theorem scsMP2_spin_sum (g d : O → O → V → V → ℝ)
    (hGap : ∀ i j a b, 0 < d i j a b)
    (hVirtualGap : ∀ i j a b, d i j a b = d i j b a) (cOS cSS : ℝ) :
    scsMP2SpinOrbitals g d cOS cSS =
      cOS * mp2OppositeSpin g d + cSS * mp2SameSpin g d := by
  classical
  have hSpin (i j : O) (a b : V) :
      (∑ s : Fin 2, ∑ t : Fin 2, ∑ u : Fin 2, ∑ v : Fin 2,
        -(if s = t then cSS else cOS) *
          (mp2SpinIntegral (g i j a b) (g i j b a) s t u v)^2 / (4 * d i j a b)) =
        cOS / 2 * (-(g i j a b)^2 / d i j a b + -(g i j b a)^2 / d i j a b) +
        cSS * (-(g i j a b - g i j b a)^2 / (2 * d i j a b)) := by
    have hDenom := ne_of_gt (hGap i j a b)
    norm_num [Fin.sum_univ_two, mp2SpinIntegral]
    field_simp [hDenom]
    ring
  have hExchange (i j : O) :
      (∑ a, ∑ b, -(g i j b a)^2 / d i j a b) =
        ∑ a, ∑ b, -(g i j a b)^2 / d i j a b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by
      rw [hVirtualGap i j b a]))
  unfold scsMP2SpinOrbitals mp2OppositeSpin mp2SameSpin
  simp only [hSpin, Finset.sum_add_distrib, ← Finset.mul_sum, hExchange]
  ring

/-- For a single occupied spatial orbital the same-spin contribution vanishes.
Grimme's 6/5 and 1/3 weights scale ordinary MP2 by 6/5 in this two-electron case. -/
theorem scsMP2_two_electrons [Subsingleton O] [Nonempty O] (g d : O → O → V → V → ℝ)
    (hGap : ∀ i j a b, 0 < d i j a b)
    (hVirtualGap : ∀ i j a b, d i j a b = d i j b a)
    (hPair : ∀ i j a b, g i j a b = g j i b a) :
    mp2SameSpin g d = 0 ∧
      scsMP2SpinOrbitals g d (6 / 5) (1 / 3) = (6 / 5) * scsMP2SpinOrbitals g d 1 1 := by
  have hSame : mp2SameSpin g d = 0 := by
    unfold mp2SameSpin
    have hExchange (i j : O) (a b : V) : g i j a b = g i j b a := by
      rw [hPair i j a b]
      rw [Subsingleton.elim j i]
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ =>
      Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))))
    rw [hExchange i j a b, sub_self]
    simp
  refine ⟨hSame, ?_⟩
  rw [scsMP2_spin_sum g d hGap hVirtualGap, scsMP2_spin_sum g d hGap hVirtualGap, hSame]
  simp

end Coelestis.Correlation
