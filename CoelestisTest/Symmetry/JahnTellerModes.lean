import Coelestis.Symmetry.JahnTellerModes
import Mathlib.LinearAlgebra.Matrix.Notation

/-! SY-10.3–SY-10.4 witnesses and the SY-10 `hActive` counterexample.

A two-level block with the off-diagonal coupling `σx` and a one-dimensional mode on which
`-1 ∈ ℤˣ` acts by `-1` (no totally symmetric component) satisfies all hypotheses of the
mode-multiplet theorem. Removing the nonzero coupling leaves the symmetry average zero but
both levels rise as `t²`, so no branch falls below the original energy. -/

namespace CoelestisTest.Symmetry

open Matrix

set_option autoImplicit false

private def coupling : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private def reversal : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]⟩

private theorem coupling_hermitian : coupling.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coupling]

private theorem coupling_active : coupling ≠ 0 := by
  intro h
  have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [coupling] at hEntry

/-- Sign representation of `ℤˣ` on a one-dimensional mode. -/
private def signRep : ℤˣ →* Matrix (Fin 1) (Fin 1) ℝ where
  toFun u := ((u : ℤ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  map_one' := by simp
  map_mul' a b := by
    simp only [Units.val_mul, Int.cast_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, mul_comm]

private def electronic (u : ℤˣ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  if u = 1 then 1 else reversal

-- Known answer: the reflection reverses the coupling, `diag(1,-1) σx diag(1,-1) = -σx`.
private theorem reversal_conj :
    (reversal : Matrix (Fin 2) (Fin 2) ℂ) * coupling * star (reversal : Matrix (Fin 2) (Fin 2) ℂ) =
      -coupling := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reversal, coupling, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

private theorem invariant (u : ℤˣ) (q : Fin 1 → ℝ) :
    (electronic u : Matrix (Fin 2) (Fin 2) ℂ) * (∑ α, ((q α : ℝ) : ℂ) • (fun _ => coupling) α) *
        star (electronic u : Matrix (Fin 2) (Fin 2) ℂ) =
      ∑ α, (((signRep u *ᵥ q) α : ℝ) : ℂ) • (fun _ => coupling) α := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [electronic, signRep]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [electronic, hne, ↓reduceIte, Fin.sum_univ_one, Matrix.mul_smul, Matrix.smul_mul,
      reversal_conj, signRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    push_cast
    simp [neg_smul, smul_neg]

private theorem no_fixed (x : Fin 1 → ℝ) (hx : ∀ g, signRep g *ᵥ x = x) : x = 0 := by
  have h := congrFun (hx (-1)) 0
  simp [signRep, Matrix.mulVec, dotProduct] at h
  funext i
  fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]
  linarith

-- All hypotheses of SY-10.4 hold together for the two-level example with E₀ = 0, k = 1.
example := Coelestis.Symmetry.jahn_teller_mode_instability
  (by decide : 2 ≤ Fintype.card (Fin 2)) electronic signRep (fun _ => coupling)
  (fun _ => coupling_hermitian) invariant no_fixed 0 coupling_active 0 1 (by norm_num)

-- SY-10.3 gives the vanishing symmetry average of the coupling.
example : ∑ u : ℤˣ, (electronic u : Matrix (Fin 2) (Fin 2) ℂ) * coupling *
    star (electronic u : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  have h := Coelestis.Symmetry.jahn_teller_symmetry_average_eq_zero electronic signRep
    (fun _ => coupling) invariant no_fixed (fun _ => 1)
  simpa using h

/-! Counterexample to dropping `hActive` from SY-10.2: zero coupling, trivial group,
unit stiffness. The symmetry average is zero, yet for every `t > 0` every eigenvalue is
`t² > 0 = E₀`, so the conclusion of SY-10.2 fails. -/

example : ∑ _g : Unit, ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
    (0 : Matrix (Fin 2) (Fin 2) ℂ) * star ((1 : Matrix.unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  simp

example : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
    ∃ Elo : ℝ, Elo < 0 ∧ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ((((0 + 1 * t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (t : ℂ) • (0 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = (Elo : ℂ) • v) := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨Elo, hElo, v, hv, hEig⟩ := h (δ / 2) (by linarith) (by linarith)
  rw [smul_zero, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hEig
  have hEq := Complex.ofReal_injective (smul_left_injective ℂ hv hEig)
  nlinarith [sq_nonneg (δ / 2)]

end CoelestisTest.Symmetry
