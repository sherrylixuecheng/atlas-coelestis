import Physlib.Relativity.MinkowskiMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Massless collinear parton tensor (PP-40, part of PP-24)

Use the Minkowski metric of signature (+,−,−,−). In the leading massless
collinear model the reference momentum P is null, the incoming parton
momentum is ξP, and the outgoing momentum ξP + q is also null. For spacelike
transfer q and positive P·q, the outgoing shell fixes ξ to the Bjorken
variable x = −q²/(2P·q).

Start with the reduced spin-1/2 vector-current trace numerator. Its metric
term and two momentum products are rewritten in the transverse DIS basis.
With a supplied charge-weighted density ρ(x) and reduced weight
ρ(x)/(2xP·q), the coefficients are ρ(x)/2 and xρ(x).

The trace identity and the normalization from the parton convolution are
inputs. This calculation does not include finite target mass, scalar partons,
or QCD scaling violations.
-/

namespace Coelestis.ParticlePhysics

open scoped minkowskiMatrix

/-- Minkowski contraction on four-momentum components. -/
noncomputable def disDot (a b : Fin 1 ⊕ Fin 3 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, η μ ν * a μ * b ν

/-- Reduced spin-averaged vector-current numerator, with momenta before and after scattering. -/
noncomputable def spinHalfPartonNumerator (k k' : Fin 1 ⊕ Fin 3 → ℝ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  fun μ ν => k μ * k' ν + k' μ * k ν - η μ ν * disDot k k'

/-- Unpolarized DIS tensor in the metric and reference-momentum structures transverse to q. -/
noncomputable def transverseDISTensor (P q : Fin 1 ⊕ Fin 3 → ℝ) (F₁ F₂ : ℝ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  fun μ ν =>
    F₁ * (-η μ ν + q μ * q ν / disDot q q) +
      F₂ / disDot P q *
        (P μ - disDot P q / disDot q q * q μ) *
        (P ν - disDot P q / disDot q q * q ν)

private theorem disDot_add_smul_add_smul
    (a b c d : Fin 1 ⊕ Fin 3 → ℝ) (r s : ℝ) :
    disDot (fun μ => r * a μ + b μ) (fun μ => s * c μ + d μ) =
      r * s * disDot a c + r * disDot a d + s * disDot b c + disDot b d := by
  simp only [disDot, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem disDot_comm (a b : Fin 1 ⊕ Fin 3 → ℝ) :
    disDot a b = disDot b a := by
  unfold disDot
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (η j i : ℝ) = η i j by
    rw [minkowskiMatrix.as_diagonal]
    by_cases h : i = j
    · subst j
      rfl
    · simp [h, Ne.symm h]]
  ring

/-- The outgoing null shell selects the Bjorken momentum fraction. -/
theorem parton_fraction_on_shell (P q : Fin 1 ⊕ Fin 3 → ℝ) (ξ : ℝ)
    (hP : disDot P P = 0) (hPq : 0 < disDot P q)
    (hOut : disDot (fun μ => ξ * P μ + q μ) (fun μ => ξ * P μ + q μ) = 0) :
    ξ = -disDot q q / (2 * disDot P q) := by
  rw [disDot_add_smul_add_smul, hP, disDot_comm q P] at hOut
  apply (eq_div_iff (by positivity)).2
  linear_combination hOut

/-- The reduced tensor has scaling coefficients satisfying the Callan–Gross relation. -/
theorem spin_half_parton_tensor_decomposition
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (ξ : ℝ) (ρ : ℝ → ℝ)
    (hP : disDot P P = 0) (hPq : 0 < disDot P q) (hq : disDot q q < 0)
    (hOut : disDot (fun μ => ξ * P μ + q μ) (fun μ => ξ * P μ + q μ) = 0) :
    let x := -disDot q q / (2 * disDot P q)
    (ρ ξ / (2 * ξ * disDot P q)) •
        spinHalfPartonNumerator (fun μ => ξ * P μ) (fun μ => ξ * P μ + q μ) =
      transverseDISTensor P q (ρ x / 2) (x * ρ x) ∧
    x * ρ x = 2 * x * (ρ x / 2) := by
  dsimp only
  have hξ := parton_fraction_on_shell P q ξ hP hPq hOut
  rw [← hξ]
  have hShell : disDot q q = -(2 * ξ * disDot P q) := by
    have h := (eq_div_iff (by positivity)).1 hξ
    linear_combination h
  have hξpos : 0 < ξ := hξ ▸ div_pos (neg_pos.mpr hq) (mul_pos (by norm_num) hPq)
  have hνne := ne_of_gt hPq
  have hξne := ne_of_gt hξpos
  have hTrace : disDot (fun μ => ξ * P μ) (fun μ => ξ * P μ + q μ) =
      ξ * disDot P q := by
    have h := disDot_add_smul_add_smul P (fun _ => 0) P q ξ ξ
    have hZero : disDot (fun _ => 0) P = 0 := by simp [disDot]
    have hZero' : disDot (fun _ => 0) q = 0 := by simp [disDot]
    simpa only [add_zero, hP, hZero, hZero', mul_zero, zero_add] using h
  constructor
  · ext μ ν
    change (ρ ξ / (2 * ξ * disDot P q)) *
        spinHalfPartonNumerator (fun μ => ξ * P μ) (fun μ => ξ * P μ + q μ) μ ν =
      transverseDISTensor P q (ρ ξ / 2) (ξ * ρ ξ) μ ν
    rw [spinHalfPartonNumerator, transverseDISTensor, hTrace, hShell]
    field_simp
    ring
  · ring

end Coelestis.ParticlePhysics
