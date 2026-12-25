import Coelestis.QuantumFieldTheory.SchwingerGammaContraction
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# QF-03 · Loop-momentum terms of the one-loop vertex numerator under symmetric integration

After Feynman parameterization and the shift of the loop momentum `k`, the
one-loop QED vertex numerator is the gamma sandwich
`Σᵢ ηᵢ γᵢ (k̸ + A + m) G (k̸ + B + m) γᵢ`, with
`A = (1-x)P - yQ`, `B = (1-y)Q - xP`, `k̸ = Σᵢ ηᵢ kᵢ γᵢ` and `G = γ^μ`.
It is a polynomial of degree two in the loop components `kᵢ`.

The loop integration at fixed Feynman parameters is modelled as a real-linear
functional `E` on polynomials in the four loop components (the integral
against the symmetric loop weight). Its symmetric-integration moments are
explicit hypotheses: odd moments vanish and `E(kᵢ kⱼ) = δᵢⱼ ηᵢ s`. The
vertex-valued loop integral `J` is defined weakly: every linear functional
on the matrix-element space commutes with the integration.

We prove that the terms linear in `k` integrate to zero, and the quadratic
term integrates to `4 s G`. The quadratic moment `s` is regulator dependent
and is left free. The integrated numerator is
`E(1)` times the loop-independent contracted numerator plus a multiple of
`G`. With both external Dirac equations, the on-shell Gordon reduction of
QF-71 then shows that the loop-momentum terms do not enter the Pauli
coefficient: after symmetrizing the fermion parameters, the Pauli
coefficient is `-E(1) · 4m a(1-a)` with `a = x + y`.

Not covered: the radial value of `E(1)`, the Feynman-parameter integral,
Wick rotation and renormalization. The gamma contraction is
`schwinger_raw_gamma_contraction` (GPT-6.2 Sol); the Gordon reduction is
QF-71.
Catalogue id: QF-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

variable {R : Type*} [Ring R] [Algebra ℝ R]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Slashed loop momentum `k̸ = Σᵢ ηᵢ kᵢ γᵢ` in the gamma frame. -/
def schwingerLoopSlash (metric : Fin 4 → ℝ) (gamma : Fin 4 → R) (k : Fin 4 → ℝ) : R :=
  ∑ i, (metric i * k i) • gamma i

/-- Shifted one-loop vertex numerator at Feynman parameters `x`, `y` and loop
momentum `k`, before the overall vertex sign. -/
def schwingerLoopNumerator (metric : Fin 4 → ℝ) (gamma : Fin 4 → R) (P Q G : R)
    (m x y : ℝ) (k : Fin 4 → ℝ) : R :=
  qedGammaSandwich metric gamma
    ((schwingerLoopSlash metric gamma k + (((1 - x) • P - y • Q) + m • (1 : R))) * G *
      (schwingerLoopSlash metric gamma k + (((1 - y) • Q - x • P) + m • (1 : R))))

/-- `J` is the loop integral of the vector-valued polynomial integrand `F`
against the functional `E`: every linear functional `φ` satisfies
`φ J = E p` for each polynomial `p` that evaluates to `φ ∘ F`. -/
def IsSchwingerWeakLoopIntegral (E : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ)
    (F : (Fin 4 → ℝ) → V) (J : V) : Prop :=
  ∀ φ : Module.Dual ℝ V, ∀ p : MvPolynomial (Fin 4) ℝ,
    (∀ k, MvPolynomial.eval k p = φ (F k)) → φ J = E p

/-- The gamma sandwich as a real-linear map. -/
private def sandwichLinear (metric : Fin 4 → ℝ) (gamma : Fin 4 → R) : R →ₗ[ℝ] R where
  toFun := qedGammaSandwich metric gamma
  map_add' X Y := by
    simp only [qedGammaSandwich, mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [qedGammaSandwich, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [mul_comm]

/-- Symmetric integration of the loop numerator: the linear terms vanish and
the quadratic term contributes only `4 s G`. -/
theorem schwinger_loop_numerator_integral (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (f : R →ₗ[ℝ] V) (P Q G : R) (p q g : Fin 4 → ℝ) (u v m x y s : ℝ)
    (E : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (J : V)
    (hMetricSq : ∀ i, metric i * metric i = 1)
    (hUnit : qedGammaSandwich metric gamma 1 = (4 : ℝ) • (1 : R))
    (hP : ∀ i, gamma i * P + P * gamma i = (2 * p i) • (1 : R))
    (hQ : ∀ i, gamma i * Q + Q * gamma i = (2 * q i) • (1 : R))
    (hG : ∀ i, gamma i * G + G * gamma i = (2 * g i) • (1 : R))
    (hPc : ∑ i, (metric i * p i) • gamma i = P)
    (hQc : ∑ i, (metric i * q i) • gamma i = Q)
    (hGc : ∑ i, (metric i * g i) • gamma i = G)
    (hGP : G * P + P * G = (2 * u) • (1 : R))
    (hGQ : G * Q + Q * G = (2 * v) • (1 : R))
    (hOdd : ∀ i, E (MvPolynomial.X i) = 0)
    (hEven : ∀ i j, E (MvPolynomial.X i * MvPolynomial.X j) =
      if i = j then metric i * s else 0)
    (hJ : IsSchwingerWeakLoopIntegral E
      (fun k => f (schwingerLoopNumerator metric gamma P Q G m x y k)) J) :
    J = E 1 • f (schwingerContractedNumerator P Q G u v m x y) + (4 * s) • f G := by
  let S := sandwichLinear metric gamma
  have hS (X : R) : S X = qedGammaSandwich metric gamma X := rfl
  let A' : R := ((1 - x) • P - y • Q) + m • (1 : R)
  let B' : R := ((1 - y) • Q - x • P) + m • (1 : R)
  have hN0 : S (A' * G * B') = schwingerContractedNumerator P Q G u v m x y :=
    schwinger_raw_gamma_contraction metric gamma P Q G p q g u v m x y hUnit hP hQ hG
      hPc hQc hGc hGP hGQ
  -- The sandwich of a slashed vector is `-2` times the vector.
  have hSG : S G = (-2 : ℝ) • G := by
    have hS1 : ∑ i, metric i • (gamma i * gamma i) = (4 : ℝ) • (1 : R) := by
      simpa [qedGammaSandwich] using hUnit
    rw [hS]
    calc qedGammaSandwich metric gamma G
        = ∑ i, ((2 : ℝ) • ((metric i * g i) • gamma i) -
            G * (metric i • (gamma i * gamma i))) := by
          unfold qedGammaSandwich
          apply Finset.sum_congr rfl
          intro i _
          rw [eq_sub_of_add_eq (hG i)]
          simp only [sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_sub, smul_smul,
            mul_assoc]
          module
      _ = (2 : ℝ) • G - G * ((4 : ℝ) • (1 : R)) := by
          rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.mul_sum, hGc, hS1]
      _ = (-2 : ℝ) • G := by rw [mul_smul_comm, mul_one]; module
  have hSSG : ∑ i, metric i • S (gamma i * G * gamma i) = (4 : ℝ) • G := by
    calc ∑ i, metric i • S (gamma i * G * gamma i)
        = S (∑ i, metric i • (gamma i * G * gamma i)) := by
          rw [map_sum]; simp only [map_smul]
      _ = S (S G) := rfl
      _ = (4 : ℝ) • G := by
          rw [hSG, map_smul, hSG, smul_smul]; norm_num
  -- Expand the loop word into its constant, linear and quadratic parts.
  have hWord (k : Fin 4 → ℝ) :
      (schwingerLoopSlash metric gamma k + A') * G * (schwingerLoopSlash metric gamma k + B') =
        A' * G * B' +
          (∑ i, (metric i * k i) • (gamma i * G * B' + A' * G * gamma i)) +
          ∑ i, ∑ j, ((metric i * k i) * (metric j * k j)) • (gamma i * G * gamma j) := by
    set L := schwingerLoopSlash metric gamma k with hL
    have hLGB : L * G * B' = ∑ i, (metric i * k i) • (gamma i * G * B') := by
      simp only [hL, schwingerLoopSlash, Finset.sum_mul, smul_mul_assoc]
    have hAGL : A' * G * L = ∑ i, (metric i * k i) • (A' * G * gamma i) := by
      simp only [hL, schwingerLoopSlash, Finset.mul_sum, mul_smul_comm]
    have hLGL : L * G * L =
        ∑ i, ∑ j, ((metric i * k i) * (metric j * k j)) • (gamma i * G * gamma j) := by
      simp only [hL, schwingerLoopSlash, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm, smul_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (metric j * k j)]
    calc (L + A') * G * (L + B') = A' * G * B' + (L * G * B' + A' * G * L) + L * G * L := by
          noncomm_ring
      _ = _ := by
          rw [hLGB, hAGL, hLGL, ← Finset.sum_add_distrib]
          simp only [smul_add]
  have hZero : ∀ φ : Module.Dual ℝ V,
      φ (J - (E 1 • f (schwingerContractedNumerator P Q G u v m x y) + (4 * s) • f G)) = 0 := by
    intro φ
    let ψ : R →ₗ[ℝ] ℝ := (φ ∘ₗ f) ∘ₗ S
    have hψ (X : R) : ψ X = φ (f (S X)) := rfl
    let b : Fin 4 → ℝ := fun i => metric i * ψ (gamma i * G * B' + A' * G * gamma i)
    let c : Fin 4 → Fin 4 → ℝ := fun i j => metric i * metric j * ψ (gamma i * G * gamma j)
    let poly : MvPolynomial (Fin 4) ℝ :=
      ψ (A' * G * B') • (1 : MvPolynomial (Fin 4) ℝ) +
        ∑ i, b i • MvPolynomial.X i +
        ∑ i, ∑ j, c i j • (MvPolynomial.X i * MvPolynomial.X j)
    have hEval : ∀ k, MvPolynomial.eval k poly =
        φ (f (schwingerLoopNumerator metric gamma P Q G m x y k)) := by
      intro k
      have hNum : φ (f (schwingerLoopNumerator metric gamma P Q G m x y k)) =
          ψ ((schwingerLoopSlash metric gamma k + A') * G *
            (schwingerLoopSlash metric gamma k + B')) := rfl
      rw [hNum, hWord k]
      simp only [poly, map_add, map_sum, map_smul, smul_eq_mul, MvPolynomial.smul_eval,
        MvPolynomial.eval_X, map_mul, map_one, mul_one]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp only [b, map_add]
        ring
      · apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [c]
        ring
    have hInt := hJ φ poly hEval
    have hEpoly : E poly = ψ (A' * G * B') * E 1 + 4 * s * φ (f G) := by
      simp only [poly, map_add, map_sum, map_smul, smul_eq_mul, hOdd, mul_zero,
        Finset.sum_const_zero, add_zero, hEven, mul_ite, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      congr 1
      have hDiag : ∀ i, c i i * (metric i * s) = s * (metric i * ψ (gamma i * G * gamma i)) := by
        intro i
        simp only [c]
        linear_combination (s * metric i * ψ (gamma i * G * gamma i)) * hMetricSq i
      rw [Finset.sum_congr rfl (fun i _ => hDiag i), ← Finset.mul_sum]
      have hSum : ∑ i, metric i * ψ (gamma i * G * gamma i) = 4 * φ (f G) := by
        have h := congrArg (fun X => φ (f X)) hSSG
        simp only [map_sum, map_smul, smul_eq_mul] at h
        simpa [hψ] using h
      rw [hSum]
      ring
    rw [map_sub, hInt, hEpoly, ← hN0]
    simp only [map_add, map_smul, smul_eq_mul, hψ]
    ring
  have hJeq := (Module.forall_dual_apply_eq_zero_iff ℝ _).mp hZero
  exact sub_eq_zero.mp hJeq

/-- After symmetric loop integration and symmetrization of the fermion
parameters, the on-shell Pauli coefficient is `-E(1) · 4m a(1-a)` with
`a = x + y`. The loop-momentum terms change only the coefficient of `G`. -/
theorem schwinger_loop_pauli_coefficient (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (f : R →ₗ[ℝ] V) (P Q G : R) (p q g : Fin 4 → ℝ) (u v d m x y sxy syx : ℝ)
    (Exy Eyx : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (Jxy Jyx : V)
    (hMetricSq : ∀ i, metric i * metric i = 1)
    (hUnit : qedGammaSandwich metric gamma 1 = (4 : ℝ) • (1 : R))
    (hP : ∀ i, gamma i * P + P * gamma i = (2 * p i) • (1 : R))
    (hQ : ∀ i, gamma i * Q + Q * gamma i = (2 * q i) • (1 : R))
    (hG : ∀ i, gamma i * G + G * gamma i = (2 * g i) • (1 : R))
    (hPc : ∑ i, (metric i * p i) • gamma i = P)
    (hQc : ∑ i, (metric i * q i) • gamma i = Q)
    (hGc : ∑ i, (metric i * g i) • gamma i = G)
    (hGP : G * P + P * G = (2 * u) • (1 : R))
    (hGQ : G * Q + Q * G = (2 * v) • (1 : R))
    (hPQ : Q * P + P * Q = (2 * d) • (1 : R))
    (hOnP : ∀ X : R, f (P * X) = m • f X)
    (hOnQ : ∀ X : R, f (X * Q) = m • f X)
    (hOddXY : ∀ i, Exy (MvPolynomial.X i) = 0)
    (hEvenXY : ∀ i j, Exy (MvPolynomial.X i * MvPolynomial.X j) =
      if i = j then metric i * sxy else 0)
    (hOddYX : ∀ i, Eyx (MvPolynomial.X i) = 0)
    (hEvenYX : ∀ i j, Eyx (MvPolynomial.X i * MvPolynomial.X j) =
      if i = j then metric i * syx else 0)
    (hSameNorm : Eyx 1 = Exy 1)
    (hJxy : IsSchwingerWeakLoopIntegral Exy
      (fun k => f (schwingerLoopNumerator metric gamma P Q G m x y k)) Jxy)
    (hJyx : IsSchwingerWeakLoopIntegral Eyx
      (fun k => f (schwingerLoopNumerator metric gamma P Q G m y x k)) Jyx) :
    let a := x + y
    (1 / 2 : ℝ) • (Jxy + Jyx) =
      (Exy 1 * (4 * d * (1 - x) * (1 - y) - 2 * m ^ 2 * (a ^ 2 + 2 * x * y)) +
          2 * (sxy + syx)) • f G -
        (Exy 1 * (4 * m * a * (1 - a))) • f (schwingerPauliStructure P Q G) := by
  have hXY := schwinger_loop_numerator_integral metric gamma f P Q G p q g u v m x y sxy Exy Jxy
    hMetricSq hUnit hP hQ hG hPc hQc hGc hGP hGQ hOddXY hEvenXY hJxy
  have hYX := schwinger_loop_numerator_integral metric gamma f P Q G p q g u v m y x syx Eyx Jyx
    hMetricSq hUnit hP hQ hG hPc hQc hGc hGP hGQ hOddYX hEvenYX hJyx
  have hGordon := schwinger_symmetric_vertex_numerator f P Q G m u v d x y hOnP hOnQ hGP hGQ hPQ
  dsimp only at hGordon ⊢
  have hSplit : (1 / 2 : ℝ) • (Jxy + Jyx) =
      Exy 1 • ((1 / 2 : ℝ) • (f (schwingerContractedNumerator P Q G u v m x y) +
        f (schwingerContractedNumerator P Q G u v m y x))) + (2 * (sxy + syx)) • f G := by
    rw [hXY, hYX, hSameNorm]
    module
  rw [hSplit, hGordon]
  module

end Coelestis.QuantumFieldTheory
