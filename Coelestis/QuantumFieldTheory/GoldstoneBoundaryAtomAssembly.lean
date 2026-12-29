import Coelestis.QuantumFieldTheory.GoldstoneBoundarySum
import Coelestis.QuantumFieldTheory.GoldstoneWeakSpectralAtom

/-!
# A Goldstone energy atom from a vanishing local boundary budget (QF-11)

In each finite volume a centered charge and field act on a ground state of
energy zero. The local Hamiltonian terms commute with the charge in the
interior. A vanishing bound on the total boundary double commutator supplies
the vanishing first charge moment in the weak spectral atom theorem.
Together with a persistent charge-field pairing, bounded charge and field
weights, and convergence on the shrinking energy probes, it yields an atom
of weight at least `b² / K` for the supplied limiting energy measure.

Existence and dynamical identification of the weak spectral limit and the
interpretation as a relativistic one-particle pole remain separate.

Catalogue parent: QF-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped ComplexConjugate NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- Vanishing boundary charge budget replaces the first-moment premise of
the weak field-spectral atom theorem. -/
theorem goldstone_atom_of_boundary_budget
    {ι X : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, DecidableEq (X n)]
    (E : ∀ n, ι n → ℝ≥0) (o : ∀ n, ι n) (Q : ∀ n, Matrix (ι n) (ι n) ℂ)
    (a : ∀ n, ι n → ℂ) (sites boundary : ∀ n, Finset (X n))
    (H : ∀ n, X n → Matrix (ι n) (ι n) ℂ) (budget : ℕ → ℝ) {b K M : ℝ}
    (hb : 0 < b) (hK : 0 < K)
    (hGround : ∀ n, E n (o n) = 0) (hExcited : ∀ n i, i ≠ o n → 0 < E n i)
    (hHerm : ∀ n i, Q n (o n) i = conj (Q n i (o n)))
    (hChargeCenter : ∀ n, Q n (o n) (o n) = 0) (hFieldCenter : ∀ n, a n (o n) = 0)
    (hHamiltonian : ∀ n, (∑ x ∈ sites n, H n x) =
      Matrix.diagonal (fun i => ((E n i : ℝ) : ℂ)))
    (hInterior : ∀ n x, x ∈ sites n → x ∉ boundary n → H n x * Q n = Q n * H n x)
    (hLocalBound : ∀ n x, x ∈ sites n → x ∈ boundary n →
      (goldstoneDoubleComm (Q n) (H n x) (o n) (o n)).re ≤ budget n)
    (hBoundary : Tendsto (fun n => (((sites n).filter (· ∈ boundary n)).card : ℝ) * budget n)
      atTop (𝓝 0))
    (hPair : ∀ᶠ n in atTop, b ≤ ‖∑ i, Q n i (o n) * a n i‖)
    (hCharge : ∀ᶠ n in atTop, (∑ i, ‖Q n i (o n)‖ ^ 2) ≤ K)
    (hField : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hWeak : ∀ k : ℕ, Tendsto (fun n => ∑ i, goldstoneSoftCutoff k (E n i) * ‖a n i‖ ^ 2)
      atTop (𝓝 (∫ x, goldstoneSoftCutoff k x ∂μ))) :
    b ^ 2 / K ≤ μ.real {0} := by
  -- Centering makes the vacuum's energy label irrelevant to both sums.
  let excitation (n : ℕ) (i : ι n) : ℝ≥0 := if i = o n then 1 else E n i
  have hPositive (n : ℕ) (i : ι n) : 0 < excitation n i := by
    by_cases hi : i = o n
    · simp [excitation, hi]
    · simpa [excitation, hi] using hExcited n i hi
  have hChargeMomentEq (n : ℕ) :
      (∑ i, (excitation n i : ℝ) * ‖Q n i (o n)‖ ^ 2) =
        ∑ i, (E n i : ℝ) * ‖Q n i (o n)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = o n
    · simp [hi, hChargeCenter]
    · simp [excitation, hi]
  have hUpper : Tendsto
      (fun n => (((sites n).filter (· ∈ boundary n)).card : ℝ) * budget n / 2)
      atTop (𝓝 0) := by
    simpa only [zero_div] using hBoundary.div_const (2 : ℝ)
  have hMoment : Tendsto (fun n => ∑ i, (excitation n i : ℝ) * ‖Q n i (o n)‖ ^ 2)
      atTop (𝓝 0) := by
    have hNonnegative (n : ℕ) : 0 ≤ ∑ i, (excitation n i : ℝ) * ‖Q n i (o n)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (excitation n i).property (sq_nonneg _)
    refine squeeze_zero hNonnegative (fun n => ?_) hUpper
    calc
      _ = _ := hChargeMomentEq n
      _ ≤ _ := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        rw [mul_comm _ (2 : ℝ)]
        exact goldstone_boundary_charge_moment (fun i => (E n i : ℝ)) (o n)
          (by simp [hGround]) (Q n) (hHerm n) (sites n) (boundary n) (H n) (budget n)
          (hHamiltonian n) (hInterior n) (hLocalBound n)
  have hProbes (k : ℕ) : Tendsto
      (fun n => ∑ i, goldstoneSoftCutoff k (excitation n i) * ‖a n i‖ ^ 2)
      atTop (𝓝 (∫ x, goldstoneSoftCutoff k x ∂μ)) := by
    refine (hWeak k).congr fun n => ?_
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = o n
    · simp [hi, hFieldCenter]
    · simp [excitation, hi]
  exact goldstone_atom_of_weak_field_spectrum excitation (fun n i => Q n i (o n)) a
    hb hK hPositive hPair hCharge hField hMoment μ hProbes

end Coelestis.QuantumFieldTheory
