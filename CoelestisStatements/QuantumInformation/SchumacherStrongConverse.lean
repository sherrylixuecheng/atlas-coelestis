import Mathlib
import CoelestisStatements.QuantumInformation.SchumacherKrausConverse
import CoelestisStatements.QuantumInformation.IIDSpectralTypicality

/-!
# QI-29 · Strong converse for memoryless spectra and general Kraus codes

Use the support as the one-letter alphabet, with strictly positive weights.
The retained high-eigenvalue tail is a subset of the spectral atypical set.
Below entropy its complement contributes exponentially little, regardless
of the encoding/decoding Kraus families. Rates use natural logs.
-/

set_option autoImplicit false
open Set Filter Topology
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal
namespace Coelestis.QuantumInformation

/-- Product eigenvalue mass agrees with the product law on every finite set. -/
theorem schumacher_weight_sum {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : PMF ι) {n : ℕ} (s : Finset (Fin n → ι)) :
    (∑ x ∈ s, ∏ j, (p (x j)).toReal) =
      (Measure.pi (fun _ : Fin n => p.toMeasure)).real (s : Set (Fin n → ι)) := by
  sorry

/-- Any subset of atypical eigenwords inherits the variance bound. -/
theorem schumacher_bad_weight {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    {n : ℕ} (hn : 0 < n) (ε : ℝ) (he : 0 < ε) (s : Finset (Fin n → ι))
    (hs : ∀ x ∈ s, (n : ℝ) * ε ≤
      |-Real.log (∏ j, (p (x j)).toReal) - n * iidSpectralEntropy p|) :
    (∑ x ∈ s, ∏ j, (p (x j)).toReal) ≤
      variance (iidSpectralInfo p) p.toMeasure / ((n : ℝ) * ε^2) := by
  sorry

/-- A strict rate deficit forces fidelity to zero for every sequence of
finite trace-preserving Kraus encoders and decoders. -/
theorem schumacher_strong_converse {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal) (R : ℝ) (hr : R < iidSpectralEntropy p)
    {J A B : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (E : ∀ n, A n → Matrix (J n) (Fin n → ι) ℂ)
    (D : ∀ n, B n → Matrix (Fin n → ι) (J n) ℂ)
    (he : ∀ n, ∑ a, (E n a)ᴴ * E n a = 1)
    (hd : ∀ n, ∑ b, (D n b)ᴴ * D n b = 1)
    (hsize : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ Real.exp (n * R)) :
    Tendsto (fun n => ∑ a, ∑ b, ‖∑ x : Fin n → ι,
      ((∏ j, (p (x j)).toReal : ℝ) : ℂ) * (D n b * E n a) x x‖ ^ 2) atTop (𝓝 0) := by
  sorry

end Coelestis.QuantumInformation
