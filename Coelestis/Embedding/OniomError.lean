import FQChem.Multiscale.ChoosingLayers.ClassicalEnvironments
import Mathlib.Tactic

/-!
# EM-13 · Error control for subtractive ONIOM

The low-level full-system and model-system calculations need only agree in their
errors relative to the high level. The discrepancy of those errors gives a
pointwise energy bound and, with independent discrepancy bounds at two geometries,
a bound for the relative energy. The bounds are conditional on the supplied
transferability estimates, with both full and model energies on consistent scales.
-/
namespace Coelestis.Embedding

open FQChem.Multiscale

/-- The pointwise ONIOM error is the full-minus-model low-level error. -/
theorem oniom_error_identity (fullHigh fullLow modelHigh modelLow : ℝ → ℝ) (x : ℝ) :
    layered fullLow modelHigh modelLow x - fullHigh x =
      (fullLow x - fullHigh x) - (modelLow x - modelHigh x) := by
  unfold layered
  ring

/-- Transferability of the low-level error at two geometries controls the error
in their computed energy difference, even if the individual errors are large. -/
theorem oniom_relative_error_bound (fullHigh fullLow modelHigh modelLow : ℝ → ℝ)
    (x y εx εy : ℝ)
    (hx : |(fullLow x - fullHigh x) - (modelLow x - modelHigh x)| ≤ εx)
    (hy : |(fullLow y - fullHigh y) - (modelLow y - modelHigh y)| ≤ εy) :
    |(layered fullLow modelHigh modelLow y - layered fullLow modelHigh modelLow x) -
      (fullHigh y - fullHigh x)| ≤ εx + εy := by
  have hRewrite :
      (layered fullLow modelHigh modelLow y - layered fullLow modelHigh modelLow x) -
        (fullHigh y - fullHigh x) =
      (layered fullLow modelHigh modelLow y - fullHigh y) -
        (layered fullLow modelHigh modelLow x - fullHigh x) := by ring
  rw [hRewrite, oniom_error_identity, oniom_error_identity]
  exact (abs_sub _ _).trans (by linarith)

/-- **EM-13.3.** Two-layer subtractive ONIOM reproduces the high-level energy of the real
system at `x` exactly when the low-level errors of the real system and of the model agree
there. -/
theorem layered_eq_fullHigh_iff (fullHigh fullLow modelHigh modelLow : ℝ → ℝ) (x : ℝ) :
    layered fullLow modelHigh modelLow x = fullHigh x ↔
      fullLow x - fullHigh x = modelLow x - modelHigh x := by
  rw [← sub_eq_zero, oniom_error_identity, sub_eq_zero]

/-- **EM-13.4.** Subtractive additivity is not automatic: for some energy surfaces the
two-layer ONIOM energy differs from the high-level energy of the real system at every
geometry. -/
theorem exists_layered_ne_fullHigh :
    ∃ fullHigh fullLow modelHigh modelLow : ℝ → ℝ,
      ∀ x, layered fullLow modelHigh modelLow x ≠ fullHigh x := by
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun x => ?_⟩
  norm_num [layered]

/-- Subtractive ONIOM energy with `n + 1` levels. `E i j` is the energy at level `i`
(`0` lowest, `n` highest) of system `j` (`0` the real system, `n` the smallest model):
`E 0 0 + ∑_{i<n} (E (i+1) (i+1) - E i (i+1))`. For `n = 2` this is
`E_low(R) + E_med(IM) + E_high(SM) - E_low(IM) - E_med(SM)`. -/
def oniomEnergy (n : ℕ) (E : ℕ → ℕ → ℝ) : ℝ :=
  E 0 0 + ∑ i ∈ Finset.range n, (E (i + 1) (i + 1) - E i (i + 1))

/-- **EM-13.5.** One correction layer recovers the two-layer subtractive energy. -/
theorem oniomEnergy_one (fullLow modelHigh modelLow : ℝ → ℝ) (x : ℝ) (E : ℕ → ℕ → ℝ)
    (hReal : E 0 0 = fullLow x) (hHigh : E 1 1 = modelHigh x) (hLow : E 0 1 = modelLow x) :
    oniomEnergy 1 E = layered fullLow modelHigh modelLow x := by
  simp only [oniomEnergy, Finset.sum_range_one, layered]
  rw [hReal, hHigh, hLow]
  ring

/-- **EM-13.6.** The multilayer ONIOM error relative to the highest level on the real system
is the sum over layers of the failure of each level correction to transfer from the model
of that layer to the real system. -/
theorem oniomEnergy_error (n : ℕ) (E : ℕ → ℕ → ℝ) :
    oniomEnergy n E - E n 0 =
      ∑ i ∈ Finset.range n,
        ((E (i + 1) (i + 1) - E i (i + 1)) - (E (i + 1) 0 - E i 0)) := by
  have hTel := Finset.sum_range_sub (fun i => E i 0) n
  simp only [oniomEnergy, Finset.sum_sub_distrib] at hTel ⊢
  linarith

/-- **EM-13.7.** Gradient of the multilayer ONIOM energy when the coordinates of model `j`
(link atoms included) are a differentiable function `q j` of the real-system coordinates:
each level correction contributes its gradient pulled back through the Jacobian `J j`. -/
theorem hasFDerivAt_oniomEnergy {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : ℕ → Type*} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    (n : ℕ) (E : ℕ → (j : ℕ) → Y j → ℝ) (q : (j : ℕ) → X → Y j) (x : X)
    (dE : ℕ → (j : ℕ) → (Y j →L[ℝ] ℝ)) (J : (j : ℕ) → (X →L[ℝ] Y j))
    (hModel : ∀ j ≤ n, HasFDerivAt (q j) (J j) x)
    (hReal : HasFDerivAt (E 0 0) (dE 0 0) (q 0 x))
    (hUpper : ∀ i < n, HasFDerivAt (E (i + 1) (i + 1)) (dE (i + 1) (i + 1)) (q (i + 1) x))
    (hLower : ∀ i < n, HasFDerivAt (E i (i + 1)) (dE i (i + 1)) (q (i + 1) x)) :
    HasFDerivAt (fun z => oniomEnergy n fun i j => E i j (q j z))
      ((dE 0 0).comp (J 0) +
        ∑ i ∈ Finset.range n, (dE (i + 1) (i + 1) - dE i (i + 1)).comp (J (i + 1))) x := by
  have hFirst := hReal.comp x (hModel 0 (Nat.zero_le n))
  have hSum : HasFDerivAt
      (fun z => ∑ i ∈ Finset.range n,
        (E (i + 1) (i + 1) (q (i + 1) z) - E i (i + 1) (q (i + 1) z)))
      (∑ i ∈ Finset.range n, (dE (i + 1) (i + 1) - dE i (i + 1)).comp (J (i + 1))) x := by
    apply HasFDerivAt.fun_sum
    intro i hi
    have hLt := Finset.mem_range.mp hi
    have hq := hModel (i + 1) hLt
    have hTerm := ((hUpper i hLt).comp x hq).sub ((hLower i hLt).comp x hq)
    rw [ContinuousLinearMap.sub_comp]
    exact hTerm
  exact hFirst.add hSum

end Coelestis.Embedding
