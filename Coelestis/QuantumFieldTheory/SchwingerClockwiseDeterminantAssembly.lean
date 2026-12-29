import Coelestis.QuantumFieldTheory.SchwingerClockwiseUltraviolet
import Coelestis.QuantumFieldTheory.SchwingerSwitchedJointAssembly

/-!
# Switched spinor determinant and the infinite clockwise proper-time limit

The jointly growing switched Dirac regulators give the same normalized
imaginary density as the infinite proper-time integral followed by its
clockwise electric boundary. The proper-time integral uses the kernel
identified from the Euclidean magnetic heat trace. The construction of an
independent Lorentzian continuum in–out operator determinant remains open.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The normalized imaginary parts of the actual prepared finite Dirac
determinants converge to the electric boundary of the infinite-cutoff
proper-time integral. -/
theorem schwinger_switched_joint_determinant_clockwise_limit (b m cutoff : ℝ) (hb : 0 < b) (hm : 0 < m)
    (hCutoff : 0 < cutoff) (hCutoffh : cutoff ≤ Real.pi / (2 * b))
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (cells : ℕ → Finset (ℤ × ℤ)) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    (∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    ∃ u v : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ,
      (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
        (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) ∧
      Tendsto (fun n =>
        2 * (schwingerSwitchedMeshAction b m (L n) (T n) (r n) (Npos n) (Nneg n)
          n (cells n) (u n) (v n)).im /
          (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2))
        atTop (𝓝 (limUnder (𝓝[>] (0 : ℝ))
          (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m cutoff ε).im))) := by
  have hAction := (schwinger_clockwise_infinite_decay b m cutoff hb hm hCutoff hCutoffh).limUnder_eq
  rw [hAction]
  exact schwinger_switched_joint_determinant_tendsto b m cutoff hb hm L T r hL hr hWidth
    hGrowL hGrowT hMargin hRelative hThin hVolume Npos Nneg cells

/-- The prepared finite determinants converge to the imaginary
boundary of the renormalized proper-time integral over the entire
positive real axis. -/
theorem schwinger_switched_joint_determinant_full_clockwise_limit (b m : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (cells : ℕ → Finset (ℤ × ℤ)) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    (∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    ∃ u v : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ,
      (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
        (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) ∧
      Tendsto (fun n =>
        2 * (schwingerSwitchedMeshAction b m (L n) (T n) (r n) (Npos n) (Nneg n)
          n (cells n) (u n) (v n)).im /
          (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2))
        atTop (𝓝 (limUnder (𝓝[>] (0 : ℝ))
          (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m 0 ε).im))) := by
  rw [(schwinger_clockwise_full_decay b m hb hm).limUnder_eq]
  exact schwinger_switched_joint_determinant_tendsto b m 0 hb hm L T r hL hr hWidth
    hGrowL hGrowT hMargin hRelative hThin hVolume Npos Nneg cells

end Coelestis.QuantumFieldTheory
