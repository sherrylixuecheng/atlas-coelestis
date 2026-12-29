import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedEdgeBands
import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedTransverseAssembly
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Large transverse gaps in a switched Dirac mode

For the constant sweep between the preparation and measurement times,
write `q` for the positive-band occupation and `Y` for twice the imaginary
off-diagonal spin coherence. The Dirac equation gives
`q' = -g Y'` with `g = b M /(4 E³)`. Comparing the corrected occupation
`q + g Y` on either side of the kinetic-momentum zero bounds the maximum
occupation, including intervals that contain that zero. The estimate
is uniform in pulse duration and longitudinal momentum. It improves
for modes that stay away from the crossing.

The switched constant-field setting is that of Gavrilov and Gitman,
Phys. Rev. D 53, 7162 (1996), Sec. III A, arXiv:hep-th/9603152.
The bound concerns the actual normalized two-component Dirac solution
with exact negative-band preparation. Its inverse fourth power in the
transverse mass is integrable in two transverse dimensions. The
longitudinal sum then has a uniform integrable majorant on the
transverse cells. Compact simultaneous convergence is separate.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory
open Filter Set
open scoped BigOperators Topology

namespace Coelestis.QuantumFieldTheory

/-- A lower bound `d` on the absolute kinetic momentum sharpens the
large-gap occupation bound uniformly in the length of the pulse. -/
theorem schwinger_switched_gap_occupation_bound (b k M s t d : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t) (hd : 0 ≤ d)
    (hDistance : ∀ x ∈ Set.Icc s t, d ≤ |k + b * x|)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1)
    (hPrepare : schwingerPositiveEnergyWeight (k + b * s) M (u s) (v s) = 0) :
    schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t) ≤
      b ^ 2 * M ^ 2 / (d ^ 2 + M ^ 2) ^ 3 := by
  sorry

/-- In the large-gap regime the same integrable envelope, multiplied
by two, bounds the no-pair logarithm. -/
theorem schwinger_switched_gap_log_bound (b k M s t d : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t) (hd : 0 ≤ d)
    (hDistance : ∀ x ∈ Set.Icc s t, d ≤ |k + b * x|)
    (hLarge : b ^ 2 * M ^ 2 / (d ^ 2 + M ^ 2) ^ 3 ≤ 1 / 2)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1)
    (hPrepare : schwingerPositiveEnergyWeight (k + b * s) M (u s) (v s) = 0) :
    let q := schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t)
    0 ≤ -Real.log (1 - q) ∧
      -Real.log (1 - q) ≤ 2 * (b ^ 2 * M ^ 2 / (d ^ 2 + M ^ 2) ^ 3) := by
  sorry

/-- The physical periodic longitudinal sum at fixed transverse mass has
a cutoff-independent bound. The crossing block costs order `M⁻⁴`,
and both noncrossing tails together cost order `M⁻³ / T`. -/
theorem schwinger_switched_longitudinal_gap_majorant (b M L T : ℝ) (bins : Finset ℤ)
    (hb : 0 < b) (hM : 0 < M) (hL : 0 < L) (hT : 0 < T)
    (hLarge : b ^ 2 / M ^ 4 ≤ 1 / 2) (u v : ℤ → ℝ → ℂ)
    (hMode : ∀ j ∈ bins, IsSchwingerDiracMode b ((2 * Real.pi / L) * (j : ℝ)) M (u j) (v j))
    (hNorm : ∀ j ∈ bins, ∀ x, Complex.normSq (u j x) + Complex.normSq (v j x) = 1)
    (hPrepare : ∀ j ∈ bins,
      schwingerPositiveEnergyWeight ((2 * Real.pi / L) * (j : ℝ)) M (u j 0) (v j 0) = 0) :
    let q := fun j : ℤ => schwingerPositiveEnergyWeight
      ((2 * Real.pi / L) * (j : ℝ) + b * T) M (u j T) (v j T)
    (∑ j ∈ bins, -Real.log (1 - q j)) / (L * T) ≤
      (2 * b ^ 2 / M ^ 4) * (b / (2 * Real.pi) + 1 / (L * T)) +
      (8 * b ^ 2 / M ^ 2) * (1 / (M ^ 2 * (L * T)) + 1 / (2 * Real.pi * M * T)) := by
  sorry

/-- A single integrable transverse majorant controls the physical
longitudinal sum on every sufficiently large-gap transverse cell.
The bound is uniform in the transverse resolution, longitudinal box,
pulse duration, and the choice of retained longitudinal momenta. -/
theorem schwinger_switched_transverse_cell_majorant (b m L T : ℝ) (n : ℕ)
    (hb : 0 < b) (hm : 0 < m) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    let C := 27 * b ^ 2 * (b / Real.pi + 10 + 4 / Real.pi)
    Integrable (fun x : ℝ × ℝ => C / (1 + ‖x‖) ^ 3) ∧
    ∀ (x : ℝ × ℝ) (bins : Finset ℤ) (u v : ℤ → ℝ → ℂ),
      let M := Real.sqrt (m ^ 2 + (schwingerGridPoint n x.1) ^ 2 +
        (schwingerGridPoint n x.2) ^ 2)
      let p := fun j : ℤ => (2 * Real.pi / L) * (j : ℝ)
      1 ≤ M → b ^ 2 / M ^ 4 ≤ 1 / 2 →
      (∀ j ∈ bins, IsSchwingerDiracMode b (p j) M (u j) (v j)) →
      (∀ j ∈ bins, ∀ t, Complex.normSq (u j t) + Complex.normSq (v j t) = 1) →
      (∀ j ∈ bins, schwingerPositiveEnergyWeight (p j) M (u j 0) (v j 0) = 0) →
      (∑ j ∈ bins, -Real.log (1 - schwingerPositiveEnergyWeight (p j + b * T) M (u j T) (v j T))) /
        (L * T) ≤ C / (1 + ‖x‖) ^ 3 := by
  sorry

/-- The normalized two-spin logarithmic loss is constant on a transverse
cell and zero when the transverse cutoff omits that cell. -/
noncomputable def schwingerSwitchedCellLoss (b m L T : ℝ) (n : ℕ) (cells : Finset (ℤ × ℤ))
    (bins : Finset ℤ) (u v : (ℤ × ℤ) → ℤ → ℝ → ℂ) (x : ℝ × ℝ) : ℝ :=
  let D := (n : ℝ) + 1
  let j := (⌊D * x.1⌋, ⌊D * x.2⌋)
  if j ∈ cells then
    let p := schwingerTransverseCellPoint n j
    let M := Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)
    (2 / (2 * Real.pi) ^ 2) *
      ((∑ k ∈ bins, -Real.log (1 - schwingerPositiveEnergyWeight
        ((2 * Real.pi / L) * (k : ℝ) + b * T) M (u j k T) (v j k T))) / (L * T))
  else 0

/-- The physical transverse-cell loss has uniformly small integrated
tails. The radius is independent of all finite mode cutoffs and the
mesh resolution and positive physical mass. The box length and pulse
duration are at least one in the chosen units. -/
theorem schwinger_switched_transverse_tail (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∃ R : ℕ, b + 2 ≤ (R : ℝ) ∧
      ∀ R' : ℕ, R ≤ R' →
      ∀ (m L T : ℝ) (n : ℕ) (cells : Finset (ℤ × ℤ)) (bins : Finset ℤ)
        (u v : (ℤ × ℤ) → ℤ → ℝ → ℂ),
        0 < m → 1 ≤ L → 1 ≤ T →
        (∀ j ∈ cells, ∀ k ∈ bins,
          let p := fun i : ℤ => (2 * Real.pi / L) * (i : ℝ)
          let M := Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
            (schwingerTransverseCellPoint n j).2 ^ 2)
          IsSchwingerDiracMode b (p k) M (u j k) (v j k) ∧
          (∀ t, Complex.normSq (u j k t) + Complex.normSq (v j k t) = 1) ∧
          schwingerPositiveEnergyWeight (p k) M (u j k 0) (v j k 0) = 0) →
        let S := {x : ℝ × ℝ | (R' : ℝ) ≤ ‖x‖}
        let loss := schwingerSwitchedCellLoss b m L T n cells bins u v
        IntegrableOn loss S ∧ (∫ x in S, loss x) < ε := by
  sorry

end Coelestis.QuantumFieldTheory
