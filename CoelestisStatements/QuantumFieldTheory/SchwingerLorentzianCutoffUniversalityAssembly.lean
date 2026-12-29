import CoelestisStatements.QuantumFieldTheory.SchwingerLorentzianFourierProjectionAssembly

/-!
# Shape independence of the projected Schwinger imaginary density

A finite longitudinal set fits inside the known crossing, switching,
and two-tail partition. The finite projected Dirac determinant has
nonnegative channel logarithms, so arbitrary finite masks between
a crossing-and-switching core and a rectangular enclosure inherit
the imaginary density of the two extremal cutoffs. The transverse
core only needs to cover each fixed bounded momentum region
eventually. The cutoffs may be non-nested and may mix longitudinal
and transverse momenta.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace Coelestis.QuantumFieldTheory

/-- One pair of tail lengths encloses every member of a prescribed
finite set of longitudinal indices. -/
theorem schwinger_longitudinal_bins_enclose_finite
    (b L T r : ℝ) (hb : 0 < b) (hL : 0 < L) (hr : 0 ≤ r) (hWidth : 2 * r ≤ T)
    (J : Finset ℤ) :
    ∃ N : ℕ, J ⊆ schwingerSwitchedLongitudinalBins b L T r N N := by
  sorry

/-- The negative logarithm of vacuum persistence for a finite Fourier mask equals
the sum of its nonnegative two-spin channel logarithms. -/
theorem schwinger_projected_switched_det_log_loss
    (b m L T : ℝ) (hb : 0 < b) (hm : 0 < m) (hT : 0 ≤ T)
    (n : ℕ) (S : Finset ((ℤ × ℤ) × ℤ))
    (U : (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
    (hU : ∀ j k, (U j k)ᴴ * U j k = 1)
    (u v uVac vVac : (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let M := fun j =>
      let x := schwingerTransverseCellPoint n j
      Real.sqrt (m ^ 2 + x.1 ^ 2 + x.2 ^ 2)
    let p := fun k : ℤ => (2 * Real.pi / L) * (k : ℝ)
    (∀ j k, IsSchwingerDiracMode b (p k) (M j) (u j k) (v j k) ∧
      (∀ t, Complex.normSq (u j k t) + Complex.normSq (v j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p k) (M j) (u j k 0) (v j k 0) = 0) →
    (∀ j k, IsSchwingerDiracMode 0 (p k) (M j) (uVac j k) (vVac j k) ∧
      (∀ t, Complex.normSq (uVac j k t) + Complex.normSq (vVac j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p k) (M j) (uVac j k 0) (vVac j k 0) = 0) →
    let loss := fun i : (ℤ × ℤ) × ℤ =>
      -Real.log (1 - schwingerPositiveEnergyWeight (p i.2 + b * T) (M i.1)
        (u i.1 i.2 T) (v i.1 i.2 T))
    (∀ i, 0 ≤ loss i) ∧
    -Real.log (Complex.normSq (schwingerProjectedSwitchedDet b m L T n S U u v uVac vVac)) =
      ∑ i ∈ S, (2 : ℝ) * loss i := by
  sorry

/-- The normalized imaginary determinant density has the same
limit for any finite shape containing the crossing-and-switching
core on an eventual transverse compact cover. A finite mask may
have arbitrary holes outside that core, and may retain different
longitudinal frequencies at different transverse points. -/
theorem schwinger_projected_cutoff_shape_universality
    (b m : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (S : ℕ → Finset ((ℤ × ℤ) × ℤ)) (cells : ℕ → Finset (ℤ × ℤ))
    (U : ℕ → (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
    (hU : ∀ n j k, (U n j k)ᴴ * U n j k = 1)
    (u v uVac vVac : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    (∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    (∀ᶠ n in atTop, (cells n).product (schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) 0 0)
      ⊆ S n) →
    (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
      (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) →
    (∀ n j k, IsSchwingerDiracMode 0 (p n k) (M n j) (uVac n j k) (vVac n j k) ∧
      (∀ t, Complex.normSq (uVac n j k t) + Complex.normSq (vVac n j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (uVac n j k 0) (vVac n j k 0) = 0) →
    Tendsto (fun n =>
      -Real.log (Complex.normSq (schwingerProjectedSwitchedDet b m (L n) (T n) n
        (S n) (U n) (u n) (v n) (uVac n) (vVac n))) /
        (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2)) atTop
      (𝓝 (limUnder (𝓝[>] (0 : ℝ)) (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m 0 ε).im))) := by
  sorry

/-- The normalized imaginary density of the full periodic box is
defined independently of the proper-time expression by the
directed limit over all finite Fourier projections of its Dirac
mixed-boundary determinant. -/
noncomputable def schwingerFullBoxImaginaryDensity (b m L T : ℝ) (n : ℕ)
    (U : (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
    (u v uVac vVac : (ℤ × ℤ) → ℤ → ℝ → ℂ) : ℝ :=
  limUnder (atTop : Filter (Finset ((ℤ × ℤ) × ℤ)))
    (fun S => -Real.log (Complex.normSq
      (schwingerProjectedSwitchedDet b m L T n S U u v uVac vVac)) /
      (L * T * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2))

/-- For sufficiently large boxes the complete Fourier-mode imaginary
action is a convergent directed limit. Its thermodynamic limit
coincides with the full clockwise proper-time imaginary density.
The finite Fourier cutoffs in the inner limit are independent of
the outer large-box path. -/
theorem schwinger_full_box_imaginary_density_limit
    (b m : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (cells : ℕ → Finset (ℤ × ℤ))
    (U : ℕ → (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
    (hU : ∀ n j k, (U n j k)ᴴ * U n j k = 1)
    (u v uVac vVac : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    (∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
      (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) →
    (∀ n j k, IsSchwingerDiracMode 0 (p n k) (M n j) (uVac n j k) (vVac n j k) ∧
      (∀ t, Complex.normSq (uVac n j k t) + Complex.normSq (vVac n j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (uVac n j k 0) (vVac n j k 0) = 0) →
    (∀ᶠ n in atTop,
      Tendsto (fun S => -Real.log (Complex.normSq (schwingerProjectedSwitchedDet
        b m (L n) (T n) n S (U n) (u n) (v n) (uVac n) (vVac n))) /
        (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2)) atTop
        (𝓝 (schwingerFullBoxImaginaryDensity b m (L n) (T n) n
          (U n) (u n) (v n) (uVac n) (vVac n)))) ∧
    Tendsto (fun n => schwingerFullBoxImaginaryDensity b m (L n) (T n) n
      (U n) (u n) (v n) (uVac n) (vVac n)) atTop
      (𝓝 (limUnder (𝓝[>] (0 : ℝ)) (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m 0 ε).im))) := by
  sorry

end Coelestis.QuantumFieldTheory
