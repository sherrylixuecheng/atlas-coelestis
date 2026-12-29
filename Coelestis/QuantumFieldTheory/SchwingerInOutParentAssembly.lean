import Coelestis.QuantumFieldTheory.SchwingerLorentzianCutoffUniversalityAssembly
import Coelestis.QuantumFieldTheory.SchwingerEuclideanHeatTrace

/-!
# QF-25 · Constant-field spinor imaginary one-loop action

The in–out imaginary density is obtained by exhausting the Fourier
projections of the periodic Dirac mixed-boundary operator at fixed
box volume, followed by the box limit. Exact prepared Dirac initial
data, the unitary spin blocks and an explicit regulator path suffice.
The independently derived Dirac-square heat-log density has the
vacuum and charge terms subtracted before continuation. Its full
clockwise electric boundary and the box construction give the same
Schwinger series for positive mass and field strength.

The statement concerns twice the imaginary density in the external
homogeneous field. Catalogue parent QF-25.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter Matrix MeasureTheory
open scoped BigOperators Topology

namespace Coelestis.QuantumFieldTheory

/-- Explicit periodic-box and pulse schedule. The transverse side
length is `2π(n+1)`, as in the Fourier projection assembly. -/
def schwingerInOutBoxLength (n : ℕ) : ℝ := 4 * ((n : ℝ) + 1) ^ 4

/-- The positive-mass Schwinger series for twice the imaginary
spinor one-loop Lagrangian in a prescribed electric field. -/
noncomputable def schwingerInOutDecaySeries (b m : ℝ) : ℝ :=
  b ^ 2 / (4 * Real.pi ^ 3) * ∑' n : ℕ,
    Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2

/-- The specified in–out periodic regulator yields the Schwinger
series after the entire Fourier lattice has been exhausted in
each sufficiently large box. The vacuum and charge subtracted
spectral heat-log has the same imaginary electric boundary. -/
theorem schwinger_constant_field_in_out_imaginary (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    let L := schwingerInOutBoxLength
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    let A := schwingerInOutDecaySeries b m
    (∃ (U : ℕ → (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
      (u v uVac vVac : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ),
      (∀ n j k, (U n j k)ᴴ * U n j k = 1 ∧ U n j k * (U n j k)ᴴ = 1 ∧ ∀ q : ℝ,
        (U n j k)ᴴ * schwingerDiracFourHamiltonian m
          (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2 q * U n j k =
          schwingerDiracSpinDirectSum q (M n j)) ∧
      (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
        (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0 ∧
        IsSchwingerDiracMode 0 (p n k) (M n j) (uVac n j k) (vVac n j k) ∧
        (∀ t, Complex.normSq (uVac n j k t) + Complex.normSq (vVac n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (uVac n j k 0) (vVac n j k 0) = 0) ∧
      (∀ᶠ n in atTop,
        Tendsto (fun S => -Real.log (Complex.normSq (schwingerProjectedSwitchedDet
          b m (L n) (L n) n S (U n) (u n) (v n) (uVac n) (vVac n))) /
          (L n * L n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2)) atTop
          (𝓝 (schwingerFullBoxImaginaryDensity b m (L n) (L n) n
            (U n) (u n) (v n) (uVac n) (vVac n)))) ∧
      Tendsto (fun n => schwingerFullBoxImaginaryDensity b m (L n) (L n) n
        (U n) (u n) (v n) (uVac n) (vVac n)) atTop (𝓝 A)) ∧
    (∀ K cutoff : ℝ, 0 < K → 0 < cutoff →
      Tendsto (fun k : ℝ => ∫ s in Set.Ioi cutoff,
        -(Real.exp (-s * m ^ 2) / (2 * s)) *
          (schwingerEuclideanHeatDensity K k s - schwingerEuclideanHeatDensity k k s -
            K ^ 2 / (12 * Real.pi ^ 2))) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ s in Set.Ioi cutoff, (schwingerMagneticProperTimeKernel (K : ℂ) m (s : ℂ)).re))) ∧
    (∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun s : ℝ => schwingerMagneticProperTimeKernel
        ((ε : ℂ) - (b : ℂ) * I) m (s : ℂ)) (Set.Ioi 0)) ∧
    Tendsto (fun ε : ℝ => 2 * (∫ s in Set.Ioi (0 : ℝ),
      schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * I) m (s : ℂ)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 A) := by
  classical
  let L := schwingerInOutBoxLength
  let r (n : ℕ) := (n : ℝ) + 1
  let cells (n : ℕ) :=
    let K := ((n : ℤ) + 1) ^ 2
    (Finset.Icc (-K) K).product (Finset.Icc (-K) K)
  let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
    (schwingerTransverseCellPoint n j).2 ^ 2)
  let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hr₁ (n : ℕ) : 1 ≤ r n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hL (n : ℕ) : 0 < L n := by dsimp only [L, schwingerInOutBoxLength]; positivity
  have hLdef (n : ℕ) : L n = 4 * (r n) ^ 4 := rfl
  have hWidth (n : ℕ) : 2 * r n ≤ L n := by
    rw [hLdef]
    have hPow : 1 ≤ (r n) ^ 3 := one_le_pow₀ (hr₁ n)
    have hRle : r n ≤ r n * (r n) ^ 3 := by
      simpa using mul_le_mul_of_nonneg_left hPow (hr n).le
    nlinarith only [hRle, (hr n).le]
  have hGrowr : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hPow (j : ℕ) (hj : j ≠ 0) :
      Tendsto (fun n => (r n) ^ j) atTop atTop :=
    (tendsto_pow_atTop hj).comp hGrowr
  have hGrowL : Tendsto L atTop atTop :=
    ((hPow 4 (by decide)).const_mul_atTop (by norm_num : 0 < (4 : ℝ))).congr
      (fun n => (hLdef n).symm)
  have hRelative : Tendsto (fun n => r n / L n) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (hPow 3 (by decide))).const_mul (1 / 4 : ℝ)
    simp only [mul_zero, Function.comp_apply] at h
    refine h.congr fun n => ?_
    rw [hLdef]
    field_simp [(hr n).ne'] <;> ring
  have hThin : Tendsto (fun n => (b * r n) ^ 2 / L n) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (hPow 2 (by decide))).const_mul (b ^ 2 / 4)
    simp only [mul_zero, Function.comp_apply] at h
    refine h.congr fun n => ?_
    rw [hLdef]
    field_simp [(hr n).ne'] <;> ring
  have hVolume : Tendsto (fun n => L n * L n) atTop atTop := hGrowL.atTop_mul_atTop₀ hGrowL
  have hCover := schwinger_expanding_square_exhausts cells (fun _ => Finset.Subset.refl _)
  have hSpin (n : ℕ) (j : ℤ × ℤ) (_k : ℤ) :=
    schwinger_dirac_two_equivalent_spin_blocks m
      (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2
  choose U hU using hSpin
  have hFamily (n : ℕ) (j : ℤ × ℤ) (k : ℤ) :=
    schwinger_prepared_dirac_parameter_family 0 (p n k) (M n j)
      (by dsimp only [M]; positivity)
  choose u v hMode hNorm hInit hPrep using hFamily
  have hPhysical (n : ℕ) (j : ℤ × ℤ) (k : ℤ) (z : ℝ) :
      IsSchwingerDiracMode z (p n k) (M n j) (u n j k z) (v n j k z) ∧
      (∀ t, Complex.normSq (u n j k z t) + Complex.normSq (v n j k z t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k z 0) (v n j k z 0) = 0 :=
    ⟨by simpa only [zero_add] using hMode n j k z, hNorm n j k z, hPrep n j k z⟩
  have hSeries : schwingerCausalProperTimeDecay b m 0 = schwingerInOutDecaySeries b m :=
    (schwinger_causal_proper_time_decay b m 0 hb).2
  have hCausal := schwinger_clockwise_full_decay b m hb hm
  have hBoundary := hCausal.limUnder_eq
  obtain ⟨hInner, hOuter⟩ := schwinger_full_box_imaginary_density_limit b m hb hm
    L L r hL hr hWidth hGrowL hGrowL hGrowr hRelative hThin hVolume cells U
    (fun n j k => (hU n j k).1)
    (fun n j k => u n j k b) (fun n j k => v n j k b)
    (fun n j k => u n j k 0) (fun n j k => v n j k 0)
    hCover (fun n j k => hPhysical n j k b) (fun n j k => hPhysical n j k 0)
  rw [hBoundary, hSeries] at hOuter
  rw [hSeries] at hCausal
  refine ⟨⟨U, (fun n j k => u n j k b), (fun n j k => v n j k b),
    (fun n j k => u n j k 0), (fun n j k => v n j k 0), hU, ?_, hInner, hOuter⟩, ?_, ?_, ?_⟩
  · exact fun n j k => ⟨(hPhysical n j k b).1, (hPhysical n j k b).2.1,
      (hPhysical n j k b).2.2, hPhysical n j k 0⟩
  · exact fun K cutoff hK hCutoff => schwinger_euclidean_relative_heat_log_limit K m cutoff hK hm hCutoff
  · exact fun ε hε => schwinger_clockwise_full_real_integrable b m ε hm hε
  · exact hCausal

end Coelestis.QuantumFieldTheory
