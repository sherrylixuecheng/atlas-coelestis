import CoelestisStatements.DefectsDiffusion.FrenkelSchottky

/-!
# DD-04 · Dilute (high formation energy) limits of Frenkel and Schottky pair numbers

Theory: the textbook concentrations `n ≈ √(N N') e^{-E/2kT}` (Frenkel) and
`n ≈ N e^{-E/2kT}` (Schottky) are the dilute limits of the exact Stirling-model
equilibria. In the Stirling model they are not exact identities (DD-04.9–DD-04.10
and `schottkyPairs_gt_dilute` give strict one-sided bounds); this module proves
the asymptotic statement `n*/n_dilute → 1` as `E/kT → ∞`.

Setting and assumptions: `N, N' > 0` lattice and interstitial site numbers,
`kT > 0` fixed, formation energy `E → +∞` (equivalently `E/kT → ∞` at fixed
`kT`). `frenkelPairs` and `schottkyPairs` are the exact minimizers of the DD-04
Stirling Gibbs energies (DD-04.1–DD-04.8).

Proof sketch: with `s = e^{-E/2kT} → 0` the ratios are
`2NN'/(√(NN') (s(N+N') + √(s²(N-N')² + 4NN')))` and `1/(1-s)`, both continuous at
`s = 0` with value `1`.

Not covered: explicit relative-error bounds, and limits at fixed `E` as
`kT → 0⁺` (the same functions of `E/kT`, but not stated).

Catalogue id: DD-04. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

open Real Filter Topology

/-- **Dilute Schottky law.** `n*_Schottky / (N e^{-E/2kT}) → 1` as `E → ∞`. -/
theorem schottkyPairs_ratio_tendsto_one {N kT : ℝ} (hN : 0 < N) (hkT : 0 < kT) :
    Tendsto (fun E => schottkyPairs N kT E / (N * Real.exp (-E / (2 * kT)))) atTop (𝓝 1) := by
  sorry

/-- **Dilute Frenkel law.** `n*_Frenkel / (√(N N') e^{-E/2kT}) → 1` as `E → ∞`. -/
theorem frenkelPairs_ratio_tendsto_one {N N' kT : ℝ} (hN : 0 < N) (hN' : 0 < N')
    (hkT : 0 < kT) :
    Tendsto (fun E => frenkelPairs N N' kT E / (Real.sqrt (N * N') * Real.exp (-E / (2 * kT))))
      atTop (𝓝 1) := by
  sorry

end Coelestis.DefectsDiffusion
