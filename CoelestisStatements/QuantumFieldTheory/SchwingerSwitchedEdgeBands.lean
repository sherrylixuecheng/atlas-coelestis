import CoelestisStatements.QuantumFieldTheory.SchwingerDiracScattering

/-!
# Survival in the switching bands of a finite Schwinger pulse (QF-25)

For one normalized Dirac mode with linear kinetic momentum p(t) and
positive transverse mass M, write q for its instantaneous positive-energy
weight. The Dirac terms in q' cancel. Resolving the remaining Bloch-vector
component perpendicular to the Hamiltonian gives the factor √(q(1−q)).
The inequality is integrated in the angle arcsin(2q−1), regularized at
the endpoints. A mode prepared in the negative-energy state has a
quantitative no-pair floor whenever at least one switching endpoint is
on the stated bounded side of the crossing. Integer lattice counts then
bound the total logarithmic loss in the two fixed-width switching bands.

The finite constant pulse has the switch-on and switch-off convention of
Gavrilov and Gitman, Phys. Rev. D 53, 7162 (1996), Sec. III A,
arXiv:hep-th/9603152. The angle estimate here is a direct consequence
of the two-level Dirac equation.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- The instantaneous positive-energy weight changes at most at the
rotation rate of the energy basis times √(q(1−q)). -/
theorem schwinger_energy_weight_angular_deriv_bound_nonneg (b k M : ℝ) (hb : 0 ≤ b) (hM : 0 < M)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) (t : ℝ) :
    let q := fun x => schwingerPositiveEnergyWeight (k + b * x) M (u x) (v x)
    DifferentiableAt ℝ q t ∧ q t ∈ Set.Icc (0 : ℝ) 1 ∧
      |deriv q t| ≤ (b * M / ((k + b * t) ^ 2 + M ^ 2)) *
        Real.sqrt (q t * (1 - q t)) := by
  sorry

/-- The angular derivative estimate for a positive slope. -/
theorem schwinger_energy_weight_angular_deriv_bound (b k M : ℝ) (hb : 0 < b) (hM : 0 < M)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) (t : ℝ) :
    let q := fun x => schwingerPositiveEnergyWeight (k + b * x) M (u x) (v x)
    DifferentiableAt ℝ q t ∧ q t ∈ Set.Icc (0 : ℝ) 1 ∧
      |deriv q t| ≤ (b * M / ((k + b * t) ^ 2 + M ^ 2)) *
        Real.sqrt (q t * (1 - q t)) := by
  sorry

/-- The integrated angle of the occupation is bounded by the change
of the energy-frame angle, including initial or final pure states. -/
theorem schwinger_energy_weight_angle_bound_nonneg (b k M s t : ℝ)
    (hb : 0 ≤ b) (hM : 0 < M) (hst : s ≤ t)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) :
    let q := fun x => schwingerPositiveEnergyWeight (k + b * x) M (u x) (v x)
    Real.arcsin (2 * q t - 1) - Real.arcsin (2 * q s - 1) ≤
      Real.arctan ((k + b * t) / M) - Real.arctan ((k + b * s) / M) := by
  sorry

/-- The integrated angle estimate for a positive slope. -/
theorem schwinger_energy_weight_angle_bound (b k M s t : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) :
    let q := fun x => schwingerPositiveEnergyWeight (k + b * x) M (u x) (v x)
    Real.arcsin (2 * q t - 1) - Real.arcsin (2 * q s - 1) ≤
      Real.arctan ((k + b * t) / M) - Real.arctan ((k + b * s) / M) := by
  sorry

/-- One bounded endpoint suffices for a positive no-pair floor and
a finite logarithmic loss after negative-energy preparation. -/
theorem schwinger_switch_edge_log_loss_bound (b k M s t P : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hst : s ≤ t) (hP : 0 ≤ P)
    (hEdge : -P ≤ k + b * s ∨ k + b * t ≤ P)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1)
    (hPrepare : schwingerPositiveEnergyWeight (k + b * s) M (u s) (v s) = 0) :
    let q := schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t)
    let δ := (1 - Real.sin (Real.arctan (P / M))) / 2
    0 < δ ∧ δ ≤ 1 - q ∧ 0 ≤ -Real.log (1 - q) ∧ -Real.log (1 - q) ≤ -Real.log δ := by
  sorry

/-- Periodic longitudinal box modes whose kinetic momentum at one
of the switches is in the closed band of radius P about zero. -/
noncomputable def schwingerSwitchEdgeBins (b L T P : ℝ) : Finset ℤ :=
  let Δ := 2 * Real.pi / L
  Finset.Icc ⌈(-P) / Δ⌉ ⌊P / Δ⌋ ∪
    Finset.Icc ⌈(-P - b * T) / Δ⌉ ⌊(P - b * T) / Δ⌋

/-- The fixed-width switching bands together have at most their total
momentum length divided by the lattice spacing plus two modes. -/
theorem schwinger_switch_edge_count (b L T P : ℝ) (hL : 0 < L) (hP : 0 ≤ P) :
    ((schwingerSwitchEdgeBins b L T P).card : ℝ) ≤ 2 * (P * L / Real.pi + 1) := by
  sorry

/-- The two fixed-width switching bands have bounded total physical
logarithmic loss per unit longitudinal length and pulse duration. -/
theorem schwinger_switch_edge_box_log_loss_bound (b M L T P : ℝ)
    (hb : 0 < b) (hM : 0 < M) (hL : 0 < L) (hT : 0 < T) (hP : 0 ≤ P)
    (u v : ℤ → ℝ → ℂ)
    (hMode : ∀ j ∈ schwingerSwitchEdgeBins b L T P,
      IsSchwingerDiracMode b ((2 * Real.pi / L) * (j : ℝ)) M (u j) (v j))
    (hNorm : ∀ j ∈ schwingerSwitchEdgeBins b L T P, ∀ x,
      Complex.normSq (u j x) + Complex.normSq (v j x) = 1)
    (hPrepare : ∀ j ∈ schwingerSwitchEdgeBins b L T P,
      schwingerPositiveEnergyWeight ((2 * Real.pi / L) * (j : ℝ)) M (u j 0) (v j 0) = 0) :
    let q := fun j : ℤ => schwingerPositiveEnergyWeight
      ((2 * Real.pi / L) * (j : ℝ) + b * T) M (u j T) (v j T)
    0 ≤ (∑ j ∈ schwingerSwitchEdgeBins b L T P, -Real.log (1 - q j)) / (L * T) ∧
    (∑ j ∈ schwingerSwitchEdgeBins b L T P, -Real.log (1 - q j)) / (L * T) ≤
      2 * (P * L / Real.pi + 1) * (3 + 2 * P / M) / (L * T) := by
  sorry

/-- The switched-band loss vanishes even when the momentum radius
grows, provided its square is negligible relative to pulse duration. -/
theorem schwinger_switch_edge_box_log_loss_tendsto (b M : ℝ) (hb : 0 < b) (hM : 0 < M)
    (L T P : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hT : ∀ n, 0 < T n) (hP : ∀ n, 0 ≤ P n)
    (hGrowL : Tendsto L atTop atTop) (hGrowP : Tendsto P atTop atTop)
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (hThin : Tendsto (fun n => P n ^ 2 / T n) atTop (𝓝 0))
    (u v : ℕ → ℤ → ℝ → ℂ)
    (hMode : ∀ n j, j ∈ schwingerSwitchEdgeBins b (L n) (T n) (P n) →
      IsSchwingerDiracMode b ((2 * Real.pi / L n) * (j : ℝ)) M (u n j) (v n j))
    (hNorm : ∀ n j, j ∈ schwingerSwitchEdgeBins b (L n) (T n) (P n) → ∀ x,
      Complex.normSq (u n j x) + Complex.normSq (v n j x) = 1)
    (hPrepare : ∀ n j, j ∈ schwingerSwitchEdgeBins b (L n) (T n) (P n) →
      schwingerPositiveEnergyWeight
        ((2 * Real.pi / L n) * (j : ℝ)) M (u n j 0) (v n j 0) = 0) :
    Tendsto (fun n => (∑ j ∈ schwingerSwitchEdgeBins b (L n) (T n) (P n),
      -Real.log (1 - schwingerPositiveEnergyWeight
        ((2 * Real.pi / L n) * (j : ℝ) + b * T n) M (u n j (T n)) (v n j (T n)))) /
      (L n * T n)) atTop (𝓝 0) := by
  sorry

end Coelestis.QuantumFieldTheory
