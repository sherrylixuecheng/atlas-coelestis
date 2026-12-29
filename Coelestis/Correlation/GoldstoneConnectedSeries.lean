import Coelestis.Correlation.GoldstoneSpectralGap
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# CR-07 · Convergence of the finite fermionic Goldstone series

For a finite fermionic occupation space, assume a unique free ground configuration with
gap Δ and an interaction whose matrix row sums are bounded by v. On any disk of positive
radius r with r v ≤ Δ / 8, the rescaled connected thermal Wick series converges for all
sufficiently large inverse temperatures. Its sum tends uniformly on that disk to the sum
of the series of coefficientwise limits. For a Hermitian interaction and real coupling,
the limiting sum is the actual shift of the ground energy.

The proof uses the spectral-gap logarithm, Weierstrass convergence of the derivatives,
the thermal linked-cluster identity and Taylor's theorem on a complex disk. It identifies
the zero-temperature coefficients by thermal limits.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open SecondQuantization SecondQuantization.Common SecondQuantization.Fermionic
open Filter Topology
open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The connected thermal series and its coefficientwise zero-temperature limit
both sum on a common disk, and the thermal sums converge uniformly to the limiting sum. -/
theorem goldstone_gap_connected_series {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (g : Label → ℂ) {c₀ : Occupation Mode} {Δ v r : ℝ}
    (hΔ : 0 < Δ)
    (hgap : ∀ c, c ≠ c₀ → fermionEnergy ε c₀ + Δ ≤ fermionEnergy ε c)
    (hV : ∀ m, ∑ n, ‖matrixCoeff
      (fieldInteractionOn Finset.univ create annihilate legs g) m n‖ ≤ v)
    (hr : 0 < r) (hrv : r * v ≤ Δ / 8) :
    let V := fieldInteractionOn Finset.univ create annihilate legs g
    let A := fun (β : ℝ) (n : ℕ) =>
      (-(β : ℂ)⁻¹) * ((n + 1).factorial : ℂ)⁻¹ *
        ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
          (Finset.univ : Finset (Fin (n + 1))) // d.IsConnected},
          wickDiagramAmplitude legs ε β g d.1
    ∃ (a : ℕ → ℂ) (G : ℂ → ℂ) (L : ℝ → ℂ → ℂ),
      (∀ n, Tendsto (fun β : ℝ => A β n) atTop (𝓝 (a n))) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n => a n * z ^ (n + 1)) (G z)) ∧
      (∀ᶠ β : ℝ in atTop, ∀ z ∈ Metric.ball (0 : ℂ) r,
        Complex.exp (L β z) = normalizedAnalyticDysonPartitionFunction
          (fermionEnergy ε) β V z ∧
        HasSum (fun n => A β n * z ^ (n + 1)) (-(β : ℂ)⁻¹ * L β z)) ∧
      TendstoUniformlyOn (fun β z => ∑' n, A β n * z ^ (n + 1))
        G atTop (Metric.ball 0 r) ∧
      ∀ _hHerm : ∀ m n, matrixCoeff V m n = star (matrixCoeff V n m),
        ∀ lam : ℝ, (lam : ℂ) ∈ Metric.ball (0 : ℂ) r → ∀ E E₀ : ℝ,
          IsGroundEnergy (continuousInteractingHamiltonian (fermionEnergy ε) V lam) E →
          IsGroundEnergy (continuousInteractingHamiltonian (fermionEnergy ε) V 0) E₀ →
          G lam = ((E - E₀ : ℝ) : ℂ) := by
  dsimp only
  let V := fieldInteractionOn Finset.univ create annihilate legs g
  obtain ⟨G, hG, hG0, hGround, L, hL, hUniform⟩ :=
    goldstone_gap_branch_tendsto (fermionEnergy ε) V hΔ hgap hV hr hrv
  let F := fun (β : ℝ) (z : ℂ) => -(β : ℂ)⁻¹ * L β z
  have hFDiff : ∀ᶠ β : ℝ in atTop, DifferentiableOn ℂ (F β) (Metric.ball 0 r) := by
    filter_upwards [hL] with β hβ
    exact (differentiableOn_const _).mul hβ.1
  have hDeriv (n : ℕ) :
      TendstoLocallyUniformlyOn (fun β => iteratedDeriv n (F β)) (iteratedDeriv n G)
          atTop (Metric.ball 0 r) ∧
        ∀ᶠ β : ℝ in atTop, DifferentiableOn ℂ (iteratedDeriv n (F β)) (Metric.ball 0 r) := by
    induction n with
    | zero =>
      simpa only [iteratedDeriv_zero] using And.intro hUniform.tendstoLocallyUniformlyOn hFDiff
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · simpa only [iteratedDeriv_succ, Function.comp_def] using
          ih.1.deriv ih.2 Metric.isOpen_ball
      · filter_upwards [ih.2] with β hβ
        rw [iteratedDeriv_succ]
        exact hβ.deriv Metric.isOpen_ball
  have hCoeff (β : ℝ) (hβ : 0 ≤ β)
      (hlocal : L β =ᶠ[𝓝 0] analyticNormalizedLogPartitionFunction (fermionEnergy ε) β V)
      (n : ℕ) :
      ((n + 1).factorial : ℂ)⁻¹ * iteratedDeriv (n + 1) (F β) 0 =
        (-(β : ℂ)⁻¹) * ((n + 1).factorial : ℂ)⁻¹ *
          ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
            (Finset.univ : Finset (Fin (n + 1))) // d.IsConnected},
            wickDiagramAmplitude legs ε β g d.1 := by
    have hsmul : F β = (-(β : ℂ)⁻¹) • L β := by
      funext z
      simp [F, smul_eq_mul]
    rw [hsmul, iteratedDeriv_const_smul_field, smul_eq_mul, hlocal.iteratedDeriv_eq,
      iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
        heven legs ε hβ g (n + 1) (Nat.succ_ne_zero n)]
    ring
  have hTaylor (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
      (hf0 : f 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
      HasSum (fun n : ℕ => ((n + 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (n + 1) f 0 * z ^ (n + 1)) (f z) := by
    have hs := Complex.hasSum_taylorSeries_on_ball hf hz
    have hs' := (hasSum_nat_add_iff' 1).mpr hs
    simp only [Finset.sum_range_one, iteratedDeriv_zero, hf0, smul_zero, sub_zero] at hs'
    convert hs' using 1
    funext n
    simp only [smul_eq_mul]
    ring
  have hThermal : ∀ᶠ β : ℝ in atTop, ∀ z ∈ Metric.ball (0 : ℂ) r,
      Complex.exp (L β z) = normalizedAnalyticDysonPartitionFunction
        (fermionEnergy ε) β V z ∧
      HasSum (fun n : ℕ => (((-(β : ℂ)⁻¹) * ((n + 1).factorial : ℂ)⁻¹) *
          ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
            (Finset.univ : Finset (Fin (n + 1))) // d.IsConnected},
            wickDiagramAmplitude legs ε β g d.1) * z ^ (n + 1)) (F β z) := by
    filter_upwards [hL, hFDiff, eventually_ge_atTop (0 : ℝ)] with β hβ hFβ hβ0 z hz
    have hL0 : L β 0 = 0 := by
      simpa [analyticNormalizedLogPartitionFunction] using hβ.2.2.eq_of_nhds
    have hF0 : F β 0 = 0 := by simp [F, hL0]
    refine ⟨hβ.2.1 z hz, ?_⟩
    simpa only [hCoeff β hβ0 hβ.2.2] using hTaylor (F β) hFβ hF0 hz
  refine ⟨fun n => ((n + 1).factorial : ℂ)⁻¹ * iteratedDeriv (n + 1) G 0,
    G, L, ?_, fun z hz => hTaylor G hG hG0 hz, hThermal, ?_, hGround⟩
  · intro n
    have h := (hDeriv (n + 1)).1.tendsto_at (Metric.mem_ball_self hr)
    have hFact : Tendsto (fun _ : ℝ => ((n + 1).factorial : ℂ)⁻¹)
        atTop (𝓝 (((n + 1).factorial : ℂ)⁻¹)) := tendsto_const_nhds
    refine (hFact.mul h).congr' ?_
    filter_upwards [hL, eventually_ge_atTop (0 : ℝ)] with β hβ hβ0
    exact hCoeff β hβ0 hβ.2.2 n
  · apply hUniform.congr
    filter_upwards [hThermal] with β hβ z hz
    exact (hβ z hz).2.tsum_eq.symm

end

end Coelestis.Correlation
