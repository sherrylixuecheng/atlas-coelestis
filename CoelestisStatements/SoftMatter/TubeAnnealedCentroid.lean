import CoelestisStatements.SoftMatter.TubeRangeErasure

/-!
# PS-11 · Bead centroid in a fixed-tube lattice with annealed end extension

The window contains `N` friction-carrying segments between `N+1` bead
coordinates. The occupied tube retains the bonds it overlaps after a
hop. At each advancing end, a newly exposed bond is independent of the
past and has the equilibrium Gaussian law. The biased rates are used
only to calibrate the unbiased clock. At zero force the sign of the hop
is independently fair. The bead centroid moves by the signed sum of all
occupied bonds and the fresh bond divided by the number of beads.

A hop changes a single end of the occupied tube and does not redraw the
whole tube on disengagement. The independent end-extension law also
applies on return to a previously vacated section. The lattice model
does not identify this annealed law with a quenched obstacle realization.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Coelestis.SoftMatter

/-- The bead coordinates after rigid curvilinear translation by one site.
The new end-to-end segment has oriented coordinate component `fresh`. -/
def tubeHopBeads (right : Bool) (fresh : ℝ) (beads : List ℝ) : List ℝ :=
  if right then beads.tail ++ [beads.getLastD 0 + fresh]
  else (beads.headD 0 - fresh) :: beads.dropLast

/-- The centroid of the current list of bead coordinates. -/
noncomputable def tubeBeadCentroid (beads : List ℝ) : ℝ :=
  beads.sum / (beads.length : ℝ)

/-- Only the removed and inserted ends affect the centroid change. -/
theorem tube_bead_centroid_hop (right : Bool) (fresh : ℝ)
    (beads : List ℝ) (h : beads ≠ []) :
    tubeBeadCentroid (tubeHopBeads right fresh beads) - tubeBeadCentroid beads =
      (if right then 1 else -1) * (beads.getLastD 0 - beads.headD 0 + fresh) /
        (beads.length : ℝ) := by
  sorry

/-- The ordered labels of bonds in the occupied window after `k` hops.
Label `N + k` names the previously unused bond supplied for hop `k`. -/
def tubeWindowBonds (N : ℕ) (signs : ℕ → Bool) : ℕ → List ℕ
  | 0 => List.range N
  | k + 1 =>
    let labels := tubeWindowBonds N signs k
    if signs k then labels.tail ++ [N + k]
    else (N + k) :: labels.dropLast

/-- The signed displacement of the actual bead centroid at hop `k`.
The coordinate span between the two ends is the sum of the current bonds. -/
noncomputable def tubeAnnealedHop (N k : ℕ) (state : (ℕ → Bool) × (ℕ → ℝ)) : ℝ :=
  (if state.1 k then 1 else -1) *
    (((tubeWindowBonds N state.1 k).map state.2).sum + state.2 (N + k)) / ((N : ℝ) + 1)

/-- The product law of fair hop directions and independent Gaussian bond coordinates. -/
noncomputable def tubeAnnealedStateLaw (b : ℝ) : Measure ((ℕ → Bool) × (ℕ → ℝ)) :=
  tubeCoinPathMeasure.prod
    (tubeResetStepMeasure (gaussianReal 0 (Real.toNNReal (b ^ 2 / 3))))

/-- The actual coordinate displacement of the bead centroid after `n` hops. -/
noncomputable def tubeAnnealedDisplacement (N n : ℕ)
    (state : (ℕ → Bool) × (ℕ → ℝ)) : ℝ :=
  ∑ k ∈ Finset.range n, tubeAnnealedHop N k state

/-- The coordinate of the left end of the occupied tube. -/
noncomputable def tubeAnnealedAnchor (N : ℕ) (state : (ℕ → Bool) × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let origin := tubeAnnealedAnchor N state k
    let bonds := (tubeWindowBonds N state.1 k).map state.2
    if state.1 k then origin + bonds.headD 0 else origin - state.2 (N + k)

/-- The actual `N+1` bead coordinates along the retained and newly
inserted tube segments. The first bead is at the current anchor. -/
noncomputable def tubeAnnealedBeads (N k : ℕ) (state : (ℕ → Bool) × (ℕ → ℝ)) : List ℝ :=
  ((tubeWindowBonds N state.1 k).map state.2).scanl (· + ·) (tubeAnnealedAnchor N state k)

/-- The accumulated signed hops are the difference of physical bead
centroids under the actual overlap-preserving dynamics. -/
theorem tube_annealed_displacement_is_centroid (N n : ℕ) (hN : 0 < N)
    (state : (ℕ → Bool) × (ℕ → ℝ)) :
    tubeAnnealedDisplacement N n state =
      tubeBeadCentroid (tubeAnnealedBeads N n state) -
        tubeBeadCentroid (tubeAnnealedBeads N 0 state) := by
  sorry

/-- Averaging the bead centroid displacement over fair directions and
independent fresh bonds gives its exact mean-square growth per hop. -/
theorem tube_annealed_centroid_msd (N n : ℕ) (hN : 0 < N) (b : ℝ) :
    Integrable (fun state => tubeAnnealedDisplacement N n state ^ 2) (tubeAnnealedStateLaw b) ∧
    (∫ state, tubeAnnealedDisplacement N n state ^ 2 ∂tubeAnnealedStateLaw b) =
      (n : ℝ) * (b ^ 2 / (3 * ((N : ℝ) + 1))) := by
  sorry

/-- With the beadwise Rouse response and local detailed balance, the
actual time-changed centroid of the annealed window has inverse-square
diffusivity asymptotically in the number of segments. -/
theorem tube_rouse_annealed_diffusion
    (N : ℕ) (hN : 0 < N) (a b ζ θ : ℝ) (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    (forward backward : ℝ → ℝ) (hBack : DifferentiableAt ℝ backward 0)
    (hBalance : forward =ᶠ[𝓝 (0 : ℝ)] fun f => Real.exp (a * f / θ) * backward f)
    (hDrag : HasDerivAt
      (fun f => ∑ _ : Fin N, ζ * (a * (forward f - backward f))) 1 0)
    (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hHoldLaw : ν = tubeExponentialHopLaw (forward 0 + backward 0)) :
    let μ := Measure.infinitePi (fun _ : ℕ => ν)
    let Q := tubeAnnealedStateLaw b
    let D (k : ℕ) (holds : ℕ → ℝ≥0∞) := (holds k).toReal
    ∃ P : ℝ → (ℕ → ℝ≥0∞) → ℕ, (∀ t, Measurable (P t)) ∧
      (∀ᵐ holds ∂μ, ∀ t : ℝ, 0 ≤ t →
        tubeRenewalEpoch D (P t holds) holds ≤ t ∧ t < tubeRenewalEpoch D (P t holds + 1) holds) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable
        (fun z => tubeAnnealedDisplacement N (P t z.1) z.2 ^ 2) (μ.prod Q)) ∧
      Tendsto (fun t : ℝ => (∫ z, tubeAnnealedDisplacement N (P t z.1) z.2 ^ 2 ∂μ.prod Q) / (2 * t))
        atTop (𝓝 ((θ * b ^ 2 / (3 * a ^ 2 * ζ)) / ((N : ℝ) * ((N : ℝ) + 1)))) := by
  sorry

/-- The marginal of the annealed dynamics on the direction and duration
paths is exactly the fixed-tube coin clock used for original-tube erasure. -/
theorem tube_annealed_coin_clock_law (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] (b : ℝ) :
    MeasurePreserving
      (fun z : (ℕ → ℝ≥0∞) × ((ℕ → Bool) × (ℕ → ℝ)) => (z.2.1, z.1))
      ((Measure.infinitePi (fun _ : ℕ => ν)).prod (tubeAnnealedStateLaw b))
      (tubeCoinClockMeasure ν) := by
  sorry

/-- The erasure clock on the same joint law as the bead centroid dynamics
has two-sided cubic mean bounds. -/
theorem tube_rouse_annealed_erasure_mean (N : ℕ) (hN : 0 < N)
    (a b ζ θ : ℝ) (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    (forward backward : ℝ → ℝ) (hBack : DifferentiableAt ℝ backward 0)
    (hBalance : forward =ᶠ[𝓝 (0 : ℝ)] fun f => Real.exp (a * f / θ) * backward f)
    (hDrag : HasDerivAt
      (fun f => ∑ _ : Fin N, ζ * (a * (forward f - backward f))) 1 0)
    (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hHoldLaw : ν = tubeExponentialHopLaw (forward 0 + backward 0)) :
    let μ := (Measure.infinitePi (fun _ : ℕ => ν)).prod (tubeAnnealedStateLaw b)
    let τ := ∫⁻ z, tubeRangeErasureWait N (z.2.1, z.1) ∂μ
    ENNReal.ofReal ((a ^ 2 * ζ / (8 * θ)) * (N : ℝ) ^ 3) ≤ τ ∧
      τ ≤ ENNReal.ofReal ((a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3) := by
  sorry

end Coelestis.SoftMatter
