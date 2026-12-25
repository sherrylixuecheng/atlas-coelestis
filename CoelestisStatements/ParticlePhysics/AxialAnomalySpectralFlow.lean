import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Axial anomaly in 1+1 dimensions by spectral flow (PP-10)

Theory: the Adler–Bell–Jackiw axial anomaly, in the spectral-flow (level-crossing) form of the
massless Schwinger-model fermion (Nielsen–Ninomiya; Jackiw). Units `ħ = c = 1`.

Setting and assumptions.
* Massless right- and left-moving fermions of charge `e` on a circle of length `L > 0`, coupled
  to a spatially constant gauge potential `A` (time dependent in the last results).
* Momentum levels are labelled by `n : ℤ` (periodic boundary conditions). The single-particle
  energies are `ε_R(n) = 2πn/L − eA` and `ε_L(n) = −(2πn/L − eA)`.
* The initial state at `A₀` is the Dirac sea: exactly the levels of strictly negative energy are
  occupied. A spatially constant `A` does not mix momentum modes, so each level `n` keeps its
  occupation while `A` changes (the evolution is diagonal in `n`); this is the model input.
* The charge of a chiral sector at `A₁`, measured from the new Dirac sea at `A₁`, is the number
  of occupied levels with non-negative energy (particles) minus the number of empty levels with
  negative energy (holes). Both sets are finite and are counted, not assumed.

Derived: with `θ(A) = eAL/(2π)`, the right-moving charge is `⌈θ₀⌉ − ⌈θ₁⌉` and the left-moving
charge is `⌊θ₁⌋ − ⌊θ₀⌋`. If `θ₁ − θ₀ = k ∈ ℤ`, then `ΔQ₅ = N_R − N_L = −2k = −eL(A₁ − A₀)/π` and
`N_R + N_L = 0`. For arbitrary `A₁` the axial charge differs from `−eL(A₁ − A₀)/π` by less than
two levels, and the vector charge vanishes when neither endpoint has a zero-energy level. With
`E = −dA/dt` and the fundamental theorem of calculus this is the integrated anomaly
`ΔQ₅ = (e/π) L ∫ E dt`.

Regularized trace (1+1). The exponentially regularized, symmetrically normal-ordered charge
`Q^δ = Σₙ (occ(n) − 1/2) e^{−δ|ε(A₁, n)|}` of the evolved state is summed in closed form (two
geometric series plus a finite set of crossed levels) and its cutoff limit is computed:
`Q_R → ⌈θ₀⌉ − θ₁ − 1/2`, `Q_L → θ₁ − ⌊θ₀⌋ − 1/2`. Hence the regularized axial charge changes by
exactly `−eL(A₁ − A₀)/π = (e/π) L ∫ E dt` for every flux change (no integrality assumption), the
regularized vector charge is zero for every `A₁`, and the vacuum value is the η-type sawtooth
`1 − 2{θ}`. Endpoints with an exactly zero-energy level are excluded (`hGap`).

3+1 dimensions, constant `B` along `z`. Landau-gauge lowest-Landau-level states on an
`Lₓ × L_y` torus are labelled by `k_y = 2πj/L_y` with guiding centre `x_j = 2πj/(eBL_y)`; counting
the guiding centres in `[0, Lₓ)` under flux quantization `eBLₓL_y = 2πN` gives the degeneracy `N`.
With the right-handed Weyl Hamiltonian in ladder form `H(u, v) = (p_z u + κ a† v, κ a u − p_z v)`
(`a` and `a†` adjoint with `[a, a†] = 1` on any complex inner-product space, `κ ≠ 0`), the
single-chirality eigenstates are exactly the lowest Landau level `(u, 0)`, `a u = 0`, with
energy `+p_z`; there is no `(0, v)` eigenstate; every other eigenstate has `p_z² < ε²` and a
partner at `−ε`, so higher levels never cross zero. Combining, `N·ΔQ₅ = e² B V ∫ E dt / (2π²)`,
i.e. `e² E·B V t / (2π²)`, both in the counted and in the regularized form.
The ladder form itself is derived from the `Π`-algebra: in Landau gauge (`Π_x = p_x`,
`Π_y = p_y − eBx`) canonical commutators give `[Π_x, Π_y] = i eB`; for symmetric `Π_x`, `Π_y`
with this commutator and `eB > 0`, `a = (Π_x + iΠ_y)/√(2eB)` and `a† = (Π_x − iΠ_y)/√(2eB)` are
mutually adjoint with `[a, a†] = 1`, and on a sector `Π_z = p_z` the Pauli Hamiltonian `σ·Π`
equals the ladder form with `κ = √(2eB)`; the chirality results then hold for `σ·Π` directly.

Proof sketch: the energy conditions reduce to `n < θ` and `θ < n`; the particle and hole sets are
integer intervals `Ico`/`Ioc`, counted by `Int.card_Ico`. The regularized sums are split at
`⌈θ₁⌉` into geometric series (`HasSum.of_nat_of_neg_add_one`) plus a finitely supported part;
the cutoff limit of the geometric part is a ratio of two difference quotients at `0`. The ladder
results use `⟨a x, y⟩ = ⟨x, a† y⟩`, the commutator (which forces `a† v = 0 → v = 0`) and the
identity `(ε + p_z)‖v‖² = (ε − p_z)‖u‖²`.

Model inputs, not derived: mode-diagonal (adiabatic) evolution of occupations; the exponential
cutoff as the regulator; the Landau-gauge guiding-centre labelling of lowest-Landau-level states
on the torus (magnetic translations are not constructed); for the chirality results, symmetric
operators `Π_x`, `Π_y` with `[Π_x, Π_y] = i eB` on a common invariant domain and the restriction
to a sector `Π_z = p_z` (separation of `p_z` is not derived).

Not covered: the local operator Ward identity `∂μ j₅^μ = (e/π) E` (or `(e²/2π²) E·B`) with a
point-split or heat-kernel (Fujikawa) regularization of the Dirac trace in a general gauge
field; the perturbative triangle diagram, Adler–Bardeen non-renormalization and non-Abelian
anomalies; the regularized sum over all 3+1 Landau levels at once (the higher-level result is
the per-branch pairing statement); independence of the result from the choice of regulator.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open MeasureTheory

/-- Flux parameter `θ(A) = e A L / (2π)`: the momentum label at which the right-moving level
crosses zero energy. -/
noncomputable def fluxPhase (e L A : ℝ) : ℝ := e * A * L / (2 * Real.pi)

/-- Right-moving energy `ε_R(n) = 2πn/L − eA` (units `ħ = c = 1`). -/
noncomputable def rightEnergy (e L A : ℝ) (n : ℤ) : ℝ := 2 * Real.pi * n / L - e * A

/-- Left-moving energy `ε_L(n) = −(2πn/L − eA)`. -/
noncomputable def leftEnergy (e L A : ℝ) (n : ℤ) : ℝ := -(2 * Real.pi * n / L - e * A)

/-- Levels occupied in the Dirac sea at `A₀` (negative energy there) whose energy at `A₁`
is non-negative: particles above the new sea. -/
def flowParticles (ε : ℝ → ℤ → ℝ) (A₀ A₁ : ℝ) : Set ℤ := {n | ε A₀ n < 0 ∧ 0 ≤ ε A₁ n}

/-- Levels empty in the Dirac sea at `A₀` whose energy at `A₁` is negative: holes in the
new sea. -/
def flowHoles (ε : ℝ → ℤ → ℝ) (A₀ A₁ : ℝ) : Set ℤ := {n | 0 ≤ ε A₀ n ∧ ε A₁ n < 0}

/-- Net charge of a chiral sector at `A₁`, counted from the Dirac sea at `A₁`, for the state that
started as the Dirac sea at `A₀`: particles minus holes. -/
noncomputable def flowNumber (ε : ℝ → ℤ → ℝ) (A₀ A₁ : ℝ) : ℤ :=
  ((flowParticles ε A₀ A₁).ncard : ℤ) - (flowHoles ε A₀ A₁).ncard

/-- Only finitely many levels cross zero energy: the particle and hole sets of both chiral
sectors are finite. -/
theorem spectral_flow_sets_finite {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    (flowParticles (rightEnergy e L) A₀ A₁).Finite ∧ (flowHoles (rightEnergy e L) A₀ A₁).Finite ∧
      (flowParticles (leftEnergy e L) A₀ A₁).Finite ∧
        (flowHoles (leftEnergy e L) A₀ A₁).Finite := by
  sorry

/-- Right-moving spectral flow: the net right-moving charge after `A₀ → A₁` is
`⌈θ(A₀)⌉ − ⌈θ(A₁)⌉`. -/
theorem right_spectral_flow {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    flowNumber (rightEnergy e L) A₀ A₁ = ⌈fluxPhase e L A₀⌉ - ⌈fluxPhase e L A₁⌉ := by
  sorry

/-- Left-moving spectral flow: the net left-moving charge after `A₀ → A₁` is
`⌊θ(A₁)⌋ − ⌊θ(A₀)⌋`. -/
theorem left_spectral_flow {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    flowNumber (leftEnergy e L) A₀ A₁ = ⌊fluxPhase e L A₁⌋ - ⌊fluxPhase e L A₀⌋ := by
  sorry

/-- Axial anomaly for an integer number of flux quanta: if `θ(A₁) − θ(A₀) = k ∈ ℤ`, the right
sector loses `k`, the left sector gains `k`, the axial charge changes by
`−2k = −eL(A₁ − A₀)/π` and the vector charge is conserved. -/
theorem axial_anomaly_integer_flux {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) (k : ℤ)
    (hFlux : fluxPhase e L A₁ - fluxPhase e L A₀ = k) :
    flowNumber (rightEnergy e L) A₀ A₁ = -k ∧ flowNumber (leftEnergy e L) A₀ A₁ = k ∧
      flowNumber (rightEnergy e L) A₀ A₁ + flowNumber (leftEnergy e L) A₀ A₁ = 0 ∧
      ((flowNumber (rightEnergy e L) A₀ A₁ - flowNumber (leftEnergy e L) A₀ A₁ : ℤ) : ℝ) =
        -(e * L * (A₁ - A₀) / Real.pi) := by
  sorry

/-- Axial anomaly for arbitrary flux change: the axial charge equals `−eL(A₁ − A₀)/π` up to an
error of less than two levels (one per chirality at each endpoint). -/
theorem axial_anomaly_bound {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    |((flowNumber (rightEnergy e L) A₀ A₁ - flowNumber (leftEnergy e L) A₀ A₁ : ℤ) : ℝ) +
        e * L * (A₁ - A₀) / Real.pi| < 2 := by
  sorry

/-- Vector-charge conservation: if neither endpoint has a level exactly at zero energy, the total
charge `N_R + N_L` of the state is zero for any change of `A`. -/
theorem vector_charge_conserved {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₀) (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    flowNumber (rightEnergy e L) A₀ A₁ + flowNumber (leftEnergy e L) A₀ A₁ = 0 := by
  sorry

/-- Integrated 1+1 axial anomaly: with a time-dependent potential `A(t)`, electric field
`E = −dA/dt`, and an integer flux change, `ΔQ₅ = (e/π) L ∫ E dt` and the vector charge is
conserved. -/
theorem axial_anomaly_electric_field {e L : ℝ} (hL : 0 < L) (A E : ℝ → ℝ) (t₀ t₁ : ℝ) (k : ℤ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hFlux : fluxPhase e L (A t₁) - fluxPhase e L (A t₀) = k) :
    ((flowNumber (rightEnergy e L) (A t₀) (A t₁) -
        flowNumber (leftEnergy e L) (A t₀) (A t₁) : ℤ) : ℝ) =
        e / Real.pi * L * ∫ t in t₀..t₁, E t ∧
      flowNumber (rightEnergy e L) (A t₀) (A t₁) + flowNumber (leftEnergy e L) (A t₀) (A t₁) = 0 := by
  sorry

/-- 3+1-dimensional axial anomaly from the lowest Landau level: a box `Lₓ × L_y × L_z` with
constant magnetic field `B` along `z`, whose lowest Landau level is `D` copies of the 1+1 chiral
system along `z`. The degeneracy `D = eBLₓL_y/(2π)` is an explicit model input. Then the total
axial charge change is `e² B (LₓL_yL_z) ∫ E dt / (2π²)`. -/
theorem axial_anomaly_landau_sector {e B Lx Ly Lz : ℝ} (hLz : 0 < Lz) (D : ℕ)
    (hDeg : (D : ℝ) = e * B * Lx * Ly / (2 * Real.pi)) (A E : ℝ → ℝ) (t₀ t₁ : ℝ) (k : ℤ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hFlux : fluxPhase e Lz (A t₁) - fluxPhase e Lz (A t₀) = k) :
    (D : ℝ) * ((flowNumber (rightEnergy e Lz) (A t₀) (A t₁) -
        flowNumber (leftEnergy e Lz) (A t₀) (A t₁) : ℤ) : ℝ) =
      e ^ 2 * B * (Lx * Ly * Lz) / (2 * Real.pi ^ 2) * ∫ t in t₀..t₁, E t := by
  sorry

/-! ## Regularized charges: the 1+1 regularized trace -/

open Filter Topology

/-- Exponentially regularized right-moving charge, at potential `A₁`, of the state that started
as the Dirac sea at `A₀`: `Σₙ (occ(n) − 1/2) e^{−δ|ε_R(A₁, n)|}` (symmetric normal ordering). -/
noncomputable def regRightCharge (e L A₀ A₁ δ : ℝ) : ℝ :=
  ∑' n : ℤ, ((if rightEnergy e L A₀ n < 0 then (1 : ℝ) else 0) - 1 / 2) *
    Real.exp (-(δ * |rightEnergy e L A₁ n|))

/-- Exponentially regularized left-moving charge, defined in the same way. -/
noncomputable def regLeftCharge (e L A₀ A₁ δ : ℝ) : ℝ :=
  ∑' n : ℤ, ((if leftEnergy e L A₀ n < 0 then (1 : ℝ) else 0) - 1 / 2) *
    Real.exp (-(δ * |leftEnergy e L A₁ n|))

/-- Change of the regularized axial charge `Q₅ = Q_R − Q_L` between `A₀` and `A₁` for the state
that started as the Dirac sea at `A₀`. -/
noncomputable def regAxialChange (e L A₀ A₁ δ : ℝ) : ℝ :=
  (regRightCharge e L A₀ A₁ δ - regLeftCharge e L A₀ A₁ δ) -
    (regRightCharge e L A₀ A₀ δ - regLeftCharge e L A₀ A₀ δ)

/-- Regularized right-moving charge: as the cutoff is removed it tends to
`⌈θ(A₀)⌉ − θ(A₁) − 1/2`, a linear function of `A₁`, provided no right-moving level sits at
zero energy at `A₁`. -/
theorem regRightCharge_tendsto {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    Tendsto (regRightCharge e L A₀ A₁) (𝓝[>] 0)
      (𝓝 ((⌈fluxPhase e L A₀⌉ : ℝ) - fluxPhase e L A₁ - 1 / 2)) := by
  sorry

/-- Regularized left-moving charge: it tends to `θ(A₁) − ⌊θ(A₀)⌋ − 1/2`. -/
theorem regLeftCharge_tendsto {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    Tendsto (regLeftCharge e L A₀ A₁) (𝓝[>] 0)
      (𝓝 (fluxPhase e L A₁ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2)) := by
  sorry

/-- Regularized vacuum axial charge (η-invariant form): for the Dirac sea at `A`, the
regularized `Q_R − Q_L` tends to `1 − 2{θ(A)}`, a periodic sawtooth in the flux. -/
theorem regularized_vacuum_axial_charge {e L : ℝ} (hL : 0 < L) (A : ℝ)
    (hGap : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A) :
    Tendsto (fun δ => regRightCharge e L A A δ - regLeftCharge e L A A δ) (𝓝[>] 0)
      (𝓝 (1 - 2 * Int.fract (fluxPhase e L A))) := by
  sorry

/-- Regularized axial anomaly for arbitrary flux: with the regularized trace, the axial charge
of the state that started as the Dirac sea at `A₀` changes by exactly `−eL(A₁ − A₀)/π`, with no
integrality assumption on the flux change. -/
theorem regularized_axial_anomaly {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₀) (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    Tendsto (regAxialChange e L A₀ A₁) (𝓝[>] 0) (𝓝 (-(e * L * (A₁ - A₀) / Real.pi))) := by
  sorry

/-- Regularized vector charge: `Q_R + Q_L` of the evolved state tends to zero for every `A₁`
without a zero mode, independently of the flux. -/
theorem regularized_vector_charge {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₀) (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    Tendsto (fun δ => regRightCharge e L A₀ A₁ δ + regLeftCharge e L A₀ A₁ δ) (𝓝[>] 0)
      (𝓝 0) := by
  sorry

/-- Regularized integrated anomaly: with `E = −dA/dt`, the regularized axial charge changes by
`(e/π) L ∫ E dt` for any field history whose endpoints have no zero mode. -/
theorem regularized_axial_anomaly_electric_field {e L : ℝ} (hL : 0 < L) (A E : ℝ → ℝ)
    (t₀ t₁ : ℝ) (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L (A t₀))
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L (A t₁)) :
    Tendsto (regAxialChange e L (A t₀) (A t₁)) (𝓝[>] 0)
      (𝓝 (e / Real.pi * L * ∫ t in t₀..t₁, E t)) := by
  sorry

/-! ## Lowest-Landau-level degeneracy on a torus -/

/-- Landau-gauge lowest-Landau-level states on an `Lₓ × L_y` torus are labelled by
`k_y = 2πj/L_y`, `j ∈ ℤ`, with guiding centre `x_j = k_y/(eB) = 2πj/(eBL_y)`; the distinct
states are those whose guiding centre lies in the fundamental domain `[0, Lₓ)`. -/
def landauGuidingCentres (e B Lx Ly : ℝ) : Set ℤ :=
  {j | 0 ≤ 2 * Real.pi * j / (e * B * Ly) ∧ 2 * Real.pi * j / (e * B * Ly) < Lx}

/-- Landau degeneracy by counting: with flux quantization `eBLₓL_y = 2πN`, exactly `N`
guiding centres lie in `[0, Lₓ)`. -/
theorem landau_degeneracy {e B Lx Ly : ℝ} (hLx : 0 < Lx) (N : ℕ) (hN : 0 < N)
    (hFlux : e * B * Lx * Ly = 2 * Real.pi * N) :
    (landauGuidingCentres e B Lx Ly).ncard = N := by
  sorry

/-- 3+1-dimensional axial anomaly with the Landau degeneracy counted: for flux
`eBLₓL_y = 2πN`, the lowest Landau level contributes `N` copies of the 1+1 spectral flow along
`z`, giving `e² B (LₓL_yL_z) ∫ E dt / (2π²)` for an integer flux change along `z`. -/
theorem axial_anomaly_landau_counted {e B Lx Ly Lz : ℝ} (hLx : 0 < Lx)
    (hLz : 0 < Lz) (N : ℕ) (hN : 0 < N) (hFluxB : e * B * Lx * Ly = 2 * Real.pi * N)
    (A E : ℝ → ℝ) (t₀ t₁ : ℝ) (k : ℤ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hFlux : fluxPhase e Lz (A t₁) - fluxPhase e Lz (A t₀) = k) :
    ((landauGuidingCentres e B Lx Ly).ncard : ℝ) *
        ((flowNumber (rightEnergy e Lz) (A t₀) (A t₁) -
          flowNumber (leftEnergy e Lz) (A t₀) (A t₁) : ℤ) : ℝ) =
      e ^ 2 * B * (Lx * Ly * Lz) / (2 * Real.pi ^ 2) * ∫ t in t₀..t₁, E t := by
  sorry

/-- Regularized 3+1 lowest-Landau-level anomaly with counted degeneracy and no integrality
assumption on the flux change along `z`. -/
theorem regularized_axial_anomaly_landau {e B Lx Ly Lz : ℝ} (hLx : 0 < Lx)
    (hLz : 0 < Lz) (N : ℕ) (hN : 0 < N) (hFluxB : e * B * Lx * Ly = 2 * Real.pi * N)
    (A E : ℝ → ℝ) (t₀ t₁ : ℝ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e Lz (A t₀))
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e Lz (A t₁)) :
    Tendsto (fun δ => ((landauGuidingCentres e B Lx Ly).ncard : ℝ) *
        regAxialChange e Lz (A t₀) (A t₁) δ) (𝓝[>] 0)
      (𝓝 (e ^ 2 * B * (Lx * Ly * Lz) / (2 * Real.pi ^ 2) * ∫ t in t₀..t₁, E t)) := by
  sorry

/-! ## Chirality of the lowest Landau level (ladder algebra) -/

open scoped InnerProductSpace

/-- Right-handed Weyl Hamiltonian in a constant magnetic field along `z`, in the ladder form
`H = p_z σ_z + κ (σ₊ a† + σ₋ a)`, `κ = √(2eB)`, acting on two-component states `(u, v)`:
`H(u, v) = (p_z u + κ a† v, κ a u − p_z v)`. -/
def weylLandauHamiltonian {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (p κ : ℝ) (a ad : V →ₗ[ℂ] V) (ψ : V × V) : V × V :=
  ((p : ℂ) • ψ.1 + (κ : ℂ) • ad ψ.2, (κ : ℂ) • a ψ.1 - (p : ℂ) • ψ.2)

/-- The lowest Landau level is chiral: a state `(u, 0)` with `a u = 0` has energy exactly
`+p_z` (one branch, crossing zero as `p_z` changes sign). -/
theorem weyl_lll_chiral_branch {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (p κ : ℝ) (a ad : V →ₗ[ℂ] V) (u : V) (hLLL : a u = 0) :
    weylLandauHamiltonian p κ a ad (u, 0) = (p : ℂ) • (u, (0 : V)) := by
  sorry

/-- Single-chirality states are exactly the lowest Landau level: an eigenstate of the form
`(u, 0)` has `ε = p_z` and `a u = 0`, and no nonzero state `(0, v)` is an eigenstate (there is no
`ε = −p_z` branch). -/
theorem weyl_single_chirality_only_lll {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (p κ : ℝ) (hκ : κ ≠ 0) (a ad : V →ₗ[ℂ] V)
    (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ) (hComm : ∀ v : V, a (ad v) - ad (a v) = v) :
    (∀ (u : V) (ε : ℂ), u ≠ 0 →
        weylLandauHamiltonian p κ a ad (u, 0) = ε • (u, (0 : V)) → ε = p ∧ a u = 0) ∧
      (∀ (v : V) (ε : ℂ), v ≠ 0 →
        weylLandauHamiltonian p κ a ad (0, v) ≠ ε • ((0 : V), v)) := by
  sorry

/-- Higher Landau levels give no spectral flow: an eigenstate `(u, v)` with both components
nonzero and real energy `ε` has `p_z² < ε²` (its branch never reaches zero energy), and `−ε` is
also an eigenvalue (the branches come in `±` pairs). -/
theorem weyl_higher_levels_paired {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (p κ : ℝ) (hκ : κ ≠ 0) (a ad : V →ₗ[ℂ] V)
    (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ) (hComm : ∀ v : V, a (ad v) - ad (a v) = v)
    (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) (ε : ℝ)
    (hEig : weylLandauHamiltonian p κ a ad (u, v) = (ε : ℂ) • (u, v)) :
    p ^ 2 < ε ^ 2 ∧ ∃ χ : V × V, χ ≠ 0 ∧
      weylLandauHamiltonian p κ a ad χ = ((-ε : ℝ) : ℂ) • χ := by
  sorry

/-! ## Ladder form from the `Π`-algebra -/

/-- Landau gauge: with canonical commutators `[x, p_x] = i`, `[x, p_y] = 0`, `[p_x, p_y] = 0` and
the kinetic momenta `Π_x = p_x`, `Π_y = p_y − eB x` (vector potential `A_y = Bx`), the
kinetic momenta satisfy `[Π_x, Π_y] = i eB`. -/
theorem landau_gauge_pi_commutator {R : Type*} [Ring R] [Algebra ℂ R] (x px py : R) (eB : ℝ)
    (hXP : x * px - px * x = Complex.I • 1) (hXPy : x * py - py * x = 0)
    (hPP : px * py - py * px = 0) :
    px * (py - (eB : ℂ) • x) - (py - (eB : ℂ) • x) * px = (Complex.I * eB) • 1 := by
  sorry

/-- Lowering operator `a = (Π_x + iΠ_y)/√(2eB)`. -/
noncomputable def ladderLower {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Px Py : V →ₗ[ℂ] V) (eB : ℝ) : V →ₗ[ℂ] V :=
  (((Real.sqrt (2 * eB))⁻¹ : ℝ) : ℂ) • (Px + Complex.I • Py)

/-- Raising operator `a† = (Π_x − iΠ_y)/√(2eB)`. -/
noncomputable def ladderRaise {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Px Py : V →ₗ[ℂ] V) (eB : ℝ) : V →ₗ[ℂ] V :=
  (((Real.sqrt (2 * eB))⁻¹ : ℝ) : ℂ) • (Px - Complex.I • Py)

/-- The ladder algebra follows from the `Π`-algebra: for symmetric `Π_x`, `Π_y` with
`[Π_x, Π_y] = i eB`, `eB > 0`, the operators `a`, `a†` are mutually adjoint and `[a, a†] = 1`. -/
theorem pi_ladder_algebra {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Px Py : V →ₗ[ℂ] V) (eB : ℝ) (hB : 0 < eB)
    (hSymX : ∀ u v : V, ⟪Px u, v⟫_ℂ = ⟪u, Px v⟫_ℂ) (hSymY : ∀ u v : V, ⟪Py u, v⟫_ℂ = ⟪u, Py v⟫_ℂ)
    (hComm : Px * Py - Py * Px = (Complex.I * eB) • 1) :
    (∀ u v : V, ⟪ladderLower Px Py eB u, v⟫_ℂ = ⟪u, ladderRaise Px Py eB v⟫_ℂ) ∧
      (∀ v : V, ladderLower Px Py eB (ladderRaise Px Py eB v) -
        ladderRaise Px Py eB (ladderLower Px Py eB v) = v) := by
  sorry

/-- Pauli (right-handed Weyl) Hamiltonian `σ·Π` on two-component states:
`(Π_z u + (Π_x − iΠ_y) v, (Π_x + iΠ_y) u − Π_z v)`. -/
def pauliHamiltonian {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Px Py Pz : V →ₗ[ℂ] V) (ψ : V × V) : V × V :=
  (Pz ψ.1 + Px ψ.2 - Complex.I • Py ψ.2, Px ψ.1 + Complex.I • Py ψ.1 - Pz ψ.2)

/-- On a sector of fixed `p_z` (`Π_z = p_z`), `σ·Π` is the ladder-form Hamiltonian with
`κ = √(2eB)` and `a`, `a†` built from `Π_x`, `Π_y`. -/
theorem pauli_eq_ladder_form {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Px Py Pz : V →ₗ[ℂ] V) (eB p : ℝ) (hB : 0 < eB) (hPz : ∀ w : V, Pz w = (p : ℂ) • w)
    (ψ : V × V) :
    pauliHamiltonian Px Py Pz ψ =
      weylLandauHamiltonian p (Real.sqrt (2 * eB)) (ladderLower Px Py eB)
        (ladderRaise Px Py eB) ψ := by
  sorry

/-- Lowest-Landau-level chirality from the `Π`-algebra: for `σ·Π` with symmetric `Π_x`, `Π_y`,
`[Π_x, Π_y] = i eB`, `eB > 0` and `Π_z = p_z`, the single-chirality eigenstates are exactly the
states `(u, 0)` with `(Π_x + iΠ_y) u = 0` and energy `p_z`, and every eigenstate with both
components nonzero has `p_z² < ε²` and a partner at `−ε`. -/
theorem pauli_landau_chirality {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Px Py Pz : V →ₗ[ℂ] V) (eB p : ℝ) (hB : 0 < eB) (hPz : ∀ w : V, Pz w = (p : ℂ) • w)
    (hSymX : ∀ u v : V, ⟪Px u, v⟫_ℂ = ⟪u, Px v⟫_ℂ) (hSymY : ∀ u v : V, ⟪Py u, v⟫_ℂ = ⟪u, Py v⟫_ℂ)
    (hComm : Px * Py - Py * Px = (Complex.I * eB) • 1) :
    (∀ (u : V) (ε : ℂ), u ≠ 0 → pauliHamiltonian Px Py Pz (u, 0) = ε • (u, (0 : V)) →
        ε = p ∧ Px u + Complex.I • Py u = 0) ∧
      (∀ (v : V) (ε : ℂ), v ≠ 0 → pauliHamiltonian Px Py Pz (0, v) ≠ ε • ((0 : V), v)) ∧
      (∀ (u v : V) (ε : ℝ), u ≠ 0 → v ≠ 0 →
        pauliHamiltonian Px Py Pz (u, v) = (ε : ℂ) • (u, v) →
        p ^ 2 < ε ^ 2 ∧ ∃ χ : V × V, χ ≠ 0 ∧
          pauliHamiltonian Px Py Pz χ = ((-ε : ℝ) : ℂ) • χ) := by
  sorry

end Coelestis.ParticlePhysics
