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

private lemma rightEnergy_neg_iff {e L A : ℝ} (hL : 0 < L) (n : ℤ) :
    rightEnergy e L A n < 0 ↔ (n : ℝ) < fluxPhase e L A := by
  have hpi : 0 < 2 * Real.pi := by positivity
  unfold rightEnergy fluxPhase
  rw [sub_neg, div_lt_iff₀ hL, lt_div_iff₀ hpi]
  constructor <;> intro h <;> linarith

private lemma rightEnergy_nonneg_iff {e L A : ℝ} (hL : 0 < L) (n : ℤ) :
    0 ≤ rightEnergy e L A n ↔ fluxPhase e L A ≤ (n : ℝ) := by
  rw [← not_lt, rightEnergy_neg_iff hL, not_lt]

private lemma leftEnergy_neg_iff {e L A : ℝ} (hL : 0 < L) (n : ℤ) :
    leftEnergy e L A n < 0 ↔ fluxPhase e L A < (n : ℝ) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  unfold leftEnergy fluxPhase
  rw [neg_neg_iff_pos, sub_pos, lt_div_iff₀ hL, div_lt_iff₀ hpi]
  constructor <;> intro h <;> linarith

private lemma leftEnergy_nonneg_iff {e L A : ℝ} (hL : 0 < L) (n : ℤ) :
    0 ≤ leftEnergy e L A n ↔ (n : ℝ) ≤ fluxPhase e L A := by
  rw [← not_lt, leftEnergy_neg_iff hL, not_lt]

private lemma right_particles_eq {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    flowParticles (rightEnergy e L) A₀ A₁ =
      ↑(Finset.Ico ⌈fluxPhase e L A₁⌉ ⌈fluxPhase e L A₀⌉) := by
  ext n
  simp only [flowParticles, Set.mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico,
    rightEnergy_neg_iff hL, rightEnergy_nonneg_iff hL, Int.ceil_le, Int.lt_ceil]
  exact and_comm

private lemma right_holes_eq {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    flowHoles (rightEnergy e L) A₀ A₁ =
      ↑(Finset.Ico ⌈fluxPhase e L A₀⌉ ⌈fluxPhase e L A₁⌉) := by
  ext n
  simp only [flowHoles, Set.mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico,
    rightEnergy_neg_iff hL, rightEnergy_nonneg_iff hL, Int.ceil_le, Int.lt_ceil]

private lemma left_particles_eq {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    flowParticles (leftEnergy e L) A₀ A₁ =
      ↑(Finset.Ioc ⌊fluxPhase e L A₀⌋ ⌊fluxPhase e L A₁⌋) := by
  ext n
  simp only [flowParticles, Set.mem_ofPred_eq, Finset.coe_Ioc, Set.mem_Ioc,
    leftEnergy_neg_iff hL, leftEnergy_nonneg_iff hL, Int.floor_lt, Int.le_floor]

private lemma left_holes_eq {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    flowHoles (leftEnergy e L) A₀ A₁ =
      ↑(Finset.Ioc ⌊fluxPhase e L A₁⌋ ⌊fluxPhase e L A₀⌋) := by
  ext n
  simp only [flowHoles, Set.mem_ofPred_eq, Finset.coe_Ioc, Set.mem_Ioc,
    leftEnergy_neg_iff hL, leftEnergy_nonneg_iff hL, Int.floor_lt, Int.le_floor]
  exact and_comm

/-- Only finitely many levels cross zero energy: the particle and hole sets of both chiral
sectors are finite. -/
theorem spectral_flow_sets_finite {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    (flowParticles (rightEnergy e L) A₀ A₁).Finite ∧ (flowHoles (rightEnergy e L) A₀ A₁).Finite ∧
      (flowParticles (leftEnergy e L) A₀ A₁).Finite ∧
        (flowHoles (leftEnergy e L) A₀ A₁).Finite := by
  rw [right_particles_eq hL, right_holes_eq hL, left_particles_eq hL, left_holes_eq hL]
  exact ⟨Finset.finite_toSet _, Finset.finite_toSet _, Finset.finite_toSet _,
    Finset.finite_toSet _⟩

/-- Right-moving spectral flow: the net right-moving charge after `A₀ → A₁` is
`⌈θ(A₀)⌉ − ⌈θ(A₁)⌉`. -/
theorem right_spectral_flow {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    flowNumber (rightEnergy e L) A₀ A₁ = ⌈fluxPhase e L A₀⌉ - ⌈fluxPhase e L A₁⌉ := by
  rw [flowNumber, right_particles_eq hL, right_holes_eq hL, Set.ncard_coe_finset,
    Set.ncard_coe_finset, Int.card_Ico, Int.card_Ico]
  omega

/-- Left-moving spectral flow: the net left-moving charge after `A₀ → A₁` is
`⌊θ(A₁)⌋ − ⌊θ(A₀)⌋`. -/
theorem left_spectral_flow {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    flowNumber (leftEnergy e L) A₀ A₁ = ⌊fluxPhase e L A₁⌋ - ⌊fluxPhase e L A₀⌋ := by
  rw [flowNumber, left_particles_eq hL, left_holes_eq hL, Set.ncard_coe_finset,
    Set.ncard_coe_finset, Int.card_Ioc, Int.card_Ioc]
  omega

private lemma two_fluxPhase_sub (e L A₀ A₁ : ℝ) :
    2 * (fluxPhase e L A₁ - fluxPhase e L A₀) = e * L * (A₁ - A₀) / Real.pi := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold fluxPhase
  field_simp

/-- Axial anomaly for an integer number of flux quanta: if `θ(A₁) − θ(A₀) = k ∈ ℤ`, the right
sector loses `k`, the left sector gains `k`, the axial charge changes by
`−2k = −eL(A₁ − A₀)/π` and the vector charge is conserved. -/
theorem axial_anomaly_integer_flux {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) (k : ℤ)
    (hFlux : fluxPhase e L A₁ - fluxPhase e L A₀ = k) :
    flowNumber (rightEnergy e L) A₀ A₁ = -k ∧ flowNumber (leftEnergy e L) A₀ A₁ = k ∧
      flowNumber (rightEnergy e L) A₀ A₁ + flowNumber (leftEnergy e L) A₀ A₁ = 0 ∧
      ((flowNumber (rightEnergy e L) A₀ A₁ - flowNumber (leftEnergy e L) A₀ A₁ : ℤ) : ℝ) =
        -(e * L * (A₁ - A₀) / Real.pi) := by
  have hθ : fluxPhase e L A₁ = fluxPhase e L A₀ + k := by linarith
  have hR : flowNumber (rightEnergy e L) A₀ A₁ = -k := by
    rw [right_spectral_flow hL, hθ, Int.ceil_add_intCast]; ring
  have hLft : flowNumber (leftEnergy e L) A₀ A₁ = k := by
    rw [left_spectral_flow hL, hθ, Int.floor_add_intCast]; ring
  refine ⟨hR, hLft, by rw [hR, hLft]; ring, ?_⟩
  rw [hR, hLft, ← two_fluxPhase_sub, hFlux]
  push_cast
  ring

/-- Axial anomaly for arbitrary flux change: the axial charge equals `−eL(A₁ − A₀)/π` up to an
error of less than two levels (one per chirality at each endpoint). -/
theorem axial_anomaly_bound {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    |((flowNumber (rightEnergy e L) A₀ A₁ - flowNumber (leftEnergy e L) A₀ A₁ : ℤ) : ℝ) +
        e * L * (A₁ - A₀) / Real.pi| < 2 := by
  rw [right_spectral_flow hL, left_spectral_flow hL, ← two_fluxPhase_sub]
  set x := fluxPhase e L A₀
  set y := fluxPhase e L A₁
  have hx1 := Int.floor_le x
  have hx2 := Int.lt_floor_add_one x
  have hx3 := Int.le_ceil x
  have hx4 := Int.ceil_lt_add_one x
  have hy1 := Int.floor_le y
  have hy2 := Int.lt_floor_add_one y
  have hy3 := Int.le_ceil y
  have hy4 := Int.ceil_lt_add_one y
  rw [abs_lt]
  push_cast
  constructor <;> linarith

/-- Vector-charge conservation: if neither endpoint has a level exactly at zero energy, the total
charge `N_R + N_L` of the state is zero for any change of `A`. -/
theorem vector_charge_conserved {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₀) (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    flowNumber (rightEnergy e L) A₀ A₁ + flowNumber (leftEnergy e L) A₀ A₁ = 0 := by
  have key : ∀ x : ℝ, (∀ n : ℤ, (n : ℝ) ≠ x) → ⌈x⌉ = ⌊x⌋ + 1 := by
    intro x hx
    have hlt : ⌊x⌋ < ⌈x⌉ := by
      have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx _)
      have h2 : x < (⌈x⌉ : ℝ) := lt_of_le_of_ne (Int.le_ceil x) (fun h => hx _ h.symm)
      exact_mod_cast h1.trans h2
    exact le_antisymm (Int.ceil_le_floor_add_one x) hlt
  rw [right_spectral_flow hL, left_spectral_flow hL, key _ hGap₀, key _ hGap₁]
  ring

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
  obtain ⟨-, -, hVec, hAx⟩ := axial_anomaly_integer_flux hL (A t₀) (A t₁) k hFlux
  have hFTC : ∫ t in t₀..t₁, -E t = A t₁ - A t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hField t) hInt.neg
  rw [intervalIntegral.integral_neg] at hFTC
  refine ⟨?_, hVec⟩
  rw [hAx]
  have hE : ∫ t in t₀..t₁, E t = -(A t₁ - A t₀) := by linarith
  rw [hE]
  ring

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
  rw [(axial_anomaly_electric_field hLz A E t₀ t₁ k hField hInt hFlux).1, hDeg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp


/-! ## Regularized charges: the 1+1 regularized trace -/

open Filter Topology

private lemma ceil_eq_floor_add_one_of_gap {θ : ℝ} (hθ : ∀ n : ℤ, (n : ℝ) ≠ θ) :
    ⌈θ⌉ = ⌊θ⌋ + 1 := by
  have h1 : (⌊θ⌋ : ℝ) < θ := lt_of_le_of_ne (Int.floor_le θ) (hθ _)
  have h2 : θ < (⌈θ⌉ : ℝ) := lt_of_le_of_ne (Int.le_ceil θ) (fun h => hθ _ h.symm)
  have hlt : ⌊θ⌋ < ⌈θ⌉ := by exact_mod_cast h1.trans h2
  exact le_antisymm (Int.ceil_le_floor_add_one θ) hlt

private lemma exp_geom (a x : ℝ) (j : ℕ) :
    Real.exp (-(a * (j + x))) = Real.exp (-(a * x)) * Real.exp (-a) ^ j := by
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  ring

/-- The symmetrically normal-ordered, exponentially regularized charge of the Dirac sea
`{n < ⌈θ⌉}` measured with weights `e^{−a|n − θ|}`: closed form by two geometric series. -/
private lemma vacuum_hasSum (θ : ℝ) (hθ : ∀ n : ℤ, (n : ℝ) ≠ θ) {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℤ => ((if n < ⌈θ⌉ then (1 : ℝ) else 0) - 1 / 2) *
        Real.exp (-(a * |(n : ℝ) - θ|)))
      ((Real.exp (-(a * Int.fract θ)) - Real.exp (-(a * (1 - Int.fract θ)))) /
        (2 * (1 - Real.exp (-a)))) := by
  set f := Int.fract θ with hfdef
  have hf0 : 0 ≤ f := Int.fract_nonneg θ
  have hf1 : f < 1 := Int.fract_lt_one θ
  have hθf : θ = ⌊θ⌋ + f := by rw [hfdef, Int.fract]; ring
  have hp := ceil_eq_floor_add_one_of_gap hθ
  set r := Real.exp (-a) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeo := hasSum_geometric_of_lt_one hr0 hr1
  rw [← (Equiv.addRight ⌈θ⌉).hasSum_iff]
  have hpos : HasSum (fun k : ℕ => (-(1 / 2) * Real.exp (-(a * (1 - f)))) * r ^ k)
      ((-(1 / 2) * Real.exp (-(a * (1 - f)))) * (1 - r)⁻¹) := hgeo.mul_left _
  have hneg : HasSum (fun k : ℕ => ((1 / 2) * Real.exp (-(a * f))) * r ^ k)
      (((1 / 2) * Real.exp (-(a * f))) * (1 - r)⁻¹) := hgeo.mul_left _
  have hsum := HasSum.of_nat_of_neg_add_one
    (f := (fun n : ℤ => ((if n < ⌈θ⌉ then (1 : ℝ) else 0) - 1 / 2) *
        Real.exp (-(a * |(n : ℝ) - θ|))) ∘ (Equiv.addRight ⌈θ⌉))
    (hpos.congr_fun ?_) (hneg.congr_fun ?_)
  · convert hsum using 1
    have hr1' : 1 - r ≠ 0 := by linarith
    field_simp
    ring
  · intro k
    simp only [Function.comp_apply, Equiv.coe_addRight]
    rw [ite_eq_right (by omega)]
    have habs : |(((k : ℤ) + ⌈θ⌉ : ℤ) : ℝ) - θ| = k + (1 - f) := by
      rw [abs_of_nonneg] <;> push_cast [hp] <;> [ring_nf; skip] <;> nlinarith [hθf]
    rw [habs, exp_geom]
    ring
  · intro k
    simp only [Function.comp_apply, Equiv.coe_addRight]
    rw [ite_eq_left (by omega)]
    have habs : |((-((k : ℤ) + 1) + ⌈θ⌉ : ℤ) : ℝ) - θ| = k + f := by
      rw [abs_of_nonpos] <;> push_cast [hp] <;> [ring_nf; skip] <;> nlinarith [hθf]
    rw [habs, exp_geom]
    ring

/-- The regularized vacuum part tends to `1/2 − {θ}` as the cutoff is removed. -/
private lemma vacuum_tendsto (f : ℝ) :
    Tendsto (fun a : ℝ => (Real.exp (-(a * f)) - Real.exp (-(a * (1 - f)))) /
        (2 * (1 - Real.exp (-a)))) (𝓝[>] 0) (𝓝 (1 / 2 - f)) := by
  have hφ : HasDerivAt (fun a : ℝ => Real.exp (-(a * f)) - Real.exp (-(a * (1 - f))))
      (1 - 2 * f) 0 := by
    have h1 := ((hasDerivAt_mul_const (x := (0 : ℝ)) f).neg).exp
    have h2 := ((hasDerivAt_mul_const (x := (0 : ℝ)) (1 - f)).neg).exp
    convert h1.sub h2 using 1
    simp
    ring
  have hψ : HasDerivAt (fun a : ℝ => 1 - Real.exp (-a)) 1 0 := by
    have h := ((hasDerivAt_neg (0 : ℝ)).exp).const_sub 1
    convert h using 1
    norm_num
  have hlim := (hφ.tendsto_slope_zero_right).div
    ((hψ.tendsto_slope_zero_right).const_mul 2) (by norm_num)
  have hval : (1 - 2 * f) / (2 * 1) = 1 / 2 - f := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt ht)
  simp only [Pi.div_apply, smul_eq_mul, zero_add, zero_mul, neg_zero, Real.exp_zero, sub_self,
    sub_zero]
  rw [mul_left_comm (2 : ℝ), mul_div_mul_left _ _ ht0]

private lemma finite_part_sum (m p : ℤ) :
    ∑ n ∈ Finset.Ico (min m p) (max m p),
        ((if n < m then (1 : ℝ) else 0) - (if n < p then 1 else 0)) = (m : ℝ) - p := by
  rcases le_total m p with hmp | hpm
  · rw [min_eq_left hmp, max_eq_right hmp]
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℝ))]
    · have hc : (((p - m).toNat : ℕ) : ℝ) = ((p - m : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, hc]
      push_cast
      ring
    · intro n hn
      rw [Finset.mem_Ico] at hn
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      ring
  · rw [min_eq_right hpm, max_eq_left hpm]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
    · have hc : (((m - p).toNat : ℕ) : ℝ) = ((m - p : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, hc]
      push_cast
      ring
    · intro n hn
      rw [Finset.mem_Ico] at hn
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      ring

/-- Regularized charge of the occupied set `{n < m}` measured from levels `n − θ`: the limit
`m − θ − 1/2` as the exponential cutoff is removed. -/
private lemma core_tendsto (m : ℤ) (θ : ℝ) (hθ : ∀ n : ℤ, (n : ℝ) ≠ θ) :
    Tendsto (fun a : ℝ => ∑' n : ℤ, ((if n < m then (1 : ℝ) else 0) - 1 / 2) *
        Real.exp (-(a * |(n : ℝ) - θ|))) (𝓝[>] 0) (𝓝 ((m : ℝ) - θ - 1 / 2)) := by
  set p := ⌈θ⌉ with hpdef
  set s := Finset.Ico (min m p) (max m p) with hs
  let D : ℝ → ℝ := fun a => ∑ n ∈ s, ((if n < m then (1 : ℝ) else 0) - (if n < p then 1 else 0)) *
    Real.exp (-(a * |(n : ℝ) - θ|))
  have hD : Tendsto D (𝓝[>] 0) (𝓝 ((m : ℝ) - p)) := by
    have hc : Continuous D := by fun_prop
    have h0 : D 0 = (m : ℝ) - p := by
      simp only [D, zero_mul, neg_zero, Real.exp_zero, mul_one]
      exact finite_part_sum m p
    rw [← h0]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsum := (vacuum_tendsto (Int.fract θ)).add hD
  have hlim : (1 / 2 - Int.fract θ) + ((m : ℝ) - p) = (m : ℝ) - θ - 1 / 2 := by
    rw [hpdef, ceil_eq_floor_add_one_of_gap hθ, Int.fract]
    push_cast
    ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hfin : HasSum (fun n : ℤ => ((if n < m then (1 : ℝ) else 0) - (if n < p then 1 else 0)) *
      Real.exp (-(a * |(n : ℝ) - θ|))) (D a) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [hs, Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
    rcases hn with hn | hn
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  have htot := (vacuum_hasSum θ hθ ha).add hfin
  rw [← htot.tsum_eq]
  congr 1
  funext n
  ring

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

private lemma abs_rightEnergy {e L : ℝ} (hL : 0 < L) (A : ℝ) (n : ℤ) :
    |rightEnergy e L A n| = 2 * Real.pi / L * |(n : ℝ) - fluxPhase e L A| := by
  have hc : 0 < 2 * Real.pi / L := by positivity
  have h : rightEnergy e L A n = 2 * Real.pi / L * ((n : ℝ) - fluxPhase e L A) := by
    unfold rightEnergy fluxPhase
    field_simp
  rw [h, abs_mul, abs_of_pos hc]

private lemma scale_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun δ : ℝ => δ * c) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h : Tendsto (fun δ : ℝ => δ * c) (𝓝 0) (𝓝 (0 * c)) := tendsto_id.mul_const c
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_pos hδ hc

/-- Regularized right-moving charge: as the cutoff is removed it tends to
`⌈θ(A₀)⌉ − θ(A₁) − 1/2`, a linear function of `A₁`, provided no right-moving level sits at
zero energy at `A₁`. -/
theorem regRightCharge_tendsto {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    Tendsto (regRightCharge e L A₀ A₁) (𝓝[>] 0)
      (𝓝 ((⌈fluxPhase e L A₀⌉ : ℝ) - fluxPhase e L A₁ - 1 / 2)) := by
  have hc : 0 < 2 * Real.pi / L := by positivity
  have h := (core_tendsto ⌈fluxPhase e L A₀⌉ _ hGap₁).comp (scale_tendsto hc)
  refine h.congr ?_
  intro δ
  simp only [Function.comp_apply, regRightCharge]
  congr 1
  funext n
  have hiff : rightEnergy e L A₀ n < 0 ↔ n < ⌈fluxPhase e L A₀⌉ :=
    (rightEnergy_neg_iff hL n).trans Int.lt_ceil.symm
  simp only [hiff, abs_rightEnergy hL, mul_assoc]

/-- Regularized left-moving charge: it tends to `θ(A₁) − ⌊θ(A₀)⌋ − 1/2`. -/
theorem regLeftCharge_tendsto {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    Tendsto (regLeftCharge e L A₀ A₁) (𝓝[>] 0)
      (𝓝 (fluxPhase e L A₁ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2)) := by
  have hc : 0 < 2 * Real.pi / L := by positivity
  have h := ((core_tendsto (⌊fluxPhase e L A₀⌋ + 1) _ hGap₁).comp (scale_tendsto hc)).neg
  have hval : -((((⌊fluxPhase e L A₀⌋ + 1 : ℤ) : ℝ)) - fluxPhase e L A₁ - 1 / 2) =
      fluxPhase e L A₁ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2 := by push_cast; ring
  rw [hval] at h
  refine h.congr ?_
  intro δ
  simp only [Function.comp_apply, regLeftCharge]
  rw [← tsum_neg]
  congr 1
  funext n
  have hle : |leftEnergy e L A₁ n| = |rightEnergy e L A₁ n| := by
    unfold leftEnergy rightEnergy; exact abs_neg _
  have hiff : leftEnergy e L A₀ n < 0 ↔ ¬ n < ⌊fluxPhase e L A₀⌋ + 1 := by
    rw [leftEnergy_neg_iff hL, not_lt, Int.add_one_le_iff, Int.floor_lt]
  simp only [hle, hiff, abs_rightEnergy hL, mul_assoc]
  split_ifs <;> ring

/-- Regularized vacuum axial charge (η-invariant form): for the Dirac sea at `A`, the
regularized `Q_R − Q_L` tends to `1 − 2{θ(A)}`, a periodic sawtooth in the flux. -/
theorem regularized_vacuum_axial_charge {e L : ℝ} (hL : 0 < L) (A : ℝ)
    (hGap : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A) :
    Tendsto (fun δ => regRightCharge e L A A δ - regLeftCharge e L A A δ) (𝓝[>] 0)
      (𝓝 (1 - 2 * Int.fract (fluxPhase e L A))) := by
  have h := (regRightCharge_tendsto hL A A hGap).sub (regLeftCharge_tendsto hL A A hGap)
  have hval : (⌈fluxPhase e L A⌉ : ℝ) - fluxPhase e L A - 1 / 2 -
      (fluxPhase e L A - (⌊fluxPhase e L A⌋ : ℝ) - 1 / 2) = 1 - 2 * Int.fract (fluxPhase e L A) := by
    rw [ceil_eq_floor_add_one_of_gap hGap, Int.fract]
    push_cast
    ring
  rw [hval] at h
  exact h

/-- Regularized axial anomaly for arbitrary flux: with the regularized trace, the axial charge
of the state that started as the Dirac sea at `A₀` changes by exactly `−eL(A₁ − A₀)/π`, with no
integrality assumption on the flux change. -/
theorem regularized_axial_anomaly {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₀) (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    Tendsto (regAxialChange e L A₀ A₁) (𝓝[>] 0) (𝓝 (-(e * L * (A₁ - A₀) / Real.pi))) := by
  have h := ((regRightCharge_tendsto hL A₀ A₁ hGap₁).sub
    (regLeftCharge_tendsto hL A₀ A₁ hGap₁)).sub
    ((regRightCharge_tendsto hL A₀ A₀ hGap₀).sub (regLeftCharge_tendsto hL A₀ A₀ hGap₀))
  have hval : (⌈fluxPhase e L A₀⌉ : ℝ) - fluxPhase e L A₁ - 1 / 2 -
      (fluxPhase e L A₁ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2) -
      ((⌈fluxPhase e L A₀⌉ : ℝ) - fluxPhase e L A₀ - 1 / 2 -
      (fluxPhase e L A₀ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2)) = -(e * L * (A₁ - A₀) / Real.pi) := by
    rw [← two_fluxPhase_sub]
    ring
  rw [hval] at h
  exact h

/-- Regularized vector charge: `Q_R + Q_L` of the evolved state tends to zero for every `A₁`
without a zero mode, independently of the flux. -/
theorem regularized_vector_charge {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₀) (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    Tendsto (fun δ => regRightCharge e L A₀ A₁ δ + regLeftCharge e L A₀ A₁ δ) (𝓝[>] 0)
      (𝓝 0) := by
  have h := (regRightCharge_tendsto hL A₀ A₁ hGap₁).add (regLeftCharge_tendsto hL A₀ A₁ hGap₁)
  have hval : (⌈fluxPhase e L A₀⌉ : ℝ) - fluxPhase e L A₁ - 1 / 2 +
      (fluxPhase e L A₁ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2) = 0 := by
    rw [ceil_eq_floor_add_one_of_gap hGap₀]
    push_cast
    ring
  rw [hval] at h
  exact h

/-- Regularized integrated anomaly: with `E = −dA/dt`, the regularized axial charge changes by
`(e/π) L ∫ E dt` for any field history whose endpoints have no zero mode. -/
theorem regularized_axial_anomaly_electric_field {e L : ℝ} (hL : 0 < L) (A E : ℝ → ℝ)
    (t₀ t₁ : ℝ) (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L (A t₀))
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L (A t₁)) :
    Tendsto (regAxialChange e L (A t₀) (A t₁)) (𝓝[>] 0)
      (𝓝 (e / Real.pi * L * ∫ t in t₀..t₁, E t)) := by
  have hFTC : ∫ t in t₀..t₁, -E t = A t₁ - A t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hField t) hInt.neg
  rw [intervalIntegral.integral_neg] at hFTC
  have hE : ∫ t in t₀..t₁, E t = -(A t₁ - A t₀) := by linarith
  have hval : e / Real.pi * L * ∫ t in t₀..t₁, E t = -(e * L * (A t₁ - A t₀) / Real.pi) := by
    rw [hE]
    ring
  rw [hval]
  exact regularized_axial_anomaly hL (A t₀) (A t₁) hGap₀ hGap₁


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
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : e * B * Ly = 2 * Real.pi * N / Lx := by
    field_simp
    linarith [hFlux]
  have hx : ∀ j : ℤ, 2 * Real.pi * j / (e * B * Ly) = j * Lx / N := by
    intro j
    rw [hK]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have hset : landauGuidingCentres e B Lx Ly = ↑(Finset.Ico (0 : ℤ) N) := by
    ext j
    simp only [landauGuidingCentres, Set.mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico, hx]
    rw [div_nonneg_iff, div_lt_iff₀ hNr]
    constructor
    · rintro ⟨hnn, hlt⟩
      have hj0 : (0 : ℝ) ≤ j := by
        rcases hnn with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact nonneg_of_mul_nonneg_left h1 hLx
        · linarith
      have hjN : (j : ℝ) < N := lt_of_mul_lt_mul_right (by linarith) hLx.le
      exact ⟨by exact_mod_cast hj0, by exact_mod_cast hjN⟩
    · rintro ⟨hj0, hjN⟩
      have hj0' : (0 : ℝ) ≤ j := by exact_mod_cast hj0
      have hjN' : (j : ℝ) < N := by exact_mod_cast hjN
      exact ⟨Or.inl ⟨mul_nonneg hj0' hLx.le, hNr.le⟩, by nlinarith⟩
  rw [hset, Set.ncard_coe_finset, Int.card_Ico]
  simp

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
  have hDeg : (((landauGuidingCentres e B Lx Ly).ncard : ℕ) : ℝ) =
      e * B * Lx * Ly / (2 * Real.pi) := by
    rw [landau_degeneracy hLx N hN hFluxB, hFluxB]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  exact axial_anomaly_landau_sector hLz _ hDeg A E t₀ t₁ k hField hInt hFlux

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
  have h := (regularized_axial_anomaly_electric_field hLz A E t₀ t₁ hField hInt hGap₀
    hGap₁).const_mul ((landauGuidingCentres e B Lx Ly).ncard : ℝ)
  have hval : ((landauGuidingCentres e B Lx Ly).ncard : ℝ) *
      (e / Real.pi * Lz * ∫ t in t₀..t₁, E t) =
      e ^ 2 * B * (Lx * Ly * Lz) / (2 * Real.pi ^ 2) * ∫ t in t₀..t₁, E t := by
    rw [landau_degeneracy hLx N hN hFluxB]
    have hNval : (N : ℝ) = e * B * Lx * Ly / (2 * Real.pi) := by
      rw [hFluxB]; field_simp
    rw [hNval]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hval] at h
  exact h

/-! ## Chirality of the lowest Landau level (ladder algebra) -/

open scoped InnerProductSpace

/-- Right-handed Weyl Hamiltonian in a constant magnetic field along `z`, in the ladder form
`H = p_z σ_z + κ (σ₊ a† + σ₋ a)`, `κ = √(2eB)`, acting on two-component states `(u, v)`:
`H(u, v) = (p_z u + κ a† v, κ a u − p_z v)`. -/
def weylLandauHamiltonian {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (p κ : ℝ) (a ad : V →ₗ[ℂ] V) (ψ : V × V) : V × V :=
  ((p : ℂ) • ψ.1 + (κ : ℂ) • ad ψ.2, (κ : ℂ) • a ψ.1 - (p : ℂ) • ψ.2)

private lemma ladder_kernel_ad {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ)
    (hComm : ∀ v : V, a (ad v) - ad (a v) = v) (v : V) (hv : ad v = 0) : v = 0 := by
  have h := hComm v
  rw [hv, map_zero, zero_sub] at h
  have h1 : ⟪v, v⟫_ℂ = -⟪a v, a v⟫_ℂ := by
    calc ⟪v, v⟫_ℂ = ⟪-ad (a v), v⟫_ℂ := by rw [h]
      _ = -⟪ad (a v), v⟫_ℂ := inner_neg_left _ _
      _ = -(starRingEnd ℂ) ⟪v, ad (a v)⟫_ℂ := by rw [inner_conj_symm]
      _ = -(starRingEnd ℂ) ⟪a v, a v⟫_ℂ := by rw [hAdj]
      _ = -⟪a v, a v⟫_ℂ := by rw [inner_conj_symm]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖v‖ ^ 2 = -‖a v‖ ^ 2 := by exact_mod_cast h1
  have h3 : ‖v‖ = 0 := by nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖a v‖, norm_nonneg v]
  exact norm_eq_zero.mp h3

/-- The lowest Landau level is chiral: a state `(u, 0)` with `a u = 0` has energy exactly
`+p_z` (one branch, crossing zero as `p_z` changes sign). -/
theorem weyl_lll_chiral_branch {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (p κ : ℝ) (a ad : V →ₗ[ℂ] V) (u : V) (hLLL : a u = 0) :
    weylLandauHamiltonian p κ a ad (u, 0) = (p : ℂ) • (u, (0 : V)) := by
  simp [weylLandauHamiltonian, hLLL]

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
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  refine ⟨fun u ε hu hEig => ?_, fun v ε hv hEig => ?_⟩
  · simp only [weylLandauHamiltonian, map_zero, smul_zero, add_zero, sub_zero, Prod.smul_mk,
      Prod.mk.injEq] at hEig
    obtain ⟨h1, h2⟩ := hEig
    have hε : ((p : ℂ) - ε) • u = 0 := by rw [sub_smul, h1, sub_self]
    refine ⟨?_, ?_⟩
    · rcases smul_eq_zero.mp hε with h | h
      · exact (sub_eq_zero.mp h).symm
      · exact absurd h hu
    · rcases smul_eq_zero.mp h2 with h | h
      · exact absurd h hκc
      · exact h
  · simp only [weylLandauHamiltonian, map_zero, smul_zero, zero_add, zero_sub, Prod.smul_mk,
      Prod.mk.injEq] at hEig
    obtain ⟨h1, -⟩ := hEig
    rcases smul_eq_zero.mp h1 with h | h
    · exact hκc h
    · exact hv (ladder_kernel_ad a ad hAdj hComm v h)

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
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  simp only [weylLandauHamiltonian, Prod.smul_mk, Prod.mk.injEq] at hEig
  obtain ⟨e1, e2⟩ := hEig
  have had : (κ : ℂ) • ad v = ((ε - p : ℝ) : ℂ) • u := by
    rw [Complex.ofReal_sub, sub_smul, ← e1]; abel
  have hau : (κ : ℂ) • a u = ((ε + p : ℝ) : ℂ) • v := by
    rw [Complex.ofReal_add, add_smul, ← e2]; abel
  -- (ε + p)‖v‖² = (ε − p)‖u‖² from adjointness
  have hkey : (ε + p) * ‖v‖ ^ 2 = (ε - p) * ‖u‖ ^ 2 := by
    have h1 : ⟪(κ : ℂ) • a u, v⟫_ℂ = ⟪u, (κ : ℂ) • ad v⟫_ℂ := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hAdj]
    rw [hau, had, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : (((ε + p) * ‖v‖ ^ 2 : ℝ) : ℂ) = (((ε - p) * ‖u‖ ^ 2 : ℝ) : ℂ) := by
      push_cast at h1 ⊢
      exact h1
    exact Complex.ofReal_injective h2
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  have hsum : ε + p ≠ 0 := by
    intro h0
    have hdiff : ε - p = 0 := by
      rw [h0, zero_mul] at hkey
      rcases mul_eq_zero.mp hkey.symm with h | h
      · exact h
      · exact absurd h hu2.ne'
    have hzero : ad v = 0 := by
      rw [hdiff, Complex.ofReal_zero, zero_smul] at had
      rcases smul_eq_zero.mp had with h | h
      · exact absurd h hκc
      · exact h
    exact hv (ladder_kernel_ad a ad hAdj hComm v hzero)
  have hprod : 0 < (ε + p) * (ε - p) := by
    have h1 : (ε + p) * (ε - p) * ‖u‖ ^ 2 = (ε + p) ^ 2 * ‖v‖ ^ 2 := by
      rw [mul_assoc, ← hkey]; ring
    have h2 : 0 < (ε + p) ^ 2 * ‖v‖ ^ 2 := mul_pos (by positivity) hv2
    rw [← h1] at h2
    exact pos_of_mul_pos_left h2 hu2.le
  have hdiff : ε - p ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod; exact lt_irrefl _ hprod
  refine ⟨by nlinarith, (((ε - p : ℝ) : ℂ) • u, -(((ε + p : ℝ) : ℂ) • v)), ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst h
    simp only [Prod.fst_zero] at h1
    rcases smul_eq_zero.mp h1 with h | h
    · exact hdiff (by exact_mod_cast h)
    · exact hu h
  · simp only [weylLandauHamiltonian, Prod.smul_mk, Prod.mk.injEq, map_neg, map_smul]
    constructor
    · rw [smul_neg, smul_comm (κ : ℂ), had]
      simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_add]
      module
    · rw [smul_comm (κ : ℂ), hau]
      simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_add]
      module


/-! ## Ladder form from the `Π`-algebra -/

/-- Landau gauge: with canonical commutators `[x, p_x] = i`, `[x, p_y] = 0`, `[p_x, p_y] = 0` and
the kinetic momenta `Π_x = p_x`, `Π_y = p_y − eB x` (vector potential `A_y = Bx`), the
kinetic momenta satisfy `[Π_x, Π_y] = i eB`. -/
theorem landau_gauge_pi_commutator {R : Type*} [Ring R] [Algebra ℂ R] (x px py : R) (eB : ℝ)
    (hXP : x * px - px * x = Complex.I • 1) (hXPy : x * py - py * x = 0)
    (hPP : px * py - py * px = 0) :
    px * (py - (eB : ℂ) • x) - (py - (eB : ℂ) • x) * px = (Complex.I * eB) • 1 := by
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  linear_combination (norm := module) hPP + (eB : ℂ) • hXP + 0 • hXPy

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
  set c : ℂ := (((Real.sqrt (2 * eB))⁻¹ : ℝ) : ℂ) with hc
  refine ⟨fun u v => ?_, fun v => ?_⟩
  · simp only [ladderLower, ladderRaise, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      hSymX, hSymY, Complex.conj_ofReal, Complex.conj_I]
    ring
  · have hcc : c * c * ((2 * eB : ℝ) : ℂ) = 1 := by
      rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      have hs : Real.sqrt (2 * eB) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp
      rw [Real.sq_sqrt (by linarith)]
    have hOp : ladderLower Px Py eB * ladderRaise Px Py eB -
        ladderRaise Px Py eB * ladderLower Px Py eB = 1 := by
      have hXY : (Px + Complex.I • Py) * (Px - Complex.I • Py) -
          (Px - Complex.I • Py) * (Px + Complex.I • Py) = ((2 * eB : ℝ) : ℂ) • 1 := by
        have hComm' : ((-2 : ℂ) * Complex.I) • (Px * Py - Py * Px) = ((2 * eB : ℝ) : ℂ) • 1 := by
          rw [hComm, smul_smul]
          congr 1
          push_cast
          ring_nf
          rw [Complex.I_sq]
          ring
        simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
        linear_combination (norm := module) hComm'
      simp only [ladderLower, ladderRaise, smul_mul_smul_comm, ← smul_sub, hXY, smul_smul]
      rw [← hc, hcc, one_smul]
    have h := LinearMap.congr_fun hOp v
    simpa only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self] using h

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
  have hs : Real.sqrt (2 * eB) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hk : ((Real.sqrt (2 * eB) : ℝ) : ℂ) * (((Real.sqrt (2 * eB))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs, Complex.ofReal_one]
  simp only [pauliHamiltonian, weylLandauHamiltonian, ladderLower, ladderRaise, hPz,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_smul, hk, one_smul]
  ext
  · simp only
    abel
  · simp only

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
  obtain ⟨hAdj, hCom⟩ := pi_ladder_algebra Px Py eB hB hSymX hSymY hComm
  have hκ : Real.sqrt (2 * eB) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hEq := pauli_eq_ladder_form Px Py Pz eB p hB hPz
  obtain ⟨hSingle, hNo⟩ := weyl_single_chirality_only_lll p _ hκ _ _ hAdj hCom
  refine ⟨fun u ε hu hEig => ?_, fun v ε hv => ?_, fun u v ε hu hv hEig => ?_⟩
  · rw [hEq] at hEig
    obtain ⟨hε, ha⟩ := hSingle u ε hu hEig
    refine ⟨hε, ?_⟩
    have hs : (((Real.sqrt (2 * eB))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero hκ
    simp only [ladderLower, LinearMap.smul_apply, LinearMap.add_apply] at ha
    rcases smul_eq_zero.mp ha with h | h
    · exact absurd h hs
    · simpa using h
  · rw [hEq]; exact hNo v ε hv
  · rw [hEq] at hEig
    obtain ⟨hlt, χ, hχ, hχEig⟩ := weyl_higher_levels_paired p _ hκ _ _ hAdj hCom u v hu hv ε hEig
    exact ⟨hlt, χ, hχ, by rw [hEq]; exact hχEig⟩

end Coelestis.ParticlePhysics
