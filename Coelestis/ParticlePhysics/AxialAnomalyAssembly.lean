import Coelestis.ParticlePhysics.AxialAnomalySpectralFlow
import Coelestis.ParticlePhysics.AxialAnomalyFujikawa
import Coelestis.ParticlePhysics.AxialAnomalyIndex
import Coelestis.ParticlePhysics.AxialAnomalyTorusLLL
import Coelestis.ParticlePhysics.AxialAnomalyTwoPlane
import Coelestis.ParticlePhysics.AxialAnomalyFourDimKernel
import Coelestis.ParticlePhysics.AxialAnomalyTorusL2Index
import Coelestis.ParticlePhysics.AxialAnomalyT4CellL2

/-!
# Axial anomaly: assembly of the PP-10 modules

Theory: the Adler–Bell–Jackiw anomaly for constant abelian fields, assembled from the
spectral-flow derivation (`AxialAnomalySpectralFlow`), the local Fujikawa form
(`AxialAnomalyFujikawa`, chiral traces of assumed Seeley–DeWitt coefficients) and the index
derivation (`AxialAnomalyIndex` and the torus modules imported below).

Setting. A planar Dirac operator in a constant magnetic field `B` on a torus `Lₓ × L_y` with
flux quantum number `N` (`eBLₓL_y = 2πN`), presented by its ladder operators `a`, `a†`
(`[a, a†] = 1`, adjoint) with `D̸² = λ a†a` on chirality `+` and `λ aa†` on chirality `−`.

Results.
* The chirality-weighted heat sum over Landau levels, `Σ_m e^{−sλm}(dim E₊(m) − dim E₋(m))`, is
  the same for every `s`, `λ` and level cutoff, and equals `eBLₓL_y/2π = ∫(e/2π)F`, the
  two-dimensional anomaly integral, once the lowest Landau level has dimension `N`; it then
  also equals the guiding-centre count used in the spectral-flow modules.
* Given magnetic translations on the lowest Landau level obeying the clock–shift relation with
  `ω` a primitive `N`-th root of unity, `N ∣ dim ker a`, so a nonzero lowest Landau level has at
  least `N` states.
* Euclidean four dimensions with constant fields in two orthogonal planes (`F₁₂ = B₁`,
  `F₃₄ = B₂`, `ε₁₂₃₄ = 1`): the product system (energies add, chiralities multiply) has the
  product heat sum `N₁N₂ = (e²/32π²) ε^{μνρσ}F_{μν}F_{ρσ} · V` with `εFF = 8B₁B₂` and
  `V = L₁L₂L₃L₄`.

* Concrete torus (`AxialAnomalyTorusLLL`): for the differential operator `a = ∂ₓ + i∂_y + eBx`
  on `C¹` functions with the magnetic boundary conditions, `dim ker a = N` is a theorem (theta
  states and Fourier analysis). `torus_index_eq_flux_concrete` uses it to discharge the
  dimension hypothesis of `torus_index_eq_flux` for any ladder whose `ker a` is linearly
  isomorphic to that concrete kernel.

* Differential operators (`AxialAnomalyTorusDirac`, `AxialAnomalyTwoPlane`): the planar
  Dirac operator `σ₁πₓ + σ₂π_y` squares to `diag(a†a, aa†)` with `[a, a†] = 2eB`, has
  `dim ker D̸₊ = N`, `dim ker D̸₋ = 0` on the magnetic torus (`anomaly_index_differential`), and on
  `T² × T²` the products of planar zero modes give `N₁N₂ = (e²/32π²)(8bc)V` zero modes of
  chirality `+` (`anomaly_index_four_dim`).

* Four dimensions, all zero modes (`AxialAnomalyFourDimKernel`, `AxialAnomalyTorusL2`):
  `ker D̸₄ = ker D̸₁ ⊗ ker D̸₂` on smooth spinors, of dimension `N₁N₂` and chirality `+`
  (`torus_four_dim_all_zero_modes`).
* `L²` and self-adjointness (`AxialAnomalyTorusL2Index`): on `L²(T²)` the Dirac operator is
  essentially self-adjoint with exactly `N` zero modes of chirality `+`
  (`torus_l2_zero_modes_unconditional`); on `L²(T²) ⊗̂ L²(T²)`, `D̸₄` is essentially self-adjoint
  with `N₁N₂` zero modes (`torus_four_dim_l2_zero_modes`).
* Functions on `T⁴` (`AxialAnomalyT4CellL2`): `L²(T²) ⊗̂ L²(T²)` is isometric to `L²` of the
  `T⁴` cell, and there `D̸₄` is essentially self-adjoint with `N₁N₂` zero modes
  (`torus_four_dim_cell_zero_modes`), all of chirality `+`
  (`torus_four_dim_cell_zero_modes_chiral`).

`four_dim_index_product` (product of two finite heat sums, with the planar indices as
hypotheses) and `torus_index_eq_flux_concrete` (conditional on a linear isomorphism `eqv`) are
superseded by the unconditional zero-mode theorems above and are kept as earlier forms.

Named inputs, still assumed: for the local density of `AxialAnomalyFujikawa`, the Fujikawa
identity `∂_μ j₅^μ = −2 lim tr[γ⁵ K_s(x, x)]` (not formalized: no current is defined) and the
Seeley–DeWitt expansion of `K_s` (a hypothesis). For the Berezin form of `AxialAnomalyIndex`, the
continuum fermion measure is not constructed; only its mode truncations are used, and their
cutoff limit is that of a constant sequence. Not covered: non-constant fields.

Proposition wrappers. The namespace `Coelestis.ParticlePhysics.AxialAnomaly` at the end of this
file re-exposes, one theorem per catalogue proposition PP-10.3–PP-10.93, the results of the
component modules with their hypotheses unchanged (each docstring names the proposition and the
component theorem). PP-10.47, .48, .49, .58, .66 and .67 are the theorems of this file above.
PP-10.10, .49 and .58 are superseded earlier forms; PP-10.28 and .32 assume the Seeley–DeWitt
expansion as the hypothesis `hHeat` (key step assumed).

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open scoped InnerProductSpace
open Module.End

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Two-dimensional index theorem for a constant field on the torus: the heat sum equals the
anomaly integral `eBLₓL_y/2π` and the guiding-centre count, for every `s`, `λ` and cutoff. -/
theorem torus_index_eq_flux (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ)
    (hComm : ∀ v : V, a (ad v) - ad (a v) = v) [FiniteDimensional ℂ (LinearMap.ker a)]
    {e B Lx Ly : ℝ} (hLx : 0 < Lx) (N : ℕ) (hN : 0 < N)
    (hFlux : e * B * Lx * Ly = 2 * Real.pi * N)
    (hLLL : Module.finrank ℂ (LinearMap.ker a) = N) (s lam : ℝ) (M : ℕ) :
    (∑ m ∈ Finset.range (M + 1), Real.exp (-(s * lam * m)) *
        ((Module.finrank ℂ (eigenspace (ad * a) (m : ℂ)) : ℝ) -
          Module.finrank ℂ (eigenspace (a * ad) (m : ℂ)))) = e * B * Lx * Ly / (2 * Real.pi) ∧
    (∑ m ∈ Finset.range (M + 1), Real.exp (-(s * lam * m)) *
        ((Module.finrank ℂ (eigenspace (ad * a) (m : ℂ)) : ℝ) -
          Module.finrank ℂ (eigenspace (a * ad) (m : ℂ)))) =
      (landauGuidingCentres e B Lx Ly).ncard := by
  rw [landau_heat_supertrace a ad hAdj hComm, hLLL, landau_degeneracy hLx N hN hFlux, hFlux]
  refine ⟨?_, rfl⟩
  field_simp

/-- A nonzero lowest Landau level carrying magnetic translations with the clock–shift relation
for a primitive `N`-th root of unity has at least `N` states (and a multiple of `N`). -/
theorem torus_lll_lower_bound (a : V →ₗ[ℂ] V) [FiniteDimensional ℂ (LinearMap.ker a)]
    (N : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω N)
    (T₁ T₂ : LinearMap.ker a →ₗ[ℂ] LinearMap.ker a) (hUnit₁ : IsUnit T₁) (hUnit₂ : IsUnit T₂)
    (hClock : T₁ * T₂ = ω • (T₂ * T₁)) (hNonzero : LinearMap.ker a ≠ ⊥) :
    N ∣ Module.finrank ℂ (LinearMap.ker a) ∧ N ≤ Module.finrank ℂ (LinearMap.ker a) := by
  have hdvd := clock_shift_finrank_dvd N ω hω T₁ T₂ hUnit₁ hUnit₂ hClock
  refine ⟨hdvd, Nat.le_of_dvd ?_ hdvd⟩
  rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  exact hNonzero

/-- Product heat-sum identity (earlier form, superseded by `torus_four_dim_cell_zero_modes`).
Four-dimensional constant-field index as a product of two planar indices. With level
degeneracy differences `d₁`, `d₂` whose heat sums are the planar indices `N₁`, `N₂` for every
`s`, the product system (energies `λ₁m₁ + λ₂m₂`, chirality the product) has heat sum
`N₁N₂ = (e²/32π²)(8B₁B₂)L₁L₂L₃L₄`, the integral of the Euclidean Pontryagin density. -/
theorem four_dim_index_product (d₁ d₂ : ℕ → ℝ) (lam₁ lam₂ : ℝ) (M₁ M₂ : ℕ)
    {e B₁ B₂ L₁ L₂ L₃ L₄ : ℝ} (N₁ N₂ : ℕ)
    (hFlux₁ : e * B₁ * L₁ * L₂ = 2 * Real.pi * N₁) (hFlux₂ : e * B₂ * L₃ * L₄ = 2 * Real.pi * N₂)
    (hIndex₁ : ∀ s : ℝ, ∑ m ∈ Finset.range (M₁ + 1), Real.exp (-(s * lam₁ * m)) * d₁ m = N₁)
    (hIndex₂ : ∀ s : ℝ, ∑ m ∈ Finset.range (M₂ + 1), Real.exp (-(s * lam₂ * m)) * d₂ m = N₂)
    (s : ℝ) :
    ∑ m₁ ∈ Finset.range (M₁ + 1), ∑ m₂ ∈ Finset.range (M₂ + 1),
        Real.exp (-(s * (lam₁ * m₁ + lam₂ * m₂))) * (d₁ m₁ * d₂ m₂) =
      e ^ 2 / (32 * Real.pi ^ 2) * (8 * B₁ * B₂) * (L₁ * L₂ * L₃ * L₄) := by
  have hsplit : ∀ m₁ m₂ : ℕ, Real.exp (-(s * (lam₁ * m₁ + lam₂ * m₂))) * (d₁ m₁ * d₂ m₂) =
      (Real.exp (-(s * lam₁ * m₁)) * d₁ m₁) * (Real.exp (-(s * lam₂ * m₂)) * d₂ m₂) := by
    intro m₁ m₂
    rw [show -(s * (lam₁ * m₁ + lam₂ * m₂)) = -(s * lam₁ * m₁) + -(s * lam₂ * m₂) by ring,
      Real.exp_add]
    ring
  simp only [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, hIndex₁, hIndex₂]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h : e ^ 2 / (32 * Real.pi ^ 2) * (8 * B₁ * B₂) * (L₁ * L₂ * L₃ * L₄) =
      (e * B₁ * L₁ * L₂) * (e * B₂ * L₃ * L₄) / (4 * Real.pi ^ 2) := by
    field_simp
    ring
  rw [h, hFlux₁, hFlux₂]
  field_simp
  ring

/-- Conditional form (superseded by `anomaly_index_differential` and
`torus_l2_zero_modes_unconditional`; the isomorphism `eqv` is a hypothesis).
Two-dimensional index theorem with the lowest-Landau-level dimension derived. If `ker a` of
a ladder system is linearly isomorphic to the lowest Landau level of the concrete torus operator
`∂ₓ + i∂_y + eBx` with flux `N`, the heat sum equals `eBLₓL_y/2π` for every `s`, `λ` and cutoff:
`dim ker a = N` comes from `torusLLL_finrank` instead of a hypothesis. -/
theorem torus_index_eq_flux_concrete (a ad : V →ₗ[ℂ] V)
    (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ) (hComm : ∀ v : V, a (ad v) - ad (a v) = v)
    {e B Lx Ly : ℝ} (hK : 0 < e * B) (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : e * B * Lx * Ly = 2 * Real.pi * N)
    (eqv : LinearMap.ker a ≃ₗ[ℂ] torusLLL (e * B) Lx Ly) (s lam : ℝ) (M : ℕ) :
    (∑ m ∈ Finset.range (M + 1), Real.exp (-(s * lam * m)) *
        ((Module.finrank ℂ (eigenspace (ad * a) (m : ℂ)) : ℝ) -
          Module.finrank ℂ (eigenspace (a * ad) (m : ℂ)))) = e * B * Lx * Ly / (2 * Real.pi) := by
  obtain ⟨hfd, hdim⟩ := torusLLL_finrank hK hLy N hN hFlux
  have : FiniteDimensional ℂ (LinearMap.ker a) := Module.Finite.equiv eqv.symm
  exact (torus_index_eq_flux a ad hAdj hComm hLx N hN hFlux
    (eqv.finrank_eq.trans hdim) s lam M).1

/-- Two-dimensional index of the torus Dirac operator, derived for the differential operator:
`dim ker D̸₊ − dim ker D̸₋ = eBLₓL_y/2π`. -/
theorem anomaly_index_differential {e B Lx Ly : ℝ} (hK : 0 < e * B) (hLy : 0 < Ly) (N : ℕ)
    (hN : 0 < N) (hFlux : e * B * Lx * Ly = 2 * Real.pi * N) :
    ((Module.finrank ℂ (LinearMap.ker (torusDiracPlus (e * B) Lx Ly)) : ℝ) -
        Module.finrank ℂ (LinearMap.ker (torusDiracMinus (e * B) Lx Ly))) =
      e * B * Lx * Ly / (2 * Real.pi) :=
  (torus_dirac_index hK hLy N hN hFlux).2.2

set_option synthInstance.maxHeartbeats 400000 in
/-- Four-dimensional constant-field zero modes on `T² × T²` (`F₀₁ = b`, `F₂₃ = c`): the
products of planar zero modes span `N₁N₂ = (e²/32π²)(8bc)L₀L₁L₂L₃` dimensions. -/
theorem anomaly_index_four_dim {e b c L₀ L₁ L₂ L₃ : ℝ} (hb : 0 < e * b) (hc : 0 < e * c)
    (hL₁ : 0 < L₁) (hL₃ : 0 < L₃) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : e * b * L₀ * L₁ = 2 * Real.pi * N₁) (hFlux₂ : e * c * L₂ * L₃ = 2 * Real.pi * N₂) :
    Module.finrank ℂ (productZeroModes (smoothDirac (e * b) L₀ L₁) (smoothDirac (e * c) L₂ L₃)) =
        N₁ * N₂ ∧
      ((N₁ * N₂ : ℕ) : ℝ) = e ^ 2 / (32 * Real.pi ^ 2) * (8 * b * c) * (L₀ * L₁ * L₂ * L₃) := by
  obtain ⟨-, -, hdim, -, hval⟩ :=
    torus_four_dim_zero_modes hb hc hL₁ hL₃ N₁ N₂ hN₁ hN₂ hFlux₁ hFlux₂
  refine ⟨hdim, ?_⟩
  rw [hval]
  ring

end Coelestis.ParticlePhysics

namespace Coelestis.ParticlePhysics.AxialAnomaly

section
open MeasureTheory

/-- PP-10.3: Finitely many levels cross zero under a change of constant gauge potential

Re-exposes `Coelestis.ParticlePhysics.spectral_flow_sets_finite` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem spectral_flow_sets_finite {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    (flowParticles (rightEnergy e L) A₀ A₁).Finite ∧ (flowHoles (rightEnergy e L) A₀ A₁).Finite ∧
      (flowParticles (leftEnergy e L) A₀ A₁).Finite ∧
        (flowHoles (leftEnergy e L) A₀ A₁).Finite := by
  intros; apply _root_.Coelestis.ParticlePhysics.spectral_flow_sets_finite (e := e) (L := L) (hL := hL) (A₀ := A₀) (A₁ := A₁) <;> assumption

end

section
open MeasureTheory

/-- PP-10.4: Right-moving spectral flow: net charge ⌈θ₀⌉ − ⌈θ₁⌉ with θ = eAL/2π

Re-exposes `Coelestis.ParticlePhysics.right_spectral_flow` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem right_spectral_flow {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    flowNumber (rightEnergy e L) A₀ A₁ = ⌈fluxPhase e L A₀⌉ - ⌈fluxPhase e L A₁⌉ := by
  intros; apply _root_.Coelestis.ParticlePhysics.right_spectral_flow (e := e) (L := L) (hL := hL) (A₀ := A₀) (A₁ := A₁) <;> assumption

end

section
open MeasureTheory

/-- PP-10.5: Left-moving spectral flow: net charge ⌊θ₁⌋ − ⌊θ₀⌋

Re-exposes `Coelestis.ParticlePhysics.left_spectral_flow` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem left_spectral_flow {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    flowNumber (leftEnergy e L) A₀ A₁ = ⌊fluxPhase e L A₁⌋ - ⌊fluxPhase e L A₀⌋ := by
  intros; apply _root_.Coelestis.ParticlePhysics.left_spectral_flow (e := e) (L := L) (hL := hL) (A₀ := A₀) (A₁ := A₁) <;> assumption

end

section
open MeasureTheory

/-- PP-10.6: 1+1 axial anomaly for integer flux change: ΔQ₅ = −eLΔA/π with conserved vector charge

Re-exposes `Coelestis.ParticlePhysics.axial_anomaly_integer_flux` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem axial_anomaly_integer_flux {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) (k : ℤ)
    (hFlux : fluxPhase e L A₁ - fluxPhase e L A₀ = k) :
    flowNumber (rightEnergy e L) A₀ A₁ = -k ∧ flowNumber (leftEnergy e L) A₀ A₁ = k ∧
      flowNumber (rightEnergy e L) A₀ A₁ + flowNumber (leftEnergy e L) A₀ A₁ = 0 ∧
      ((flowNumber (rightEnergy e L) A₀ A₁ - flowNumber (leftEnergy e L) A₀ A₁ : ℤ) : ℝ) =
        -(e * L * (A₁ - A₀) / Real.pi) := by
  intros; apply _root_.Coelestis.ParticlePhysics.axial_anomaly_integer_flux (e := e) (L := L) (hL := hL) (A₀ := A₀) (A₁ := A₁) (k := k) (hFlux := hFlux) <;> assumption

end

section
open MeasureTheory

/-- PP-10.7: Axial charge within two levels of −eLΔA/π for arbitrary flux change

Re-exposes `Coelestis.ParticlePhysics.axial_anomaly_bound` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem axial_anomaly_bound {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    |((flowNumber (rightEnergy e L) A₀ A₁ - flowNumber (leftEnergy e L) A₀ A₁ : ℤ) : ℝ) +
        e * L * (A₁ - A₀) / Real.pi| < 2 := by
  intros; apply _root_.Coelestis.ParticlePhysics.axial_anomaly_bound (e := e) (L := L) (hL := hL) (A₀ := A₀) (A₁ := A₁) <;> assumption

end

section
open MeasureTheory

/-- PP-10.8: Vector charge conservation when no endpoint zero mode exists

Re-exposes `Coelestis.ParticlePhysics.vector_charge_conserved` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem vector_charge_conserved {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₀) (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    flowNumber (rightEnergy e L) A₀ A₁ + flowNumber (leftEnergy e L) A₀ A₁ = 0 := by
  intros; apply _root_.Coelestis.ParticlePhysics.vector_charge_conserved (e := e) (L := L) (hL := hL) (A₀ := A₀) (A₁ := A₁) (hGap₀ := hGap₀) (hGap₁ := hGap₁) <;> assumption

end

section
open MeasureTheory

/-- PP-10.9: Integrated 1+1 axial anomaly ΔQ₅ = (e/π) L ∫E dt by spectral flow

Re-exposes `Coelestis.ParticlePhysics.axial_anomaly_electric_field` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem axial_anomaly_electric_field {e L : ℝ} (hL : 0 < L) (A E : ℝ → ℝ) (t₀ t₁ : ℝ) (k : ℤ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hFlux : fluxPhase e L (A t₁) - fluxPhase e L (A t₀) = k) :
    ((flowNumber (rightEnergy e L) (A t₀) (A t₁) -
        flowNumber (leftEnergy e L) (A t₀) (A t₁) : ℤ) : ℝ) =
        e / Real.pi * L * ∫ t in t₀..t₁, E t ∧
      flowNumber (rightEnergy e L) (A t₀) (A t₁) + flowNumber (leftEnergy e L) (A t₀) (A t₁) = 0 := by
  intros; apply _root_.Coelestis.ParticlePhysics.axial_anomaly_electric_field (e := e) (L := L) (hL := hL) (A := A) (E := E) (t₀ := t₀) (t₁ := t₁) (k := k) (hField := hField) (hInt := hInt) (hFlux := hFlux) <;> assumption

end

section
open MeasureTheory

/-- PP-10.10: 3+1 lowest-Landau-level axial anomaly e²E·B V t/(2π²) given the Landau degeneracy eBLₓL_y/2π as a hypothesis (superseded earlier form; see PP-10.18, PP-10.19)

Re-exposes `Coelestis.ParticlePhysics.axial_anomaly_landau_sector` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem axial_anomaly_landau_sector {e B Lx Ly Lz : ℝ} (hLz : 0 < Lz) (D : ℕ)
    (hDeg : (D : ℝ) = e * B * Lx * Ly / (2 * Real.pi)) (A E : ℝ → ℝ) (t₀ t₁ : ℝ) (k : ℤ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hFlux : fluxPhase e Lz (A t₁) - fluxPhase e Lz (A t₀) = k) :
    (D : ℝ) * ((flowNumber (rightEnergy e Lz) (A t₀) (A t₁) -
        flowNumber (leftEnergy e Lz) (A t₀) (A t₁) : ℤ) : ℝ) =
      e ^ 2 * B * (Lx * Ly * Lz) / (2 * Real.pi ^ 2) * ∫ t in t₀..t₁, E t := by
  intros; apply _root_.Coelestis.ParticlePhysics.axial_anomaly_landau_sector (e := e) (B := B) (Lx := Lx) (Ly := Ly) (Lz := Lz) (hLz := hLz) (D := D) (hDeg := hDeg) (A := A) (E := E) (t₀ := t₀) (t₁ := t₁) (k := k) (hField := hField) (hInt := hInt) (hFlux := hFlux) <;> assumption

end

section
open MeasureTheory
open Filter Topology

/-- PP-10.11: Regularized right-moving charge of the evolved Dirac sea tends to ⌈θ₀⌉ − θ₁ − 1/2

Re-exposes `Coelestis.ParticlePhysics.regRightCharge_tendsto` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem regRightCharge_tendsto {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    Tendsto (regRightCharge e L A₀ A₁) (𝓝[>] 0)
      (𝓝 ((⌈fluxPhase e L A₀⌉ : ℝ) - fluxPhase e L A₁ - 1 / 2)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.regRightCharge_tendsto (e := e) (L := L) (hL := hL) (A₀ := A₀) (A₁ := A₁) (hGap₁ := hGap₁) <;> assumption

end

section
open MeasureTheory
open Filter Topology

/-- PP-10.12: Regularized left-moving charge tends to θ₁ − ⌊θ₀⌋ − 1/2

Re-exposes `Coelestis.ParticlePhysics.regLeftCharge_tendsto` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem regLeftCharge_tendsto {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    Tendsto (regLeftCharge e L A₀ A₁) (𝓝[>] 0)
      (𝓝 (fluxPhase e L A₁ - (⌊fluxPhase e L A₀⌋ : ℝ) - 1 / 2)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.regLeftCharge_tendsto (e := e) (L := L) (hL := hL) (A₀ := A₀) (A₁ := A₁) (hGap₁ := hGap₁) <;> assumption

end

section
open MeasureTheory
open Filter Topology

/-- PP-10.13: Regularized vacuum axial charge is the sawtooth 1 − 2{θ}

Re-exposes `Coelestis.ParticlePhysics.regularized_vacuum_axial_charge` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem regularized_vacuum_axial_charge {e L : ℝ} (hL : 0 < L) (A : ℝ)
    (hGap : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A) :
    Tendsto (fun η => regRightCharge e L A A η - regLeftCharge e L A A η) (𝓝[>] 0)
      (𝓝 (1 - 2 * Int.fract (fluxPhase e L A))) := by
  intros; apply _root_.Coelestis.ParticlePhysics.regularized_vacuum_axial_charge (e := e) (L := L) (hL := hL) (A := A) (hGap := hGap) <;> assumption

end

section
open MeasureTheory
open Filter Topology

/-- PP-10.14: Regularized 1+1 axial anomaly ΔQ₅ = −eLΔA/π for arbitrary flux change

Re-exposes `Coelestis.ParticlePhysics.regularized_axial_anomaly` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem regularized_axial_anomaly {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₀) (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    Tendsto (regAxialChange e L A₀ A₁) (𝓝[>] 0) (𝓝 (-(e * L * (A₁ - A₀) / Real.pi))) := by
  intros; apply _root_.Coelestis.ParticlePhysics.regularized_axial_anomaly (e := e) (L := L) (hL := hL) (A₀ := A₀) (A₁ := A₁) (hGap₀ := hGap₀) (hGap₁ := hGap₁) <;> assumption

end

section
open MeasureTheory
open Filter Topology

/-- PP-10.15: Regularized vector charge vanishes for every flux

Re-exposes `Coelestis.ParticlePhysics.regularized_vector_charge` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem regularized_vector_charge {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₀) (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L A₁) :
    Tendsto (fun η => regRightCharge e L A₀ A₁ η + regLeftCharge e L A₀ A₁ η) (𝓝[>] 0)
      (𝓝 0) := by
  intros; apply _root_.Coelestis.ParticlePhysics.regularized_vector_charge (e := e) (L := L) (hL := hL) (A₀ := A₀) (A₁ := A₁) (hGap₀ := hGap₀) (hGap₁ := hGap₁) <;> assumption

end

section
open MeasureTheory
open Filter Topology

/-- PP-10.16: Regularized integrated anomaly ΔQ₅ = (e/π) L ∫E dt without integer flux

Re-exposes `Coelestis.ParticlePhysics.regularized_axial_anomaly_electric_field` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem regularized_axial_anomaly_electric_field {e L : ℝ} (hL : 0 < L) (A E : ℝ → ℝ)
    (t₀ t₁ : ℝ) (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L (A t₀))
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L (A t₁)) :
    Tendsto (regAxialChange e L (A t₀) (A t₁)) (𝓝[>] 0)
      (𝓝 (e / Real.pi * L * ∫ t in t₀..t₁, E t)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.regularized_axial_anomaly_electric_field (e := e) (L := L) (hL := hL) (A := A) (E := E) (t₀ := t₀) (t₁ := t₁) (hField := hField) (hInt := hInt) (hGap₀ := hGap₀) (hGap₁ := hGap₁) <;> assumption

end

section
open MeasureTheory
open Filter Topology

/-- PP-10.17: Lowest-Landau-level degeneracy N on a torus with flux 2πN by counting Landau-gauge guiding centres

Re-exposes `Coelestis.ParticlePhysics.landau_degeneracy` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem landau_degeneracy {e B Lx Ly : ℝ} (hLx : 0 < Lx) (N : ℕ) (hN : 0 < N)
    (hFlux : e * B * Lx * Ly = 2 * Real.pi * N) :
    (landauGuidingCentres e B Lx Ly).ncard = N := by
  intros; apply _root_.Coelestis.ParticlePhysics.landau_degeneracy (e := e) (B := B) (Lx := Lx) (Ly := Ly) (hLx := hLx) (N := N) (hN := hN) (hFlux := hFlux) <;> assumption

end

section
open MeasureTheory
open Filter Topology

/-- PP-10.18: 3+1 lowest-Landau-level anomaly with counted degeneracy (integer flux along z)

Re-exposes `Coelestis.ParticlePhysics.axial_anomaly_landau_counted` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem axial_anomaly_landau_counted {e B Lx Ly Lz : ℝ} (hLx : 0 < Lx)
    (hLz : 0 < Lz) (N : ℕ) (hN : 0 < N) (hFluxB : e * B * Lx * Ly = 2 * Real.pi * N)
    (A E : ℝ → ℝ) (t₀ t₁ : ℝ) (k : ℤ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hFlux : fluxPhase e Lz (A t₁) - fluxPhase e Lz (A t₀) = k) :
    ((landauGuidingCentres e B Lx Ly).ncard : ℝ) *
        ((flowNumber (rightEnergy e Lz) (A t₀) (A t₁) -
          flowNumber (leftEnergy e Lz) (A t₀) (A t₁) : ℤ) : ℝ) =
      e ^ 2 * B * (Lx * Ly * Lz) / (2 * Real.pi ^ 2) * ∫ t in t₀..t₁, E t := by
  intros; apply _root_.Coelestis.ParticlePhysics.axial_anomaly_landau_counted (e := e) (B := B) (Lx := Lx) (Ly := Ly) (Lz := Lz) (hLx := hLx) (hLz := hLz) (N := N) (hN := hN) (hFluxB := hFluxB) (A := A) (E := E) (t₀ := t₀) (t₁ := t₁) (k := k) (hField := hField) (hInt := hInt) (hFlux := hFlux) <;> assumption

end

section
open MeasureTheory
open Filter Topology

/-- PP-10.19: Regularized 3+1 lowest-Landau-level anomaly e²E·B V t/(2π²) with counted degeneracy

Re-exposes `Coelestis.ParticlePhysics.regularized_axial_anomaly_landau` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem regularized_axial_anomaly_landau {e B Lx Ly Lz : ℝ} (hLx : 0 < Lx)
    (hLz : 0 < Lz) (N : ℕ) (hN : 0 < N) (hFluxB : e * B * Lx * Ly = 2 * Real.pi * N)
    (A E : ℝ → ℝ) (t₀ t₁ : ℝ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e Lz (A t₀))
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e Lz (A t₁)) :
    Tendsto (fun η => ((landauGuidingCentres e B Lx Ly).ncard : ℝ) *
        regAxialChange e Lz (A t₀) (A t₁) η) (𝓝[>] 0)
      (𝓝 (e ^ 2 * B * (Lx * Ly * Lz) / (2 * Real.pi ^ 2) * ∫ t in t₀..t₁, E t)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.regularized_axial_anomaly_landau (e := e) (B := B) (Lx := Lx) (Ly := Ly) (Lz := Lz) (hLx := hLx) (hLz := hLz) (N := N) (hN := hN) (hFluxB := hFluxB) (A := A) (E := E) (t₀ := t₀) (t₁ := t₁) (hField := hField) (hInt := hInt) (hGap₀ := hGap₀) (hGap₁ := hGap₁) <;> assumption

end

section
open MeasureTheory
open Filter Topology
open scoped InnerProductSpace

/-- PP-10.20: Lowest-Landau-level states form the single chiral branch ε = +p_z

Re-exposes `Coelestis.ParticlePhysics.weyl_lll_chiral_branch` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem weyl_lll_chiral_branch {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (p κ : ℝ) (a ad : V →ₗ[ℂ] V) (u : V) (hLLL : a u = 0) :
    weylLandauHamiltonian p κ a ad (u, 0) = (p : ℂ) • (u, (0 : V)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.weyl_lll_chiral_branch (V := V) (p := p) (κ := κ) (a := a) (ad := ad) (u := u) (hLLL := hLLL) <;> assumption

end

section
open MeasureTheory
open Filter Topology
open scoped InnerProductSpace

/-- PP-10.21: Single-chirality Weyl eigenstates in a magnetic field are exactly the lowest Landau level

Re-exposes `Coelestis.ParticlePhysics.weyl_single_chirality_only_lll` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem weyl_single_chirality_only_lll {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (p κ : ℝ) (hκ : κ ≠ 0) (a ad : V →ₗ[ℂ] V)
    (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ) (hComm : ∀ v : V, a (ad v) - ad (a v) = v) :
    (∀ (u : V) (ε : ℂ), u ≠ 0 →
        weylLandauHamiltonian p κ a ad (u, 0) = ε • (u, (0 : V)) → ε = p ∧ a u = 0) ∧
      (∀ (v : V) (ε : ℂ), v ≠ 0 →
        weylLandauHamiltonian p κ a ad (0, v) ≠ ε • ((0 : V), v)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.weyl_single_chirality_only_lll (V := V) (p := p) (κ := κ) (hκ := hκ) (a := a) (ad := ad) (hAdj := hAdj) (hComm := hComm) <;> assumption

end

section
open MeasureTheory
open Filter Topology
open scoped InnerProductSpace

/-- PP-10.22: Higher-Landau-level Weyl branches satisfy p_z² < ε² and come in ± pairs

Re-exposes `Coelestis.ParticlePhysics.weyl_higher_levels_paired` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem weyl_higher_levels_paired {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (p κ : ℝ) (hκ : κ ≠ 0) (a ad : V →ₗ[ℂ] V)
    (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ) (hComm : ∀ v : V, a (ad v) - ad (a v) = v)
    (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) (ε : ℝ)
    (hEig : weylLandauHamiltonian p κ a ad (u, v) = (ε : ℂ) • (u, v)) :
    p ^ 2 < ε ^ 2 ∧ ∃ χ : V × V, χ ≠ 0 ∧
      weylLandauHamiltonian p κ a ad χ = ((-ε : ℝ) : ℂ) • χ := by
  intros; apply _root_.Coelestis.ParticlePhysics.weyl_higher_levels_paired (V := V) (p := p) (κ := κ) (hκ := hκ) (a := a) (ad := ad) (hAdj := hAdj) (hComm := hComm) (u := u) (v := v) (hu := hu) (hv := hv) (ε := ε) (hEig := hEig) <;> assumption

end

section
open MeasureTheory
open Filter Topology
open scoped InnerProductSpace

/-- PP-10.23: Landau-gauge kinetic momenta satisfy [Π_x, Π_y] = i eB from canonical commutators

Re-exposes `Coelestis.ParticlePhysics.landau_gauge_pi_commutator` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem landau_gauge_pi_commutator {R : Type*} [Ring R] [Algebra ℂ R] (x px py : R) (eB : ℝ)
    (hXP : x * px - px * x = Complex.I • 1) (hXPy : x * py - py * x = 0)
    (hPP : px * py - py * px = 0) :
    px * (py - (eB : ℂ) • x) - (py - (eB : ℂ) • x) * px = (Complex.I * eB) • 1 := by
  intros; apply _root_.Coelestis.ParticlePhysics.landau_gauge_pi_commutator (R := R) (x := x) (px := px) (py := py) (eB := eB) (hXP := hXP) (hXPy := hXPy) (hPP := hPP) <;> assumption

end

section
open MeasureTheory
open Filter Topology
open scoped InnerProductSpace

/-- PP-10.24: Ladder algebra [a, a†] = 1 and adjointness from the Π-algebra

Re-exposes `Coelestis.ParticlePhysics.pi_ladder_algebra` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem pi_ladder_algebra {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Px Py : V →ₗ[ℂ] V) (eB : ℝ) (hB : 0 < eB)
    (hSymX : ∀ u v : V, ⟪Px u, v⟫_ℂ = ⟪u, Px v⟫_ℂ) (hSymY : ∀ u v : V, ⟪Py u, v⟫_ℂ = ⟪u, Py v⟫_ℂ)
    (hComm : Px * Py - Py * Px = (Complex.I * eB) • 1) :
    (∀ u v : V, ⟪ladderLower Px Py eB u, v⟫_ℂ = ⟪u, ladderRaise Px Py eB v⟫_ℂ) ∧
      (∀ v : V, ladderLower Px Py eB (ladderRaise Px Py eB v) -
        ladderRaise Px Py eB (ladderLower Px Py eB v) = v) := by
  intros; apply _root_.Coelestis.ParticlePhysics.pi_ladder_algebra (V := V) (Px := Px) (Py := Py) (eB := eB) (hB := hB) (hSymX := hSymX) (hSymY := hSymY) (hComm := hComm) <;> assumption

end

section
open MeasureTheory
open Filter Topology
open scoped InnerProductSpace

/-- PP-10.25: σ·Π on a fixed-p_z sector equals the ladder-form Weyl Hamiltonian with κ = √(2eB)

Re-exposes `Coelestis.ParticlePhysics.pauli_eq_ladder_form` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
theorem pauli_eq_ladder_form {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Px Py Pz : V →ₗ[ℂ] V) (eB p : ℝ) (hB : 0 < eB) (hPz : ∀ w : V, Pz w = (p : ℂ) • w)
    (ψ : V × V) :
    pauliHamiltonian Px Py Pz ψ =
      weylLandauHamiltonian p (Real.sqrt (2 * eB)) (ladderLower Px Py eB)
        (ladderRaise Px Py eB) ψ := by
  intros; apply _root_.Coelestis.ParticlePhysics.pauli_eq_ladder_form (V := V) (Px := Px) (Py := Py) (Pz := Pz) (eB := eB) (p := p) (hB := hB) (hPz := hPz) (ψ := ψ) <;> assumption

end

section
open MeasureTheory
open Filter Topology
open scoped InnerProductSpace

/-- PP-10.26: Lowest-Landau-level chirality and higher-level pairing for σ·Π from the Π-algebra

Re-exposes `Coelestis.ParticlePhysics.pauli_landau_chirality` (`Coelestis.ParticlePhysics.AxialAnomalySpectralFlow`) with its hypotheses unchanged. -/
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
  intros; apply _root_.Coelestis.ParticlePhysics.pauli_landau_chirality (V := V) (Px := Px) (Py := Py) (Pz := Pz) (eB := eB) (p := p) (hB := hB) (hPz := hPz) (hSymX := hSymX) (hSymY := hSymY) (hComm := hComm) <;> assumption

end

section
open Filter Topology MeasureTheory Fermion.Dirac

/-- PP-10.27: Two-dimensional chirality traces of the heat-kernel coefficients

Re-exposes `Coelestis.ParticlePhysics.chiralTraceTwo` (`Coelestis.ParticlePhysics.AxialAnomalyFujikawa`) with its hypotheses unchanged. -/
theorem chiralTraceTwo (e : ℝ) (dA : Fin 2 → Fin 2 → ℂ) :
    Matrix.trace (gammaFiveTwo * 1) = 0 ∧
      Matrix.trace (gammaFiveTwo * heatEndoTwo e (fieldOfGradient dA)) =
        2 * Complex.I * e * fieldOfGradient dA 0 1 := by
  intros; apply _root_.Coelestis.ParticlePhysics.chiralTraceTwo (e := e) (dA := dA) <;> assumption

end

section
open Filter Topology MeasureTheory Fermion.Dirac

/-- PP-10.28: Chiral traces of the Seeley–DeWitt coefficients give (e/π)ε^{μν}∂_μA_ν (key step assumed: the Seeley–DeWitt expansion is a hypothesis and the Fujikawa identity ∂j₅ = −2 lim K is not formalized)

Re-exposes `Coelestis.ParticlePhysics.chiralTrace_heatCoeffs_limit_two` (`Coelestis.ParticlePhysics.AxialAnomalyFujikawa`) with its hypotheses unchanged. -/
theorem chiralTrace_heatCoeffs_limit_two (e : ℝ) (dA : Fin 2 → Fin 2 → ℂ) (K R : ℝ → ℂ)
    (hHeat : ∀ s : ℝ, 0 < s → K s = Complex.I * ((4 * Real.pi * s : ℝ) : ℂ)⁻¹ *
      (Matrix.trace (gammaFiveTwo * 1) +
        (s : ℂ) * Matrix.trace (gammaFiveTwo * heatEndoTwo e (fieldOfGradient dA)) +
        (s : ℂ) * R s))
    (hRem : Tendsto R (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => -2 * K s) (𝓝[>] 0) (𝓝 (wardDensityTwo e dA)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.chiralTrace_heatCoeffs_limit_two (e := e) (dA := dA) (K := K) (R := R) (hHeat := hHeat) (hRem := hRem) <;> assumption

end

section
open Filter Topology MeasureTheory Fermion.Dirac

/-- PP-10.29: σ^{μν}F_{μν} is twice the ordered Clifford contraction

Re-exposes `Coelestis.ParticlePhysics.sigma_contraction_eq_clifford` (`Coelestis.ParticlePhysics.AxialAnomalyFujikawa`) with its hypotheses unchanged. -/
theorem sigma_contraction_eq_clifford (f01 f02 f03 f12 f13 f23 : ℂ) :
    ∑ μ, ∑ ν, fieldTensor f01 f02 f03 f12 f13 f23 μ ν • sigmaUp μ ν =
      (2 : ℂ) • fieldStrengthClifford f01 f02 f03 f12 f13 f23 := by
  intros; apply _root_.Coelestis.ParticlePhysics.sigma_contraction_eq_clifford (f01 := f01) (f02 := f02) (f03 := f03) (f12 := f12) (f13 := f13) (f23 := f23) <;> assumption

end

section
open Filter Topology MeasureTheory Fermion.Dirac

/-- PP-10.30: ε^{μνρσ}F_{μν}F_{ρσ} = −8 Pf(F)

Re-exposes `Coelestis.ParticlePhysics.levi_contraction` (`Coelestis.ParticlePhysics.AxialAnomalyFujikawa`) with its hypotheses unchanged. -/
theorem levi_contraction (f01 f02 f03 f12 f13 f23 : ℂ) :
    ∑ μ, ∑ ν, ∑ ρ, ∑ σ, leviFour μ ν ρ σ * fieldTensor f01 f02 f03 f12 f13 f23 μ ν *
        fieldTensor f01 f02 f03 f12 f13 f23 ρ σ =
      -8 * (f01 * f23 - f02 * f13 + f03 * f12) := by
  intros; apply _root_.Coelestis.ParticlePhysics.levi_contraction (f01 := f01) (f02 := f02) (f03 := f03) (f12 := f12) (f13 := f13) (f23 := f23) <;> assumption

end

section
open Filter Topology MeasureTheory Fermion.Dirac

/-- PP-10.31: Chirality traces of a₀, a₁, a₂: divergences cancel and tr γ⁵a₂ = 4ie² Pf(F)

Re-exposes `Coelestis.ParticlePhysics.chiral_traces_heat_coeffs` (`Coelestis.ParticlePhysics.AxialAnomalyFujikawa`) with its hypotheses unchanged. -/
theorem chiral_traces_heat_coeffs (e : ℝ) (f01 f02 f03 f12 f13 f23 : ℂ)
    (G : Fin 4 → Fin 4 → ℂ) (g01 g02 g03 g12 g13 g23 : ℂ)
    (hG : G = fieldTensor g01 g02 g03 g12 g13 g23) (ω : ℂ) :
    chiralSpinTrace 1 = 0 ∧
      chiralSpinTrace (heatEndoFour e (fieldTensor f01 f02 f03 f12 f13 f23)) = 0 ∧
      chiralSpinTrace (heatCoeffTwo e (fieldTensor f01 f02 f03 f12 f13 f23) G ω) =
        4 * Complex.I * e ^ 2 * (f01 * f23 - f02 * f13 + f03 * f12) := by
  intros; apply _root_.Coelestis.ParticlePhysics.chiral_traces_heat_coeffs (e := e) (f01 := f01) (f02 := f02) (f03 := f03) (f12 := f12) (f13 := f13) (f23 := f23) (G := G) (g01 := g01) (g02 := g02) (g03 := g03) (g12 := g12) (g13 := g13) (g23 := g23) (hG := hG) (ω := ω) <;> assumption

end

section
open Filter Topology MeasureTheory Fermion.Dirac

/-- PP-10.32: Chiral traces of the Seeley–DeWitt coefficients give (e²/16π²)εFF (key step assumed: the Seeley–DeWitt expansion is a hypothesis and the Fujikawa identity ∂j₅ = −2 lim K is not formalized)

Re-exposes `Coelestis.ParticlePhysics.chiralTrace_heatCoeffs_limit_four` (`Coelestis.ParticlePhysics.AxialAnomalyFujikawa`) with its hypotheses unchanged. -/
theorem chiralTrace_heatCoeffs_limit_four (e : ℝ) (f01 f02 f03 f12 f13 f23 : ℂ)
    (g01 g02 g03 g12 g13 g23 ω : ℂ) (K R : ℝ → ℂ)
    (hHeat : ∀ s : ℝ, 0 < s → K s = Complex.I ^ 3 * ((4 * Real.pi * s : ℝ) : ℂ)⁻¹ ^ 2 *
      (chiralSpinTrace 1 +
        (s : ℂ) * chiralSpinTrace (heatEndoFour e (fieldTensor f01 f02 f03 f12 f13 f23)) +
        (s : ℂ) ^ 2 * chiralSpinTrace (heatCoeffTwo e (fieldTensor f01 f02 f03 f12 f13 f23)
          (fieldTensor g01 g02 g03 g12 g13 g23) ω) +
        (s : ℂ) ^ 2 * R s))
    (hRem : Tendsto R (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => -2 * K s) (𝓝[>] 0)
      (𝓝 (wardDensityFour e (fieldTensor f01 f02 f03 f12 f13 f23))) := by
  intros; apply _root_.Coelestis.ParticlePhysics.chiralTrace_heatCoeffs_limit_four (e := e) (f01 := f01) (f02 := f02) (f03 := f03) (f12 := f12) (f13 := f13) (f23 := f23) (g01 := g01) (g02 := g02) (g03 := g03) (g12 := g12) (g13 := g13) (g23 := g23) (ω := ω) (K := K) (R := R) (hHeat := hHeat) (hRem := hRem) <;> assumption

end

section
open Filter Topology MeasureTheory Fermion.Dirac

/-- PP-10.33: Local anomaly densities (e/π)E and e²EB/(2π²) in constant fields

Re-exposes `Coelestis.ParticlePhysics.ward_densities_constant_fields` (`Coelestis.ParticlePhysics.AxialAnomalyFujikawa`) with its hypotheses unchanged. -/
theorem ward_densities_constant_fields (e E B : ℝ) :
    wardDensityTwo e (temporalGradientTwo E) = ((e / Real.pi * E : ℝ) : ℂ) ∧
      wardDensityFour e (parallelField E B) = ((e ^ 2 * E * B / (2 * Real.pi ^ 2) : ℝ) : ℂ) := by
  intros; apply _root_.Coelestis.ParticlePhysics.ward_densities_constant_fields (e := e) (E := E) (B := B) <;> assumption

end

section
open Filter Topology MeasureTheory Fermion.Dirac

/-- PP-10.34: Integrated 1+1 chiral-trace density equals the regularized spectral-flow axial charge change

Re-exposes `Coelestis.ParticlePhysics.fujikawa_matches_spectral_flow_two` (`Coelestis.ParticlePhysics.AxialAnomalyFujikawa`) with its hypotheses unchanged. -/
theorem fujikawa_matches_spectral_flow_two {e L : ℝ} (hL : 0 < L) (A E : ℝ → ℝ) (t₀ t₁ : ℝ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L (A t₀))
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L (A t₁)) :
    Tendsto (regAxialChange e L (A t₀) (A t₁)) (𝓝[>] 0)
      (𝓝 (∫ t in t₀..t₁, L * (wardDensityTwo e (temporalGradientTwo (E t))).re)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.fujikawa_matches_spectral_flow_two (e := e) (L := L) (hL := hL) (A := A) (E := E) (t₀ := t₀) (t₁ := t₁) (hField := hField) (hInt := hInt) (hGap₀ := hGap₀) (hGap₁ := hGap₁) <;> assumption

end

section
open Filter Topology MeasureTheory Fermion.Dirac

/-- PP-10.35: Integrated 3+1 chiral-trace density equals the lowest-Landau-level spectral flow

Re-exposes `Coelestis.ParticlePhysics.fujikawa_matches_spectral_flow_four` (`Coelestis.ParticlePhysics.AxialAnomalyFujikawa`) with its hypotheses unchanged. -/
theorem fujikawa_matches_spectral_flow_four {e B Lx Ly Lz : ℝ} (hLx : 0 < Lx) (hLz : 0 < Lz)
    (N : ℕ) (hN : 0 < N) (hFluxB : e * B * Lx * Ly = 2 * Real.pi * N)
    (A E : ℝ → ℝ) (t₀ t₁ : ℝ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e Lz (A t₀))
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e Lz (A t₁)) :
    Tendsto (fun η => ((landauGuidingCentres e B Lx Ly).ncard : ℝ) *
        regAxialChange e Lz (A t₀) (A t₁) η) (𝓝[>] 0)
      (𝓝 (∫ t in t₀..t₁, (Lx * Ly * Lz) * (wardDensityFour e (parallelField (E t) B)).re)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.fujikawa_matches_spectral_flow_four (e := e) (B := B) (Lx := Lx) (Ly := Ly) (Lz := Lz) (hLx := hLx) (hLz := hLz) (N := N) (hN := hN) (hFluxB := hFluxB) (A := A) (E := E) (t₀ := t₀) (t₁ := t₁) (hField := hField) (hInt := hInt) (hGap₀ := hGap₀) (hGap₁ := hGap₁) <;> assumption

end

section
open Matrix NormedSpace
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- PP-10.36: Finite McKean–Singer formula

Re-exposes `Coelestis.ParticlePhysics.mckean_singer_finite` (`Coelestis.ParticlePhysics.AxialAnomalyIndex`) with its hypotheses unchanged. -/
theorem mckean_singer_finite (A : Matrix m n ℂ) (s : ℂ) :
    trace (exp (-s • (Aᴴ * A))) - trace (exp (-s • (A * Aᴴ))) =
      (Fintype.card n : ℂ) - Fintype.card m := by
  intros; apply _root_.Coelestis.ParticlePhysics.mckean_singer_finite (A := A) (s := s) <;> assumption

end

section
open Matrix NormedSpace
open scoped InnerProductSpace
open Module.End
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
open ComplexOrder in
/-- PP-10.37: Index equals the difference of kernel dimensions

Re-exposes `Coelestis.ParticlePhysics.index_eq_kernel_dims` (`Coelestis.ParticlePhysics.AxialAnomalyIndex`) with its hypotheses unchanged. -/
theorem index_eq_kernel_dims (A : Matrix m n ℂ) :
    (Fintype.card n : ℤ) - Fintype.card m =
      (Module.finrank ℂ (LinearMap.ker A.mulVecLin) : ℤ) -
        Module.finrank ℂ (LinearMap.ker Aᴴ.mulVecLin) := by
  intros; apply _root_.Coelestis.ParticlePhysics.index_eq_kernel_dims (A := A) <;> assumption

end

section
open Matrix NormedSpace
open scoped InnerProductSpace
open Module.End
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- PP-10.38: Chiral supertrace tr γ⁵e^{−sD̸²} = n₊ − n₋ on a finite mode space

Re-exposes `Coelestis.ParticlePhysics.chiral_supertrace_heat` (`Coelestis.ParticlePhysics.AxialAnomalyIndex`) with its hypotheses unchanged. -/
theorem chiral_supertrace_heat (A : Matrix m n ℂ) (s : ℂ) :
    trace (modeChirality n m * exp (-s • modeDirac A ^ 2)) =
      (Fintype.card n : ℂ) - Fintype.card m := by
  intros; apply _root_.Coelestis.ParticlePhysics.chiral_supertrace_heat (A := A) (s := s) <;> assumption

end

section
open Matrix NormedSpace
open scoped InnerProductSpace
open Module.End
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- PP-10.39: Lowest Landau level = ker a

Re-exposes `Coelestis.ParticlePhysics.landau_ground_level` (`Coelestis.ParticlePhysics.AxialAnomalyIndex`) with its hypotheses unchanged. -/
theorem landau_ground_level (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ) :
    eigenspace (ad * a) 0 = LinearMap.ker a := by
  intros; apply _root_.Coelestis.ParticlePhysics.landau_ground_level (a := a) (ad := ad) (hAdj := hAdj) <;> assumption

end

section
open Matrix NormedSpace
open scoped InnerProductSpace
open Module.End
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- PP-10.40: Landau level degeneracy from the ladder algebra

Re-exposes `Coelestis.ParticlePhysics.landau_level_finrank` (`Coelestis.ParticlePhysics.AxialAnomalyIndex`) with its hypotheses unchanged. -/
theorem landau_level_finrank (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ)
    (hComm : ∀ v : V, a (ad v) - ad (a v) = v) [FiniteDimensional ℂ (LinearMap.ker a)]
    (n : ℕ) :
    FiniteDimensional ℂ (eigenspace (ad * a) (n : ℂ)) ∧
      Module.finrank ℂ (eigenspace (ad * a) (n : ℂ)) = Module.finrank ℂ (LinearMap.ker a) := by
  intros; apply _root_.Coelestis.ParticlePhysics.landau_level_finrank (a := a) (ad := ad) (hAdj := hAdj) (hComm := hComm) (n := n) <;> assumption

end

section
open Matrix NormedSpace
open scoped InnerProductSpace
open Module.End
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- PP-10.41: Partner chirality: no zero mode, equal excited degeneracies

Re-exposes `Coelestis.ParticlePhysics.landau_partner_finrank` (`Coelestis.ParticlePhysics.AxialAnomalyIndex`) with its hypotheses unchanged. -/
theorem landau_partner_finrank (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ)
    (hComm : ∀ v : V, a (ad v) - ad (a v) = v) [FiniteDimensional ℂ (LinearMap.ker a)]
    (n : ℕ) :
    eigenspace (a * ad) 0 = ⊥ ∧
      Module.finrank ℂ (eigenspace (a * ad) ((n + 1 : ℕ) : ℂ)) =
        Module.finrank ℂ (LinearMap.ker a) := by
  intros; apply _root_.Coelestis.ParticlePhysics.landau_partner_finrank (a := a) (ad := ad) (hAdj := hAdj) (hComm := hComm) (n := n) <;> assumption

end

section
open Matrix NormedSpace
open scoped InnerProductSpace
open Module.End
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- PP-10.42: Landau heat supertrace equals dim ker a for every s

Re-exposes `Coelestis.ParticlePhysics.landau_heat_supertrace` (`Coelestis.ParticlePhysics.AxialAnomalyIndex`) with its hypotheses unchanged. -/
theorem landau_heat_supertrace (a ad : V →ₗ[ℂ] V) (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ)
    (hComm : ∀ v : V, a (ad v) - ad (a v) = v) [FiniteDimensional ℂ (LinearMap.ker a)]
    (s lam : ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), Real.exp (-(s * lam * m)) *
        ((Module.finrank ℂ (eigenspace (ad * a) (m : ℂ)) : ℝ) -
          Module.finrank ℂ (eigenspace (a * ad) (m : ℂ))) =
      Module.finrank ℂ (LinearMap.ker a) := by
  intros; apply _root_.Coelestis.ParticlePhysics.landau_heat_supertrace (a := a) (ad := ad) (hAdj := hAdj) (hComm := hComm) (s := s) (lam := lam) (M := M) <;> assumption

end

section
open Matrix NormedSpace
open scoped InnerProductSpace
open Module.End
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- PP-10.43: Determinant of the chiral rotation exp(iαγ⁵) is e^{iα(n₊−n₋)}

Re-exposes `Coelestis.ParticlePhysics.chiralRotation_det` (`Coelestis.ParticlePhysics.AxialAnomalyIndex`) with its hypotheses unchanged. -/
theorem chiralRotation_det (α : ℝ) :
    (chiralRotation n m α).det =
      Complex.exp ((α : ℂ) * Complex.I * ((Fintype.card n : ℂ) - Fintype.card m)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.chiralRotation_det (α := α) <;> assumption

end

section
open Matrix NormedSpace
open scoped InnerProductSpace
open Module.End
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- PP-10.44: Berezin change of variables d(Uθ) = det(U)⁻¹dθ

Re-exposes `Coelestis.ParticlePhysics.berezin_change_of_variables` (`Coelestis.ParticlePhysics.AxialAnomalyIndex`) with its hypotheses unchanged. -/
theorem berezin_change_of_variables {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M] (e : Module.Basis ι ℂ M) (U : M ≃ₗ[ℂ] M) (v : ι → M) :
    (e.map U).det v = (LinearMap.det (U : M →ₗ[ℂ] M))⁻¹ * e.det v := by
  intros; apply _root_.Coelestis.ParticlePhysics.berezin_change_of_variables (ι := ι) (M := M) (e := e) (U := U) (v := v) <;> assumption

end

section
open Matrix NormedSpace
open scoped InnerProductSpace
open Module.End
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- PP-10.45: Regularized Fujikawa Jacobian exp(−2iα tr γ⁵e^{−sD̸²}) on a finite mode space

Re-exposes `Coelestis.ParticlePhysics.chiral_berezin_jacobian` (`Coelestis.ParticlePhysics.AxialAnomalyIndex`) with its hypotheses unchanged. -/
theorem chiral_berezin_jacobian (A : Matrix m n ℂ) (α : ℝ) (s : ℂ)
    (v w : n ⊕ m → (n ⊕ m → ℂ)) :
    ((Pi.basisFun ℂ (n ⊕ m)).map (chiralRotationEquiv n m α)).det v *
        ((Pi.basisFun ℂ (n ⊕ m)).map (chiralRotationEquiv n m α)).det w =
      Complex.exp (-2 * ((α : ℂ) * Complex.I) *
          trace (modeChirality n m * exp (-s • modeDirac A ^ 2))) *
        ((Pi.basisFun ℂ (n ⊕ m)).det v * (Pi.basisFun ℂ (n ⊕ m)).det w) := by
  intros; apply _root_.Coelestis.ParticlePhysics.chiral_berezin_jacobian (A := A) (α := α) (s := s) (v := v) (w := w) <;> assumption

end

section
open Matrix NormedSpace
open scoped InnerProductSpace
open Module.End

/-- PP-10.46: Clock–shift degeneracy: N divides the dimension

Re-exposes `Coelestis.ParticlePhysics.clock_shift_finrank_dvd` (`Coelestis.ParticlePhysics.AxialAnomalyIndex`) with its hypotheses unchanged. -/
theorem clock_shift_finrank_dvd {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (N : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω N)
    (T₁ T₂ : W →ₗ[ℂ] W) (hUnit₁ : IsUnit T₁) (hUnit₂ : IsUnit T₂)
    (hClock : T₁ * T₂ = ω • (T₂ * T₁)) :
    N ∣ Module.finrank ℂ W := by
  intros; apply _root_.Coelestis.ParticlePhysics.clock_shift_finrank_dvd (W := W) (N := N) (ω := ω) (hω := hω) (T₁ := T₁) (T₂ := T₂) (hUnit₁ := hUnit₁) (hUnit₂ := hUnit₂) (hClock := hClock) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
variable {K Lx Ly : ℝ}

/-- PP-10.50: Fourier modes of a lowest-Landau-level state on the magnetic torus are Gaussians c_n(0)e^{k_n x − Kx²/2}

Re-exposes `Coelestis.ParticlePhysics.modeCoeff_gaussian` (`Coelestis.ParticlePhysics.AxialAnomalyTorusLLL`) with its hypotheses unchanged. -/
theorem modeCoeff_gaussian (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly)
    (hker : ∀ x y, landauLower K ψ x y = 0) (n : ℤ) (x : ℝ) :
    modeCoeff Ly ψ n x =
      modeCoeff Ly ψ n 0 * cexp (gaussExponent (kMode Ly n) K x : ℂ) := by
  intros; apply _root_.Coelestis.ParticlePhysics.modeCoeff_gaussian (hLy := hLy) (ψ := ψ) (hψ := hψ) (hker := hker) (n := n) (x := x) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
variable {K Lx Ly : ℝ}

/-- PP-10.51: The magnetic boundary condition shifts Fourier modes: c_n(x + Lₓ) = c_{n−N}(x)

Re-exposes `Coelestis.ParticlePhysics.modeCoeff_shift` (`Coelestis.ParticlePhysics.AxialAnomalyTorusLLL`) with its hypotheses unchanged. -/
theorem modeCoeff_shift (hLy : 0 < Ly) (N : ℕ) (hFlux : K * Lx * Ly = 2 * Real.pi * N)
    {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly) (n : ℤ) (x : ℝ) :
    modeCoeff Ly ψ n (x + Lx) = modeCoeff Ly ψ (n - N) x := by
  intros; apply _root_.Coelestis.ParticlePhysics.modeCoeff_shift (hLy := hLy) (N := N) (hFlux := hFlux) (ψ := ψ) (hψ := hψ) (n := n) (x := x) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
variable {K Lx Ly : ℝ}

/-- PP-10.52: The torus lowest Landau level has dimension at most N

Re-exposes `Coelestis.ParticlePhysics.torusLLL_finrank_le` (`Coelestis.ParticlePhysics.AxialAnomalyTorusLLL`) with its hypotheses unchanged. -/
theorem torusLLL_finrank_le (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    FiniteDimensional ℂ (torusLLL K Lx Ly) ∧ Module.finrank ℂ (torusLLL K Lx Ly) ≤ N := by
  intros; apply _root_.Coelestis.ParticlePhysics.torusLLL_finrank_le (hLy := hLy) (N := N) (hN := hN) (hFlux := hFlux) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
variable {K Lx Ly : ℝ}

/-- PP-10.53: Theta-function states lie in the kernel of the torus lowering operator

Re-exposes `Coelestis.ParticlePhysics.lllState_lower` (`Coelestis.ParticlePhysics.AxialAnomalyTorusLLL`) with its hypotheses unchanged. -/
theorem lllState_lower (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N) (j : ℤ) (x y : ℝ) :
    landauLower K (lllState K Ly N j) x y = 0 := by
  intros; apply _root_.Coelestis.ParticlePhysics.lllState_lower (hK := hK) (hLy := hLy) (N := N) (hN := hN) (j := j) (x := x) (y := y) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
variable {K Lx Ly : ℝ}

/-- PP-10.54: The N theta-function states are linearly independent

Re-exposes `Coelestis.ParticlePhysics.lllBasisVec_linearIndependent` (`Coelestis.ParticlePhysics.AxialAnomalyTorusLLL`) with its hypotheses unchanged. -/
theorem lllBasisVec_linearIndependent (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    LinearIndependent ℂ (lllBasisVec hK hLy N hN hFlux) := by
  intros; apply _root_.Coelestis.ParticlePhysics.lllBasisVec_linearIndependent (hK := hK) (hLy := hLy) (N := N) (hN := hN) (hFlux := hFlux) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
variable {K Lx Ly : ℝ}

/-- PP-10.55: The torus lowest Landau level has dimension exactly N

Re-exposes `Coelestis.ParticlePhysics.torusLLL_finrank` (`Coelestis.ParticlePhysics.AxialAnomalyTorusLLL`) with its hypotheses unchanged. -/
theorem torusLLL_finrank (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    FiniteDimensional ℂ (torusLLL K Lx Ly) ∧ Module.finrank ℂ (torusLLL K Lx Ly) = N := by
  intros; apply _root_.Coelestis.ParticlePhysics.torusLLL_finrank (hK := hK) (hLy := hLy) (N := N) (hN := hN) (hFlux := hFlux) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
open Filter Topology Module.End
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- PP-10.56: Cutoff independence of the truncated chiral Jacobian

Re-exposes `Coelestis.ParticlePhysics.regularized_jacobian_tendsto` (`Coelestis.ParticlePhysics.AxialAnomalyTorusLLL`) with its hypotheses unchanged. -/
theorem regularized_jacobian_tendsto (a ad : V →ₗ[ℂ] V)
    (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ) (hComm : ∀ v : V, a (ad v) - ad (a v) = v)
    [FiniteDimensional ℂ (LinearMap.ker a)] (s lam α : ℝ) :
    Tendsto (fun Λ : ℝ => cexp (-2 * ((α : ℂ) * I) *
        ((∑ m ∈ Finset.range (⌊Λ / lam⌋₊ + 1), Real.exp (-(s * lam * m)) *
          ((Module.finrank ℂ (eigenspace (ad * a) (m : ℂ)) : ℝ) -
            Module.finrank ℂ (eigenspace (a * ad) (m : ℂ))) : ℝ) : ℂ)))
      atTop (𝓝 (cexp (-2 * ((α : ℂ) * I) * (Module.finrank ℂ (LinearMap.ker a) : ℂ)))) := by
  intros; apply _root_.Coelestis.ParticlePhysics.regularized_jacobian_tendsto (a := a) (ad := ad) (hAdj := hAdj) (hComm := hComm) (s := s) (lam := lam) (α := α) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
open Filter Topology Module.End
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- PP-10.57: Berezin Jacobian of the chiral rotation on a level-truncated mode space equals exp(−2iα dim ker a)

Re-exposes `Coelestis.ParticlePhysics.truncated_berezin_jacobian` (`Coelestis.ParticlePhysics.AxialAnomalyTorusLLL`) with its hypotheses unchanged. -/
theorem truncated_berezin_jacobian (a ad : V →ₗ[ℂ] V)
    (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ) (hComm : ∀ v : V, a (ad v) - ad (a v) = v)
    [FiniteDimensional ℂ (LinearMap.ker a)] {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (M : ℕ)
    (hModes : (Fintype.card n : ℝ) - Fintype.card m =
      ∑ l ∈ Finset.range (M + 1), ((Module.finrank ℂ (eigenspace (ad * a) (l : ℂ)) : ℝ) -
        Module.finrank ℂ (eigenspace (a * ad) (l : ℂ))))
    (A : Matrix m n ℂ) (α : ℝ) (s : ℂ) (v w : n ⊕ m → (n ⊕ m → ℂ)) :
    ((Pi.basisFun ℂ (n ⊕ m)).map (chiralRotationEquiv n m α)).det v *
        ((Pi.basisFun ℂ (n ⊕ m)).map (chiralRotationEquiv n m α)).det w =
      cexp (-2 * ((α : ℂ) * I) * (Module.finrank ℂ (LinearMap.ker a) : ℂ)) *
        ((Pi.basisFun ℂ (n ⊕ m)).det v * (Pi.basisFun ℂ (n ⊕ m)).det w) := by
  intros; apply _root_.Coelestis.ParticlePhysics.truncated_berezin_jacobian (a := a) (ad := ad) (hAdj := hAdj) (hComm := hComm) (n := n) (m := m) (M := M) (hModes := hModes) (A := A) (α := α) (s := s) (v := v) (w := w) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
variable {K : ℝ}

/-- PP-10.59: [a, a†] = 2K on C² functions in Landau gauge

Re-exposes `Coelestis.ParticlePhysics.landau_commutator` (`Coelestis.ParticlePhysics.AxialAnomalyTorusDirac`) with its hypotheses unchanged. -/
theorem landau_commutator {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (x y : ℝ) :
    landauLower K (landauRaise K f) x y - landauRaise K (landauLower K f) x y =
      2 * K * f x y := by
  intros; apply _root_.Coelestis.ParticlePhysics.landau_commutator (f := f) (hf := hf) (x := x) (y := y) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
variable {K : ℝ}

/-- PP-10.60: The torus Dirac operator squares to diag(a†a, aa†) (ladder form)

Re-exposes `Coelestis.ParticlePhysics.torusDirac_sq` (`Coelestis.ParticlePhysics.AxialAnomalyTorusDirac`) with its hypotheses unchanged. -/
theorem torusDirac_sq (ψ : Fin 2 → ℝ → ℝ → ℂ) :
    torusDirac K (torusDirac K ψ) 0 = landauRaise K (landauLower K (ψ 0)) ∧
      torusDirac K (torusDirac K ψ) 1 = landauLower K (landauRaise K (ψ 1)) := by
  intros; apply _root_.Coelestis.ParticlePhysics.torusDirac_sq (ψ := ψ) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
variable {K Lx Ly : ℝ}

/-- PP-10.61: The raising operator a† has trivial kernel on the C¹ magnetic torus

Re-exposes `Coelestis.ParticlePhysics.torusRaise_ker` (`Coelestis.ParticlePhysics.AxialAnomalyTorusDirac`) with its hypotheses unchanged. -/
theorem torusRaise_ker (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : LinearMap.ker (torusRaise K Lx Ly) = ⊥ := by
  intros; apply _root_.Coelestis.ParticlePhysics.torusRaise_ker (hK := hK) (hLy := hLy) (N := N) (hN := hN) (hFlux := hFlux) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
variable {K Lx Ly : ℝ}

/-- PP-10.62: Two-dimensional torus Dirac index: dim ker D̸₊ = N, dim ker D̸₋ = 0, index = eBLₓL_y/2π

Re-exposes `Coelestis.ParticlePhysics.torus_dirac_index` (`Coelestis.ParticlePhysics.AxialAnomalyTorusDirac`) with its hypotheses unchanged. -/
theorem torus_dirac_index (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    Module.finrank ℂ (LinearMap.ker (torusDiracPlus K Lx Ly)) = N ∧
      Module.finrank ℂ (LinearMap.ker (torusDiracMinus K Lx Ly)) = 0 ∧
      ((Module.finrank ℂ (LinearMap.ker (torusDiracPlus K Lx Ly)) : ℝ) -
        Module.finrank ℂ (LinearMap.ker (torusDiracMinus K Lx Ly))) = K * Lx * Ly / (2 * Real.pi) := by
  intros; apply _root_.Coelestis.ParticlePhysics.torus_dirac_index (hK := hK) (hLy := hLy) (N := N) (hN := hN) (hFlux := hFlux) <;> assumption

end

section
open Complex MeasureTheory intervalIntegral
variable {K Lx Ly : ℝ}

/-- PP-10.63: Smooth magnetic-torus zero modes form an N-dimensional space of chirality +

Re-exposes `Coelestis.ParticlePhysics.smoothDirac_ker_finrank` (`Coelestis.ParticlePhysics.AxialAnomalyTorusDirac`) with its hypotheses unchanged. -/
theorem smoothDirac_ker_finrank (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    FiniteDimensional ℂ (LinearMap.ker (smoothDirac K Lx Ly)) ∧
      Module.finrank ℂ (LinearMap.ker (smoothDirac K Lx Ly)) = N ∧
      ∀ ψ ∈ LinearMap.ker (smoothDirac K Lx Ly), smoothChirality K Lx Ly ψ = ψ := by
  intros; apply _root_.Coelestis.ParticlePhysics.smoothDirac_ker_finrank (hK := hK) (hLy := hLy) (N := N) (hN := hN) (hFlux := hFlux) <;> assumption

end

section
open TensorProduct
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

/-- PP-10.64: D̸₄ = D̸₁⊗1 + γ⁵₁⊗D̸₂ squares to D̸₁²⊗1 + 1⊗D̸₂²

Re-exposes `Coelestis.ParticlePhysics.dirac4_sq` (`Coelestis.ParticlePhysics.AxialAnomalyTwoPlane`) with its hypotheses unchanged. -/
theorem dirac4_sq (D₁ Γ₁ : Module.End ℂ V₁) (D₂ : Module.End ℂ V₂)
    (hSq : Γ₁ * Γ₁ = 1) (hAnti : Γ₁ * D₁ = -(D₁ * Γ₁)) :
    dirac4 D₁ Γ₁ D₂ * dirac4 D₁ Γ₁ D₂ =
      TensorProduct.map (D₁ * D₁) 1 + TensorProduct.map 1 (D₂ * D₂) := by
  intros; apply _root_.Coelestis.ParticlePhysics.dirac4_sq (D₁ := D₁) (Γ₁ := Γ₁) (D₂ := D₂) (hSq := hSq) (hAnti := hAnti) <;> assumption

end

section
open TensorProduct
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

/-- PP-10.65: Products of planar zero modes lie in ker D̸₄, with product dimension and chirality +

Re-exposes `Coelestis.ParticlePhysics.productZeroModes_spec` (`Coelestis.ParticlePhysics.AxialAnomalyTwoPlane`) with its hypotheses unchanged. -/
theorem productZeroModes_spec (D₁ Γ₁ : Module.End ℂ V₁) (D₂ Γ₂ : Module.End ℂ V₂)
    [FiniteDimensional ℂ (LinearMap.ker D₁)] [FiniteDimensional ℂ (LinearMap.ker D₂)]
    (hChi₁ : ∀ u ∈ LinearMap.ker D₁, Γ₁ u = u) (hChi₂ : ∀ v ∈ LinearMap.ker D₂, Γ₂ v = v) :
    productZeroModes D₁ D₂ ≤ LinearMap.ker (dirac4 D₁ Γ₁ D₂) ∧
      Module.finrank ℂ (productZeroModes D₁ D₂) =
        Module.finrank ℂ (LinearMap.ker D₁) * Module.finrank ℂ (LinearMap.ker D₂) ∧
      ∀ w ∈ productZeroModes D₁ D₂, chirality4 Γ₁ Γ₂ w = w := by
  intros; apply _root_.Coelestis.ParticlePhysics.productZeroModes_spec (D₁ := D₁) (Γ₁ := Γ₁) (D₂ := D₂) (Γ₂ := Γ₂) (hChi₁ := hChi₁) (hChi₂ := hChi₂) <;> assumption

end

section
open TensorProduct
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

/-- PP-10.68: A tensor killed by D̸₁⊗1 and 1⊗D̸₂ lies in ker D̸₁ ⊗ ker D̸₂

Re-exposes `Coelestis.ParticlePhysics.mem_productZeroModes_of` (`Coelestis.ParticlePhysics.AxialAnomalyFourDimKernel`) with its hypotheses unchanged. -/
theorem mem_productZeroModes_of (D₁ : Module.End ℂ V₁) (D₂ : Module.End ℂ V₂)
    (ψ : V₁ ⊗[ℂ] V₂) (hLeft : TensorProduct.map D₁ (1 : Module.End ℂ V₂) ψ = 0)
    (hRight : TensorProduct.map (1 : Module.End ℂ V₁) D₂ ψ = 0) : ψ ∈ productZeroModes D₁ D₂ := by
  intros; apply _root_.Coelestis.ParticlePhysics.mem_productZeroModes_of (D₁ := D₁) (D₂ := D₂) (ψ := ψ) (hLeft := hLeft) (hRight := hRight) <;> assumption

end

section
open TensorProduct
variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]

/-- PP-10.69: ‖D̸₄ψ‖² = ‖(D̸₁⊗1)ψ‖² + ‖(1⊗D̸₂)ψ‖² for symmetric anticommuting factors

Re-exposes `Coelestis.ParticlePhysics.norm_dirac4_sq` (`Coelestis.ParticlePhysics.AxialAnomalyFourDimKernel`) with its hypotheses unchanged. -/
theorem norm_dirac4_sq {D₁ Γ₁ : Module.End ℂ V₁} {D₂ : Module.End ℂ V₂}
    (hD₁ : D₁.IsSymmetric) (hΓ₁ : Γ₁.IsSymmetric) (hD₂ : D₂.IsSymmetric)
    (hSq : Γ₁ * Γ₁ = 1) (hAnti : Γ₁ * D₁ = -(D₁ * Γ₁)) (ψ : V₁ ⊗[ℂ] V₂) :
    ‖dirac4 D₁ Γ₁ D₂ ψ‖ ^ 2 =
      ‖TensorProduct.map D₁ (1 : Module.End ℂ V₂) ψ‖ ^ 2 +
        ‖TensorProduct.map (1 : Module.End ℂ V₁) D₂ ψ‖ ^ 2 := by
  intros; apply _root_.Coelestis.ParticlePhysics.norm_dirac4_sq (D₁ := D₁) (Γ₁ := Γ₁) (D₂ := D₂) (hD₁ := hD₁) (hΓ₁ := hΓ₁) (hD₂ := hD₂) (hSq := hSq) (hAnti := hAnti) (ψ := ψ) <;> assumption

end

section
open TensorProduct
variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]

/-- PP-10.70: ker D̸₄ = ker D̸₁ ⊗ ker D̸₂, with product dimension and chirality +

Re-exposes `Coelestis.ParticlePhysics.dirac4_ker_spec` (`Coelestis.ParticlePhysics.AxialAnomalyFourDimKernel`) with its hypotheses unchanged. -/
theorem dirac4_ker_spec {D₁ Γ₁ : Module.End ℂ V₁} {D₂ Γ₂ : Module.End ℂ V₂}
    (hD₁ : D₁.IsSymmetric) (hΓ₁ : Γ₁.IsSymmetric) (hD₂ : D₂.IsSymmetric)
    (hSq : Γ₁ * Γ₁ = 1) (hAnti : Γ₁ * D₁ = -(D₁ * Γ₁))
    [FiniteDimensional ℂ (LinearMap.ker D₁)] [FiniteDimensional ℂ (LinearMap.ker D₂)]
    (hChi₁ : ∀ u ∈ LinearMap.ker D₁, Γ₁ u = u) (hChi₂ : ∀ v ∈ LinearMap.ker D₂, Γ₂ v = v) :
    Module.finrank ℂ (LinearMap.ker (dirac4 D₁ Γ₁ D₂)) =
        Module.finrank ℂ (LinearMap.ker D₁) * Module.finrank ℂ (LinearMap.ker D₂) ∧
      ∀ w ∈ LinearMap.ker (dirac4 D₁ Γ₁ D₂), chirality4 Γ₁ Γ₂ w = w := by
  intros; apply _root_.Coelestis.ParticlePhysics.dirac4_ker_spec (D₁ := D₁) (Γ₁ := Γ₁) (D₂ := D₂) (Γ₂ := Γ₂) (hD₁ := hD₁) (hΓ₁ := hΓ₁) (hD₂ := hD₂) (hSq := hSq) (hAnti := hAnti) (hChi₁ := hChi₁) (hChi₂ := hChi₂) <;> assumption

end

section
open Complex MeasureTheory Set ComplexConjugate
variable {K Lx Ly : ℝ}

/-- PP-10.71: The cell L² inner product on smooth magnetic-torus spinors is definite

Re-exposes `Coelestis.ParticlePhysics.spinorInner_definite` (`Coelestis.ParticlePhysics.AxialAnomalyTorusL2`) with its hypotheses unchanged. -/
theorem spinorInner_definite (hLx : 0 < Lx) (hLy : 0 < Ly) (ψ : TorusSpinor K Lx Ly)
    (h : spinorInner ψ ψ = 0) : ψ = 0 := by
  intros; apply _root_.Coelestis.ParticlePhysics.spinorInner_definite (hLx := hLx) (hLy := hLy) (ψ := ψ) (h := h) <;> assumption

end

section
open Complex MeasureTheory Set ComplexConjugate
variable {K Lx Ly : ℝ}

/-- PP-10.72: The Dirac operator on smooth magnetic-torus spinors is symmetric for the cell L² inner product

Re-exposes `Coelestis.ParticlePhysics.l2Dirac_isSymmetric` (`Coelestis.ParticlePhysics.AxialAnomalyTorusL2`) with its hypotheses unchanged. -/
theorem l2Dirac_isSymmetric [Fact (0 < Lx)] [Fact (0 < Ly)] :
    (l2Dirac K Lx Ly).IsSymmetric := by
  intros; apply _root_.Coelestis.ParticlePhysics.l2Dirac_isSymmetric <;> assumption

end

section
open Complex MeasureTheory Set ComplexConjugate

/-- PP-10.73: On T²×T², all zero modes of D̸₄ are products: dimension N₁N₂, chirality +, equal to (e²/32π²)∫εFF

Re-exposes `Coelestis.ParticlePhysics.torus_four_dim_all_zero_modes` (`Coelestis.ParticlePhysics.AxialAnomalyTorusL2`) with its hypotheses unchanged. -/
theorem torus_four_dim_all_zero_modes {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)]
    [Fact (0 < L₂)] [Fact (0 < L₃)] (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    LinearMap.ker (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)) =
        productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) ∧
      Module.finrank ℂ (LinearMap.ker
        (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))) = N₁ * N₂ ∧
      (∀ w ∈ LinearMap.ker
          (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)),
        chirality4 (l2Chirality K₁ L₀ L₁) (l2Chirality K₂ L₂ L₃) w = w) ∧
      ((N₁ * N₂ : ℕ) : ℝ) =
        1 / (32 * Real.pi ^ 2) * (8 * K₁ * K₂) * (L₀ * L₁ * L₂ * L₃) := by
  intros; apply _root_.Coelestis.ParticlePhysics.torus_four_dim_all_zero_modes (K₁ := K₁) (K₂ := K₂) (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) (hK₁ := hK₁) (hK₂ := hK₂) (N₁ := N₁) (N₂ := N₂) (hN₁ := hN₁) (hN₂ := hN₂) (hFlux₁ := hFlux₁) (hFlux₂ := hFlux₂) <;> assumption

end

section
open Complex TensorProduct
variable {K₁ L₀ L₁ K₂ L₂ L₃ : ℝ}

/-- PP-10.74: The algebraic tensor product embeds into fields on ℝ⁴ as finite sums of products

Re-exposes `Coelestis.ParticlePhysics.t4Field_injective` (`Coelestis.ParticlePhysics.AxialAnomalyT4Realization`) with its hypotheses unchanged. -/
theorem t4Field_injective : Function.Injective (t4Field K₁ L₀ L₁ K₂ L₂ L₃) := by
  intros; apply _root_.Coelestis.ParticlePhysics.t4Field_injective <;> assumption

end

section
open Complex TensorProduct
variable {K₁ L₀ L₁ K₂ L₂ L₃ : ℝ}

/-- PP-10.75: On the realized fields D̸₄ is the four-dimensional Dirac differential operator, with an N₁N₂-dimensional zero-mode space

Re-exposes `Coelestis.ParticlePhysics.t4_field_zero_modes` (`Coelestis.ParticlePhysics.AxialAnomalyT4Realization`) with its hypotheses unchanged. -/
theorem t4_field_zero_modes [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    (∀ w : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃,
        dirac4Field K₁ K₂ (t4Field K₁ L₀ L₁ K₂ L₂ L₃ w) = 0 ↔
          w ∈ productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)) ∧
      Module.finrank ℂ ((productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
        (t4Field K₁ L₀ L₁ K₂ L₂ L₃)) = N₁ * N₂ := by
  intros; apply _root_.Coelestis.ParticlePhysics.t4_field_zero_modes (hK₁ := hK₁) (hK₂ := hK₂) (N₁ := N₁) (N₂ := N₂) (hN₁ := hN₁) (hN₂ := hN₂) (hFlux₁ := hFlux₁) (hFlux₂ := hFlux₂) <;> assumption

end

section
open Coelestis.AdvancedQuantum (diagonalOperator diagonalOperator_isEssentiallySelfAdjoint
  diagonalOperator_apply_basis)
open LinearPMap ComplexConjugate
variable {ι E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- PP-10.76: A symmetric operator with a Hilbert eigenbasis in a completion is essentially self-adjoint, with closure equal to the diagonal closure

Re-exposes `Coelestis.ParticlePhysics.transportOp_closure_eq` (`Coelestis.ParticlePhysics.AxialAnomalyTorusESA`) with its hypotheses unchanged. -/
theorem transportOp_closure_eq (D : E →ₗ[ℂ] E) (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H)
    (b : HilbertBasis ι ℂ H) (u : ι → E) (hu : ∀ i, j (u i) = b i) (lam : ι → ℝ)
    (heig : ∀ i, D (u i) = (lam i : ℂ) • u i) :
    (transportOp D j).closure = (diagonalOperator b lam).closure ∧
      (transportOp D j).IsEssentiallySelfAdjoint := by
  intros; apply _root_.Coelestis.ParticlePhysics.transportOp_closure_eq (D := D) (hD := hD) (j := j) (b := b) (u := u) (hu := hu) (lam := lam) (heig := heig) <;> assumption

end

section
open Coelestis.AdvancedQuantum (diagonalOperator diagonalOperator_isEssentiallySelfAdjoint
  diagonalOperator_apply_basis)
open LinearPMap ComplexConjugate
variable {ι E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- PP-10.77: The kernel of that self-adjoint closure is the image of ker D when ker D is finite-dimensional

Re-exposes `Coelestis.ParticlePhysics.eigenbasis_esa_zero_modes` (`Coelestis.ParticlePhysics.AxialAnomalyTorusESA`) with its hypotheses unchanged. -/
theorem eigenbasis_esa_zero_modes (D : E →ₗ[ℂ] E) (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H)
    (b : HilbertBasis ι ℂ H) (u : ι → E) (hu : ∀ i, j (u i) = b i) (lam : ι → ℝ)
    (heig : ∀ i, D (u i) = (lam i : ℂ) • u i) [FiniteDimensional ℂ (LinearMap.ker D)] :
    (transportOp D j).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp D j).closure.toFun).map
          (transportOp D j).closure.domain.subtype = (LinearMap.ker D).map j.toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker D).map j.toLinearMap) =
        Module.finrank ℂ (LinearMap.ker D) := by
  intros; apply _root_.Coelestis.ParticlePhysics.eigenbasis_esa_zero_modes (D := D) (hD := hD) (j := j) (b := b) (u := u) (hu := hu) (lam := lam) (heig := heig) <;> assumption

end

section
open Coelestis.AdvancedQuantum (diagonalOperator diagonalOperator_isEssentiallySelfAdjoint
  diagonalOperator_apply_basis)
open LinearPMap ComplexConjugate
variable {ι : Type*} {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]

/-- PP-10.78: Given the Landau eigenbasis on the torus, the self-adjoint L² Dirac operator has exactly N zero modes of chirality + (conditional form; see PP-10.87)

Re-exposes `Coelestis.ParticlePhysics.torus_l2_zero_modes` (`Coelestis.ParticlePhysics.AxialAnomalyTorusESA`) with its hypotheses unchanged. -/
theorem torus_l2_zero_modes (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N)
    (b : HilbertBasis ι ℂ (UniformSpace.Completion (TorusL2 K Lx Ly)))
    (u : ι → TorusL2 K Lx Ly) (hu : ∀ i, (u i : UniformSpace.Completion (TorusL2 K Lx Ly)) = b i)
    (lam : ι → ℝ) (heig : ∀ i, l2Dirac K Lx Ly (u i) = (lam i : ℂ) • u i) :
    (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (l2Dirac K Lx Ly)
          UniformSpace.Completion.toComplₗᵢ).closure.toFun).map
          (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).closure.domain.subtype =
        (LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap) = N ∧
      ∀ ψ ∈ LinearMap.ker (l2Dirac K Lx Ly), l2Chirality K Lx Ly ψ = ψ := by
  intros; apply _root_.Coelestis.ParticlePhysics.torus_l2_zero_modes (hK := hK) (N := N) (hN := hN) (hFlux := hFlux) (b := b) (u := u) (hu := hu) (lam := lam) (heig := heig) <;> assumption

end

section
open Complex MeasureTheory
open scoped InnerProductSpace
open QuantumMechanics.OneDimension Constants

/-- PP-10.79: Raising polynomials have degree n

Re-exposes `Coelestis.ParticlePhysics.raisePoly_natDegree` (`Coelestis.ParticlePhysics.AxialAnomalyHermiteMoments`) with its hypotheses unchanged. -/
theorem raisePoly_natDegree {K : ℝ} (hK : K ≠ 0) (k : ℝ) (n : ℕ) :
    (raisePoly K k n).natDegree = n ∧ (raisePoly K k n).leadingCoeff = (2 * K : ℂ) ^ n := by
  intros; apply _root_.Coelestis.ParticlePhysics.raisePoly_natDegree (K := K) (hK := hK) (k := k) (n := n) <;> assumption

end

section
open Complex MeasureTheory
open scoped InnerProductSpace
open QuantumMechanics.OneDimension Constants

/-- PP-10.80: Completeness of the shifted Hermite functions in L²(ℝ)

Re-exposes `Coelestis.ParticlePhysics.ae_zero_of_orthogonal_raisePoly` (`Coelestis.ParticlePhysics.AxialAnomalyHermiteMoments`) with its hypotheses unchanged. -/
theorem ae_zero_of_orthogonal_raisePoly {K : ℝ} (hK : 0 < K) (k : ℝ) {X : ℝ → ℂ}
    (hX : MemLp X 2 volume)
    (hOrth : ∀ n : ℕ, ∫ x : ℝ, starRingEnd ℂ ((raisePoly K k n).eval (x : ℂ) *
      cexp (gaussExponent k K x)) * X x = 0) :
    X =ᵐ[volume] 0 := by
  intros; apply _root_.Coelestis.ParticlePhysics.ae_zero_of_orthogonal_raisePoly (K := K) (hK := hK) (k := k) (X := X) (hX := hX) (hOrth := hOrth) <;> assumption

end

section
open MeasureTheory Set Complex
open scoped ENNReal
variable {K Lx Ly : ℝ}

/-- PP-10.81: Parseval in y for the torus Fourier coefficients

Re-exposes `Coelestis.ParticlePhysics.periodic_parseval` (`Coelestis.ParticlePhysics.AxialAnomalyTorusUnfold`) with its hypotheses unchanged. -/
theorem periodic_parseval {Ly : ℝ} (hLy : 0 < Ly) {g : ℝ → ℂ} (hg : Continuous g)
    (hper : ∀ t, g (t + Ly) = g t) :
    ∑' n : ℤ, ‖∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * g t‖ₑ ^ 2 =
      ENNReal.ofReal Ly * ∫⁻ t in Ioc (0 : ℝ) Ly, ‖g t‖ₑ ^ 2 := by
  intros; apply _root_.Coelestis.ParticlePhysics.periodic_parseval (Ly := Ly) (hLy := hLy) (g := g) (hg := hg) (hper := hper) <;> assumption

end

section
open MeasureTheory Set Complex
open scoped ENNReal
variable {K Lx Ly : ℝ}

/-- PP-10.82: Unfolding of the magnetic torus cell norm onto N real lines

Re-exposes `Coelestis.ParticlePhysics.cell_integral_norm_sq_unfold` (`Coelestis.ParticlePhysics.AxialAnomalyTorusUnfold`) with its hypotheses unchanged. -/
theorem cell_integral_norm_sq_unfold (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly) :
    ∫ p in torusCell Lx Ly, ‖ψ p.1 p.2‖ ^ 2 =
      Ly⁻¹ * ∑ r : Fin N, ∫ x, ‖modeCoeff Ly ψ (r : ℤ) x‖ ^ 2 := by
  intros; apply _root_.Coelestis.ParticlePhysics.cell_integral_norm_sq_unfold (hLx := hLx) (hLy := hLy) (N := N) (hN := hN) (hFlux := hFlux) (ψ := ψ) (hψ := hψ) <;> assumption

end

section
open Complex MeasureTheory ComplexConjugate
open scoped InnerProductSpace
variable {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]

/-- PP-10.83: Smooth torus Landau spinors are orthonormal

Re-exposes `Coelestis.ParticlePhysics.torusLandauSpinor_orthonormal` (`Coelestis.ParticlePhysics.AxialAnomalyTorusLandauBasis`) with its hypotheses unchanged. -/
theorem torusLandauSpinor_orthonormal (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    Orthonormal ℂ (torusLandauSpinor (Lx := Lx) (Ly := Ly) hK N hN hFlux) := by
  intros; apply _root_.Coelestis.ParticlePhysics.torusLandauSpinor_orthonormal (hK := hK) (N := N) (hN := hN) (hFlux := hFlux) <;> assumption

end

section
open Complex MeasureTheory ComplexConjugate
open scoped InnerProductSpace
variable {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]

/-- PP-10.84: The torus Landau spinors are total in L²(T²)

Re-exposes `Coelestis.ParticlePhysics.torusLandauSpinor_total` (`Coelestis.ParticlePhysics.AxialAnomalyTorusLandauBasis`) with its hypotheses unchanged. -/
theorem torusLandauSpinor_total (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    (Submodule.span ℂ (Set.range fun i =>
      (torusLandauSpinor (Lx := Lx) (Ly := Ly) hK N hN hFlux i :
        UniformSpace.Completion (TorusL2 K Lx Ly)))).topologicalClosure = ⊤ := by
  intros; apply _root_.Coelestis.ParticlePhysics.torusLandauSpinor_total (hK := hK) (N := N) (hN := hN) (hFlux := hFlux) <;> assumption

end

section
open LinearPMap
variable {ι A : Type} {E H : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- PP-10.85: Essential self-adjointness and closure kernel from finite invariant blocks

Re-exposes `Coelestis.ParticlePhysics.blocks_esa_zero_modes` (`Coelestis.ParticlePhysics.AxialAnomalyBlockESA`) with its hypotheses unchanged. -/
theorem blocks_esa_zero_modes
    (D : E →ₗ[ℂ] E) (hD : D.IsSymmetric) (j : E →ₗᵢ[ℂ] H) (w : ι → E) (hw : Orthonormal ℂ w)
    (htot : (Submodule.span ℂ (Set.range (j ∘ w))).topologicalClosure = ⊤)
    (β : ι → A) (hfin : ∀ a, (β ⁻¹' {a}).Finite)
    (hblock : ∀ i, D (w i) ∈ Submodule.span ℂ (w '' (β ⁻¹' {β i})))
    [FiniteDimensional ℂ (LinearMap.ker D)] :
    (transportOp D j).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp D j).closure.toFun).map
          (transportOp D j).closure.domain.subtype = (LinearMap.ker D).map j.toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker D).map j.toLinearMap) =
        Module.finrank ℂ (LinearMap.ker D) := by
  intros; apply _root_.Coelestis.ParticlePhysics.blocks_esa_zero_modes (D := D) (hD := hD) (j := j) (w := w) (hw := hw) (htot := htot) (β := β) (hfin := hfin) (hblock := hblock) <;> assumption

end

section
open LinearPMap

/-- PP-10.86: Hilbert tensor products: four-dimensional essential self-adjointness and zero modes from block data

Re-exposes `Coelestis.ParticlePhysics.dirac4_esa_zero_modes` (`Coelestis.ParticlePhysics.AxialAnomalyBlockESA`) with its hypotheses unchanged. -/
theorem dirac4_esa_zero_modes {ι₁ ι₂ A₁ A₂ : Type} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {D₁ Γ₁ : Module.End ℂ E₁} {D₂ : Module.End ℂ E₂}
    (hD₁ : D₁.IsSymmetric) (hΓ₁ : Γ₁.IsSymmetric) (hD₂ : D₂.IsSymmetric)
    (hSq : Γ₁ * Γ₁ = 1) (hAnti : Γ₁ * D₁ = -(D₁ * Γ₁))
    (w₁ : ι₁ → E₁) (w₂ : ι₂ → E₂) (hw₁ : Orthonormal ℂ w₁) (hw₂ : Orthonormal ℂ w₂)
    (htot₁ : (Submodule.span ℂ (Set.range fun i =>
      (w₁ i : UniformSpace.Completion E₁))).topologicalClosure = ⊤)
    (htot₂ : (Submodule.span ℂ (Set.range fun i =>
      (w₂ i : UniformSpace.Completion E₂))).topologicalClosure = ⊤)
    (β₁ : ι₁ → A₁) (β₂ : ι₂ → A₂) (hfin₁ : ∀ a, (β₁ ⁻¹' {a}).Finite)
    (hfin₂ : ∀ a, (β₂ ⁻¹' {a}).Finite)
    (hblock₁ : ∀ i, D₁ (w₁ i) ∈ Submodule.span ℂ (w₁ '' (β₁ ⁻¹' {β₁ i})))
    (hblock₂ : ∀ i, D₂ (w₂ i) ∈ Submodule.span ℂ (w₂ '' (β₂ ⁻¹' {β₂ i})))
    (hΓw : ∀ i, Γ₁ (w₁ i) ∈ Submodule.span ℂ {w₁ i})
    [FiniteDimensional ℂ (LinearMap.ker D₁)] [FiniteDimensional ℂ (LinearMap.ker D₂)] :
    (transportOp (dirac4 D₁ Γ₁ D₂) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (dirac4 D₁ Γ₁ D₂)
          UniformSpace.Completion.toComplₗᵢ).closure.toFun).map
          (transportOp (dirac4 D₁ Γ₁ D₂) UniformSpace.Completion.toComplₗᵢ).closure.domain.subtype =
        (productZeroModes D₁ D₂).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TensorProduct ℂ E₁ E₂)).toLinearMap ∧
      Module.finrank ℂ ((productZeroModes D₁ D₂).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TensorProduct ℂ E₁ E₂)).toLinearMap) =
        Module.finrank ℂ (LinearMap.ker D₁) * Module.finrank ℂ (LinearMap.ker D₂) := by
  intros; apply _root_.Coelestis.ParticlePhysics.dirac4_esa_zero_modes (ι₁ := ι₁) (ι₂ := ι₂) (A₁ := A₁) (A₂ := A₂) (E₁ := E₁) (E₂ := E₂) (D₁ := D₁) (Γ₁ := Γ₁) (D₂ := D₂) (hD₁ := hD₁) (hΓ₁ := hΓ₁) (hD₂ := hD₂) (hSq := hSq) (hAnti := hAnti) (w₁ := w₁) (w₂ := w₂) (hw₁ := hw₁) (hw₂ := hw₂) (htot₁ := htot₁) (htot₂ := htot₂) (β₁ := β₁) (β₂ := β₂) (hfin₁ := hfin₁) (hfin₂ := hfin₂) (hblock₁ := hblock₁) (hblock₂ := hblock₂) (hΓw := hΓw) <;> assumption

end

section
open LinearPMap
variable {K Lx Ly : ℝ}

/-- PP-10.87: The L² Dirac operator on T² is essentially self-adjoint with exactly N zero modes of chirality +

Re-exposes `Coelestis.ParticlePhysics.torus_l2_zero_modes_unconditional` (`Coelestis.ParticlePhysics.AxialAnomalyTorusL2Index`) with its hypotheses unchanged. -/
theorem torus_l2_zero_modes_unconditional [Fact (0 < Lx)] [Fact (0 < Ly)] (hK : 0 < K)
    (N : ℕ) (hN : 0 < N) (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (l2Dirac K Lx Ly)
          UniformSpace.Completion.toComplₗᵢ).closure.toFun).map
          (transportOp (l2Dirac K Lx Ly) UniformSpace.Completion.toComplₗᵢ).closure.domain.subtype =
        (LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap ∧
      Module.finrank ℂ ((LinearMap.ker (l2Dirac K Lx Ly)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap) = N ∧
      ∀ ψ ∈ LinearMap.ker (l2Dirac K Lx Ly), l2Chirality K Lx Ly ψ = ψ := by
  intros; apply _root_.Coelestis.ParticlePhysics.torus_l2_zero_modes_unconditional (hK := hK) (N := N) (hN := hN) (hFlux := hFlux) <;> assumption

end

section
open LinearPMap
variable {K Lx Ly : ℝ}

/-- PP-10.88: On L²(T²)⊗̂L²(T²), D̸₄ is essentially self-adjoint with N₁N₂ zero modes, equal to (e²/32π²)∫εFF

Re-exposes `Coelestis.ParticlePhysics.torus_four_dim_l2_zero_modes` (`Coelestis.ParticlePhysics.AxialAnomalyTorusL2Index`) with its hypotheses unchanged. -/
theorem torus_four_dim_l2_zero_modes {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)]
    [Fact (0 < L₂)] [Fact (0 < L₃)] (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁)
          (l2Dirac K₂ L₂ L₃)) UniformSpace.Completion.toComplₗᵢ).closure.toFun).map
          (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
            UniformSpace.Completion.toComplₗᵢ).closure.domain.subtype =
        (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
            (E := TensorProduct ℂ (TorusL2 K₁ L₀ L₁) (TorusL2 K₂ L₂ L₃))).toLinearMap ∧
      Module.finrank ℂ ((productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
            (E := TensorProduct ℂ (TorusL2 K₁ L₀ L₁) (TorusL2 K₂ L₂ L₃))).toLinearMap) =
        N₁ * N₂ := by
  intros; apply _root_.Coelestis.ParticlePhysics.torus_four_dim_l2_zero_modes (K₁ := K₁) (K₂ := K₂) (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) (hK₁ := hK₁) (hK₂ := hK₂) (N₁ := N₁) (N₂ := N₂) (hN₁ := hN₁) (hN₂ := hN₂) (hFlux₁ := hFlux₁) (hFlux₂ := hFlux₂) <;> assumption

end

section
open MeasureTheory
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- PP-10.89: Products of L² functions on finite product measure spaces are total

Re-exposes `Coelestis.ParticlePhysics.lpTensor_span_dense` (`Coelestis.ParticlePhysics.AxialAnomalyProductL2`) with its hypotheses unchanged. -/
theorem lpTensor_span_dense :
    (Submodule.span ℂ (Set.range fun fg : Lp ℂ 2 μ × Lp ℂ 2 ν => lpTensor fg.1 fg.2)).topologicalClosure = ⊤ := by
  intros; apply _root_.Coelestis.ParticlePhysics.lpTensor_span_dense <;> assumption

end

section
open Complex MeasureTheory Set ComplexConjugate Filter Topology
open scoped ContDiff
variable {K Lx Ly : ℝ}

/-- PP-10.90: The completion of smooth magnetic-torus spinors is all of L²(cell)² under flux quantization

Re-exposes `Coelestis.ParticlePhysics.cellEmbedCompletion_surjective` (`Coelestis.ParticlePhysics.AxialAnomalyTorusCellL2`) with its hypotheses unchanged. -/
theorem cellEmbedCompletion_surjective {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (N : ℤ) (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    Function.Surjective (cellEmbedCompletion K Lx Ly) := by
  intros; apply _root_.Coelestis.ParticlePhysics.cellEmbedCompletion_surjective (K := K) (Lx := Lx) (Ly := Ly) (N := N) (hFlux := hFlux) <;> assumption

end

section
open MeasureTheory LinearPMap
open scoped TensorProduct
variable {K₁ L₀ L₁ K₂ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)]
  [Fact (0 < L₃)]

/-- PP-10.91: L²(T²) ⊗̂ L²(T²) ≅ L²(T⁴ cell)⁴ isometrically and onto

Re-exposes `Coelestis.ParticlePhysics.t4EmbedCompletion_surjective` (`Coelestis.ParticlePhysics.AxialAnomalyT4CellL2`) with its hypotheses unchanged. -/
theorem t4EmbedCompletion_surjective (N₁ N₂ : ℤ) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    Function.Surjective (t4EmbedCompletion K₁ L₀ L₁ K₂ L₂ L₃) := by
  intros; apply _root_.Coelestis.ParticlePhysics.t4EmbedCompletion_surjective (N₁ := N₁) (N₂ := N₂) (hFlux₁ := hFlux₁) (hFlux₂ := hFlux₂) <;> assumption

end

section
open MeasureTheory LinearPMap
open scoped TensorProduct

/-- PP-10.92: On L²(T⁴ cell)⁴, D̸₄ is essentially self-adjoint with an N₁N₂-dimensional kernel (chirality not stated; see PP-10.93)

Re-exposes `Coelestis.ParticlePhysics.torus_four_dim_cell_zero_modes` (`Coelestis.ParticlePhysics.AxialAnomalyT4CellL2`) with its hypotheses unchanged. -/
theorem torus_four_dim_cell_zero_modes {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)]
    [Fact (0 < L₂)] [Fact (0 < L₃)] (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁)
          (l2Dirac K₂ L₂ L₃)) (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.toFun).map
          (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
            (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.domain.subtype =
        (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap ∧
      Module.finrank ℂ ((productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap) = N₁ * N₂ := by
  intros; apply _root_.Coelestis.ParticlePhysics.torus_four_dim_cell_zero_modes (K₁ := K₁) (K₂ := K₂) (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) (hK₁ := hK₁) (hK₂ := hK₂) (N₁ := N₁) (N₂ := N₂) (hN₁ := hN₁) (hN₂ := hN₂) (hFlux₁ := hFlux₁) (hFlux₂ := hFlux₂) <;> assumption

end

section
open MeasureTheory LinearPMap
open scoped TensorProduct

/-- PP-10.93: On L²(T⁴ cell)⁴, D̸₄ is essentially self-adjoint with N₁N₂ zero modes, all of chirality + on the algebraic tensor product: the index is N₁N₂

Re-exposes `Coelestis.ParticlePhysics.torus_four_dim_cell_zero_modes_chiral` (`Coelestis.ParticlePhysics.AxialAnomalyT4CellL2`) with its hypotheses unchanged. -/
theorem torus_four_dim_cell_zero_modes_chiral {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)]
    [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)] (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    ((transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).IsEssentiallySelfAdjoint ∧
      (LinearMap.ker (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁)
          (l2Dirac K₂ L₂ L₃)) (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.toFun).map
          (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
            (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.domain.subtype =
        (productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap ∧
      Module.finrank ℂ ((productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)).map
          (t4Embed K₁ L₀ L₁ K₂ L₂ L₃).toLinearMap) = N₁ * N₂) ∧
    ∀ w ∈ productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃),
      chirality4 (l2Chirality K₁ L₀ L₁) (l2Chirality K₂ L₂ L₃) w = w := by
  intros; apply _root_.Coelestis.ParticlePhysics.torus_four_dim_cell_zero_modes_chiral (K₁ := K₁) (K₂ := K₂) (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) (hK₁ := hK₁) (hK₂ := hK₂) (N₁ := N₁) (N₂ := N₂) (hN₁ := hN₁) (hN₂ := hN₂) (hFlux₁ := hFlux₁) (hFlux₂ := hFlux₂) <;> assumption

end

end Coelestis.ParticlePhysics.AxialAnomaly
