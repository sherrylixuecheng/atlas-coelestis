import CoelestisStatements.Response.Polarizability
import CoelestisStatements.QuantumDynamics.DysonAbsoluteConvergence

/-!
# AM-22 · Kramers–Heisenberg dispersion formula for light scattering (statement)

**Theory.** A photon `(ω, ε)` scatters off an atom in state `|i⟩` into a photon `(ω', ε')`, leaving
the atom in `|f⟩`. In second-order perturbation theory in the dipole coupling the amplitude is the
Kramers–Heisenberg sum over intermediate states

  `M_fi(ω, ω') = Σ_n [ ⟨f|D'|n⟩⟨n|D|i⟩ / (E_n − E_i − ω) + ⟨f|D|n⟩⟨n|D'|i⟩ / (E_n − E_i + ω') ]`,

with `D = d·ε` (absorption vertex) and `D' = d·ε'*` (emission vertex; `d·ε'` for a real polarization).
The first term absorbs first and then emits, the second emits first. It is the matrix element
`−⟨f| D' G(E_i + ω) D + D G(E_i − ω') D' |i⟩` of the resolvent `G(z) = (z − H₀)⁻¹` (the sign comes
from writing the denominators as `E_n − E_i ∓ …`). Energy conservation is `ω' = ω + E_i − E_f`;
`f = i` (`ω' = ω`) is Rayleigh scattering, `f ≠ i` Raman scattering. For `f = i` the amplitude is the
dynamic polarizability `α_{D'D}(ω)`, which for `D' = D` Hermitian is
`α(ω) = Σ_n 2 (E_n − E_i) |⟨n|D|i⟩|² / ((E_n − E_i)² − ω²)`: real and even in `ω`. Its static value
`α(0)` is the sum-over-states static polarizability of RS-02.

**Setting and conventions.** `ħ = 1`, so photon energies are the frequencies `ω, ω' : ℝ`. Finite
basis, the orthonormal eigenbasis of `H₀ = diagonal e` with real energies `e : ι → ℝ`, as in RS-02
(`CoelestisStatements/Response/Polarizability.lean`, whose `sosPolarizability` is imported and reused).
`D, D' : Matrix ι ι ℂ` are the matrices of the two dipole vertices in that basis, so `D n i = ⟨n|D|i⟩`.
Any Hermitian `H₀` on `ℂⁿ` reaches this form by the spectral theorem (conjugating `H₀`, `D`, `D'` by
one unitary). No Hermiticity of `D, D'` is assumed except where stated. The polarizability tensor of
RS-02 is recovered with `D = μ_b`, `D' = μ_a`.

**Resonances, Lean's `x / 0 = 0`, and the `n = i` terms.** The formulas are physical only away from
resonances. The resolvent identity (AM-22.2) assumes `E_i + ω ≠ E_n` and `E_i − ω' ≠ E_n` for every
`n` (in particular `ω, ω' ≠ 0`, the `n = i` poles). In the Rayleigh sum the two `n = i` terms are
`D'_ii D_ii / (−ω) + D_ii D'_ii / ω`; for `ω ≠ 0` they cancel exactly, so the permanent dipole never
contributes (AM-22.4). At `ω = 0` the same terms are individually singular; Lean's convention sets
them to `0`, which agrees with the `ω → 0` limit. We do not assume a vanishing permanent dipole or
exclude `n = i` by hand: AM-22.4 proves the cancellation, and AM-22.10 proves that `α_{ab}(ω)` tends
to the RS-02 value as `ω → 0`, under the hypothesis that level `i` is non-degenerate
(`e n ≠ e i` for `n ≠ i`). The real two-pole form (AM-22.6) assumes `(E_n − E_i)² ≠ ω²` for `n ≠ i`.
The static expressions at `ω = 0` have their usual nondegenerate perturbation-theory
interpretation when the other energy gaps are nonzero. With a degenerate level, the formal Lean
identities still use totalized division, and the physical static response requires degenerate
perturbation theory.

**Statements.**
* AM-22.1 `khResolvent_eq_diagonal`: off resonance, `(z − H₀)⁻¹ = diagonal (z − E_n)⁻¹`.
* AM-22.2 `kramersHeisenberg_eq_resolvent`: `M_fi = −⟨f| D' G(E_i + ω) D + D G(E_i − ω') D' |i⟩`.
* AM-22.3 `kramersHeisenberg_onShell`: with `ω' = ω + E_i − E_f` the second denominator is
  `E_n − E_f + ω` (the usual Raman form).
* AM-22.4 `kramersHeisenberg_rayleigh`: `M_ii(ω, ω) = α_{D'D}(ω)`.
* AM-22.4 `khPolarizability_eq_sum_erase`: the `n = i` terms cancel; `α` is a sum over `n ≠ i`.
* AM-22.5 `khPolarizability_neg`: `α_{DD}(−ω) = α_{DD}(ω)`.
* AM-22.6 `khPolarizability_eq_real`: for Hermitian `D`,
  `α_{DD}(ω) = Σ_n 2 (E_n − E_i) |D_ni|² / ((E_n − E_i)² − ω²)`, a real number.
* AM-22.7 `khPolarizability_zero_self`: `α_{DD}(0) = 2 Σ_{n≠i} |D_ni|² / (E_n − E_i)`.
* AM-22.8 `khPolarizability_zero_eq_sosPolarizability`: for Hermitian `μ_a`,
  `α_{μ_a μ_b}(0) = sosPolarizability e μ i a b` (RS-02).
* AM-22.9 `khPolarizability_continuousAt`: `α` is continuous at every `ω₀` with
  `(E_n − E_i)² ≠ ω₀²` for `n ≠ i`.
* AM-22.10 `tendsto_khPolarizability_static`: for a non-degenerate level, `α_{ab}(ω) → α^SOS_ab`
  as `ω → 0`.
* AM-22.11 `khPhotonCoupling_isHermitian`: the dipole coupling of the atom to one incoming and one
  outgoing photon mode is Hermitian.
* AM-22.12 `tendsto_secondOrderAmplitude_kramersHeisenberg`: on the energy shell and off
  resonance, the second-order time-ordered (Dyson) amplitude for
  `|i; one photon ω⟩ → |f; one photon ω'⟩`, divided by `t`, tends to `i M_fi(ω, ω')`.

**Derivation of the amplitude (AM-22.11, AM-22.12).** The sum `M_fi` above is a definition; these
two results derive it. The states are `(n, a, b)`: atom level `n`, occupation `a ∈ {0, 1}` of the
incoming mode and `b ∈ {0, 1}` of the outgoing mode, with free energy
`E_n + a ω + b ω'`. The coupling `V = D a + D† a† + D' a'† + D'† a'` (mode amplitudes absorbed into
`D` and `D'`) contains the rotating and the counter-rotating terms. The interaction-picture generator
is `−i V_I(t)` with `V_I(t)_{sr} = e^{i(E_s − E_r)t} V_{sr}`, and the second-order amplitude is the
`(f,0,1), (i,1,0)` entry of the ordered Dyson coefficient `D₂(t) = ∫₀ᵗ A(s) ∫₀ˢ A(r) dr ds` of
QD-38 (`dysonOrderedTerm`, with the `L∞` operator norm on matrices). The only intermediate states
are `(n,0,0)` (absorb first, gap `E_n − E_i − ω`) and `(n,1,1)` (emit first, gap `E_n − E_i + ω'`),
so the denominators, their signs and the two-term structure are computed, not assumed. Truncating
the occupations at `1` drops no second-order path for this transition. On shell each path gives
`(i/Δ)(t − (1 − e^{−iΔt})/(iΔ))`, so `D₂(t)/t → i M_fi`. Off resonance is needed: at a resonance
(two levels, `i = f = 0`, `ω = ω' = E₁ − E₀`, `D₁₀ ≠ 0`, `D'₀₁ ≠ 0`) the second-order amplitude grows
like `t²`, so `D₂(t)/t` diverges.

**Not covered here.** Damping (resonance widths `iΓ_n/2`) and the resonance region; the full
quantized radiation field (the `A²` seagull term of the `A·p` gauge, the equivalence of the two
gauges, and the photon mode sum); the golden-rule rate, cross sections and the `ω⁴` law; orientation
averaging; continuum intermediate states; and the identification of `α(ω)` with the linear response
of the exact time-dependent problem (RS-14 derives the mixed electric–magnetic case).

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/AMOPhysics/KramersHeisenberg.lean` under the same names, and `lake
comparator` checks that they prove exactly these statements. Catalogue id AM-22
(propositions AM-22.1–AM-22.12).
-/

namespace Coelestis.AMOPhysics

open Matrix Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The resolvent `G(z) = (z − H₀)⁻¹` of `H₀ = diagonal e`, as Mathlib's matrix inverse. -/
noncomputable def khResolvent (e : ι → ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  (z • (1 : Matrix ι ι ℂ) - diagonal fun n => (e n : ℂ))⁻¹

/-- The Kramers–Heisenberg amplitude `M_fi(ω, ω')`. -/
noncomputable def kramersHeisenberg (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i f : ι) (ω ω' : ℝ) : ℂ :=
  ∑ n, (D' f n * D n i / ((e n - e i - ω : ℝ) : ℂ) + D f n * D' n i / ((e n - e i + ω' : ℝ) : ℂ))

/-- The dynamic (Kramers–Heisenberg) polarizability `α_{D'D}(ω)` of level `i`. -/
noncomputable def khPolarizability (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i : ι) (ω : ℝ) : ℂ :=
  ∑ n, (D' i n * D n i / ((e n - e i - ω : ℝ) : ℂ) + D i n * D' n i / ((e n - e i + ω : ℝ) : ℂ))

/-- **AM-22.1 · Spectral form of the resolvent off resonance.** If `z ≠ E_n` for every `n`, the
resolvent `(z − H₀)⁻¹` is diagonal in the eigenbasis with entries `(z − E_n)⁻¹`. -/
theorem khResolvent_eq_diagonal (e : ι → ℝ) (z : ℂ) (hNonRes : ∀ n, z ≠ e n) :
    khResolvent e z = diagonal fun n => (z - e n)⁻¹ := by
  sorry

/-- **AM-22.2 · The amplitude as a second-order resolvent matrix element.** Off resonance,
`M_fi(ω, ω') = −⟨f| D' G(E_i + ω) D + D G(E_i − ω') D' |i⟩` with `G(z) = (z − H₀)⁻¹`. -/
theorem kramersHeisenberg_eq_resolvent (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i f : ι) (ω ω' : ℝ)
    (hNonResAbs : ∀ n, e i + ω ≠ e n) (hNonResEm : ∀ n, e i - ω' ≠ e n) :
    kramersHeisenberg e D D' i f ω ω' =
      -((D' * khResolvent e ((e i + ω : ℝ) : ℂ) * D +
          D * khResolvent e ((e i - ω' : ℝ) : ℂ) * D') f i) := by
  sorry

omit [DecidableEq ι] in
/-- **AM-22.3 · On-shell (Raman) form under energy conservation.** If `ω' = ω + E_i − E_f`,
`M_fi = Σ_n [D'_fn D_ni / (E_n − E_i − ω) + D_fn D'_ni / (E_n − E_f + ω)]`. -/
theorem kramersHeisenberg_onShell (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i f : ι) (ω ω' : ℝ)
    (hEnergy : ω' = ω + e i - e f) :
    kramersHeisenberg e D D' i f ω ω' =
      ∑ n, (D' f n * D n i / ((e n - e i - ω : ℝ) : ℂ) +
        D f n * D' n i / ((e n - e f + ω : ℝ) : ℂ)) := by
  sorry

omit [DecidableEq ι] in
/-- **AM-22.4 · Rayleigh scattering is the dynamic polarizability.** For `f = i` (so `ω' = ω`)
the amplitude is `α_{D'D}(ω)`. -/
theorem kramersHeisenberg_rayleigh (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i : ι) (ω : ℝ) :
    kramersHeisenberg e D D' i i ω ω = khPolarizability e D D' i ω := by
  sorry

/-- **AM-22.4 · The permanent-dipole terms cancel.** The two `n = i` terms of `α_{D'D}(ω)` sum to
zero (exactly for `ω ≠ 0`; by Lean's `x / 0 = 0` at `ω = 0`), so `α` is a sum over `n ≠ i`. -/
theorem khPolarizability_eq_sum_erase (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i : ι) (ω : ℝ) :
    khPolarizability e D D' i ω = ∑ n ∈ Finset.univ.erase i,
      (D' i n * D n i / ((e n - e i - ω : ℝ) : ℂ) + D i n * D' n i / ((e n - e i + ω : ℝ) : ℂ)) := by
  sorry

omit [DecidableEq ι] in
/-- **AM-22.5 · The polarizability is even in the frequency.** For `D' = D`, `α(−ω) = α(ω)`. -/
theorem khPolarizability_neg (e : ι → ℝ) (D : Matrix ι ι ℂ) (i : ι) (ω : ℝ) :
    khPolarizability e D D i (-ω) = khPolarizability e D D i ω := by
  sorry

/-- **AM-22.6 · Real two-pole form for a Hermitian dipole.** For Hermitian `D` and
`(E_n − E_i)² ≠ ω²` for `n ≠ i`, `α(ω) = Σ_n 2 (E_n − E_i) |⟨n|D|i⟩|² / ((E_n − E_i)² − ω²)`. -/
theorem khPolarizability_eq_real (e : ι → ℝ) (D : Matrix ι ι ℂ) (i : ι) (ω : ℝ)
    (hHerm : D.IsHermitian) (hNonRes : ∀ n, n ≠ i → (e n - e i) ^ 2 ≠ ω ^ 2) :
    khPolarizability e D D i ω =
      ((∑ n, 2 * (e n - e i) * Complex.normSq (D n i) / ((e n - e i) ^ 2 - ω ^ 2) : ℝ) : ℂ) := by
  sorry

/-- **AM-22.7 · Static value: twice the sum over states.** For Hermitian `D`,
`α(0) = 2 Σ_{n≠i} |⟨n|D|i⟩|² / (E_n − E_i)`. -/
theorem khPolarizability_zero_self (e : ι → ℝ) (D : Matrix ι ι ℂ) (i : ι)
    (hHerm : D.IsHermitian) :
    khPolarizability e D D i 0 =
      ((2 * ∑ n ∈ Finset.univ.erase i, Complex.normSq (D n i) / (e n - e i) : ℝ) : ℂ) := by
  sorry

/-- **AM-22.8 · Static tensor is RS-02's sum-over-states polarizability.** For Hermitian dipole
components `μ_a`, `α_{μ_a μ_b}(0) = α^SOS_ab = 2 Σ_{n≠i} Re(⟨i|μ_a|n⟩⟨n|μ_b|i⟩) / (E_n − E_i)`. -/
theorem khPolarizability_zero_eq_sosPolarizability {κ : Type*} (e : ι → ℝ)
    (μ : κ → Matrix ι ι ℂ) (i : ι) (hHerm : ∀ a, (μ a).IsHermitian) (a b : κ) :
    khPolarizability e (μ b) (μ a) i 0 = (Response.sosPolarizability e μ i a b : ℂ) := by
  sorry

/-- **AM-22.9 · Continuity away from resonances.** `α_{D'D}` is continuous at every `ω₀` with
`(E_n − E_i)² ≠ ω₀²` for all `n ≠ i` (the `n = i` terms having cancelled). -/
theorem khPolarizability_continuousAt (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i : ι) (ω₀ : ℝ)
    (hNonRes : ∀ n, n ≠ i → (e n - e i) ^ 2 ≠ ω₀ ^ 2) :
    ContinuousAt (khPolarizability e D D' i) ω₀ := by
  sorry

/-- **AM-22.10 · Static limit.** For a non-degenerate level `i` and Hermitian `μ_a`,
`α_{μ_a μ_b}(ω) → α^SOS_ab` (RS-02) as `ω → 0`. -/
theorem tendsto_khPolarizability_static {κ : Type*} (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (i : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hNondeg : ∀ n, n ≠ i → e n ≠ e i) (a b : κ) :
    Tendsto (khPolarizability e (μ b) (μ a) i) (𝓝 0)
      (𝓝 (Response.sosPolarizability e μ i a b : ℂ)) := by
  sorry

section Amplitude

open scoped Matrix.Norms.Operator

/-- Atom level, occupation of the incoming mode, occupation of the outgoing mode. -/
abbrev KHState (ι : Type*) := ι × Bool × Bool

/-- Energy `E_n + a ω + b ω'` of the uncoupled atom and photon modes, `ħ = 1`. -/
noncomputable def khFreeEnergy (e : ι → ℝ) (ω ω' : ℝ) (s : KHState ι) : ℝ :=
  e s.1 + (if s.2.1 then ω else 0) + (if s.2.2 then ω' else 0)

/-- Dipole coupling `D a + D† a† + D' a'† + D'† a'` between occupations `0` and `1`: `D` absorbs
the incoming photon, `D'` emits the outgoing one. It contains the rotating and the counter-rotating
terms. -/
noncomputable def khPhotonCoupling (D D' : Matrix ι ι ℂ) : Matrix (KHState ι) (KHState ι) ℂ :=
  Matrix.of fun s t => match s, t with
    | (m, false, q), (n, true, q') => if q = q' then D m n else 0
    | (m, true, q), (n, false, q') => if q = q' then star (D n m) else 0
    | (m, _, true), (n, _, false) => D' m n
    | (m, _, false), (n, _, true) => star (D' n m)
    | _, _ => 0

/-- Generator `−i V_I(t)` of the interaction picture, `V_I(t)_{sr} = e^{i(E_s − E_r)t} V_{sr}`. -/
noncomputable def khInteraction (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (ω ω' t : ℝ) :
    Matrix (KHState ι) (KHState ι) ℂ :=
  Matrix.of fun s r => -Complex.I *
    Complex.exp (Complex.I * (((khFreeEnergy e ω ω' s - khFreeEnergy e ω ω' r) * t : ℝ) : ℂ)) *
    khPhotonCoupling D D' s r

omit [Fintype ι] [DecidableEq ι] in
/-- **AM-22.11 · The two-mode dipole coupling is Hermitian.** -/
theorem khPhotonCoupling_isHermitian (D D' : Matrix ι ι ℂ) :
    (khPhotonCoupling D D').IsHermitian := by
  sorry

/-- **AM-22.12 · Kramers–Heisenberg sum as the second-order scattering amplitude.** On the energy
shell `ω' = ω + E_i − E_f` and off resonance, the second-order time-ordered Dyson amplitude for
`|i; one photon ω⟩ → |f; one photon ω'⟩`, divided by `t`, tends to `i M_fi(ω, ω')` as `t → ∞`. -/
theorem tendsto_secondOrderAmplitude_kramersHeisenberg (e : ι → ℝ) (D D' : Matrix ι ι ℂ)
    (i f : ι) (ω ω' : ℝ) (hEnergy : ω' = ω + e i - e f)
    (hNonResAbs : ∀ n, e i + ω ≠ e n) (hNonResEm : ∀ n, e i - ω' ≠ e n) :
    Tendsto (fun t : ℝ =>
        QuantumDynamics.dysonOrderedTerm (khInteraction e D D' ω ω') 2 t
          (f, false, true) (i, true, false) / (t : ℂ)) atTop
      (𝓝 (Complex.I * kramersHeisenberg e D D' i f ω ω')) := by
  sorry

end Amplitude

end Coelestis.AMOPhysics
