import Mathlib

/-!
# CP-18 · Finite-volume long-range order from the Fourier infrared bound

**Theory.** Fröhlich–Simon–Spencer long-range order in finite volume. On the periodic box
`V = (ZMod L)^d`, the Fourier characters `x ↦ exp(iθ_p(x))` are orthogonal, so the Plancherel
identity `Σ_p Σ_k |Σ_x e^{iθ_p(x)} φ_x^k|² = |V| Σ_x Σ_k (φ_x^k)²` holds for every field
`φ : V → ℝ^N`; for unit spins the right side is `|V|²`. Taking the Gibbs expectation,
splitting off the zero mode `p = 0` and bounding every nonzero mode by the Fourier infrared
bound (CP-62) gives a lower bound on the squared magnetisation:
`E[Σ_k (Σ_x σ_x^k)²] / |V|² ≥ 1 - (N/|V|) Σ_{p ≠ 0} (2/β)/λ_p`.

**Setting and assumptions.** Vertex set `V = (ZMod L)^d` with `L` even and nonzero;
coupling `fssLROTorusCoupling β` (`β` on nearest-neighbour pairs, `0` otherwise) with
`β > 0`; a single-spin space `S` with a finite nonzero a priori measure `μ₀`; a measurable
spin map `σ : S → ℝ^N` taking values on the unit sphere, `Σ_k (σ s k)² = 1` for every `s`
(explicit hypothesis `hUnit`). The definitions `fssLROGibbsIntegral`, `fssLROTorusCoupling`,
`fssLROGibbsMeasure`, `fssLROPairing`, `fssLROAngle` and `fssLROEigenvalue` repeat, under new
names and with identical bodies, those of `FSSFourierInfrared` (CP-62). The phase is
`θ_p(x) = 2π ⟨p, x⟩.val / L` with `⟨p, x⟩ = Σ_j p_j x_j ∈ ZMod L`.

**Results.**
* `fssLRO_characterSum`: `Σ_p exp(iθ_p(z)) = |V|` if `z = 0` and `0` otherwise.
* `fssLRO_plancherel`: the Plancherel identity for a vector-valued field.
* `fssLRO_plancherel_unit`: for unit-length fields the Plancherel sum is `|V|²`.
* `fssTorusGibbs_magnetisation_lower`: `|V|² - N |V| Σ_{p≠0} (2/β)/λ_p ≤ E[Σ_k (Σ_x σ_x^k)²]`.
* `fssTorusGibbs_longRangeOrder`: the same bound divided by `|V|²`.
* `fssLRO_rhs_pos`: the right side `1 - (N/|V|) Σ_{p≠0} (2/β)/λ_p` is positive as soon as
  `β > 2N (1/|V|) Σ_{p≠0} 1/λ_p`.

**Proof sketch.** `exp(iθ(a))` is Mathlib's standard additive character `ZMod.stdAddChar`;
`p ↦ exp(iθ_p(z))` is an additive character of `(ZMod L)^d`, nontrivial for `z ≠ 0`, so its
sum vanishes. Expanding `|S_p|² = S_p conj S_p` and summing over `p` gives Plancherel. The
long-range order bound integrates Plancherel against the (probability) Gibbs measure,
isolates `p = 0`, and applies the CP-62 bound `E|Ŝ_p^k|² ≤ (2/β)/λ_p |V|` for `p ≠ 0`.

**Not covered.** The thermodynamic limit (uniformity of `(1/|V|) Σ_{p≠0} 1/λ_p` in `L` for
`d ≥ 3`, its convergence to a lattice Green's-function integral, and the existence of an
infinite-volume Gibbs state with spontaneous magnetisation), odd `L`, and spins off the unit
sphere.

Catalogue: CP-18.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena

variable {d L : ℕ}

/-- Inhomogeneous Gibbs integral, identical to `fssFIGibbsIntegral`. -/
noncomputable def fssLROGibbsIntegral {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ) : ℝ :=
  ∫ ω : V → S, Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y *
      ∑ k, ((σ (ω x) k - h x k) - (σ (ω y) k - h y k)) ^ 2) ∂(Measure.pi fun _ => μ₀)

open Classical in
/-- Nearest-neighbour coupling on `(ZMod L)^d`, identical to `fssFITorusCoupling`. -/
noncomputable def fssLROTorusCoupling {d L : ℕ} (β : ℝ) (x y : Fin d → ZMod L) : ℝ :=
  if ∃ i, y - x = Pi.single i 1 ∨ x - y = Pi.single i 1 then β else 0

/-- Normalised Gibbs measure, identical to `fssFIGibbsMeasure`. -/
noncomputable def fssLROGibbsMeasure {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) : Measure (V → S) :=
  (Measure.pi fun _ => μ₀).withDensity fun ω => ENNReal.ofReal
    (Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y * ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) /
      fssLROGibbsIntegral μ₀ σ J 0)

/-- The pairing `⟨p, x⟩ = Σ_j p_j x_j` in `ZMod L`, identical to `fssFIPairing`. -/
def fssLROPairing (p x : Fin d → ZMod L) : ZMod L := ∑ j, p j * x j

/-- The angle `2π a.val / L`, identical to `fssFIAngle`. -/
noncomputable def fssLROAngle (a : ZMod L) : ℝ := 2 * Real.pi * (a.val : ℝ) / L

open Classical in
/-- Eigenvalue of the oriented-bond Laplacian at momentum `p`, identical to
`fssFIEigenvalue`. -/
noncomputable def fssLROEigenvalue [NeZero L] (p : Fin d → ZMod L) : ℝ :=
  ∑ z : Fin d → ZMod L, if ∃ i, z = Pi.single i 1 ∨ -z = Pi.single i 1 then
    2 * (1 - Real.cos (fssLROAngle (fssLROPairing p z))) else 0

/-- Orthogonality of characters: `Σ_p exp(iθ_p(z)) = |V|·[z = 0]`. -/
theorem fssLRO_characterSum [NeZero L] (z : Fin d → ZMod L) :
    (∑ p : Fin d → ZMod L, Complex.exp (↑(fssLROAngle (fssLROPairing p z)) * Complex.I)) =
      if z = 0 then (Fintype.card (Fin d → ZMod L) : ℂ) else 0 := by
  sorry

/-- Plancherel identity on the torus for a field `φ : V → ℝ^N`:
`Σ_p Σ_k |Σ_x e^{iθ_p(x)} φ_x^k|² = |V| Σ_x Σ_k (φ_x^k)²`. -/
theorem fssLRO_plancherel [NeZero L] {N : ℕ} (φ : (Fin d → ZMod L) → Fin N → ℝ) :
    (∑ p : Fin d → ZMod L, ∑ k, ‖∑ x, Complex.exp (↑(fssLROAngle (fssLROPairing p x)) *
        Complex.I) * (φ x k : ℂ)‖ ^ 2) =
      Fintype.card (Fin d → ZMod L) * ∑ x, ∑ k, φ x k ^ 2 := by
  sorry

/-- Sum rule for unit-length fields: the Plancherel sum equals `|V|²`. -/
theorem fssLRO_plancherel_unit [NeZero L] {N : ℕ} (φ : (Fin d → ZMod L) → Fin N → ℝ)
    (hUnit : ∀ x, ∑ k, φ x k ^ 2 = 1) :
    (∑ p : Fin d → ZMod L, ∑ k, ‖∑ x, Complex.exp (↑(fssLROAngle (fssLROPairing p x)) *
        Complex.I) * (φ x k : ℂ)‖ ^ 2) =
      (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 := by
  sorry

/-- Finite-volume long-range order, unnormalised:
`|V|² - N |V| Σ_{p≠0} (2/β)/λ_p ≤ E[Σ_k (Σ_x σ_x^k)²]` for unit spins. -/
theorem fssTorusGibbs_magnetisation_lower [NeZero L] (hEven : Even L) {N : ℕ}
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) :
    (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 - N * Fintype.card (Fin d → ZMod L) *
        ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssLROEigenvalue p ≤
      ∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x, σ (ω x) k) ^ 2 ∂(fssLROGibbsMeasure μ₀ σ (fssLROTorusCoupling β)) := by
  sorry

/-- Finite-volume long-range order:
`E[Σ_k (Σ_x σ_x^k)²] / |V|² ≥ 1 - (N/|V|) Σ_{p≠0} (2/β)/λ_p` for unit spins. -/
theorem fssTorusGibbs_longRangeOrder [NeZero L] (hEven : Even L) {N : ℕ}
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) :
    1 - N / Fintype.card (Fin d → ZMod L) *
        ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssLROEigenvalue p ≤
      (∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x, σ (ω x) k) ^ 2 ∂(fssLROGibbsMeasure μ₀ σ (fssLROTorusCoupling β))) /
        (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 := by
  sorry

/-- The long-range order bound is nontrivial for large `β`: if
`β > 2N (1/|V|) Σ_{p≠0} 1/λ_p` then `1 - (N/|V|) Σ_{p≠0} (2/β)/λ_p > 0`. -/
theorem fssLRO_rhs_pos [NeZero L] {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (hLarge : 2 * N / Fintype.card (Fin d → ZMod L) *
        ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 1 / fssLROEigenvalue p < β) :
    0 < 1 - N / Fintype.card (Fin d → ZMod L) *
        ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssLROEigenvalue p := by
  sorry

end Coelestis.CriticalPhenomena
