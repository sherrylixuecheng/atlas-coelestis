import Mathlib

/-!
# CP-18 · Volume-uniform long-range order on the torus in dimension `d ≥ 3`

**Theory.** The finite-volume core of the Fröhlich–Simon–Spencer long-range-order theorem.
CP-63 (`FSSFiniteLongRangeOrder`) proves, on the periodic box `V = (ZMod L)^d`, that
`E[Σ_k (Σ_x σ_x^k)²] / |V|² ≥ 1 - (N/|V|) Σ_{p ≠ 0} (2/β)/λ_p`. This file bounds the
infrared sum `(1/|V|) Σ_{p ≠ 0} 1/λ_p` by a constant `K(d)` independent of `L` when `d ≥ 3`,
and concludes a lower bound on the squared magnetisation per site squared that is uniform in
the volume: for `β ≥ 4 N K(d)` it is at least `1/2` for every admissible `L`.

**Setting and assumptions.** Vertex set `V = (ZMod L)^d` with `d ≥ 3` (hypothesis `hd`),
`L` even (`hEven`) and `L > 2` (`hL`; the box `L = 2`, where the two neighbour displacements
`±e_i` coincide, is excluded). Coupling `fssUniTorusCoupling β` (`β` on nearest-neighbour pairs)
with `β > 0`; a single-spin space `S` with a finite nonzero a priori measure `μ₀`; a measurable
spin map `σ : S → ℝ^N` with values on the unit sphere (`hUnit`). The definitions
`fssUniGibbsIntegral`, `fssUniTorusCoupling`, `fssUniGibbsMeasure`, `fssUniPairing`,
`fssUniAngle` and `fssUniEigenvalue` repeat, with identical bodies, the `fssLRO*` definitions
of CP-63 (themselves copies of CP-62's `fssFI*`). The constant is
`K(d) = fssUniConstant d = (2^d + 2·3^d) / (8·2^d)`; `K(3) = 31/32`.

**Results.**
* `fssUni_one_sub_cos_ge`: `1 - cos(2π a/L) ≥ 8 m(a)²/L²` with `m(a) = min(a, L - a)`.
* `fssUni_eigenvalue_ge`: `λ_p ≥ 32 m(p_j)²/L²` for every coordinate `j` (`L > 2`).
* `fssUni_card_le`: at most `2s + 1` residues `a` have `m(a) ≤ s`.
* `fssUni_weight_le`: `1/s² - 1/(s+1)² ≤ 2/s³` for `s ≥ 1`.
* `fssUni_infraredSum_le`: `(1/|V|) Σ_{p ≠ 0} 1/λ_p ≤ K(d)` for `d ≥ 3`, `L` even, `L > 2`.
* `fssUniTorusGibbs_longRangeOrder`: `E[Σ_k (Σ_x σ_x^k)²]/|V|² ≥ 1 - 2 N K(d)/β`.
* `fssUniTorusGibbs_longRangeOrder_half`: if `β ≥ 4 N K(d)` the left side is at least `1/2`.

**Proof sketch.** Jordan's inequality in the form `cos x ≤ 1 - 2x²/π²` (`|x| ≤ π`), applied
to `x = 2πa/L` or `x = 2πa/L - 2π`, gives the cosine bound, hence `λ_p ≥ 32 R(p)²/L²` with
`R(p) = max_j m(p_j) ∈ [1, L/2]` for `p ≠ 0`. Writing `n = L/2` and telescoping
`1/R² = 1/(n+1)² + Σ_{s=R}^{n} (1/s² - 1/(s+1)²)`, exchanging the sums and counting
`#{p : R(p) ≤ s} ≤ (2s+1)^d` gives
`Σ_{p≠0} 1/R(p)² ≤ L^d/(n+1)² + Σ_{s=1}^{n} (2/s³)(3s)^d ≤ (2^d + 2·3^d) n^{d-2}`,
which uses `d ≥ 3`. Dividing by `|V| = (2n)^d` yields `K(d)`. The corollaries combine this
with CP-63.

**Not covered.** This is the uniform finite-volume form only: no infinite-volume Gibbs state,
weak limit or spontaneous magnetisation of a limiting state is constructed, and no convergence
of the infrared sum to a lattice Green's-function integral is proved. The constant `K(d)` is
far from optimal. Odd `L`, `L = 2`, `d ≤ 2` and spins off the unit sphere are excluded.

Catalogue: CP-18 (derived from CP-63).
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena

variable {d L : ℕ}

/-- Inhomogeneous Gibbs integral, identical to `fssLROGibbsIntegral`. -/
noncomputable def fssUniGibbsIntegral {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ) : ℝ :=
  ∫ ω : V → S, Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y *
      ∑ k, ((σ (ω x) k - h x k) - (σ (ω y) k - h y k)) ^ 2) ∂(Measure.pi fun _ => μ₀)

open Classical in
/-- Nearest-neighbour coupling on `(ZMod L)^d`, identical to `fssLROTorusCoupling`. -/
noncomputable def fssUniTorusCoupling {d L : ℕ} (β : ℝ) (x y : Fin d → ZMod L) : ℝ :=
  if ∃ i, y - x = Pi.single i 1 ∨ x - y = Pi.single i 1 then β else 0

/-- Normalised Gibbs measure, identical to `fssLROGibbsMeasure`. -/
noncomputable def fssUniGibbsMeasure {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) : Measure (V → S) :=
  (Measure.pi fun _ => μ₀).withDensity fun ω => ENNReal.ofReal
    (Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y * ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) /
      fssUniGibbsIntegral μ₀ σ J 0)

/-- The pairing `⟨p, x⟩ = Σ_j p_j x_j` in `ZMod L`, identical to `fssLROPairing`. -/
def fssUniPairing (p x : Fin d → ZMod L) : ZMod L := ∑ j, p j * x j

/-- The angle `2π a.val / L`, identical to `fssLROAngle`. -/
noncomputable def fssUniAngle (a : ZMod L) : ℝ := 2 * Real.pi * (a.val : ℝ) / L

open Classical in
/-- Eigenvalue of the oriented-bond Laplacian at momentum `p`, identical to
`fssLROEigenvalue`. -/
noncomputable def fssUniEigenvalue [NeZero L] (p : Fin d → ZMod L) : ℝ :=
  ∑ z : Fin d → ZMod L, if ∃ i, z = Pi.single i 1 ∨ -z = Pi.single i 1 then
    2 * (1 - Real.cos (fssUniAngle (fssUniPairing p z))) else 0

/-- The volume-uniform constant `K(d) = (2^d + 2·3^d)/(8·2^d)`. -/
noncomputable def fssUniConstant (d : ℕ) : ℝ := (2 ^ d + 2 * 3 ^ d) / (8 * 2 ^ d)


/-- Jordan-type cosine bound: `1 - cos(2π a/L) ≥ 8 m²/L²` with `m = min(a.val, L - a.val)`. -/
theorem fssUni_one_sub_cos_ge [NeZero L] (a : ZMod L) :
    8 * ((min a.val (L - a.val) : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤
      1 - Real.cos (2 * Real.pi * (a.val : ℝ) / L) := by
  sorry

/-- For `L > 2`, `λ_p ≥ 32 m(p_j)²/L²` for every coordinate `j`. -/
theorem fssUni_eigenvalue_ge [NeZero L] (hL : 2 < L) (p : Fin d → ZMod L) (j : Fin d) :
    32 * ((min (p j).val (L - (p j).val) : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ fssUniEigenvalue p := by
  sorry

/-- At most `2s + 1` residues `a ∈ ZMod L` satisfy `min(a.val, L - a.val) ≤ s`. -/
theorem fssUni_card_le [NeZero L] (s : ℕ) :
    (Finset.univ.filter fun a : ZMod L => min a.val (L - a.val) ≤ s).card ≤ 2 * s + 1 := by
  sorry

/-- `1/s² - 1/(s+1)² ≤ 2/s³` for `s ≥ 1`. -/
theorem fssUni_weight_le {s : ℝ} (hs : 1 ≤ s) :
    1 / s ^ 2 - 1 / (s + 1) ^ 2 ≤ 2 / s ^ 3 := by
  sorry

/-- Uniform infrared bound for `d ≥ 3`: `(1/|V|) Σ_{p ≠ 0} 1/λ_p ≤ K(d)` for every even
`L > 2`. -/
theorem fssUni_infraredSum_le [NeZero L] (hd : 3 ≤ d) (hEven : Even L) (hL : 2 < L) :
    1 / (Fintype.card (Fin d → ZMod L) : ℝ) *
        ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 1 / fssUniEigenvalue p ≤
      fssUniConstant d := by
  sorry

/-- Volume-uniform long-range order bound for `d ≥ 3`:
`E[Σ_k (Σ_x σ_x^k)²]/|V|² ≥ 1 - 2 N K(d)/β` for every even `L > 2`. -/
theorem fssUniTorusGibbs_longRangeOrder [NeZero L] (hd : 3 ≤ d) (hEven : Even L) (hL : 2 < L)
    {N : ℕ} {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) :
    1 - 2 * N * fssUniConstant d / β ≤
      (∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x, σ (ω x) k) ^ 2
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β))) /
        (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 := by
  sorry

/-- Volume-uniform long-range order with an explicit threshold: for `d ≥ 3`, every even
`L > 2` and `β ≥ 4 N K(d)`, `E[Σ_k (Σ_x σ_x^k)²]/|V|² ≥ 1/2`. -/
theorem fssUniTorusGibbs_longRangeOrder_half [NeZero L] (hd : 3 ≤ d) (hEven : Even L)
    (hL : 2 < L) {N : ℕ} {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) (hLarge : 4 * N * fssUniConstant d ≤ β) :
    1 / 2 ≤
      (∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x, σ (ω x) k) ^ 2
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β))) /
        (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 := by
  sorry

end Coelestis.CriticalPhenomena
