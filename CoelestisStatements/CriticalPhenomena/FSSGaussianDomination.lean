import Mathlib

/-!
# CP-18 · Gaussian domination on the periodic box

**Theory.** Fröhlich–Simon–Spencer Gaussian domination for a nearest-neighbour N-vector
type model on a periodic box: the inhomogeneous Gibbs integral
`Z(h) = ∫ exp(-(1/4) Σ_{x,y} J x y |(σ(ω x) - h x) - (σ(ω y) - h y)|²) Π_x dμ₀(ω x)`
is maximised by the zero field, `Z(h) ≤ Z(0)`. Expanding the square turns this into a
sub-Gaussian bound on the moment generating function of the bond observable
`X_h = Σ_{(x,y) bond} (h_y - h_x)·(σ_y - σ_x)` under the normalised Gibbs measure.

**Setting and assumptions.** Vertex set `(ZMod L)^d` with `L` even and nonzero; coupling
`fssGDTorusCoupling β`, equal to `β ≥ 0` on nearest-neighbour pairs `y - x = ±e_i` and `0`
otherwise; a single-spin space `S` with a finite a priori measure `μ₀`; a measurable spin
map `σ : S → ℝ^N` with bounded components (spheres `S^{N-1}` are one example); an
arbitrary field `h : (ZMod L)^d → ℝ^N`. For the MGF bound `β > 0`; for the Gibbs measure
to be a probability measure, `μ₀ ≠ 0`.

**Results.**
* `fss_le_const_of_reflection_list`: abstract maximiser argument. If each map of a list
  has a partner with `Z f² ≤ Z(f ∘ c) Z(f ∘ c')` and the composite of the list is
  constant, then `Z u ≤ Z(const)` for some constant field.
* `fssTorusGibbs_gaussianDomination`: `Z(h) ≤ Z(0)` on the torus.
* `fssTorusGibbs_expand`: `Z(h) = exp(-(β/4)‖∇h‖²) ∫ e^{-H(σ)} exp((β/2) X_h)`.
* `fssTorusGibbs_subgaussianMGF`: `X_h` has a sub-Gaussian MGF with parameter
  `(2/β) ‖∇h‖²` under `fssGDGibbsMeasure`.
* `fssGDGibbsMeasure_isProbability`, `fssGDGibbsIntegral_const`,
  `fssGDTorusGibbs_translate`: normalisation, invariance under constant shifts of the
  field, and translation invariance.

**Proof sketch.** Among the finitely many relabelled fields `h ∘ r`, `r : V → V`, pick
one maximising `Z`. Reflection Cauchy–Schwarz (CP-60, `fssTorusGibbs_reflection_sq_le`)
gives `Z(f)² ≤ Z(f ∘ ℓ) Z(f ∘ ρ)` for the two folds `ℓ`, `ρ` of the box through the planes
`x_j = -1/2, L/2 - 1/2`; translations leave `Z` unchanged. Hence precomposing a
maximiser with a fold or a translation gives another maximiser. The map
`x ↦ ℓ_j(x - e_j)` moves coordinate `j` one step towards `0` inside the half box, so its
`L`-th iterate sends coordinate `j` to `0`; composing over all `j` gives a constant map.
A maximiser composed with it is a constant field, whose integral equals `Z(0)` since only
field differences enter. For the MGF, expand the square and apply domination to the
field `(2t/β) h`.

**Not covered.** Unbounded spins (Gaussian or φ⁴ a priori measures), odd `L`, couplings
other than uniform nearest-neighbour, non-gradient bond fields in the MGF bound, the
Fourier-space infrared bound, the thermodynamic limit and long-range order.

Catalogue: CP-18.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena

/-- Inhomogeneous Gibbs integral
`Z(h) = ∫ exp(-(1/4) Σ_{x,y} J x y |(σ(ω x) - h x) - (σ(ω y) - h y)|²) Π_x dμ₀(ω x)`. -/
noncomputable def fssGDGibbsIntegral {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ) : ℝ :=
  ∫ ω : V → S, Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y *
      ∑ k, ((σ (ω x) k - h x k) - (σ (ω y) k - h y k)) ^ 2) ∂(Measure.pi fun _ => μ₀)

open Classical in
/-- Nearest-neighbour coupling on the periodic box `(ZMod L)^d`: `β` if `y - x = ±e_i`
for some `i`, and `0` otherwise. -/
noncomputable def fssGDTorusCoupling {d L : ℕ} (β : ℝ) (x y : Fin d → ZMod L) : ℝ :=
  if ∃ i, y - x = Pi.single i 1 ∨ x - y = Pi.single i 1 then β else 0

/-- Oriented nearest-neighbour bonds `(x, y)` of the periodic box, `y - x = ±e_i`. -/
abbrev fssGDTorusBond (d L : ℕ) : Type :=
  {p : (Fin d → ZMod L) × (Fin d → ZMod L) //
    ∃ i, p.2 - p.1 = Pi.single i 1 ∨ p.1 - p.2 = Pi.single i 1}

/-- Pair an oriented bond field with spin differences (same formula as CP-39). -/
noncomputable def fssGDBondObservable {Ω V E K : Type*} [Fintype E] [Fintype K]
    (tail head : E → V) (spin : Ω → V → K → ℝ) (field : E → K → ℝ) (ω : Ω) : ℝ :=
  ∑ e, ∑ k, field e k * (spin ω (head e) k - spin ω (tail e) k)

/-- Squared Euclidean norm of an oriented bond field (same formula as CP-39). -/
noncomputable def fssGDBondNormSq {E K : Type*} [Fintype E] [Fintype K]
    (field : E → K → ℝ) : NNReal :=
  ⟨∑ e, ∑ k, field e k ^ 2, Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

/-- Normalised Gibbs measure on configurations `ω : V → S`: density
`exp(-(1/4) Σ_{x,y} J x y |σ(ω x) - σ(ω y)|²) / Z(0)` against the product a priori measure. -/
noncomputable def fssGDGibbsMeasure {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) : Measure (V → S) :=
  (Measure.pi fun _ => μ₀).withDensity fun ω => ENNReal.ofReal
    (Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y * ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) /
      fssGDGibbsIntegral μ₀ σ J 0)

/-! ### Abstract maximiser argument -/

section Abstract

variable {V α : Type*}

/-- Abstract Gaussian-domination step. Let `Z` be a nonnegative weight on fields
`V → α` over a finite set. Suppose every map in the list `cs` comes with a partner map
such that `Z f ^ 2 ≤ Z (f ∘ c) * Z (f ∘ c')` for every field `f` (a reflection
Cauchy–Schwarz inequality, or invariance `Z (f ∘ c) = Z f` with `c' = c`), and the
composite of the list is a constant map. Then every `Z u` is bounded by `Z` of some
constant field. -/
theorem fss_le_const_of_reflection_list [Finite V] [Nonempty V] (Z : (V → α) → ℝ)
    (hZ : ∀ f, 0 ≤ Z f)
    (cs : List (V → V))
    (hcs : ∀ c ∈ cs, ∃ c' : V → V, ∀ f, Z f ^ 2 ≤ Z (f ∘ c) * Z (f ∘ c'))
    (hconst : ∀ x y, cs.foldr (· ∘ ·) id x = cs.foldr (· ∘ ·) id y) (u : V → α) :
    ∃ y, Z u ≤ Z (fun _ => u y) := by
  sorry

end Abstract

/-! ### General facts about the Gibbs integral -/

section Gibbs

variable {S : Type*} [MeasurableSpace S] {N : ℕ}

theorem fssGDGibbsIntegral_nonneg {V : Type*} [Fintype V] (μ₀ : Measure S)
    (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ) :
    0 ≤ fssGDGibbsIntegral μ₀ σ J h := by
  sorry

/-- Only differences of the field enter: a constant field gives the same integral as the
zero field. -/
theorem fssGDGibbsIntegral_const {V : Type*} [Fintype V] (μ₀ : Measure S)
    (σ : S → Fin N → ℝ) (J : V → V → ℝ) (a : Fin N → ℝ) :
    fssGDGibbsIntegral μ₀ σ J (fun _ => a) = fssGDGibbsIntegral μ₀ σ J 0 := by
  sorry

theorem fssGDGibbsIntegral_reindex {V W : Type*} [Fintype V] [Fintype W] (μ₀ : Measure S)
    [IsFiniteMeasure μ₀] (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ)
    (e : W ≃ V) :
    fssGDGibbsIntegral μ₀ σ J h =
      fssGDGibbsIntegral μ₀ σ (fun a b => J (e a) (e b)) (fun a => h (e a)) := by
  sorry

end Gibbs

/-! ### The periodic box -/

section Torus

variable {d L : ℕ}

/-- Translation invariance of the nearest-neighbour coupling. -/
theorem fssGDTorusCoupling_sub (β : ℝ) (t x y : Fin d → ZMod L) :
    fssGDTorusCoupling β (x - t) (y - t) = fssGDTorusCoupling β x y := by
  sorry

/-- Translation invariance of the torus Gibbs integral. -/
theorem fssGDTorusGibbs_translate [NeZero L] {S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    [IsFiniteMeasure μ₀] {N : ℕ} (σ : S → Fin N → ℝ) (β : ℝ) (t : Fin d → ZMod L)
    (h : (Fin d → ZMod L) → Fin N → ℝ) :
    fssGDGibbsIntegral μ₀ σ (fssGDTorusCoupling β) (fun x => h (x - t)) =
      fssGDGibbsIntegral μ₀ σ (fssGDTorusCoupling β) h := by
  sorry

/-- **Gaussian domination** on the periodic box `(ZMod L)^d`, `L` even, for the
nearest-neighbour O(N)-type Gibbs integral with `β ≥ 0`, bounded measurable spins and a
finite a priori measure: `Z(h) ≤ Z(0)` for every external field `h`. -/
theorem fssTorusGibbs_gaussianDomination [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] {N : ℕ}
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 ≤ β) (h : (Fin d → ZMod L) → Fin N → ℝ) :
    fssGDGibbsIntegral μ₀ σ (fssGDTorusCoupling β) h ≤
      fssGDGibbsIntegral μ₀ σ (fssGDTorusCoupling β) (0 : (Fin d → ZMod L) → Fin N → ℝ) := by
  sorry

end Torus

/-! ### Gibbs integrand, measurability and normalisation -/

theorem fssGDBondNormSq_coe {E K : Type*} [Fintype E] [Fintype K] (field : E → K → ℝ) :
    (fssGDBondNormSq field : ℝ) = ∑ e, ∑ k, field e k ^ 2 := by
  sorry

section Measure

variable {S : Type*} [MeasurableSpace S] {N : ℕ}

/-- The Gibbs measure is a probability measure when the a priori measure is nonzero
and the coupling is nonnegative. -/
theorem fssGDGibbsMeasure_isProbability {V : Type*} [Fintype V] (μ₀ : Measure S)
    [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) :
    IsProbabilityMeasure (fssGDGibbsMeasure μ₀ σ J) := by
  sorry

end Measure

/-! ### Expanding the square on the torus -/

section Expand

variable {d L : ℕ} {N : ℕ}

/-- **Expanding the square.** On the torus,
`Z(h) = exp(-(β/4) ‖∇h‖²) ∫ exp(-(1/4) Σ J |∇σ|²) exp((β/2) X_h) dμ₀^V`, where
`X_h = Σ_{bonds} (h_y - h_x)·(σ_y - σ_x)` is the bond observable of the gradient field and
`‖∇h‖²` its squared norm, both summed over oriented nearest-neighbour bonds. -/
theorem fssTorusGibbs_expand [NeZero L] {S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    (σ : S → Fin N → ℝ) (β : ℝ) (h : (Fin d → ZMod L) → Fin N → ℝ) :
    fssGDGibbsIntegral μ₀ σ (fssGDTorusCoupling β) h =
      Real.exp (-(β / 4) * (fssGDBondNormSq (fun e : fssGDTorusBond d L => fun k =>
          h e.1.2 k - h e.1.1 k) : ℝ)) *
        ∫ ω, Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, fssGDTorusCoupling β x y *
            ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) *
          Real.exp (β / 2 * fssGDBondObservable (fun e : fssGDTorusBond d L => e.1.1)
            (fun e => e.1.2) (fun ω x k => σ (ω x) k) (fun e k => h e.1.2 k - h e.1.1 k) ω)
          ∂(Measure.pi fun _ => μ₀) := by
  sorry

end Expand

section SubGaussian

variable {d L : ℕ} {N : ℕ}

/-- **Gaussian domination as a sub-Gaussian MGF bound.** Under the normalised torus Gibbs
measure, the bond observable `X_h` of every gradient field `∇h` satisfies
`E[exp(t X_h)] ≤ exp((2/β) ‖∇h‖² t² / 2)`, the hypothesis of CP-39 with
`invJ = 2/β`. -/
theorem fssTorusGibbs_subgaussianMGF [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (h : (Fin d → ZMod L) → Fin N → ℝ) :
    ProbabilityTheory.HasSubgaussianMGF
      (fssGDBondObservable (fun e : fssGDTorusBond d L => e.1.1) (fun e => e.1.2)
        (fun ω x k => σ (ω x) k) (fun e k => h e.1.2 k - h e.1.1 k))
      (Real.toNNReal (2 / β) *
        fssGDBondNormSq (fun e : fssGDTorusBond d L => fun k => h e.1.2 k - h e.1.1 k))
      (fssGDGibbsMeasure μ₀ σ (fssGDTorusCoupling β)) := by
  sorry

end SubGaussian

end Coelestis.CriticalPhenomena
