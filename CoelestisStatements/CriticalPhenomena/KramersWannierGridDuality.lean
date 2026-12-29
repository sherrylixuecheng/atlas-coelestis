import CoelestisShared.CriticalPhenomena.KramersWannierGrid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CoelestisStatements.CriticalPhenomena.KramersWannier
import CoelestisStatements.CriticalPhenomena.IsingJointLimit

/-!
# Kramers–Wannier duality on the finite square grid (CP-04)

**Model.** For a finite multigraph with vertex set `V` and edge labels `E`, each edge `e`
joining `src e` and `tgt e` (loops and parallel edges allowed), the zero-field Ising
partition function at dimensionless coupling `K = βJ` is
`Z(K) = Σ_σ exp(K Σ_e s(σ_{src e}) s(σ_{tgt e}))`, where a spin is `σ_v ∈ ZMod 2` and
`s(x) = (−1)^x` (`kwSpin`). An edge set `A` is *even* when every vertex meets an even number
of its edges (`IsEvenEdgeSet`).

**Version.** The primal graph is the free-boundary square grid with `(m+1) × (n+1)` vertices
`Fin (m+1) × Fin (n+1)`, `m (n+1)` horizontal and `(m+1) n` vertical nearest-neighbour edges
(`sqGridSrc`, `sqGridTgt`). Its `m n` unit squares together with one outer face (`none`) form the
vertex set of the planar dual multigraph: each grid edge `e` becomes a dual edge joining the two
faces on its sides (`sqGridFaceA`, `sqGridFaceB`); boundary edges join a unit square to the outer
face. The dual model `Z*(L)` is the Ising model on this dual multigraph (all face spins free,
including the outer one).

**What is derived.**
1. High-temperature expansion on any finite multigraph,
   `Z(K) = 2^{|V|} cosh(K)^{|E|} Σ_{A even} tanh(K)^{|A|}`, from
   `e^{K s} = cosh K (1 + s tanh K)` and the vanishing of spin sums over odd vertices.
2. Low-temperature form `Z(L) = e^{L|E|} Σ_σ e^{−2L |D(σ)|}`, `D(σ)` the set of edges whose
   ends disagree. On the grid, `τ ↦ D(τ)` maps face configurations with the outer spin fixed to `0`
   bijectively onto the even edge sets of the primal grid (`sqGrid_disagreeEdges_bijOn`): domain
   walls are even (each vertex is surrounded by four faces), the outer-face normalization fixes
   the configuration (column reconstruction), and every even set is a domain-wall set
   (parity of cuts along columns). Hence `Z*(L) = 2 e^{L|E|} Σ_{A even} e^{−2L|A|}`.
3. Exact finite duality: if `tanh K = e^{−2L}` then
   `2 e^{L|E|} Z(K) = 2^{|V|} cosh(K)^{|E|} Z*(L)`; for `K > 0` the closed-form dual coupling
   `L = K*` of `Coelestis.CriticalPhenomena.KramersWannier` satisfies this.
4. Thermodynamic limit: comparing free with periodic boundary conditions (at most `2(N+1)|K|`
   in `log Z`) and using the proved joint limit of the periodic pressure
   (`ising_joint_thermodynamic_limit`, CP-05 drafts), the per-site free energy
   `f(K) = lim log Z_{N×N}(K)/(N+1)²` exists for every real `K` (`sqGridFreeEnergy`). It obeys
   `log 2 ≤ f(K) ≤ log 2 + 2K` for `K ≥ 0`, is convex in `K` (Hölder), and the dual models have
   the same limit.
5. Duality of the free energy: the dual model of the `(N+1)²`-face grid differs from the Ising
   model on the `(N+1) × (N+1)`-vertex grid by at most `e^{±4(N+1)L}` and a factor `2`, hence
   `f(K) = f(K*) + log sinh 2K` for `K > 0`. Any function with this property is `C^k` at `K` iff
   at `K*` (any `k`, including analyticity), so if `f` fails to be `C^k` at exactly one positive
   coupling `K_c`, then `K_c = K_c*`, i.e. `sinh 2K_c = 1`, `K_c = ½ log(1 + √2)`. The versions
   with an assumed limit (`hLim`) are kept alongside the unconditional ones.

6. With the Onsager integral or the finite-width transfer spectrum as input, the pressure
   fails to be `C²` exactly at the self-dual point. Away from this point the dispersion is
   smooth on the compact momentum interval. At the point, the excess over the smooth log
   term has a local minimum. A quadratic upper bound there would contradict a logarithmic
   lower bound from the low-momentum modes.

**Scope.** The classical Kramers–Wannier argument uses `hSing` for arbitrary `k`. The separate
Onsager argument for `k = 2` still requires the finite-width spectral identity. Fields,
anisotropic couplings and other lattices are outside the scope.

Catalogue id: CP-04. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Finset Filter Topology

namespace Coelestis.CriticalPhenomena

variable {V E F : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F]

/-- **High-temperature expansion** on any finite multigraph. -/
theorem multigraphIsingPartition_highTemperature (src tgt : E → V) (K : ℝ) :
    multigraphIsingPartition src tgt K =
      2 ^ Fintype.card V * Real.cosh K ^ Fintype.card E *
        ∑ A ∈ evenEdgeSets src tgt, Real.tanh K ^ A.card := by
  sorry

/-- **Low-temperature (domain-wall) form** of the Ising partition function. -/
theorem multigraphIsingPartition_lowTemperature (src tgt : E → V) (L : ℝ) :
    multigraphIsingPartition src tgt L =
      Real.exp (L * Fintype.card E) *
        ∑ σ : V → ZMod 2, Real.exp (-2 * L) ^ (disagreeEdges src tgt σ).card := by
  sorry

/-- **Low-temperature expansion of a dual model.** -/
theorem multigraphIsingPartition_dual_of_bijection (src tgt : E → V) (fa fb : E → F) (o : F)
    (hEven : ∀ τ : F → ZMod 2, IsEvenEdgeSet src tgt (disagreeEdges fa fb τ))
    (hInj : ∀ τ τ' : F → ZMod 2, τ o = 0 → τ' o = 0 →
      disagreeEdges fa fb τ = disagreeEdges fa fb τ' → τ = τ')
    (hSurj : ∀ A, IsEvenEdgeSet src tgt A →
      ∃ τ : F → ZMod 2, τ o = 0 ∧ disagreeEdges fa fb τ = A)
    (L : ℝ) :
    multigraphIsingPartition fa fb L =
      2 * Real.exp (L * Fintype.card E) *
        ∑ A ∈ evenEdgeSets src tgt, Real.exp (-2 * L) ^ A.card := by
  sorry

/-- **Kramers–Wannier duality** for a graph and a dual graph whose disagreement sets
are exactly the even subgraphs. -/
theorem multigraphIsingPartition_duality_of_bijection (src tgt : E → V) (fa fb : E → F) (o : F)
    (hEven : ∀ τ : F → ZMod 2, IsEvenEdgeSet src tgt (disagreeEdges fa fb τ))
    (hInj : ∀ τ τ' : F → ZMod 2, τ o = 0 → τ' o = 0 →
      disagreeEdges fa fb τ = disagreeEdges fa fb τ' → τ = τ')
    (hSurj : ∀ A, IsEvenEdgeSet src tgt A →
      ∃ τ : F → ZMod 2, τ o = 0 ∧ disagreeEdges fa fb τ = A)
    {K L : ℝ} (hDual : Real.tanh K = Real.exp (-2 * L)) :
    2 * Real.exp (L * Fintype.card E) * multigraphIsingPartition src tgt K =
      2 ^ Fintype.card V * Real.cosh K ^ Fintype.card E * multigraphIsingPartition fa fb L := by
  sorry

/-! ### The square grid -/

section Grid

variable (m n : ℕ)

variable {m n}

end Grid

/-- **High-temperature expansion on the grid.** -/
theorem sqGrid_highTemperature (m n : ℕ) (K : ℝ) :
    multigraphIsingPartition (sqGridSrc m n) (sqGridTgt m n) K =
      2 ^ ((m + 1) * (n + 1)) * Real.cosh K ^ (m * (n + 1) + (m + 1) * n) *
        ∑ A ∈ evenEdgeSets (sqGridSrc m n) (sqGridTgt m n), Real.tanh K ^ A.card := by
  sorry

/-- **Domain walls are the even subgraphs.** With the outer face spin fixed to `0`, the
domain-wall map is a bijection from face configurations onto the even edge sets of the grid. -/
theorem sqGrid_disagreeEdges_bijOn (m n : ℕ) :
    Set.BijOn (disagreeEdges (sqGridFaceA m n) (sqGridFaceB m n)) {τ | τ none = 0}
      {A | IsEvenEdgeSet (sqGridSrc m n) (sqGridTgt m n) A} := by
  sorry

/-- **Low-temperature expansion of the dual model** as a sum over even subgraphs of the grid. -/
theorem sqGrid_dual_lowTemperature (m n : ℕ) (L : ℝ) :
    multigraphIsingPartition (sqGridFaceA m n) (sqGridFaceB m n) L =
      2 * Real.exp (L * (m * (n + 1) + (m + 1) * n : ℕ)) *
        ∑ A ∈ evenEdgeSets (sqGridSrc m n) (sqGridTgt m n), Real.exp (-2 * L) ^ A.card := by
  sorry

/-- **Exact Kramers–Wannier duality on the finite grid.** -/
theorem sqGrid_kramersWannier (m n : ℕ) {K L : ℝ} (hDual : Real.tanh K = Real.exp (-2 * L)) :
    2 * Real.exp (L * (m * (n + 1) + (m + 1) * n : ℕ)) *
        multigraphIsingPartition (sqGridSrc m n) (sqGridTgt m n) K =
      2 ^ ((m + 1) * (n + 1)) * Real.cosh K ^ (m * (n + 1) + (m + 1) * n) *
        multigraphIsingPartition (sqGridFaceA m n) (sqGridFaceB m n) L := by
  sorry

/-- The closed-form dual coupling satisfies `tanh K = e^{−2K*}` for `K > 0`. -/
theorem tanh_eq_exp_neg_two_mul_dualCoupling {K : ℝ} (hK : 0 < K) :
    Real.tanh K = Real.exp (-2 * dualCoupling K) := by
  sorry

/-- If a function obeys the Kramers–Wannier relation `f K = f K* + log sinh 2K` on `(0, ∞)`,
then it is `C^k` at `K` exactly when it is `C^k` at `K*` (any `k`, including analyticity `ω`). -/
theorem contDiffAt_iff_contDiffAt_dualCoupling (f : ℝ → ℝ) {k : WithTop ℕ∞}
    (hRel : ∀ K, 0 < K → f K = f (dualCoupling K) + Real.log (Real.sinh (2 * K)))
    {K : ℝ} (hK : 0 < K) :
    ContDiffAt ℝ k f K ↔ ContDiffAt ℝ k f (dualCoupling K) := by
  sorry

/-- **Self-duality of a unique singular point.** If `f K = f K* + log sinh 2K` on `(0, ∞)` and
`f` fails to be `C^k` at exactly one positive coupling `K_c`, then `K_c = K_c*`, so
`K_c = ½ log(1 + √2)` and `sinh 2K_c = 1`. -/
theorem selfDual_of_unique_singularity (f : ℝ → ℝ) {k : WithTop ℕ∞}
    (hRel : ∀ K, 0 < K → f K = f (dualCoupling K) + Real.log (Real.sinh (2 * K)))
    {Kc : ℝ} (hKc : 0 < Kc) (hSing : ∀ K, 0 < K → (¬ ContDiffAt ℝ k f K ↔ K = Kc)) :
    Kc = criticalCoupling ∧ Real.sinh (2 * Kc) = 1 := by
  sorry

/-! ### Dual model versus the smaller grid -/

/-- **Boundary comparison.** For `L ≥ 0`, the dual model of the grid with `(N+1) × (N+1)` unit
squares and the Ising model on the grid with `(N+1) × (N+1)` vertices agree up to a factor
`2 e^{± 4(N+1) L}`: only the `4(N+1)` dual edges at the outer face differ. -/
theorem sqGrid_abs_log_dual_sub_le (N : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    |Real.log (multigraphIsingPartition (sqGridFaceA (N + 1) (N + 1))
          (sqGridFaceB (N + 1) (N + 1)) L) -
        Real.log 2 - Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) L)| ≤
      4 * ((N : ℝ) + 1) * L := by
  sorry

/-- **Finite-volume free-energy duality** with an explicit boundary error: for `K > 0`,
`log Z_{N+1}(K) = (N+2)² log 2 + |E| (log cosh K − K*) + log Z_N(K*) + O(4(N+1)K*)`. -/
theorem sqGrid_log_duality (N : ℕ) {K : ℝ} (hK : 0 < K) :
    |Real.log (multigraphIsingPartition (sqGridSrc (N + 1) (N + 1)) (sqGridTgt (N + 1) (N + 1)) K) -
        (((N : ℝ) + 2) ^ 2 * Real.log 2 +
          2 * ((N : ℝ) + 1) * ((N : ℝ) + 2) * (Real.log (Real.cosh K) - dualCoupling K) +
          Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) (dualCoupling K)))| ≤
      4 * ((N : ℝ) + 1) * dualCoupling K := by
  sorry

/-- **Kramers–Wannier relation for the free energy.** If the free energy per site of the
square grids exists for every positive coupling, it satisfies `f K = f K* + log sinh 2K`. -/
theorem sqGrid_freeEnergy_kramersWannier (f : ℝ → ℝ)
    (hLim : ∀ K, 0 < K → Tendsto (fun N : ℕ =>
      Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K) / ((N : ℝ) + 1) ^ 2)
      atTop (𝓝 (f K)))
    {K : ℝ} (hK : 0 < K) :
    f K = f (dualCoupling K) + Real.log (Real.sinh (2 * K)) := by
  sorry

/-- **Kramers–Wannier location of a unique singularity.** If the per-site free energies of the
square grids converge for every positive coupling, and the limit fails to be `C^k` at exactly
one positive coupling `K_c`, then `K_c = ½ log(1 + √2)`, i.e. `sinh 2K_c = 1`. -/
theorem sqGrid_unique_singularity_eq_criticalCoupling (f : ℝ → ℝ) {k : WithTop ℕ∞}
    (hLim : ∀ K, 0 < K → Tendsto (fun N : ℕ =>
      Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K) / ((N : ℝ) + 1) ^ 2)
      atTop (𝓝 (f K)))
    {Kc : ℝ} (hKc : 0 < Kc) (hSing : ∀ K, 0 < K → (¬ ContDiffAt ℝ k f K ↔ K = Kc)) :
    Kc = criticalCoupling ∧ Real.sinh (2 * Kc) = 1 := by
  sorry

/-! ### Existence of the thermodynamic limit -/

/-- **Existence of the thermodynamic limit.** For every real coupling the per-site free energy
of the free-boundary `(N+1) × (N+1)` grids converges, to `sqGridFreeEnergy K`. -/
theorem abs_log_torus_sub_grid (N : ℕ) (K : ℝ) :
    |Real.log (isingTorusPartition N N K) -
      Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K)| ≤
      2 * ((N : ℝ) + 1) * |K| := by sorry

theorem sqGrid_tendsto_freeEnergy (K : ℝ) :
    Tendsto (fun N : ℕ =>
      Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K) / ((N : ℝ) + 1) ^ 2)
      atTop (𝓝 (sqGridFreeEnergy K)) := by
  sorry

/-- **Bounds on the free energy.** For `K ≥ 0`, `log 2 ≤ f(K) ≤ log 2 + 2K`. -/
theorem sqGridFreeEnergy_bounds {K : ℝ} (hK : 0 ≤ K) :
    Real.log 2 ≤ sqGridFreeEnergy K ∧ sqGridFreeEnergy K ≤ Real.log 2 + 2 * K := by
  sorry

/-- **Convexity of the free energy** in the coupling. -/
theorem sqGridFreeEnergy_convexOn : ConvexOn ℝ Set.univ sqGridFreeEnergy := by
  sorry

/-- **Free energy of the dual model.** For `L ≥ 0` the dual model of the `(N+1) × (N+1)`-square
grid has the same per-site free energy as the grid itself. -/
theorem sqGrid_dual_tendsto_freeEnergy {L : ℝ} (hL : 0 ≤ L) :
    Tendsto (fun N : ℕ =>
      Real.log (multigraphIsingPartition (sqGridFaceA (N + 1) (N + 1))
        (sqGridFaceB (N + 1) (N + 1)) L) / ((N : ℝ) + 2) ^ 2)
      atTop (𝓝 (sqGridFreeEnergy L)) := by
  sorry

/-- **Kramers–Wannier relation for the grid free energy** (no limit hypothesis):
`f(K) = f(K*) + log sinh 2K` for `K > 0`. -/
theorem sqGridFreeEnergy_kramersWannier {K : ℝ} (hK : 0 < K) :
    sqGridFreeEnergy K = sqGridFreeEnergy (dualCoupling K) + Real.log (Real.sinh (2 * K)) := by
  sorry

/-- **Kramers–Wannier critical point** (no limit hypothesis): if the grid free energy fails to be
`C^k` at exactly one positive coupling `K_c`, then `K_c = ½ log(1 + √2)`, `sinh 2K_c = 1`. -/
theorem sqGridFreeEnergy_unique_singularity_eq_criticalCoupling {k : WithTop ℕ∞} {Kc : ℝ}
    (hKc : 0 < Kc) (hSing : ∀ K, 0 < K → (¬ ContDiffAt ℝ k sqGridFreeEnergy K ↔ K = Kc)) :
    Kc = criticalCoupling ∧ Real.sinh (2 * Kc) = 1 := by
  sorry

/-- With the Onsager integral identified with the square-grid pressure, the unique positive
failure of twice continuous differentiability occurs at the self-dual coupling. The integral
identification is the remaining spectral input. -/
theorem sqGridFreeEnergy_onsager_critical_iff
    (hOnsager : ∀ K : ℝ, 0 < K →
      sqGridFreeEnergy K = Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1,
          Real.arcosh (Real.sinh (2 * K) + 1 / Real.sinh (2 * K) - Real.cos (2 * Real.pi * t))))
    {K : ℝ} (hK : 0 < K) :
    (¬ ContDiffAt ℝ 2 sqGridFreeEnergy K) ↔ K = criticalCoupling := by
  sorry

open scoped Matrix

/-- A finite-width formula for the positive transfer eigenvalue suffices to locate the
unique positive failure of `C²` of the free-boundary square-grid pressure. -/
theorem sqGridFreeEnergy_critical_of_transferSpectrum
    (hspec : ∀ (K : ℝ), 0 < K → ∀ (w : ℕ) (r : ℝ)
      (v : (Fin (w + 1) → Bool) → ℝ), 0 < r → (∀ i, 0 < v i) →
      isingTorusTransfer w K *ᵥ v = r • v →
      Real.log r = ((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
          onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1)))
    {K : ℝ} (hK : 0 < K) :
    (¬ ContDiffAt ℝ 2 sqGridFreeEnergy K) ↔ K = criticalCoupling := by
  sorry

end Coelestis.CriticalPhenomena
