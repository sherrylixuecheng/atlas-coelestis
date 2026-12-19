import Coelestis.GeneralRelativity.MetricEnergyGeodesic
import Lightlike.Spacetime.RiemannSymmetry
import Lightlike.GR.Schwarzschild
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# GR-49 · Killing conserved quantities and Schwarzschild orbit structure

Units `G = c = 1`, signature `(−,+,+,+)` for the Schwarzschild part.

**Part I (any coordinate chart, any signature).** The setting is that of GR-04: real coordinates
`Fin n → ℝ`, a metric `g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ`, symmetric, whose coefficients
are differentiable along the curve, and Fréchet derivatives `fderiv` in place of partial
derivatives. A vector field `ξ` with components `ξ y i` is *Killing at `x`*
(`IsCoordKillingAt`) when the Lie derivative of the metric vanishes there:
`ξ^i ∂_i g_{jk} + g_{ik} ∂_j ξ^i + g_{ji} ∂_k ξ^i = 0`. A curve `q` with velocity `v` and
acceleration `a` satisfies the *lowered geodesic equation* at `τ` (`IsLoweredGeodesicAt`) when
`g_{ij} a^j + Γ_{ijk} v^j v^k = 0` with GR-04's first-kind symbols `metricChristoffelLower`; by
GR-04.1 this is the coordinate Euler–Lagrange equation of the metric energy, and by GR-04.2 it is
the affinely parametrized geodesic equation `a^i + Γ^i_{jk} v^j v^k = 0` when `g` is nondegenerate.
* `killingCharge_hasDerivAt_zero` (GR-49.1): along such a curve the Killing charge
  `g(ξ, v) = g_{ij} ξ^i v^j` has derivative `0`.
* `killingCharge_const` (GR-49.2): on a parameter interval `[τ₀, τ₁]` the charge is constant.
* `isCoordKillingAt_of_translationInvariant` (GR-49.3): if `g` does not depend on the coordinate
  `c` (`g (y + s e_c) = g y`), the coordinate field `∂_c` is Killing wherever `g` is differentiable.

**Part II (Schwarzschild).** Lightlike's Schwarzschild metric `schMetric M`
`= diag(−(1−2M/r), (1−2M/r)⁻¹, r², r² sin²θ)` in `(t, r, θ, φ)` (GR-07), on the exterior chart
`schU M` (`r > 2M`, `0 < θ < π`, `M > 0`). `E = (1 − 2M/r) ṫ` and `L = r² sin²θ φ̇`.
* `schwarzschild_energy_angularMomentum_conserved` (GR-49.4): along a curve in the exterior
  satisfying the lowered geodesic equation, `E` and `L` are constant. This is derived from Part I:
  the metric does not depend on `t` or `φ`, so `∂_t` and `∂_φ` are Killing, and `g(∂_t, v) = −E`,
  `g(∂_φ, v) = L`.
* `schwarzschild_radial_equation` (GR-49.5): at an equatorial state (`θ = π/2`, `θ̇ = 0`) with
  `g(v, v) = −κ`, `ṙ² + V_κ(r) = E²` with `V_κ(r) = (1 − 2M/r)(κ + L²/r²)`
  (`schwarzschildVeff`); `κ = 1` is a timelike geodesic in proper time, `κ = 0` a null geodesic.
* `hasDerivAt_schwarzschildVeff`, `deriv_schwarzschildVeff`, `deriv2_schwarzschildVeff` (GR-49.6):
  `V_κ′ = 2(Mκr² − L²r + 3ML²)/r⁴` and `V_κ″ = 2(−2Mκr² + 3L²r − 12ML²)/r⁵` for `r ≠ 0`.
* `timelike_circular_iff` (GR-49.7): for `r > 0`, `V₁′(r) = 0 ⇔ L²(r − 3M) = Mr²`.
* `timelike_circular_exists_iff` (GR-49.8): for `M > 0`, `r > 0`, some `L` makes `r` a critical
  point of `V₁` iff `r > 3M`.
* `timelike_circular_stability` (GR-49.9): for `M > 0`, `r > 3M` and `V₁′(r) = 0`,
  `V₁″(r) > 0 ⇔ r > 6M` and `V₁″(r) = 0 ⇔ r = 6M`: circular orbits are linearly stable exactly for
  `r > 6M`, marginal at the ISCO `r = 6M`, unstable for `3M < r < 6M`.
* `null_circular_iff` (GR-49.10): for `L ≠ 0`, `r > 0`, `V₀′(r) = 0 ⇔ r = 3M` (photon sphere).
* `null_circular_unstable` (GR-49.11): for `M > 0`, `L ≠ 0`, `V₀″(3M) < 0`.

"Circular orbit at `r`" means here a critical point of the effective potential, with
`E² = V(r)`; "stable" means `V″(r) > 0` (linear stability of the radial motion), and at `r = 6M`
where `V″ = 0` the statement records marginality, not a stability claim.

**Proof sketch.** Part I: differentiate `g_{ij}(q) ξ^i(q) v^j` by the chain and product rules;
substitute `g_{ij} a^j = −Γ_{ijk} v^j v^k = −∂_v g_{ij} v^j + ½ ∂_i g_{jk} v^j v^k`; the remainder is
`g_{ij} (∂_v ξ^i) v^j + ½ (ξ·∂ g_{jk}) v^j v^k`, which is half the Killing equation contracted with
`v^j v^k` (symmetry of `g` merges the two `∂ξ` terms). Integration over the interval uses
`constant_of_has_deriv_right_zero`. Translation invariance gives `∂_c g_{jk} = 0` by uniqueness of
the derivative of a constant function. Part II: smoothness of `schMetric` on `schU` is Lightlike's
`isCoordMetric_sch`; the two charges are read off the diagonal metric; the radial equation is
`g(v, v) = −κ` multiplied by `1 − 2M/r`; the potential is written in `u = 1/r` and differentiated
with `hasDerivAt_inv`; the circular and stability conditions are polynomial algebra, the key
identity being `(r − 3M)(−2Mr² + 3L²r − 12ML²) = Mr²(r − 6M)` when `L²(r − 3M) = Mr²`.

**Not covered.** The manifold-level Killing equation and chart independence (the Killing equation
is the coordinate Lie-derivative condition with Fréchet derivatives, not GR-25's covariant form;
the two agree mathematically but no Lean bridge is given); existence of geodesics; confinement of
Schwarzschild orbits to the equatorial plane (the radial equation assumes `θ = π/2`, `θ̇ = 0` at the
instant considered); the derivation `r̈ = −V′(r)/2` and the identification of a critical point of
`V` with an actual circular geodesic; nonlinear stability and the behaviour at `r = 6M` beyond
`V″ = 0`; the null `E/L` impact-parameter form; Kerr. Part II assumes `M > 0`.

Catalogue id: GR-49 (proposed).
-/

open Set Filter Topology Real

noncomputable section

namespace Coelestis.GeneralRelativity

/-! ## Part I: Killing charges in a coordinate chart -/

/-- The Killing charge `g(ξ, w) = g_{ij}(x) ξ^i(x) w^j` at the point `x` with velocity `w`. -/
def killingCharge {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → Fin n → ℝ) (x w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, g x i j * ξ x i * w j

/-- Killing's equation at `x` in coordinates: the Lie derivative of the metric along `ξ` vanishes,
`ξ^i ∂_i g_{jk} + g_{ik} ∂_j ξ^i + g_{ji} ∂_k ξ^i = 0`, with Fréchet derivatives at `x`. -/
def IsCoordKillingAt {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ j k, fderiv ℝ (fun y ↦ g y j k) x (ξ x) +
      ∑ i, g x i k * fderiv ℝ (fun y ↦ ξ y i) x (Pi.single j 1) +
      ∑ i, g x j i * fderiv ℝ (fun y ↦ ξ y i) x (Pi.single k 1) = 0

/-- The lowered geodesic equation `g_{ij} a^j + Γ_{ijk} w^j w^k = 0` at the point `x` with
velocity `w` and acceleration `a`, using GR-04's Christoffel symbols of the first kind built from
the Fréchet derivatives of the metric coefficients at `x`. -/
def IsLoweredGeodesicAt {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x w a : Fin n → ℝ) : Prop :=
  ∀ i, ∑ j, g x i j * a j +
    ∑ j, ∑ k, metricChristoffelLower (fun j k ↦ fderiv ℝ (fun y ↦ g y j k) x) i j k *
      w j * w k = 0

/-! ## Part II: Schwarzschild -/

/-- The Killing energy `E = (1 − 2M/r) ṫ` at `y = (t, r, θ, φ)` with velocity `w`. -/
def schwarzschildEnergy (M : ℝ) (y w : Fin 4 → ℝ) : ℝ :=
  (1 - 2 * M / y 1) * w 0

/-- The Killing angular momentum `L = r² sin²θ φ̇` at `y = (t, r, θ, φ)` with velocity `w`. -/
def schwarzschildAngularMomentum (y w : Fin 4 → ℝ) : ℝ :=
  y 1 ^ 2 * Real.sin (y 2) ^ 2 * w 3

/-- The Schwarzschild effective potential `V_κ(r) = (1 − 2M/r)(κ + L²/r²)`; `κ = 1` for timelike
and `κ = 0` for null geodesics. -/
def schwarzschildVeff (M κ L r : ℝ) : ℝ :=
  (1 - 2 * M / r) * (κ + L ^ 2 / r ^ 2)

/-! ## Auxiliary algebra -/

private theorem gr49_clm_sum_single {n : ℕ} (D : (Fin n → ℝ) →L[ℝ] ℝ) (u : Fin n → ℝ) :
    ∑ k, D (Pi.single k 1) * u k = D u := by
  have hu : (∑ k, u k • (Pi.single k 1 : Fin n → ℝ)) = u := by
    ext k
    simp [Pi.single_apply]
  calc
    (∑ k, D (Pi.single k 1) * u k) = D (∑ k, u k • (Pi.single k 1 : Fin n → ℝ)) := by
      simp [map_sum, mul_comm]
    _ = D u := congrArg D hu

private theorem gr49_christoffelLower_contract {n : ℕ}
    (dg : Fin n → Fin n → (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (∑ j, ∑ k, metricChristoffelLower dg i j k * v j * v k) =
      (∑ j, dg i j v * v j) -
        (1 / 2) * ∑ j, ∑ k, dg j k (Pi.single i 1) * v j * v k := by
  let A := fun j k ↦ dg i j (Pi.single k 1) * v k * v j
  have hsum : (∑ j, ∑ k, A j k) = ∑ j, dg i j v * v j := by
    apply Finset.sum_congr rfl
    intro j _
    unfold A
    rw [← Finset.sum_mul]
    congr 1
    have hv : (∑ k, v k • (Pi.single k 1 : Fin n → ℝ)) = v := by
      ext k
      simp [Pi.single_apply]
    calc
      (∑ k, dg i j (Pi.single k 1) * v k) =
          dg i j (∑ k, v k • (Pi.single k 1 : Fin n → ℝ)) := by
        simp [map_sum, mul_comm]
      _ = dg i j v := congrArg (dg i j) hv
  have hA :
      (∑ j, ∑ k, dg i k (Pi.single j 1) * v j * v k) = ∑ j, ∑ k, A j k :=
    Finset.sum_comm
  have hB :
      (∑ j, ∑ k, dg i j (Pi.single k 1) * v j * v k) = ∑ j, ∑ k, A j k := by
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by unfold A; ring
  have hsplit : (∑ j, ∑ k, metricChristoffelLower dg i j k * v j * v k) =
      (1 / 2) * (∑ j, ∑ k, dg i k (Pi.single j 1) * v j * v k) +
      (1 / 2) * (∑ j, ∑ k, dg i j (Pi.single k 1) * v j * v k) -
      (1 / 2) * (∑ j, ∑ k, dg j k (Pi.single i 1) * v j * v k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      unfold metricChristoffelLower
      ring
  rw [hsplit, hA, hB, hsum]
  ring

/-- The derivative of the Killing charge, written out at one point, vanishes. -/
private theorem gr49_killing_algebra {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (Dg : Fin n → Fin n → (Fin n → ℝ) →L[ℝ] ℝ) (ξ : Fin n → ℝ)
    (Dξ : Fin n → (Fin n → ℝ) →L[ℝ] ℝ) (w a : Fin n → ℝ)
    (hSymm : ∀ i j, G i j = G j i)
    (hGeo : ∀ i, ∑ j, G i j * a j +
      ∑ j, ∑ k, metricChristoffelLower Dg i j k * w j * w k = 0)
    (hKill : ∀ j k, Dg j k ξ + ∑ i, G i k * Dξ i (Pi.single j 1) +
      ∑ i, G j i * Dξ i (Pi.single k 1) = 0) :
    ∑ i, ∑ j, ((Dg i j w * ξ i + G i j * Dξ i w) * w j + G i j * ξ i * a j) = 0 := by
  have hlin := @gr49_clm_sum_single n
  -- the `ξ · ∂g` term of the Killing equation, contracted with `w w`
  have hC : ∑ j, ∑ k, Dg j k ξ * w j * w k =
      ∑ i, ξ i * ∑ j, ∑ k, Dg j k (Pi.single i 1) * w j * w k := by
    calc ∑ j, ∑ k, Dg j k ξ * w j * w k
        = ∑ j, ∑ k, ∑ i, Dg j k (Pi.single i 1) * ξ i * w j * w k := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← hlin (Dg j k) ξ, Finset.sum_mul, Finset.sum_mul]
      _ = ∑ j, ∑ i, ∑ k, Dg j k (Pi.single i 1) * ξ i * w j * w k :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, Dg j k (Pi.single i 1) * ξ i * w j * w k := Finset.sum_comm
      _ = ∑ i, ξ i * ∑ j, ∑ k, Dg j k (Pi.single i 1) * w j * w k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  -- the two `g ∂ξ` terms, contracted with `w w`
  have hX1 : ∑ j, ∑ k, (∑ i, G i k * Dξ i (Pi.single j 1)) * w j * w k =
      ∑ i, ∑ j, G i j * Dξ i w * w j := by
    calc ∑ j, ∑ k, (∑ i, G i k * Dξ i (Pi.single j 1)) * w j * w k
        = ∑ j, ∑ k, ∑ i, G i k * Dξ i (Pi.single j 1) * w j * w k := by
          simp only [Finset.sum_mul]
      _ = ∑ j, ∑ i, ∑ k, G i k * Dξ i (Pi.single j 1) * w j * w k :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, G i k * Dξ i (Pi.single j 1) * w j * w k := Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ j, G i k * Dξ i (Pi.single j 1) * w j * w k :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ k, G i k * Dξ i w * w k := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← hlin (Dξ i) w]
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hX2 : ∑ j, ∑ k, (∑ i, G j i * Dξ i (Pi.single k 1)) * w j * w k =
      ∑ i, ∑ j, G i j * Dξ i w * w j := by
    calc ∑ j, ∑ k, (∑ i, G j i * Dξ i (Pi.single k 1)) * w j * w k
        = ∑ j, ∑ k, ∑ i, G j i * Dξ i (Pi.single k 1) * w j * w k := by
          simp only [Finset.sum_mul]
      _ = ∑ j, ∑ i, ∑ k, G j i * Dξ i (Pi.single k 1) * w j * w k :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, G j i * Dξ i (Pi.single k 1) * w j * w k := Finset.sum_comm
      _ = ∑ i, ∑ j, G i j * Dξ i w * w j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hlin (Dξ i) w, hSymm i j]
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  -- Killing's equation contracted with `w w`: `C + 2 X = 0`
  have hK0 : ∑ j, ∑ k, (Dg j k ξ + ∑ i, G i k * Dξ i (Pi.single j 1) +
      ∑ i, G j i * Dξ i (Pi.single k 1)) * w j * w k = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by rw [hKill j k]; ring
  have hsplit : ∑ j, ∑ k, (Dg j k ξ + ∑ i, G i k * Dξ i (Pi.single j 1) +
      ∑ i, G j i * Dξ i (Pi.single k 1)) * w j * w k =
      ∑ j, ∑ k, Dg j k ξ * w j * w k +
      ∑ j, ∑ k, (∑ i, G i k * Dξ i (Pi.single j 1)) * w j * w k +
      ∑ j, ∑ k, (∑ i, G j i * Dξ i (Pi.single k 1)) * w j * w k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, hC, hX1, hX2] at hK0
  -- split the derivative of the charge
  have hsplitS : ∑ i, ∑ j, ((Dg i j w * ξ i + G i j * Dξ i w) * w j + G i j * ξ i * a j) =
      ∑ i, ∑ j, Dg i j w * ξ i * w j + ∑ i, ∑ j, G i j * Dξ i w * w j +
      ∑ i, ξ i * ∑ j, G i j * a j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- the acceleration term from the geodesic equation
  have hB : ∑ i, ξ i * ∑ j, G i j * a j =
      -(∑ i, ∑ j, Dg i j w * ξ i * w j) +
        (1 / 2) * ∑ i, ξ i * ∑ j, ∑ k, Dg j k (Pi.single i 1) * w j * w k := by
    have hrow : ∀ i, ξ i * ∑ j, G i j * a j =
        -(∑ j, Dg i j w * ξ i * w j) +
          (1 / 2) * (ξ i * ∑ j, ∑ k, Dg j k (Pi.single i 1) * w j * w k) := by
      intro i
      have hgi := hGeo i
      rw [gr49_christoffelLower_contract Dg w i] at hgi
      have hcomm : ∑ j, Dg i j w * ξ i * w j = ξ i * ∑ j, Dg i j w * w j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hGa : ∑ j, G i j * a j = -(∑ j, Dg i j w * w j) +
          (1 / 2) * ∑ j, ∑ k, Dg j k (Pi.single i 1) * w j * w k := by linarith
      rw [hcomm, hGa]
      ring
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hrow i
  rw [hsplitS, hB]
  linarith

private theorem gr49_schMetric_symm (M : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    Lightlike.schMetric M x i j = Lightlike.schMetric M x j i := by
  simp only [Lightlike.schMetric, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

private theorem gr49_schMetric_translate (M : ℝ) (c : Fin 4) (hc : c = 0 ∨ c = 3)
    (y : Fin 4 → ℝ) (s : ℝ) :
    Lightlike.schMetric M (y + s • Pi.single c 1) = Lightlike.schMetric M y := by
  have h1 : (y + s • (Pi.single c 1 : Fin 4 → ℝ)) 1 = y 1 := by
    rcases hc with rfl | rfl <;> simp [Pi.single_apply]
  have h2 : (y + s • (Pi.single c 1 : Fin 4 → ℝ)) 2 = y 2 := by
    rcases hc with rfl | rfl <;> simp [Pi.single_apply]
  simp only [Lightlike.schMetric, Lightlike.schD, h1, h2]

private theorem gr49_charge_time (M : ℝ) (y w : Fin 4 → ℝ) :
    killingCharge (Lightlike.schMetric M) (fun _ ↦ Pi.single 0 1) y w =
      -schwarzschildEnergy M y w := by
  simp [killingCharge, schwarzschildEnergy, Lightlike.schMetric, Lightlike.schD,
    Matrix.diagonal_apply, Fin.sum_univ_four, Pi.single_apply] <;> ring

private theorem gr49_charge_phi (M : ℝ) (y w : Fin 4 → ℝ) :
    killingCharge (Lightlike.schMetric M) (fun _ ↦ Pi.single 3 1) y w =
      schwarzschildAngularMomentum y w := by
  simp [killingCharge, schwarzschildAngularMomentum, Lightlike.schMetric, Lightlike.schD,
    Matrix.diagonal_apply, Fin.sum_univ_four, Pi.single_apply] <;> ring

/-- GR-49.1: along a curve satisfying the lowered geodesic equation, the charge `g(ξ, v)` of a
field satisfying Killing's equation has derivative zero. -/
theorem killingCharge_hasDerivAt_zero {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → Fin n → ℝ) (q v : ℝ → Fin n → ℝ) (a : Fin n → ℝ) (τ : ℝ)
    (hSymm : ∀ i j, g (q τ) i j = g (q τ) j i)
    (hMetricDiff : ∀ j k, DifferentiableAt ℝ (fun y ↦ g y j k) (q τ))
    (hFieldDiff : ∀ i, DifferentiableAt ℝ (fun y ↦ ξ y i) (q τ))
    (hVelocity : HasDerivAt q (v τ) τ)
    (hAccel : ∀ j, HasDerivAt (fun s ↦ v s j) (a j) τ)
    (hGeodesic : IsLoweredGeodesicAt g (q τ) (v τ) a)
    (hKilling : IsCoordKillingAt g ξ (q τ)) :
    HasDerivAt (fun s ↦ killingCharge g ξ (q s) (v s)) 0 τ := by
  have hterm : ∀ i j, HasDerivAt (fun s ↦ g (q s) i j * ξ (q s) i * v s j)
      ((fderiv ℝ (fun y ↦ g y i j) (q τ) (v τ) * ξ (q τ) i +
          g (q τ) i j * fderiv ℝ (fun y ↦ ξ y i) (q τ) (v τ)) * v τ j +
        g (q τ) i j * ξ (q τ) i * a j) τ := fun i j ↦
    (((hMetricDiff i j).hasFDerivAt.comp_hasDerivAt τ hVelocity).fun_mul
      ((hFieldDiff i).hasFDerivAt.comp_hasDerivAt τ hVelocity)).fun_mul (hAccel j)
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j
  exact hsum.congr_deriv (gr49_killing_algebra (g (q τ))
    (fun j k ↦ fderiv ℝ (fun y ↦ g y j k) (q τ)) (ξ (q τ))
    (fun i ↦ fderiv ℝ (fun y ↦ ξ y i) (q τ)) (v τ) a hSymm hGeodesic hKilling)

/-- GR-49.2: the Killing charge is constant along a geodesic segment `[τ₀, τ₁]`. -/
theorem killingCharge_const {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → Fin n → ℝ) (q v a : ℝ → Fin n → ℝ) {τ₀ τ₁ : ℝ}
    (hSymm : ∀ x i j, g x i j = g x j i)
    (hMetricDiff : ∀ τ ∈ Icc τ₀ τ₁, ∀ j k, DifferentiableAt ℝ (fun y ↦ g y j k) (q τ))
    (hFieldDiff : ∀ τ ∈ Icc τ₀ τ₁, ∀ i, DifferentiableAt ℝ (fun y ↦ ξ y i) (q τ))
    (hVelocity : ∀ τ ∈ Icc τ₀ τ₁, HasDerivAt q (v τ) τ)
    (hAccel : ∀ τ ∈ Icc τ₀ τ₁, ∀ j, HasDerivAt (fun s ↦ v s j) (a τ j) τ)
    (hGeodesic : ∀ τ ∈ Icc τ₀ τ₁, IsLoweredGeodesicAt g (q τ) (v τ) (a τ))
    (hKilling : ∀ τ ∈ Icc τ₀ τ₁, IsCoordKillingAt g ξ (q τ)) :
    ∀ τ ∈ Icc τ₀ τ₁, killingCharge g ξ (q τ) (v τ) = killingCharge g ξ (q τ₀) (v τ₀) := by
  have hd : ∀ τ ∈ Icc τ₀ τ₁, HasDerivAt (fun s ↦ killingCharge g ξ (q s) (v s)) 0 τ :=
    fun τ hτ ↦ killingCharge_hasDerivAt_zero g ξ q v (a τ) τ (hSymm (q τ))
      (hMetricDiff τ hτ) (hFieldDiff τ hτ) (hVelocity τ hτ) (hAccel τ hτ) (hGeodesic τ hτ)
      (hKilling τ hτ)
  exact constant_of_has_deriv_right_zero (f := fun s ↦ killingCharge g ξ (q s) (v s))
    (fun τ hτ ↦ (hd τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hd τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)

/-- GR-49.3: if the metric does not depend on the coordinate `c`, the coordinate field `∂_c` is a
Killing field wherever the metric coefficients are differentiable. -/
theorem isCoordKillingAt_of_translationInvariant {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (c : Fin n)
    (hInvariant : ∀ (y : Fin n → ℝ) (s : ℝ), g (y + s • Pi.single c 1) = g y)
    (x : Fin n → ℝ) (hMetricDiff : ∀ j k, DifferentiableAt ℝ (fun y ↦ g y j k) x) :
    IsCoordKillingAt g (fun _ ↦ Pi.single c 1) x := by
  have hzero : ∀ j k, fderiv ℝ (fun y ↦ g y j k) x (Pi.single c 1) = 0 := by
    intro j k
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (Pi.single c 1 : Fin n → ℝ))
        (Pi.single c 1) 0 := by
      simpa only [id_eq, one_smul] using
        HasDerivAt.const_add x
          ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c 1 : Fin n → ℝ))
    have hcomp := (hMetricDiff j k).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hfun : ((fun y ↦ g y j k) ∘ fun s : ℝ ↦ x + s • (Pi.single c 1 : Fin n → ℝ)) =
        fun _ ↦ g x j k := by
      funext s
      simp only [Function.comp_apply, hInvariant]
    rw [hfun] at hcomp
    exact hcomp.unique (hasDerivAt_const 0 (g x j k))
  unfold IsCoordKillingAt
  intro j k
  simp [fderiv_const_apply, hzero]

/-- GR-49.4: along a geodesic segment in the Schwarzschild exterior the energy
`E = (1 − 2M/r) ṫ` and the angular momentum `L = r² sin²θ φ̇` are constant. -/
theorem schwarzschild_energy_angularMomentum_conserved {M : ℝ} (hM : 0 < M) {τ₀ τ₁ : ℝ}
    (q v a : ℝ → Fin 4 → ℝ)
    (hExterior : ∀ τ ∈ Icc τ₀ τ₁, q τ ∈ Lightlike.schU M)
    (hVelocity : ∀ τ ∈ Icc τ₀ τ₁, HasDerivAt q (v τ) τ)
    (hAccel : ∀ τ ∈ Icc τ₀ τ₁, ∀ j, HasDerivAt (fun s ↦ v s j) (a τ j) τ)
    (hGeodesic : ∀ τ ∈ Icc τ₀ τ₁,
      IsLoweredGeodesicAt (Lightlike.schMetric M) (q τ) (v τ) (a τ)) :
    ∀ τ ∈ Icc τ₀ τ₁,
      schwarzschildEnergy M (q τ) (v τ) = schwarzschildEnergy M (q τ₀) (v τ₀) ∧
      schwarzschildAngularMomentum (q τ) (v τ) =
        schwarzschildAngularMomentum (q τ₀) (v τ₀) := by
  have hg := Lightlike.isCoordMetric_sch M hM
  have hDiff : ∀ τ ∈ Icc τ₀ τ₁, ∀ j k,
      DifferentiableAt ℝ (fun y ↦ Lightlike.schMetric M y j k) (q τ) := fun τ hτ j k ↦
    Lightlike.differentiableAt_of_contDiffOn (hg.smooth j k) hg.isOpen (hExterior τ hτ)
  have hConst : ∀ c : Fin 4, (c = 0 ∨ c = 3) → ∀ τ ∈ Icc τ₀ τ₁,
      killingCharge (Lightlike.schMetric M) (fun _ ↦ Pi.single c 1) (q τ) (v τ) =
        killingCharge (Lightlike.schMetric M) (fun _ ↦ Pi.single c 1) (q τ₀) (v τ₀) := by
    intro c hc
    exact killingCharge_const (Lightlike.schMetric M) (fun _ ↦ Pi.single c 1) q v a
      (gr49_schMetric_symm M) hDiff (fun _ _ _ ↦ differentiableAt_const _) hVelocity hAccel
      hGeodesic (fun τ hτ ↦ isCoordKillingAt_of_translationInvariant (Lightlike.schMetric M) c
        (gr49_schMetric_translate M c hc) (q τ) (hDiff τ hτ))
  intro τ hτ
  have hE := hConst 0 (Or.inl rfl) τ hτ
  have hL := hConst 3 (Or.inr rfl) τ hτ
  rw [gr49_charge_time, gr49_charge_time] at hE
  rw [gr49_charge_phi, gr49_charge_phi] at hL
  exact ⟨by linarith, hL⟩

/-- GR-49.5: at an equatorial state with `g(v, v) = −κ`, `ṙ² + V_κ(r) = E²`. -/
theorem schwarzschild_radial_equation (M κ : ℝ) (y w : Fin 4 → ℝ) (hr : y 1 ≠ 0)
    (hHorizon : 1 - 2 * M / y 1 ≠ 0) (hEquator : y 2 = π / 2) (hPolar : w 2 = 0)
    (hNorm : ∑ i, ∑ j, Lightlike.schMetric M y i j * w i * w j = -κ) :
    w 1 ^ 2 + schwarzschildVeff M κ (schwarzschildAngularMomentum y w) (y 1) =
      schwarzschildEnergy M y w ^ 2 := by
  have hq : ∑ i, ∑ j, Lightlike.schMetric M y i j * w i * w j =
      -(1 - 2 * M / y 1) * w 0 ^ 2 + (1 - 2 * M / y 1)⁻¹ * w 1 ^ 2 + y 1 ^ 2 * w 2 ^ 2 +
        y 1 ^ 2 * Real.sin (y 2) ^ 2 * w 3 ^ 2 := by
    simp [Lightlike.schMetric, Lightlike.schD, Matrix.diagonal_apply, Fin.sum_univ_four] <;> ring
  rw [hq, hEquator, Real.sin_pi_div_two, hPolar] at hNorm
  unfold schwarzschildVeff schwarzschildAngularMomentum schwarzschildEnergy
  rw [hEquator, Real.sin_pi_div_two]
  have hL : (y 1 ^ 2 * 1 ^ 2 * w 3) ^ 2 / y 1 ^ 2 = y 1 ^ 2 * w 3 ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 2 hr)]
    ring
  have hv1 : w 1 ^ 2 = (1 - 2 * M / y 1) * ((1 - 2 * M / y 1)⁻¹ * w 1 ^ 2) := by
    rw [← mul_assoc, mul_inv_cancel₀ hHorizon, one_mul]
  rw [hL]
  linear_combination (1 - 2 * M / y 1) * hNorm + hv1

/-- GR-49.6: the radial derivative of the effective potential. -/
theorem hasDerivAt_schwarzschildVeff (M κ L : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (schwarzschildVeff M κ L)
      (2 * (M * κ * r ^ 2 - L ^ 2 * r + 3 * M * L ^ 2) / r ^ 4) r := by
  have hV : schwarzschildVeff M κ L = fun x ↦ κ - 2 * M * κ * x⁻¹ + L ^ 2 * (x⁻¹ * x⁻¹) -
      2 * M * L ^ 2 * (x⁻¹ * x⁻¹ * x⁻¹) := by
    funext x
    unfold schwarzschildVeff
    ring
  have hu := hasDerivAt_inv hr
  have h := (((hu.const_mul (2 * M * κ)).const_sub κ).fun_add
      ((hu.fun_mul hu).const_mul (L ^ 2))).fun_sub
      (((hu.fun_mul hu).fun_mul hu).const_mul (2 * M * L ^ 2))
  rw [hV]
  refine h.congr_deriv ?_
  field_simp
  ring

theorem deriv_schwarzschildVeff (M κ L : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (schwarzschildVeff M κ L) r =
      2 * (M * κ * r ^ 2 - L ^ 2 * r + 3 * M * L ^ 2) / r ^ 4 := by
  exact (hasDerivAt_schwarzschildVeff M κ L hr).deriv

/-- GR-49.6: the second radial derivative of the effective potential. -/
theorem deriv2_schwarzschildVeff (M κ L : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (schwarzschildVeff M κ L)) r =
      2 * (-2 * M * κ * r ^ 2 + 3 * L ^ 2 * r - 12 * M * L ^ 2) / r ^ 5 := by
  have hev : deriv (schwarzschildVeff M κ L) =ᶠ[𝓝 r] fun x ↦
      2 * M * κ * (x⁻¹ * x⁻¹) - 2 * L ^ 2 * (x⁻¹ * x⁻¹ * x⁻¹) +
        6 * M * L ^ 2 * (x⁻¹ * x⁻¹ * x⁻¹ * x⁻¹) := by
    filter_upwards [eventually_ne_nhds hr] with x hx
    rw [(hasDerivAt_schwarzschildVeff M κ L hx).deriv]
    field_simp
    ring
  have hu := hasDerivAt_inv hr
  have h := (((hu.fun_mul hu).const_mul (2 * M * κ)).fun_sub
      (((hu.fun_mul hu).fun_mul hu).const_mul (2 * L ^ 2))).fun_add
      ((((hu.fun_mul hu).fun_mul hu).fun_mul hu).const_mul (6 * M * L ^ 2))
  rw [hev.deriv_eq]
  exact h.deriv.trans (by field_simp; ring)

/-- GR-49.7: the timelike circular-orbit condition `L²(r − 3M) = Mr²`. -/
theorem timelike_circular_iff {M L r : ℝ} (hr : 0 < r) :
    deriv (schwarzschildVeff M 1 L) r = 0 ↔ L ^ 2 * (r - 3 * M) = M * r ^ 2 := by
  rw [deriv_schwarzschildVeff M 1 L hr.ne', div_eq_zero_iff, or_iff_left (pow_pos hr 4).ne']
  constructor
  · intro h
    linear_combination (-1 / 2 : ℝ) * h
  · intro h
    linear_combination (-2 : ℝ) * h

/-- GR-49.8: timelike circular orbits exist exactly at radii `r > 3M`. -/
theorem timelike_circular_exists_iff {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    (∃ L, deriv (schwarzschildVeff M 1 L) r = 0) ↔ 3 * M < r := by
  constructor
  · rintro ⟨L, hL⟩
    rw [timelike_circular_iff hr] at hL
    by_contra hle
    push_neg at hle
    have hMr : 0 < M * r ^ 2 := by positivity
    nlinarith [mul_nonneg (sq_nonneg L) (by linarith : (0 : ℝ) ≤ 3 * M - r)]
  · intro h
    have hpos : 0 < r - 3 * M := by linarith
    have hne : r - 3 * M ≠ 0 := hpos.ne'
    refine ⟨Real.sqrt (M * r ^ 2 / (r - 3 * M)), ?_⟩
    rw [timelike_circular_iff hr, Real.sq_sqrt (div_pos (by positivity) hpos).le]
    have hne' : r - M * 3 ≠ 0 := by linarith
    field_simp [hne, hne']

/-- GR-49.9: a timelike circular orbit is linearly stable iff `r > 6M` and marginal iff `r = 6M`
(innermost stable circular orbit). -/
theorem timelike_circular_stability {M L r : ℝ} (hM : 0 < M) (hr : 3 * M < r)
    (hCircular : deriv (schwarzschildVeff M 1 L) r = 0) :
    (0 < deriv (deriv (schwarzschildVeff M 1 L)) r ↔ 6 * M < r) ∧
      (deriv (deriv (schwarzschildVeff M 1 L)) r = 0 ↔ r = 6 * M) := by
  have hr0 : 0 < r := by linarith
  have hL := (timelike_circular_iff hr0).mp hCircular
  have h3 : 0 < r - 3 * M := by linarith
  have hr5 : 0 < r ^ 5 := by positivity
  have hMr : 0 < M * r ^ 2 := by positivity
  rw [deriv2_schwarzschildVeff M 1 L hr0.ne', div_pos_iff_of_pos_right hr5, div_eq_zero_iff,
    or_iff_left hr5.ne']
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = -2 * M * 1 * r ^ 2 + 3 * L ^ 2 * r - 12 * M * L ^ 2 :=
    ⟨_, rfl⟩
  rw [← hN]
  have hkey : (r - 3 * M) * N = M * r ^ 2 * (r - 6 * M) := by
    linear_combination (r - 3 * M) * hN + (3 * r - 12 * M) * hL
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · by_contra hle
    push_neg at hle
    nlinarith [mul_pos h3 (by linarith : (0 : ℝ) < N),
      mul_nonneg hMr.le (by linarith : (0 : ℝ) ≤ 6 * M - r)]
  · by_contra hle
    push_neg at hle
    nlinarith [mul_pos hMr (by linarith : (0 : ℝ) < r - 6 * M),
      mul_nonneg h3.le (by linarith : (0 : ℝ) ≤ -N)]
  · have h0 : M * r ^ 2 * (r - 6 * M) = 0 := by
      linear_combination (-1 : ℝ) * hkey + (r - 3 * M) / 2 * h
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact absurd h' hMr.ne'
    · linarith
  · have hprod : (r - 3 * M) * (2 * N) = 0 := by
      linear_combination 2 * hkey + 2 * M * r ^ 2 * h
    rcases mul_eq_zero.mp hprod with h' | h'
    · exact absurd h' h3.ne'
    · exact h'

/-- GR-49.10: the only circular null orbit is the photon sphere `r = 3M`. -/
theorem null_circular_iff {M L r : ℝ} (hL : L ≠ 0) (hr : 0 < r) :
    deriv (schwarzschildVeff M 0 L) r = 0 ↔ r = 3 * M := by
  rw [deriv_schwarzschildVeff M 0 L hr.ne', div_eq_zero_iff, or_iff_left (pow_pos hr 4).ne']
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  constructor
  · intro h
    have h' : L ^ 2 * (3 * M - r) = 0 := by linear_combination h / 2
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' hL2
    · linarith
  · intro h
    rw [h]
    ring

/-- GR-49.11: the photon sphere is a maximum of the null effective potential. -/
theorem null_circular_unstable {M L : ℝ} (hM : 0 < M) (hL : L ≠ 0) :
    deriv (deriv (schwarzschildVeff M 0 L)) (3 * M) < 0 := by
  have h3 : (3 * M) ≠ 0 := by positivity
  have hL2 : 0 < L ^ 2 := lt_of_le_of_ne (sq_nonneg L) (Ne.symm (pow_ne_zero 2 hL))
  have hML : 0 < M * L ^ 2 := mul_pos hM hL2
  rw [deriv2_schwarzschildVeff M 0 L h3]
  apply div_neg_of_neg_of_pos
  · nlinarith [hML]
  · positivity

end Coelestis.GeneralRelativity
