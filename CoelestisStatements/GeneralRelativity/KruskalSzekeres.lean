import Lightlike.GR.Schwarzschild
import Lightlike.Spacetime.RiemannSymmetry

/-!
# GR-22 · Kruskal–Szekeres extension of the Schwarzschild metric

The Schwarzschild metric of mass `M > 0` is singular at `r = 2M` only because of its coordinates.
In Kruskal–Szekeres coordinates the metric is smooth and nondegenerate across the horizon, agrees
with Schwarzschild on the exterior and solves the vacuum Einstein equations on the whole Kruskal
domain. The curvature invariant `R_{ρσμν} R^{ρσμν} = 48 M² / r⁶` is finite there and diverges
only as `r → 0`.

**Setting.** Units `G = c = 1` and mass `M > 0`. The coordinates are `y = (T, X, θ, φ)`. With
`w = X² − T²`, the areal radius `r = kruskalR M w` is the unique `r > 0` with
`h(r) = (r/2M − 1) e^{r/2M} = w`. It exists for every `w > −1`. It is defined by choice from
existence (intermediate value theorem) and uniqueness (`h` is strictly increasing on `r ≥ 0`). The
Lambert `W` function is not used. The metric (`kruskalMetric`) is
`ds² = F(r) (−dT² + dX²) + r² (dθ² + sin² θ dφ²)` with `F(r) = (32 M³ / r) e^{−r/2M}`. In the null
coordinates `U = T − X`, `V = T + X`, `−dT² + dX² = −dU dV`. So
`ds² = −(32 M³/r) e^{−r/2M} dU dV + r² dΩ²` and `UV = (1 − r/2M) e^{r/2M}`. The Kruskal domain
(`kruskalDomain`) is `T² − X² < 1` (that is, `UV < 1`) with `0 < θ < π`. It contains both
horizons `X = ±T`. Curvature is Lightlike's coordinate `christoffel`, `riemann`, `ricci` and
`IsVacuumSolution` (Carroll's conventions), the same as for GR-07. The Kretschmann scalar
(`kretschmann`) is `R_{ρσμν} R^{ρσμν}`, with the first index lowered and the last three raised by
the coordinate metric. Schwarzschild is Lightlike's `schMetric M` in `(t, r, θ, φ)` on the exterior
`schU M` (`r > 2M`, `0 < θ < π`). The exterior map (`kruskalExt`) is `T = S(r) sinh(t/4M)`,
`X = S(r) cosh(t/4M)` with `S(r) = √(r/2M − 1) e^{r/4M}`. Equivalently,
`U = −e^{−(t − r*)/4M}` and `V = e^{(t + r*)/4M}` with `r* = r + 2M log(r/2M − 1)`.

**Results.**
* `kruskalR_spec` (GR-22.1): for `w > −1`, `r(w) > 0` and `h(r(w)) = w`.
* `kruskalR_contDiffOn` (GR-22.2): `r(w)` is `C^∞` on `w > −1`.
* `kruskal_UV` (GR-22.3): `UV = (1 − r/2M) e^{r/2M}` on the domain.
* `kruskal_isLorentzian` (GR-22.4): on the whole domain, the Kruskal metric is smooth, symmetric
  and invertible. It has Lorentzian signature, across `r = 2M` as well.
* `kruskal_pullback` (GR-22.5): on the exterior, the pullback of the Kruskal metric by the
  exterior map equals the Schwarzschild metric: `Jᵀ g_K J = g_Schw`, with `J` the coordinate
  Jacobian.
* `kruskalExt_null` (GR-22.6): the exterior map in null coordinates,
  `U = −S(r) e^{−t/4M}` and `V = S(r) e^{t/4M}`.
* `kruskalExt_bijOn` (GR-22.7): the exterior map is a bijection from the Schwarzschild exterior
  onto the right wedge `|T| < X` (`kruskalRight`). With GR-22.5 this makes the exterior isometric
  to the right wedge.
* `kruskal_isVacuumSolution` (GR-22.8): `G_{μν} = 0` on the whole Kruskal domain.
* `kretschmann_kruskal` (GR-22.9): `K = 48 M² / r⁶` at every point of the domain. In particular
  `K` is finite on the horizon.
* `kretschmann_kruskal_tendsto_atTop` (GR-22.10): `K → ∞` on approach within the domain to any
  point of `T² − X² = 1` (`UV = 1`, `r = 0`).

**Proof sketch.** `h' (r) = (r/4M²) e^{r/2M} > 0`, so `h` is strictly increasing. The inverse is
monotone with an open image, hence continuous. The inverse-function rule
(`HasDerivAt.of_local_left_inverse`) gives `r' = 4M² e^{−r/2M}/r`. Smoothness follows by
bootstrapping, since `r'` is a smooth function of `r`. The curvature is a direct coordinate
computation on the whole domain, not a transport from the exterior plus analytic continuation.
The Christoffel symbols and their partial derivatives are first proved equal to explicit tables.
Each Ricci component then vanishes after eliminating `r` with `r = 2M + 2M w e^{−r/2M}`. The same
tables give all Riemann components. The Kretschmann sum for a diagonal metric then gives
`48 M²/r⁶`. Divergence uses `r(w) → 0⁺` as `w → −1⁺`. For the pullback, the cross terms cancel and
`cosh² − sinh² = 1`, `S² = h(r)`, `S S' = (r/8M²) e^{r/2M}`.

**Not covered.** This is not the maximal-extension theorem. Maximality and inextendibility are
not formalised: no statement that the Kruskal spacetime admits no proper isometric extension, no
geodesic-completeness analysis, and no proof that incomplete geodesics end at `r = 0`. The result is
in one chart, with no smooth-manifold structure and no treatment of the polar axis `θ ∈ {0, π}`.
Real analyticity is not proved. Only the right exterior wedge is identified with exterior
Schwarzschild. The interior regions (black and white hole) and the second exterior are not
matched to interior Schwarzschild or to each other. "Only curvature singularity" is shown through
the Kretschmann scalar alone: it is finite at every point of `UV < 1` and diverges at `UV = 1`.
Other invariants are not considered.

Catalogue id: GR-22.
-/

open Lightlike Matrix Real Filter Topology Set
open scoped ContDiff

noncomputable section

namespace Coelestis.GeneralRelativity

variable (M : ℝ)

/-- `h(r) = (r/2M − 1) e^{r/2M}`; on the Kruskal domain `X² − T² = h(r)`. -/
def kruskalH (r : ℝ) : ℝ := (r / (2 * M) - 1) * exp (r / (2 * M))

open Classical in
/-- Areal radius as a function of `w = X² − T²`: the unique `r > 0` with `h(r) = w` when one
exists (every `w > −1`), and `0` otherwise. -/
def kruskalR (w : ℝ) : ℝ :=
  if h : ∃ r, 0 < r ∧ kruskalH M r = w then Classical.choose h else 0

/-- Conformal factor `F(r) = (32 M³ / r) e^{−r/2M}` of the `(T, X)` block. -/
def kruskalF (r : ℝ) : ℝ := 32 * M ^ 3 / r * exp (-r / (2 * M))

/-- Diagonal entries `(−F, F, r², r² sin² θ)` of the Kruskal metric in `(T, X, θ, φ)`,
with `r = r(X² − T²)`. -/
def kruskalD (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-kruskalF M (kruskalR M (y 1 ^ 2 - y 0 ^ 2)), kruskalF M (kruskalR M (y 1 ^ 2 - y 0 ^ 2)),
    kruskalR M (y 1 ^ 2 - y 0 ^ 2) ^ 2, kruskalR M (y 1 ^ 2 - y 0 ^ 2) ^ 2 * sin (y 2) ^ 2]

/-- The Kruskal metric `F(r)(−dT² + dX²) + r² dθ² + r² sin² θ dφ²`. -/
def kruskalMetric : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun y => diagonal (kruskalD M y)

/-- The Kruskal domain `T² − X² < 1` (`UV < 1`), `0 < θ < π`. -/
def kruskalDomain : Set (Fin 4 → ℝ) := {y | y 0 ^ 2 - y 1 ^ 2 < 1 ∧ 0 < y 2 ∧ y 2 < π}

/-- Radial factor `S(r) = √(r/2M − 1) e^{r/4M}` of the exterior map. -/
def kruskalS (r : ℝ) : ℝ := √(r / (2 * M) - 1) * exp (r / (4 * M))

/-- The exterior map `(t, r, θ, φ) ↦ (T, X, θ, φ)`, `T = S(r) sinh(t/4M)`, `X = S(r) cosh(t/4M)`. -/
def kruskalExt (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![√(y 1 / (2 * M) - 1) * exp (y 1 / (4 * M)) * sinh (y 0 / (4 * M)),
    √(y 1 / (2 * M) - 1) * exp (y 1 / (4 * M)) * cosh (y 0 / (4 * M)), y 2, y 3]

/-- The right exterior wedge `|T| < X` of the Kruskal diagram (away from the polar axis). -/
def kruskalRight : Set (Fin 4 → ℝ) := {y | |y 0| < y 1 ∧ 0 < y 2 ∧ y 2 < π}

/-- Kretschmann scalar `K = R_{ρσμν} R^{ρσμν}` of a coordinate metric, with
`R_{ρσμν} = g_{ρλ} R^λ_{σμν}` and `R^{ρσμν} = g^{σβ} g^{μγ} g^{νδ} R^ρ_{βγδ}`. -/
def kretschmann {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ ρ, ∑ σ, ∑ μ, ∑ ν, riemannLower g ρ σ μ ν x *
    ∑ β, ∑ γ, ∑ δ, (g x)⁻¹ σ β * (g x)⁻¹ μ γ * (g x)⁻¹ ν δ * riemann g ρ β γ δ x

variable {M}

/-- **Areal radius.** For `w > −1` the radius `r(w)` is positive and solves
`(r/2M − 1) e^{r/2M} = w`. -/
theorem kruskalR_spec (hM : 0 < M) {w : ℝ} (hw : -1 < w) :
    0 < kruskalR M w ∧ kruskalH M (kruskalR M w) = w := by
  sorry

theorem kruskalR_kruskalH (hM : 0 < M) {r : ℝ} (hr : 0 < r) : kruskalR M (kruskalH M r) = r := by
  sorry

/-- Formalization result · GR-22.11. -/
theorem kruskalR_hasDerivAt (hM : 0 < M) {w : ℝ} (hw : -1 < w) :
    HasDerivAt (kruskalR M) (4 * M ^ 2 * exp (-(kruskalR M w) / (2 * M)) / kruskalR M w) w := by
  sorry

/-- **Smoothness of the areal radius.** `r(w)` is `C^∞` on `w > −1`. -/
theorem kruskalR_contDiffOn (hM : 0 < M) : ContDiffOn ℝ ∞ (kruskalR M) (Ioi (-1)) := by
  sorry

variable (M)

def krE (w : ℝ) : ℝ := exp (-kruskalR M w / (2 * M))

/-- Derivative coefficient for the Kruskal conformal factor. Its term elaborates the
finite-index witnesses shared by the curvature components. -/
def krdF (w : ℝ) : ℝ := -(64 * M ^ 4 * (2 * M + kruskalR M w) * krE M w ^ 2 / kruskalR M w ^ 3)

def krRegion : Set (Fin 4 → ℝ) := {y | y 0 ^ 2 - y 1 ^ 2 < 1 ∧ sin (y 2) ≠ 0}

variable {M}

/-- Scientific result · GR-22.12. -/
theorem ricci_kr (hM : 0 < M) {x : Fin 4 → ℝ} (hx : x ∈ krRegion) (σ ν : Fin 4) :
    ricci (kruskalMetric M) σ ν x = 0 := by
  sorry

/-- Formalization result · GR-22.13. -/
theorem isCoordMetric_kruskal (hM : 0 < M) : IsCoordMetric (kruskalMetric M) (kruskalDomain) := by
  sorry

/-- **Null form of the areal relation.** On the Kruskal domain, with `U = T − X` and `V = T + X`,
`UV = (1 − r/2M) e^{r/2M}` where `r = r(X² − T²)`. -/
theorem kruskal_UV (hM : 0 < M) {y : Fin 4 → ℝ} (hy : y 0 ^ 2 - y 1 ^ 2 < 1) :
    (y 0 - y 1) * (y 0 + y 1) =
      (1 - kruskalR M (y 1 ^ 2 - y 0 ^ 2) / (2 * M)) *
        exp (kruskalR M (y 1 ^ 2 - y 0 ^ 2) / (2 * M)) := by
  sorry

/-- The Kruskal metric has Lorentzian signature on the whole domain `T² − X² < 1`, `0 < θ < π`,
including the horizon `X = ±T`. -/
theorem kruskal_isLorentzian (hM : 0 < M) :
    IsLorentzianCoordMetric (kruskalMetric M) kruskalDomain := by
  sorry

/-- **Exterior isometry.** On the Schwarzschild exterior `r > 2M`, `0 < θ < π`, the pullback of
the Kruskal metric by the exterior map is the Schwarzschild metric:
`∑_{a,b} ∂_i Φ^a g^K_{ab}(Φ y) ∂_j Φ^b = g^{Schw}_{ij}(y)`. -/
theorem kruskal_pullback (hM : 0 < M) {y : Fin 4 → ℝ} (hy : y ∈ schU M) (i j : Fin 4) :
    ∑ a, ∑ b, pd i (fun z => kruskalExt M z a) y * kruskalMetric M (kruskalExt M y) a b *
      pd j (fun z => kruskalExt M z b) y = schMetric M y i j := by
  sorry

/-- **Exterior map in null coordinates.** `U = T − X = −S(r) e^{−t/4M}` and
`V = T + X = S(r) e^{t/4M}`, with `S(r) = √(r/2M − 1) e^{r/4M}`. -/
theorem kruskalExt_null (y : Fin 4 → ℝ) :
    kruskalExt M y 0 - kruskalExt M y 1 = -(kruskalS M (y 1) * exp (-(y 0 / (4 * M)))) ∧
      kruskalExt M y 0 + kruskalExt M y 1 = kruskalS M (y 1) * exp (y 0 / (4 * M)) := by
  sorry

/-- The exterior map is a bijection from the Schwarzschild exterior `r > 2M`, `0 < θ < π` onto the
right wedge `|T| < X` of the Kruskal domain. -/
theorem kruskalExt_bijOn (hM : 0 < M) : BijOn (kruskalExt M) (schU M) kruskalRight := by
  sorry

/-- **Vacuum.** The Kruskal metric solves the vacuum Einstein equations on `T² − X² < 1`,
`0 < θ < π`. -/
theorem kruskal_isVacuumSolution (hM : 0 < M) :
    IsVacuumSolution 0 (kruskalMetric M) kruskalDomain := by
  sorry

variable (M)

def krRiemBase (ρ σ μ ν : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  let R := kruskalR M (y 1 ^ 2 - y 0 ^ 2)
  let E := krE M (y 1 ^ 2 - y 0 ^ 2)
  if ρ = 0 ∧ σ = 1 ∧ μ = 0 ∧ ν = 1 then 64 * M ^ 4 * E / R ^ 4
  else if ρ = 0 ∧ σ = 2 ∧ μ = 0 ∧ ν = 2 then -(M / R)
  else if ρ = 0 ∧ σ = 3 ∧ μ = 0 ∧ ν = 3 then -(M * sin (y 2) ^ 2 / R)
  else if ρ = 1 ∧ σ = 0 ∧ μ = 0 ∧ ν = 1 then 64 * M ^ 4 * E / R ^ 4
  else if ρ = 1 ∧ σ = 2 ∧ μ = 1 ∧ ν = 2 then -(M / R)
  else if ρ = 1 ∧ σ = 3 ∧ μ = 1 ∧ ν = 3 then -(M * sin (y 2) ^ 2 / R)
  else if ρ = 2 ∧ σ = 0 ∧ μ = 0 ∧ ν = 2 then -(32 * M ^ 4 * E / R ^ 4)
  else if ρ = 2 ∧ σ = 1 ∧ μ = 1 ∧ ν = 2 then 32 * M ^ 4 * E / R ^ 4
  else if ρ = 2 ∧ σ = 3 ∧ μ = 2 ∧ ν = 3 then 2 * M * sin (y 2) ^ 2 / R
  else if ρ = 3 ∧ σ = 0 ∧ μ = 0 ∧ ν = 3 then -(32 * M ^ 4 * E / R ^ 4)
  else if ρ = 3 ∧ σ = 1 ∧ μ = 1 ∧ ν = 3 then 32 * M ^ 4 * E / R ^ 4
  else if ρ = 3 ∧ σ = 2 ∧ μ = 2 ∧ ν = 3 then -(2 * M / R)
  else 0

def krRiem (ρ σ μ ν : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  if μ < ν then krRiemBase M ρ σ μ ν y else -krRiemBase M ρ σ ν μ y

variable {M}

-- Scientific result · GR-22.14.
set_option maxHeartbeats 4000000 in
theorem riemann_kr (hM : 0 < M) {x : Fin 4 → ℝ} (hx : x ∈ krRegion) (ρ σ μ ν : Fin 4) :
    riemann (kruskalMetric M) ρ σ μ ν x = krRiem M ρ σ μ ν x := by
  sorry

/-- **Kretschmann scalar.** At every point of the Kruskal domain (horizon included),
`R_{ρσμν} R^{ρσμν} = 48 M² / r⁶` with `r = r(X² − T²) > 0`. -/
theorem kretschmann_kruskal (hM : 0 < M) {x : Fin 4 → ℝ} (hx : x ∈ kruskalDomain) :
    kretschmann (kruskalMetric M) x = 48 * M ^ 2 / kruskalR M (x 1 ^ 2 - x 0 ^ 2) ^ 6 := by
  sorry

/-- **Curvature singularity.** The Kretschmann scalar diverges on approach, inside the Kruskal
domain, to any point of the hyperbola `T² − X² = 1` (`UV = 1`, `r = 0`). -/
theorem kretschmann_kruskal_tendsto_atTop (hM : 0 < M) {y₀ : Fin 4 → ℝ}
    (hy₀ : y₀ 0 ^ 2 - y₀ 1 ^ 2 = 1) :
    Tendsto (kretschmann (kruskalMetric M)) (𝓝[kruskalDomain] y₀) atTop := by
  sorry

end Coelestis.GeneralRelativity
