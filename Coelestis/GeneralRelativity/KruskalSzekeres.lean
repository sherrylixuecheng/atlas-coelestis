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

lemma kruskalH_hasDerivAt (hM : 0 < M) (r : ℝ) :
    HasDerivAt (kruskalH M) (r / (4 * M ^ 2) * exp (r / (2 * M))) r := by
  have hl : HasDerivAt (fun r : ℝ => r / (2 * M)) (1 / (2 * M)) r := by
    simpa using (hasDerivAt_id r).div_const (2 * M)
  have := (hl.sub_const 1).mul hl.exp
  show HasDerivAt (fun r => (r / (2 * M) - 1) * exp (r / (2 * M))) _ r
  convert this using 1
  have : M ≠ 0 := hM.ne'
  field_simp
  ring

lemma kruskalH_continuous : Continuous (kruskalH M) := by
  unfold kruskalH; fun_prop

lemma kruskalH_strictMonoOn (hM : 0 < M) : StrictMonoOn (kruskalH M) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) kruskalH_continuous.continuousOn ?_
  intro r hr
  rw [interior_Ici] at hr
  rw [(kruskalH_hasDerivAt hM r).deriv]
  exact mul_pos (div_pos hr (by positivity)) (exp_pos _)

lemma kruskalH_zero : kruskalH M 0 = -1 := by simp [kruskalH]

lemma neg_one_lt_kruskalH (hM : 0 < M) {r : ℝ} (hr : 0 < r) : -1 < kruskalH M r := by
  rw [← kruskalH_zero (M := M)]
  exact kruskalH_strictMonoOn hM (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr

lemma kruskalH_exists (hM : 0 < M) {w : ℝ} (hw : -1 < w) : ∃ r, 0 < r ∧ kruskalH M r = w := by
  set b := 2 * M * (w + 2)
  have hw2 : 0 < w + 2 := by linarith
  have hb : 0 ≤ b := by positivity
  have hHb : w ≤ kruskalH M b := by
    have : kruskalH M b = (w + 1) * exp (w + 2) := by
      have : M ≠ 0 := hM.ne'
      simp only [kruskalH, b]; field_simp; ring_nf
    rw [this]
    have : 1 ≤ exp (w + 2) := one_le_exp (by linarith)
    nlinarith
  obtain ⟨r, hr, hrw⟩ := intermediate_value_Icc hb kruskalH_continuous.continuousOn
    ⟨by rw [kruskalH_zero]; exact hw.le, hHb⟩
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, hrw⟩
  rintro rfl
  rw [kruskalH_zero] at hrw; linarith

/-- **Areal radius.** For `w > −1` the radius `r(w)` is positive and solves
`(r/2M − 1) e^{r/2M} = w`. -/
theorem kruskalR_spec (hM : 0 < M) {w : ℝ} (hw : -1 < w) :
    0 < kruskalR M w ∧ kruskalH M (kruskalR M w) = w := by
  have h := kruskalH_exists hM hw
  rw [kruskalR, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

theorem kruskalR_kruskalH (hM : 0 < M) {r : ℝ} (hr : 0 < r) : kruskalR M (kruskalH M r) = r := by
  obtain ⟨h1, h2⟩ := kruskalR_spec hM (neg_one_lt_kruskalH hM hr)
  exact (kruskalH_strictMonoOn hM).injOn h1.le hr.le h2

lemma kruskalR_strictMonoOn (hM : 0 < M) : StrictMonoOn (kruskalR M) (Ioi (-1)) := by
  intro a ha b hb hab
  obtain ⟨pa, ea⟩ := kruskalR_spec hM ha
  obtain ⟨pb, eb⟩ := kruskalR_spec hM hb
  by_contra hcon
  have := (kruskalH_strictMonoOn hM).monotoneOn pb.le pa.le (not_lt.mp hcon)
  rw [ea, eb] at this; linarith

lemma kruskalR_continuousAt (hM : 0 < M) {w : ℝ} (hw : -1 < w) : ContinuousAt (kruskalR M) w := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds (kruskalR_strictMonoOn hM).monotoneOn
    (Ioi_mem_nhds hw) ?_
  have himg : kruskalR M '' Ioi (-1) = Ioi 0 := by
    ext r; constructor
    · rintro ⟨w, hw, rfl⟩; exact (kruskalR_spec hM hw).1
    · intro hr; exact ⟨kruskalH M r, neg_one_lt_kruskalH hM hr, kruskalR_kruskalH hM hr⟩
  rw [himg]; exact Ioi_mem_nhds (kruskalR_spec hM hw).1

/-- `dr/dw = 4 M² e^{-r/2M} / r`. -/
theorem kruskalR_hasDerivAt (hM : 0 < M) {w : ℝ} (hw : -1 < w) :
    HasDerivAt (kruskalR M) (4 * M ^ 2 * exp (-(kruskalR M w) / (2 * M)) / kruskalR M w) w := by
  obtain ⟨hpos, -⟩ := kruskalR_spec hM hw
  have h := HasDerivAt.of_local_left_inverse (kruskalR_continuousAt hM hw)
    (kruskalH_hasDerivAt hM (kruskalR M w)) (mul_pos (div_pos hpos (by positivity)) (exp_pos _)).ne'
    (by filter_upwards [Ioi_mem_nhds hw] with y hy using (kruskalR_spec hM hy).2)
  convert h using 1
  rw [neg_div, exp_neg]; field_simp

/-- **Smoothness of the areal radius.** `r(w)` is `C^∞` on `w > −1`. -/
theorem kruskalR_contDiffOn (hM : 0 < M) : ContDiffOn ℝ ∞ (kruskalR M) (Ioi (-1)) := by
  have hderiv : ∀ w ∈ Ioi (-1 : ℝ), deriv (kruskalR M) w =
      (fun r => 4 * M ^ 2 * exp (-r / (2 * M)) / r) (kruskalR M w) := fun w hw =>
    (kruskalR_hasDerivAt hM hw).deriv
  have hφ : ContDiffOn ℝ ∞ (fun r : ℝ => 4 * M ^ 2 * exp (-r / (2 * M)) / r) (Ioi 0) := by
    refine ContDiffOn.div (by fun_prop) contDiffOn_id ?_
    intro r hr; exact (mem_Ioi.mp hr).ne'
  have hmaps : MapsTo (kruskalR M) (Ioi (-1)) (Ioi 0) := fun w hw => (kruskalR_spec hM hw).1
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr fun w hw => (kruskalR_continuousAt hM hw).continuousWithinAt
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun w hw => (kruskalR_hasDerivAt hM hw).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact ((hφ.of_le (by exact_mod_cast le_top)).comp ih hmaps).congr hderiv

/-! ## B: metric -/

variable (M)

/-- `e^{-r/2M}` as a function of `w = X² − T²`. -/
def krE (w : ℝ) : ℝ := exp (-kruskalR M w / (2 * M))

private def krA (w : ℝ) : ℝ := 2 * M * (2 * M + kruskalR M w) * krE M w / kruskalR M w ^ 2
private def krB (w : ℝ) : ℝ := -(8 * M ^ 2 * krE M w / kruskalR M w ^ 2)
private def krC (w : ℝ) : ℝ := -(kruskalR M w / (4 * M))
private def krdA (w : ℝ) : ℝ :=
  -(4 * M ^ 2 * (8 * M ^ 2 + 4 * M * kruskalR M w + kruskalR M w ^ 2) * krE M w ^ 2 /
    kruskalR M w ^ 4)
private def krdB (w : ℝ) : ℝ := 16 * M ^ 3 * (4 * M + kruskalR M w) * krE M w ^ 2 / kruskalR M w ^ 4
private def krdC (w : ℝ) : ℝ := -(M * krE M w / kruskalR M w)
def krdF (w : ℝ) : ℝ := -(64 * M ^ 4 * (2 * M + kruskalR M w) * krE M w ^ 2 / kruskalR M w ^ 3)

variable {M}

private lemma kruskalF_R (w : ℝ) : kruskalF M (kruskalR M w) = 32 * M ^ 3 / kruskalR M w * krE M w := rfl

private lemma krE_pos (w : ℝ) : 0 < krE M w := exp_pos _

lemma krR_hasDerivAt (hM : 0 < M) {w : ℝ} (hw : -1 < w) :
    HasDerivAt (kruskalR M) (4 * M ^ 2 * krE M w / kruskalR M w) w :=
  kruskalR_hasDerivAt hM hw

private lemma krE_hasDerivAt (hM : 0 < M) {w : ℝ} (hw : -1 < w) :
    HasDerivAt (krE M) (-(2 * M * krE M w ^ 2 / kruskalR M w)) w := by
  have hR := (krR_hasDerivAt hM hw)
  have h := ((hR.neg.div_const (2 * M)).exp)
  have hpos := (kruskalR_spec hM hw).1
  convert h using 1
  · funext v; simp [krE, neg_div]
  · simp only [krE, Pi.neg_apply]; field_simp; ring

/-- The relation `r = 2M + 2M w e^{-r/2M}`. -/
lemma krR_rel (hM : 0 < M) {w : ℝ} (hw : -1 < w) :
    kruskalR M w = 2 * M + 2 * M * w * krE M w := by
  have h := (kruskalR_spec hM hw).2
  simp only [kruskalH] at h
  have he : exp (kruskalR M w / (2 * M)) * krE M w = 1 := by
    rw [krE, ← exp_add]; simp [neg_div]
  have hM' : M ≠ 0 := hM.ne'
  have key : 2 * M + 2 * M * ((kruskalR M w / (2 * M) - 1) * exp (kruskalR M w / (2 * M))) *
      krE M w = kruskalR M w := by
    have : 2 * M * ((kruskalR M w / (2 * M) - 1) * exp (kruskalR M w / (2 * M))) * krE M w =
        2 * M * (kruskalR M w / (2 * M) - 1) * (exp (kruskalR M w / (2 * M)) * krE M w) := by ring
    rw [this, he]; field_simp; ring
  rw [h] at key; exact key.symm

private lemma krA_hasDerivAt (hM : 0 < M) {w : ℝ} (hw : -1 < w) : HasDerivAt (krA M) (krdA M w) w := by
  have hR := krR_hasDerivAt hM hw
  have hE := krE_hasDerivAt hM hw
  have hpos := (kruskalR_spec hM hw).1
  have h := ((((hasDerivAt_const w (2 * M)).add hR).const_mul (2 * M)).mul hE).div (hR.pow 2)
    (pow_ne_zero 2 hpos.ne')
  convert h using 1
  · funext v; simp [krA]
  · simp only [krdA, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; field_simp; ring

private lemma krB_hasDerivAt (hM : 0 < M) {w : ℝ} (hw : -1 < w) : HasDerivAt (krB M) (krdB M w) w := by
  have hR := krR_hasDerivAt hM hw
  have hE := krE_hasDerivAt hM hw
  have hpos := (kruskalR_spec hM hw).1
  have h := ((hE.const_mul (8 * M ^ 2)).div (hR.pow 2) (pow_ne_zero 2 hpos.ne')).neg
  convert h using 1
  · funext v; simp [krB]
  · simp only [krdB, Pi.pow_apply]; field_simp; ring

private lemma krC_hasDerivAt (hM : 0 < M) {w : ℝ} (hw : -1 < w) : HasDerivAt (krC M) (krdC M w) w := by
  have hR := krR_hasDerivAt hM hw
  have hpos := (kruskalR_spec hM hw).1
  have h := (hR.div_const (4 * M)).neg
  convert h using 1
  · funext v; simp [krC]
  · simp only [krdC, krE]; field_simp

private lemma krF_hasDerivAt (hM : 0 < M) {w : ℝ} (hw : -1 < w) :
    HasDerivAt (fun v => kruskalF M (kruskalR M v)) (krdF M w) w := by
  have hR := krR_hasDerivAt hM hw
  have hE := krE_hasDerivAt hM hw
  have hpos := (kruskalR_spec hM hw).1
  have h := ((hasDerivAt_const w (32 * M ^ 3)).div hR hpos.ne').mul hE
  convert h using 1
  · funext v; simp [kruskalF, krE]
  · unfold krdF; simp only [Pi.div_apply]; field_simp; ring

/-! ## C: partial derivatives and Christoffel symbols -/

/-- `∂_k w` for `w = y₁² − y₀²`. -/
private def wD (k : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  (if k = 1 then 2 * x 1 else 0) - (if k = 0 then 2 * x 0 else 0)

private lemma hasFDerivAt_w {f : ℝ → ℝ} {f' : ℝ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (x 1 ^ 2 - x 0 ^ 2)) :
    ∃ L : (Fin 4 → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y : Fin 4 → ℝ => f (y 1 ^ 2 - y 0 ^ 2)) L x ∧
      ∀ k, L (Pi.single k 1) = f' * wD k x := by
  have h1 := hasFDerivAt_coord (n := 4) 1 (hasDerivAt_pow 2 (x 1))
  have h0 := hasFDerivAt_coord (n := 4) 0 (hasDerivAt_pow 2 (x 0))
  refine ⟨_, hf.comp_hasFDerivAt x (h1.sub h0), fun k => ?_⟩
  fin_cases k <;> simp [wD]

private lemma pd_wf (k : Fin 4) {f : ℝ → ℝ} {f' : ℝ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (x 1 ^ 2 - x 0 ^ 2)) :
    pd k (fun y => f (y 1 ^ 2 - y 0 ^ 2)) x = f' * wD k x := by
  obtain ⟨L, hL, hLk⟩ := hasFDerivAt_w hf
  simp only [pd, hL.fderiv, hLk]

private lemma pd_wf_sin (k : Fin 4) {f : ℝ → ℝ} {f' : ℝ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (x 1 ^ 2 - x 0 ^ 2)) :
    pd k (fun y => f (y 1 ^ 2 - y 0 ^ 2) * sin (y 2) ^ 2) x =
      f' * wD k x * sin (x 2) ^ 2 +
        f (x 1 ^ 2 - x 0 ^ 2) * (if k = 2 then 2 * sin (x 2) * cos (x 2) else 0) := by
  obtain ⟨L, hL, hLk⟩ := hasFDerivAt_w hf
  have hs : HasDerivAt (fun θ => sin θ ^ 2) (2 * sin (x 2) * cos (x 2)) (x 2) := by
    convert (Real.hasDerivAt_sin (x 2)).pow 2 using 1; push_cast; ring
  have h : HasFDerivAt (fun y : Fin 4 → ℝ => f (y 1 ^ 2 - y 0 ^ 2) * sin (y 2) ^ 2) _ x :=
    hL.mul (hasFDerivAt_coord (n := 4) 2 hs)
  simp only [pd, h.fderiv]
  fin_cases k <;> simp [Pi.single_apply, hLk] <;> ring

private lemma pd_lin (j k : Fin 4) {f : ℝ → ℝ} {f' : ℝ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (x 1 ^ 2 - x 0 ^ 2)) :
    pd k (fun y => y j * f (y 1 ^ 2 - y 0 ^ 2)) x =
      (if k = j then f (x 1 ^ 2 - x 0 ^ 2) else 0) + x j * (f' * wD k x) := by
  obtain ⟨L, hL, hLk⟩ := hasFDerivAt_w hf
  have hj : HasFDerivAt (fun y : Fin 4 → ℝ => y j) (ContinuousLinearMap.proj j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).hasFDerivAt
  have h : HasFDerivAt (fun y : Fin 4 → ℝ => y j * f (y 1 ^ 2 - y 0 ^ 2)) _ x := hj.mul hL
  simp only [pd, h.fderiv]
  by_cases hk : k = j
  · subst hk; simp [hLk]; ring
  · simp [Pi.single_apply, hk, Ne.symm hk, hLk]

private lemma pd_lin_neg (j k : Fin 4) {f : ℝ → ℝ} {f' : ℝ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (x 1 ^ 2 - x 0 ^ 2)) :
    pd k (fun y => -(y j * f (y 1 ^ 2 - y 0 ^ 2))) x =
      -((if k = j then f (x 1 ^ 2 - x 0 ^ 2) else 0) + x j * (f' * wD k x)) := by
  have h := pd_lin j k hf.neg
  have hfun : (fun y : Fin 4 → ℝ => -(y j * f (y 1 ^ 2 - y 0 ^ 2))) =
      fun y => y j * (-f) (y 1 ^ 2 - y 0 ^ 2) := by funext y; simp
  rw [hfun, h]
  split_ifs <;> simp <;> ring

private lemma pd_lin_sin (j k : Fin 4) {f : ℝ → ℝ} {f' : ℝ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (x 1 ^ 2 - x 0 ^ 2)) :
    pd k (fun y => y j * f (y 1 ^ 2 - y 0 ^ 2) * sin (y 2) ^ 2) x =
      ((if k = j then f (x 1 ^ 2 - x 0 ^ 2) else 0) + x j * (f' * wD k x)) * sin (x 2) ^ 2 +
        x j * f (x 1 ^ 2 - x 0 ^ 2) * (if k = 2 then 2 * sin (x 2) * cos (x 2) else 0) := by
  obtain ⟨L, hL, hLk⟩ := hasFDerivAt_w hf
  have hj : HasFDerivAt (fun y : Fin 4 → ℝ => y j) (ContinuousLinearMap.proj j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).hasFDerivAt
  have hs : HasDerivAt (fun θ => sin θ ^ 2) (2 * sin (x 2) * cos (x 2)) (x 2) := by
    convert (Real.hasDerivAt_sin (x 2)).pow 2 using 1; push_cast; ring
  have h : HasFDerivAt (fun y : Fin 4 → ℝ => y j * f (y 1 ^ 2 - y 0 ^ 2) * sin (y 2) ^ 2) _ x :=
    (hj.mul hL).mul (hasFDerivAt_coord (n := 4) 2 hs)
  simp only [pd, h.fderiv]
  fin_cases k <;> fin_cases j <;> simp [Pi.single_apply, hLk] <;> ring

variable (M)

/-- Expected Christoffel symbols in Kruskal coordinates `(T, X, θ, φ)`. -/
private def krΓ (i j k : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  if i = 0 ∧ j = 0 ∧ k = 0 then y 0 * krA M (y 1 ^ 2 - y 0 ^ 2)
  else if i = 0 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0)) then -(y 1 * krA M (y 1 ^ 2 - y 0 ^ 2))
  else if i = 0 ∧ j = 1 ∧ k = 1 then y 0 * krA M (y 1 ^ 2 - y 0 ^ 2)
  else if i = 0 ∧ j = 2 ∧ k = 2 then y 0 * krC M (y 1 ^ 2 - y 0 ^ 2)
  else if i = 0 ∧ j = 3 ∧ k = 3 then y 0 * krC M (y 1 ^ 2 - y 0 ^ 2) * sin (y 2) ^ 2
  else if i = 1 ∧ j = 0 ∧ k = 0 then -(y 1 * krA M (y 1 ^ 2 - y 0 ^ 2))
  else if i = 1 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0)) then y 0 * krA M (y 1 ^ 2 - y 0 ^ 2)
  else if i = 1 ∧ j = 1 ∧ k = 1 then -(y 1 * krA M (y 1 ^ 2 - y 0 ^ 2))
  else if i = 1 ∧ j = 2 ∧ k = 2 then y 1 * krC M (y 1 ^ 2 - y 0 ^ 2)
  else if i = 1 ∧ j = 3 ∧ k = 3 then y 1 * krC M (y 1 ^ 2 - y 0 ^ 2) * sin (y 2) ^ 2
  else if i = 2 ∧ ((j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0)) then y 0 * krB M (y 1 ^ 2 - y 0 ^ 2)
  else if i = 2 ∧ ((j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)) then -(y 1 * krB M (y 1 ^ 2 - y 0 ^ 2))
  else if i = 2 ∧ j = 3 ∧ k = 3 then -(sin (y 2) * cos (y 2))
  else if i = 3 ∧ ((j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0)) then y 0 * krB M (y 1 ^ 2 - y 0 ^ 2)
  else if i = 3 ∧ ((j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1)) then -(y 1 * krB M (y 1 ^ 2 - y 0 ^ 2))
  else if i = 3 ∧ ((j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2)) then cos (y 2) / sin (y 2)
  else 0

/-- Region where the coordinate computation is valid: `T² − X² < 1`, `sin θ ≠ 0`. -/
def krRegion : Set (Fin 4 → ℝ) := {y | y 0 ^ 2 - y 1 ^ 2 < 1 ∧ sin (y 2) ≠ 0}

/-- Coordinate derivatives `∂_k g_ii` of the Kruskal metric. -/
private def krDD (k i : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  if i = 0 then -(krdF M (y 1 ^ 2 - y 0 ^ 2) * wD k y)
  else if i = 1 then krdF M (y 1 ^ 2 - y 0 ^ 2) * wD k y
  else if i = 2 then 8 * M ^ 2 * krE M (y 1 ^ 2 - y 0 ^ 2) * wD k y
  else 8 * M ^ 2 * krE M (y 1 ^ 2 - y 0 ^ 2) * wD k y * sin (y 2) ^ 2 +
    kruskalR M (y 1 ^ 2 - y 0 ^ 2) ^ 2 * (if k = 2 then 2 * sin (y 2) * cos (y 2) else 0)

variable {M}

private lemma krRegion_open : IsOpen krRegion := by
  show IsOpen ({y : Fin 4 → ℝ | y 0 ^ 2 - y 1 ^ 2 < 1} ∩ {y | sin (y 2) ≠ 0})
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)

private lemma krR2_hasDerivAt (hM : 0 < M) {w : ℝ} (hw : -1 < w) :
    HasDerivAt (fun v => kruskalR M v ^ 2) (8 * M ^ 2 * krE M w) w := by
  have hpos := (kruskalR_spec hM hw).1
  convert (krR_hasDerivAt hM hw).pow 2 using 1
  push_cast; field_simp; ring

private lemma pd_krD (hM : 0 < M) {y : Fin 4 → ℝ} (hy : -1 < y 1 ^ 2 - y 0 ^ 2) (k i : Fin 4) :
    pd k (fun y => kruskalD M y i) y = krDD M k i y := by
  have c0 := pd_wf k (krF_hasDerivAt hM hy).neg
  have c1 := pd_wf k (krF_hasDerivAt hM hy)
  have c2 := pd_wf k (krR2_hasDerivAt hM hy)
  have c3 := pd_wf_sin k (krR2_hasDerivAt hM hy)
  fin_cases i <;> simp only [kruskalD, krDD] <;> simp <;>
    first
    | simpa using c0
    | simpa using c1
    | simpa using c2
    | simpa using c3

lemma christoffel_kr (hM : 0 < M) {y : Fin 4 → ℝ} (hy : y ∈ krRegion) (i j k : Fin 4) :
    christoffel (kruskalMetric M) i j k y = krΓ M i j k y := by
  obtain ⟨h1, h3⟩ := hy
  have hw : -1 < y 1 ^ 2 - y 0 ^ 2 := by linarith
  have hR := (kruskalR_spec hM hw).1
  have hR' := hR.ne'
  have hE := (krE_pos (M := M) (y 1 ^ 2 - y 0 ^ 2)).ne'
  have hM' := hM.ne'
  have hd : ∀ i, kruskalD M y i ≠ 0 := by
    intro i; fin_cases i <;> simp [kruskalD, kruskalF_R, hR', hE, hM', h3]
  change christoffel (fun y => diagonal (kruskalD M y)) i j k y = _
  rw [christoffel_diagonal _ y hd]
  simp only [pd_krD hM hw]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [krΓ, krDD, kruskalD, kruskalF_R, wD, krA, krB, krC, krdF] <;> field_simp <;> ring

/-- Derivative of `y j * f(w)` along `∂_m`. -/
private def linD (j m : Fin 4) (f f' : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (if m = j then f else 0) + x j * (f' * wD m x)

/-- Derivative of `y j * f(w) * sin² θ` along `∂_m`. -/
private def linSD (j m : Fin 4) (f f' : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  linD j m f f' x * sin (x 2) ^ 2 + x j * f * (if m = 2 then 2 * sin (x 2) * cos (x 2) else 0)

variable (M)

/-- Coordinate derivatives `∂_m Γ^i_{jk}` of the expected Christoffel symbols. -/
private def krDΓ (m i j k : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  let w := x 1 ^ 2 - x 0 ^ 2
  if i = 0 ∧ j = 0 ∧ k = 0 then linD 0 m (krA M w) (krdA M w) x
  else if i = 0 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0)) then -linD 1 m (krA M w) (krdA M w) x
  else if i = 0 ∧ j = 1 ∧ k = 1 then linD 0 m (krA M w) (krdA M w) x
  else if i = 0 ∧ j = 2 ∧ k = 2 then linD 0 m (krC M w) (krdC M w) x
  else if i = 0 ∧ j = 3 ∧ k = 3 then linSD 0 m (krC M w) (krdC M w) x
  else if i = 1 ∧ j = 0 ∧ k = 0 then -linD 1 m (krA M w) (krdA M w) x
  else if i = 1 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0)) then linD 0 m (krA M w) (krdA M w) x
  else if i = 1 ∧ j = 1 ∧ k = 1 then -linD 1 m (krA M w) (krdA M w) x
  else if i = 1 ∧ j = 2 ∧ k = 2 then linD 1 m (krC M w) (krdC M w) x
  else if i = 1 ∧ j = 3 ∧ k = 3 then linSD 1 m (krC M w) (krdC M w) x
  else if i = 2 ∧ ((j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0)) then linD 0 m (krB M w) (krdB M w) x
  else if i = 2 ∧ ((j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)) then -linD 1 m (krB M w) (krdB M w) x
  else if i = 2 ∧ j = 3 ∧ k = 3 then (if m = 2 then -(cos (x 2) ^ 2 - sin (x 2) ^ 2) else 0)
  else if i = 3 ∧ ((j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0)) then linD 0 m (krB M w) (krdB M w) x
  else if i = 3 ∧ ((j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1)) then -linD 1 m (krB M w) (krdB M w) x
  else if i = 3 ∧ ((j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2)) then
    (if m = 2 then -1 / sin (x 2) ^ 2 else 0)
  else 0

variable {M}

set_option maxHeartbeats 2000000 in
private lemma pd_krΓ (hM : 0 < M) {x : Fin 4 → ℝ} (hx : x ∈ krRegion) (m i j k : Fin 4) :
    pd m (fun y => krΓ M i j k y) x = krDΓ M m i j k x := by
  obtain ⟨h1, h3⟩ := hx
  have hw : -1 < x 1 ^ 2 - x 0 ^ 2 := by linarith
  have hA := krA_hasDerivAt hM hw
  have hB := krB_hasDerivAt hM hw
  have hC := krC_hasDerivAt hM hw
  have c1 := pd_lin 0 m hA
  have c2 := pd_lin_neg 1 m hA
  have c3 := pd_lin 0 m hC
  have c4 := pd_lin_sin 0 m hC
  have c5 := pd_lin 1 m hC
  have c6 := pd_lin_sin 1 m hC
  have c7 := pd_lin 0 m hB
  have c8 := pd_lin_neg 1 m hB
  have d7 : HasDerivAt (fun θ => -(sin θ * cos θ)) (-(cos (x 2) ^ 2 - sin (x 2) ^ 2)) (x 2) := by
    convert ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg using 1; ring
  have d8 : HasDerivAt (fun θ => cos θ / sin θ) (-1 / sin (x 2) ^ 2) (x 2) := by
    convert (Real.hasDerivAt_cos (x 2)).div (Real.hasDerivAt_sin (x 2)) h3 using 1
    field_simp; nlinarith [sin_sq_add_cos_sq (x 2)]
  have c9 := pd_coord (n := 4) 2 m d7
  have c10 := pd_coord (n := 4) 2 m d8
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [krΓ, krDΓ, linSD, linD] <;>
    simp <;>
    first
    | simpa using c1
    | simpa using c2
    | simpa using c3
    | simpa using c4
    | simpa using c5
    | simpa using c6
    | simpa using c7
    | simpa using c8
    | simpa using c9
    | simpa using c10
    | simp [pd_const]

lemma pd_christoffel_kr (hM : 0 < M) {x : Fin 4 → ℝ} (hx : x ∈ krRegion) (m i j k : Fin 4) :
    pd m (christoffel (kruskalMetric M) i j k) x = krDΓ M m i j k x := by
  have hev : christoffel (kruskalMetric M) i j k =ᶠ[nhds x] fun y => krΓ M i j k y :=
    Filter.eventually_of_mem (krRegion_open.mem_nhds hx) fun y hy => christoffel_kr hM hy i j k
  rw [pd_congr hev, pd_krΓ hM hx]

theorem ricci_kr (hM : 0 < M) {x : Fin 4 → ℝ} (hx : x ∈ krRegion) (σ ν : Fin 4) :
    ricci (kruskalMetric M) σ ν x = 0 := by
  have hx' := hx
  obtain ⟨h1, h3⟩ := hx'
  have hw : -1 < x 1 ^ 2 - x 0 ^ 2 := by linarith
  have hR := (kruskalR_spec hM hw).1
  have hR' := hR.ne'
  have hE := (krE_pos (M := M) (x 1 ^ 2 - x 0 ^ 2)).ne'
  have hM' := hM.ne'
  have hrel := krR_rel hM hw
  have hc : cos (x 2) ^ 2 = 1 - sin (x 2) ^ 2 := cos_sq' _
  fin_cases σ <;> fin_cases ν <;>
    simp [ricci, riemann, Fin.sum_univ_four, pd_christoffel_kr hM hx, christoffel_kr hM hx,
      krΓ, krDΓ, linD, linSD, wD, krA, krB, krC, krdA, krdB, krdC] <;> field_simp <;>
    rw [hrel] <;> (try simp only [hc]) <;> ring

/-! ## D: coordinate metric, signature, vacuum -/

lemma kruskalDomain_open : IsOpen (kruskalDomain) := by
  show IsOpen ({y : Fin 4 → ℝ | y 0 ^ 2 - y 1 ^ 2 < 1} ∩ ({y | 0 < y 2} ∩ {y | y 2 < π}))
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))

lemma kruskalDomain_subset : kruskalDomain ⊆ krRegion := fun _ ⟨h1, h2, h3⟩ =>
  ⟨h1, (sin_pos_of_pos_of_lt_pi h2 h3).ne'⟩

lemma kruskalDomain_w {y : Fin 4 → ℝ} (hy : y ∈ kruskalDomain) : -1 < y 1 ^ 2 - y 0 ^ 2 := by
  have := hy.1; linarith

lemma krR_contDiffOn_domain (hM : 0 < M) :
    ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ => kruskalR M (y 1 ^ 2 - y 0 ^ 2)) (kruskalDomain) :=
  (kruskalR_contDiffOn hM).comp
    (by fun_prop : ContDiff ℝ ∞ fun y : Fin 4 → ℝ => y 1 ^ 2 - y 0 ^ 2).contDiffOn
    fun y hy => kruskalDomain_w hy

theorem isCoordMetric_kruskal (hM : 0 < M) : IsCoordMetric (kruskalMetric M) (kruskalDomain) := by
  have hr := krR_contDiffOn_domain hM
  have hr0 : ∀ y ∈ kruskalDomain, kruskalR M (y 1 ^ 2 - y 0 ^ 2) ≠ 0 := fun y hy =>
    (kruskalR_spec hM (kruskalDomain_w hy)).1.ne'
  have hθ : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => y 2) := by fun_prop
  have hF : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ => kruskalF M (kruskalR M (y 1 ^ 2 - y 0 ^ 2)))
      (kruskalDomain) := by
    simp only [kruskalF]
    exact (contDiffOn_const.div hr hr0).mul ((hr.neg.div_const _).exp)
  have hM' := hM.ne'
  refine isCoordMetric_diagonal (kruskalD M) kruskalDomain_open (fun i => ?_) (fun y hy i => ?_)
  · fin_cases i
    · exact hF.neg
    · exact hF
    · exact hr.pow 2
    · exact (hr.pow 2).mul ((Real.contDiff_sin.comp hθ).pow 2).contDiffOn
  · have hs := (kruskalDomain_subset hy).2
    have hE := (krE_pos (M := M) (y 1 ^ 2 - y 0 ^ 2)).ne'
    fin_cases i <;> simp [kruskalD, kruskalF_R, hr0 y hy, hE, hM', hs]

/-- The Kruskal metric has Lorentzian signature on the whole domain `T² − X² < 1`, `0 < θ < π`,
including the horizon `X = ±T`. -/
theorem kruskal_isLorentzian (hM : 0 < M) :
    IsLorentzianCoordMetric (kruskalMetric M) kruskalDomain := by
  refine ⟨isCoordMetric_kruskal hM, fun y hy => ?_⟩
  set r := kruskalR M (y 1 ^ 2 - y 0 ^ 2)
  have hr : 0 < r := (kruskalR_spec hM (kruskalDomain_w hy)).1
  have hs : 0 < sin (y 2) := sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2
  have hF : 0 < kruskalF M r := by unfold kruskalF; positivity
  have hsq : 0 < √(kruskalF M r) := Real.sqrt_pos.mpr hF
  have hmul : √(kruskalF M r) * √(kruskalF M r) = kruskalF M r := Real.mul_self_sqrt hF.le
  refine ⟨diagonal ![√(kruskalF M r), √(kruskalF M r), r, r * sin (y 2)], ?_, ?_⟩
  · rw [det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    exact (mul_pos (mul_pos (mul_pos hsq hsq) hr) (mul_pos hr hs)).ne'.isUnit
  · rw [diagonal_transpose, eta, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [kruskalMetric]
    congr 1
    ext i
    fin_cases i
    · simp [kruskalD, etaDiag, r, hmul]
    · simp [kruskalD, etaDiag, r, hmul]
    · simp [kruskalD, etaDiag, r]; ring
    · simp [kruskalD, etaDiag, r]; ring

/-- **Vacuum.** The Kruskal metric solves the vacuum Einstein equations on `T² − X² < 1`,
`0 < θ < π`. -/
theorem kruskal_isVacuumSolution (hM : 0 < M) :
    IsVacuumSolution 0 (kruskalMetric M) kruskalDomain :=
  ⟨isCoordMetric_kruskal hM, fun x hx μ ν => by
    simp [einsteinTensor, scalarCurvature, ricci_kr hM (kruskalDomain_subset hx)]⟩

/-! ## E: the exterior chart -/

variable (M)

/-- `dS/dr`. -/
private def kruskalS' (r : ℝ) : ℝ :=
  1 / (2 * M) / (2 * √(r / (2 * M) - 1)) * exp (r / (4 * M)) +
    √(r / (2 * M) - 1) * (exp (r / (4 * M)) * (1 / (4 * M)))

variable {M}

private lemma kruskalS_hasDerivAt (hM : 0 < M) {r : ℝ} (hr : 2 * M < r) :
    HasDerivAt (kruskalS M) (kruskalS' M r) r := by
  have hu : r / (2 * M) - 1 ≠ 0 := by
    have : 1 < r / (2 * M) := (one_lt_div (by positivity)).mpr hr
    linarith
  have h1 : HasDerivAt (fun r : ℝ => r / (2 * M) - 1) (1 / (2 * M)) r := by
    simpa using ((hasDerivAt_id r).div_const (2 * M)).sub_const 1
  have h2 : HasDerivAt (fun r : ℝ => r / (4 * M)) (1 / (4 * M)) r := by
    simpa using (hasDerivAt_id r).div_const (4 * M)
  exact (h1.sqrt hu).mul h2.exp

lemma kruskalS_sq (hM : 0 < M) {r : ℝ} (hr : 2 * M < r) :
    kruskalS M r ^ 2 = kruskalH M r := by
  have hu : 0 ≤ r / (2 * M) - 1 := by
    have : 1 < r / (2 * M) := (one_lt_div (by positivity)).mpr hr
    linarith
  simp only [kruskalS, kruskalH, mul_pow, Real.sq_sqrt hu, ← Real.exp_natCast_mul]
  congr 2; push_cast; field_simp; ring

private lemma kruskalS_mul_S' (hM : 0 < M) {r : ℝ} (hr : 2 * M < r) :
    kruskalS M r * kruskalS' M r = r / (8 * M ^ 2) * exp (r / (2 * M)) := by
  have hu : 0 < r / (2 * M) - 1 := by
    have : 1 < r / (2 * M) := (one_lt_div (by positivity)).mpr hr
    linarith
  have hs := Real.sqrt_pos.mpr hu
  have hsq := Real.sq_sqrt hu.le
  have he : exp (r / (4 * M)) * exp (r / (4 * M)) = exp (r / (2 * M)) := by
    rw [← exp_add]; congr 1; field_simp; ring
  simp only [kruskalS, kruskalS']
  rw [← he]
  have hM' := hM.ne'
  generalize √(r / (2 * M) - 1) = q at hs hsq ⊢
  have hr' : r = 2 * M * (q ^ 2 + 1) := by rw [hsq]; field_simp; ring
  subst hr'
  field_simp
  ring

lemma kruskalExt_w (hM : 0 < M) {y : Fin 4 → ℝ} (hr : 2 * M < y 1) :
    kruskalExt M y 1 ^ 2 - kruskalExt M y 0 ^ 2 = kruskalH M (y 1) := by
  have h := kruskalS_sq hM hr
  simp only [kruskalS] at h
  simp only [kruskalExt, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← h, mul_pow, mul_pow, Real.cosh_sq]; ring

lemma kruskalD_ext (hM : 0 < M) {y : Fin 4 → ℝ} (hr : 2 * M < y 1) :
    kruskalD M (kruskalExt M y) =
      ![-kruskalF M (y 1), kruskalF M (y 1), y 1 ^ 2, y 1 ^ 2 * sin (y 2) ^ 2] := by
  have hr0 : 0 < y 1 := by linarith
  have hw := kruskalExt_w hM hr
  have h2 : kruskalExt M y 2 = y 2 := by simp [kruskalExt]
  simp only [kruskalD, hw, kruskalR_kruskalH hM hr0, h2]

/-- **Exterior isometry.** On the Schwarzschild exterior `r > 2M`, `0 < θ < π`, the pullback of
the Kruskal metric by the exterior map is the Schwarzschild metric:
`∑_{a,b} ∂_i Φ^a g^K_{ab}(Φ y) ∂_j Φ^b = g^{Schw}_{ij}(y)`. -/
theorem kruskal_pullback (hM : 0 < M) {y : Fin 4 → ℝ} (hy : y ∈ schU M) (i j : Fin 4) :
    ∑ a, ∑ b, pd i (fun z => kruskalExt M z a) y * kruskalMetric M (kruskalExt M y) a b *
      pd j (fun z => kruskalExt M z b) y = schMetric M y i j := by
  obtain ⟨hr, -, -⟩ := hy
  have hS := kruskalS_hasDerivAt hM hr
  have hlin : HasDerivAt (fun t : ℝ => t / (4 * M)) (1 / (4 * M)) (y 0) := by
    simpa using (hasDerivAt_id (y 0)).div_const (4 * M)
  have hsh : HasDerivAt (fun t => sinh (t / (4 * M)))
      (cosh (y 0 / (4 * M)) * (1 / (4 * M))) (y 0) := hlin.sinh
  have hch : HasDerivAt (fun t => cosh (t / (4 * M)))
      (sinh (y 0 / (4 * M)) * (1 / (4 * M))) (y 0) := hlin.cosh
  have p0 : ∀ k, pd k (fun z => kruskalExt M z 0) y = _ := fun k =>
    pd_coord_mul (n := 4) 1 0 k hS hsh
  have p1 : ∀ k, pd k (fun z => kruskalExt M z 1) y = _ := fun k =>
    pd_coord_mul (n := 4) 1 0 k hS hch
  have p2 : ∀ k, pd k (fun z => kruskalExt M z 2) y = if k = 2 then 1 else 0 := fun k => by
    simpa [kruskalExt] using pd_coord (n := 4) 2 k (hasDerivAt_id (y 2))
  have p3 : ∀ k, pd k (fun z => kruskalExt M z 3) y = if k = 3 then 1 else 0 := fun k => by
    simpa [kruskalExt] using pd_coord (n := 4) 3 k (hasDerivAt_id (y 3))
  have hSS := kruskalS_mul_S' hM hr
  have hS2 := kruskalS_sq hM hr
  have hc := Real.cosh_sq (y 0 / (4 * M))
  have hXY : exp (y 1 / (2 * M)) * exp (-y 1 / (2 * M)) = 1 := by rw [← exp_add]; simp [neg_div]
  have hY : exp (-y 1 / (2 * M)) = (exp (y 1 / (2 * M)))⁻¹ := by rw [neg_div, exp_neg]
  have hM' := hM.ne'
  have hr0 : y 1 ≠ 0 := by linarith
  have hr2 : y 1 - 2 * M ≠ 0 := by linarith
  have hH : 0 < kruskalH M (y 1) := by
    unfold kruskalH
    have : 1 < y 1 / (2 * M) := (one_lt_div (by positivity)).mpr hr
    exact mul_pos (by linarith) (exp_pos _)
  have hSne : kruskalS M (y 1) ≠ 0 := by
    intro h0; rw [h0] at hS2; linarith
  have hS'2 : kruskalS' M (y 1) ^ 2 = (y 1 / (8 * M ^ 2) * exp (y 1 / (2 * M))) ^ 2 /
      kruskalH M (y 1) := by
    rw [← hSS, ← hS2]; field_simp
  simp only [kruskalMetric, kruskalD_ext hM hr, diagonal_apply, Fin.sum_univ_four, p0, p1, p2, p3]
  fin_cases i <;> fin_cases j <;> simp [schMetric, schD, kruskalF]
  · have e1 : ∀ S ch sh k F : ℝ,
        -(S * (ch * k) * F * (S * (ch * k))) + S * (sh * k) * F * (S * (sh * k)) =
          -(S ^ 2 * (ch ^ 2 - sh ^ 2)) * k ^ 2 * F := fun _ _ _ _ _ => by ring
    rw [e1, hc, hS2, hY]
    simp only [kruskalH]
    field_simp
    ring
  · ring
  · ring
  · have e1 : ∀ S ch sh F : ℝ, -(S * sh * F * (S * sh)) + S * ch * F * (S * ch)
        = S ^ 2 * (ch ^ 2 - sh ^ 2) * F := fun _ _ _ _ => by ring
    rw [e1, hc, hS'2, hY]
    simp only [kruskalH]
    have h1 : 1 - 2 * M / y 1 ≠ 0 := by
      rw [one_sub_div hr0]; exact div_ne_zero (by linarith) hr0
    have h2 : y 1 / (2 * M) - 1 ≠ 0 := by
      have : 1 < y 1 / (2 * M) := (one_lt_div (by positivity)).mpr hr
      linarith
    field_simp
    ring

private lemma kruskalExt_zero (y : Fin 4 → ℝ) :
    kruskalExt M y 0 = kruskalS M (y 1) * sinh (y 0 / (4 * M)) := rfl

private lemma kruskalExt_one (y : Fin 4 → ℝ) :
    kruskalExt M y 1 = kruskalS M (y 1) * cosh (y 0 / (4 * M)) := rfl

private lemma kruskalS_pos (hM : 0 < M) {r : ℝ} (hr : 2 * M < r) : 0 < kruskalS M r := by
  have : 1 < r / (2 * M) := (one_lt_div (by positivity)).mpr hr
  exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (exp_pos _)

lemma kruskalH_two_M (hM : 0 < M) : kruskalH M (2 * M) = 0 := by
  simp [kruskalH, div_self (by positivity : 2 * M ≠ 0)]

/-- The exterior map is a bijection from the Schwarzschild exterior `r > 2M`, `0 < θ < π` onto the
right wedge `|T| < X` of the Kruskal domain. -/
theorem kruskalExt_bijOn (hM : 0 < M) : BijOn (kruskalExt M) (schU M) kruskalRight := by
  refine ⟨fun y hy => ?_, fun y hy y' hy' hyy => ?_, fun z hz => ?_⟩
  · obtain ⟨hr, h2, h3⟩ := hy
    have hS := kruskalS_pos hM hr
    refine ⟨?_, by simpa [kruskalExt] using h2, by simpa [kruskalExt] using h3⟩
    rw [kruskalExt_zero, kruskalExt_one, abs_mul, abs_of_pos hS]
    refine mul_lt_mul_of_pos_left ?_ hS
    have hc := Real.cosh_sq (y 0 / (4 * M))
    have hcp := Real.cosh_pos (y 0 / (4 * M))
    have : |sinh (y 0 / (4 * M))| ^ 2 < cosh (y 0 / (4 * M)) ^ 2 := by rw [sq_abs]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hcp.le this
  · have hr := hy.1
    have hr' := hy'.1
    have hw : kruskalH M (y 1) = kruskalH M (y' 1) := by
      rw [← kruskalExt_w hM hr, ← kruskalExt_w hM hr', hyy]
    have h1 : y 1 = y' 1 := by
      rw [← kruskalR_kruskalH hM (by linarith : 0 < y 1), hw, kruskalR_kruskalH hM (by linarith)]
    have h0 : y 0 = y' 0 := by
      have e := congrFun hyy 0
      rw [kruskalExt_zero, kruskalExt_zero, h1] at e
      have := Real.sinh_injective (mul_left_cancel₀ (kruskalS_pos hM hr').ne' e)
      field_simp at this; linarith
    have h2 : y 2 = y' 2 := by simpa [kruskalExt] using congrFun hyy 2
    have h3 : y 3 = y' 3 := by simpa [kruskalExt] using congrFun hyy 3
    funext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · obtain ⟨hT, h2, h3⟩ := hz
    have hX : 0 < z 1 := lt_of_le_of_lt (abs_nonneg _) hT
    have hwpos : 0 < z 1 ^ 2 - z 0 ^ 2 := by
      have : z 0 ^ 2 < z 1 ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hT (abs_nonneg _) two_ne_zero
      linarith
    obtain ⟨hRpos, hRH⟩ := kruskalR_spec hM (by linarith : -1 < z 1 ^ 2 - z 0 ^ 2)
    set r := kruskalR M (z 1 ^ 2 - z 0 ^ 2)
    have hr : 2 * M < r := by
      by_contra hcon
      have := (kruskalH_strictMonoOn hM).monotoneOn hRpos.le (by positivity : (0:ℝ) ≤ 2 * M)
        (not_lt.mp hcon)
      rw [hRH, kruskalH_two_M hM] at this; linarith
    have hSw : kruskalS M r = √(z 1 ^ 2 - z 0 ^ 2) := by
      rw [← hRH, ← kruskalS_sq hM hr, Real.sqrt_sq (kruskalS_pos hM hr).le]
    have hsw := Real.sqrt_pos.mpr hwpos
    refine ⟨![4 * M * arsinh (z 0 / √(z 1 ^ 2 - z 0 ^ 2)), r, z 2, z 3],
      ⟨by simpa using hr, by simpa using h2, by simpa using h3⟩, ?_⟩
    have harg : 4 * M * arsinh (z 0 / √(z 1 ^ 2 - z 0 ^ 2)) / (4 * M) =
        arsinh (z 0 / √(z 1 ^ 2 - z 0 ^ 2)) := by field_simp
    funext i; fin_cases i
    · show kruskalExt M _ 0 = z 0
      rw [kruskalExt_zero]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, harg, Real.sinh_arsinh, hSw]
      field_simp
    · show kruskalExt M _ 1 = z 1
      rw [kruskalExt_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, harg, Real.cosh_arsinh, hSw]
      rw [← Real.sqrt_mul hwpos.le, div_pow, Real.sq_sqrt hwpos.le]
      have : (z 1 ^ 2 - z 0 ^ 2) * (1 + z 0 ^ 2 / (z 1 ^ 2 - z 0 ^ 2)) = z 1 ^ 2 := by
        field_simp; ring
      rw [this, Real.sqrt_sq hX.le]
    · simp [kruskalExt]
    · simp [kruskalExt]

/-! ## F: Kretschmann scalar -/

lemma kretschmann_diagonal {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    {d : Fin n → ℝ} (hgx : g x = diagonal d) (hd : ∀ i, d i ≠ 0) :
    kretschmann g x = ∑ ρ, ∑ σ, ∑ μ, ∑ ν,
      d ρ * (d σ)⁻¹ * (d μ)⁻¹ * (d ν)⁻¹ * riemann g ρ σ μ ν x ^ 2 := by
  simp only [kretschmann, riemannLower, hgx, inv_diagonal_of_ne hd, diagonal_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, mul_ite]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (M)

/-- Riemann components `R^ρ_{σμν}` with `μ < ν` in Kruskal coordinates. -/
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

/-- All Riemann components in Kruskal coordinates. -/
def krRiem (ρ σ μ ν : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  if μ < ν then krRiemBase M ρ σ μ ν y else -krRiemBase M ρ σ ν μ y

variable {M}

set_option maxHeartbeats 4000000 in
theorem riemann_kr (hM : 0 < M) {x : Fin 4 → ℝ} (hx : x ∈ krRegion) (ρ σ μ ν : Fin 4) :
    riemann (kruskalMetric M) ρ σ μ ν x = krRiem M ρ σ μ ν x := by
  have hx' := hx
  obtain ⟨h1, h3⟩ := hx'
  have hw : -1 < x 1 ^ 2 - x 0 ^ 2 := by linarith
  have hR := (kruskalR_spec hM hw).1
  have hR' := hR.ne'
  have hE := (krE_pos (M := M) (x 1 ^ 2 - x 0 ^ 2)).ne'
  have hM' := hM.ne'
  have hrel := krR_rel hM hw
  have hc : cos (x 2) ^ 2 = 1 - sin (x 2) ^ 2 := cos_sq' _
  fin_cases ρ <;> fin_cases σ <;> fin_cases μ <;> fin_cases ν <;>
    simp [riemann, Fin.sum_univ_four, pd_christoffel_kr hM hx, christoffel_kr hM hx,
      krΓ, krDΓ, linD, linSD, wD, krA, krB, krC, krdA, krdB, krdC, krRiem, krRiemBase] <;>
    field_simp <;> (try rw [hrel]) <;> (try simp only [hc]) <;> ring

/-- **Kretschmann scalar.** At every point of the Kruskal domain (horizon included),
`R_{ρσμν} R^{ρσμν} = 48 M² / r⁶` with `r = r(X² − T²) > 0`. -/
theorem kretschmann_kruskal (hM : 0 < M) {x : Fin 4 → ℝ} (hx : x ∈ kruskalDomain) :
    kretschmann (kruskalMetric M) x = 48 * M ^ 2 / kruskalR M (x 1 ^ 2 - x 0 ^ 2) ^ 6 := by
  have hreg := kruskalDomain_subset hx
  have hw := kruskalDomain_w hx
  have hR' := (kruskalR_spec hM hw).1.ne'
  have hE := (krE_pos (M := M) (x 1 ^ 2 - x 0 ^ 2)).ne'
  have hM' := hM.ne'
  have hs := hreg.2
  have hd : ∀ i, kruskalD M x i ≠ 0 := by
    intro i; fin_cases i <;> simp [kruskalD, kruskalF_R, hR', hE, hM', hs]
  rw [kretschmann_diagonal (g := kruskalMetric M) rfl hd]
  simp only [riemann_kr hM hreg]
  simp [Fin.sum_univ_four, krRiem, krRiemBase, kruskalD, kruskalF_R]
  field_simp
  ring

/-- `r → 0⁺` as `w = X² − T² → −1⁺`, i.e. as `UV = T² − X² → 1⁻`. -/
lemma kruskalR_tendsto_zero (hM : 0 < M) :
    Tendsto (kruskalR M) (𝓝[>] (-1)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact ha.trans (kruskalR_spec hM hw).1
    · filter_upwards [Ioo_mem_nhdsGT (neg_one_lt_kruskalH hM ha)] with w hw
      have h : kruskalR M w < kruskalR M (kruskalH M a) :=
        kruskalR_strictMonoOn hM hw.1 (show kruskalH M a ∈ Ioi (-1) from
          neg_one_lt_kruskalH hM ha) hw.2
      rwa [kruskalR_kruskalH hM ha] at h
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (kruskalR_spec hM hw).1

/-- **Curvature singularity.** The Kretschmann scalar diverges on approach, inside the Kruskal
domain, to any point of the hyperbola `T² − X² = 1` (`UV = 1`, `r = 0`). -/
theorem kretschmann_kruskal_tendsto_atTop (hM : 0 < M) {y₀ : Fin 4 → ℝ}
    (hy₀ : y₀ 0 ^ 2 - y₀ 1 ^ 2 = 1) :
    Tendsto (kretschmann (kruskalMetric M)) (𝓝[kruskalDomain] y₀) atTop := by
  have hw : Tendsto (fun y : Fin 4 → ℝ => y 1 ^ 2 - y 0 ^ 2) (𝓝[kruskalDomain] y₀)
      (𝓝[>] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun y : Fin 4 → ℝ => y 1 ^ 2 - y 0 ^ 2) := by fun_prop
      have := (hc.tendsto y₀).mono_left (nhdsWithin_le_nhds (s := kruskalDomain))
      convert this using 2; linarith
    · filter_upwards [self_mem_nhdsWithin] with y hy using kruskalDomain_w hy
  have hpow : Tendsto (fun r : ℝ => r ^ 6) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := ((continuous_pow 6).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with r hr using pow_pos (mem_Ioi.mp hr) 6
  have hK : Tendsto (fun r : ℝ => 48 * M ^ 2 / r ^ 6) (𝓝[>] 0) atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp hpow).const_mul_atTop (by positivity : 0 < 48 * M ^ 2)
    simpa [div_eq_mul_inv] using this
  refine (hK.comp ((kruskalR_tendsto_zero hM).comp hw)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (kretschmann_kruskal hM hy).symm

/-! ## G: null coordinates `U = T − X`, `V = T + X` -/

/-- **Null form of the areal relation.** On the Kruskal domain, with `U = T − X` and `V = T + X`,
`UV = (1 − r/2M) e^{r/2M}` where `r = r(X² − T²)`. -/
theorem kruskal_UV (hM : 0 < M) {y : Fin 4 → ℝ} (hy : y 0 ^ 2 - y 1 ^ 2 < 1) :
    (y 0 - y 1) * (y 0 + y 1) =
      (1 - kruskalR M (y 1 ^ 2 - y 0 ^ 2) / (2 * M)) *
        exp (kruskalR M (y 1 ^ 2 - y 0 ^ 2) / (2 * M)) := by
  have h := (kruskalR_spec hM (by linarith : -1 < y 1 ^ 2 - y 0 ^ 2)).2
  simp only [kruskalH] at h
  linear_combination h

/-- **Exterior map in null coordinates.** `U = T − X = −S(r) e^{−t/4M}` and
`V = T + X = S(r) e^{t/4M}`, with `S(r) = √(r/2M − 1) e^{r/4M}`. -/
theorem kruskalExt_null (y : Fin 4 → ℝ) :
    kruskalExt M y 0 - kruskalExt M y 1 = -(kruskalS M (y 1) * exp (-(y 0 / (4 * M)))) ∧
      kruskalExt M y 0 + kruskalExt M y 1 = kruskalS M (y 1) * exp (y 0 / (4 * M)) := by
  rw [kruskalExt_zero, kruskalExt_one, ← mul_sub, ← mul_add, Real.sinh_sub_cosh,
    Real.sinh_add_cosh]
  exact ⟨by ring, rfl⟩

end Coelestis.GeneralRelativity
