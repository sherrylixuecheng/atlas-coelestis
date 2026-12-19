import GRLab.SSRicci
import Lightlike.GR.Schwarzschild

/-!
# GR-21 · The Reissner–Nordström metric solves the Einstein–Maxwell equations

The spherically symmetric electrovac solution of mass `M` and electric charge `Q` is the
Reissner–Nordström metric. In Schwarzschild coordinates `(t, r, θ, φ)`

  `ds² = −f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`,  `f(r) = 1 − 2M/r + Q²/r²`,

together with the radial Coulomb field, the electromagnetic field tensor `F = dA` of the potential
`A = −(Q/r) dt`, whose only nonzero components are `F_{rt} = −F_{tr} = Q/r²`.

**Units and conventions.** Geometrized units `G = c = 1`, signature `(−, +, +, +)`, Gaussian
(unrationalized) electromagnetic units, so that the Coulomb potential of the charge is `Q/r` and the
Maxwell stress–energy tensor is

  `T_{μν} = (1/4π) (F_{μα} F_ν{}^α − ¼ g_{μν} F_{αβ} F^{αβ})`  (`emStressEnergy`).

The Einstein equations are `G_{μν} = 8π T_{μν}`. With this normalization the lapse is
`1 − 2M/r + Q²/r²` (a rationalized-units charge `q` would give `Q² = q²/4π`).

**Setting.** One coordinate chart: the open region `r > 0`, `f(r) ≠ 0`, `0 < θ < π` of `ℝ⁴`
(`rnRegion`), which includes the exterior, inter-horizon region and inner region where they exist.
The coordinate vector `∂t` is timelike where `f > 0` and spacelike where `f < 0`.
The metric is GRLab's `ssMetric f` (the diagonal spherical form)
with `f = rnLapse M Q`. Curvature is computed from the generic coordinate formulas of
`GRLab.Curvature` — `Γ^a_{bc} = ½ g^{ad}(∂_b g_{dc} + ∂_c g_{db} − ∂_d g_{bc})`,
`R^a_{bcd} = ∂_c Γ^a_{db} − ∂_d Γ^a_{cb} + Γ^a_{ce} Γ^e_{db} − Γ^a_{de} Γ^e_{cb}`,
`R_{bd} = R^a_{bad}`, `R = g^{bd} R_{bd}`, `G_{bd} = R_{bd} − ½ R g_{bd}` — with GRLab's coordinate
partial derivative `pderiv` (the derivative along a coordinate line). No component table is
trusted: the Christoffel symbols and Ricci tensor are GRLab's theorems `christoffel_ss` and
`ricci_ss`, proved from these definitions for an arbitrary lapse.

The electromagnetic side is also defined generically for any chart metric `g` and any potential
`A` or field `F`: `F_{μν} = ∂_μ A_ν − ∂_ν A_μ` (`emFieldStrength`), `F^{μν} = g^{μα} g^{νβ} F_{αβ}`
(`raiseBoth`), the covariant divergence
`∇_μ F^{μν} = ∂_μ F^{μν} + Γ^μ_{μκ} F^{κν} + Γ^ν_{μκ} F^{μκ}` (`maxwellDivergence`) and the cyclic
sum `∂_κ F_{μν} + ∂_μ F_{νκ} + ∂_ν F_{κμ}` (`cyclicDerivative`, the components of `dF`).

**Results.**
* `rn_fieldStrength` (GR-21.1): for `r ≠ 0`, `F = dA` of `A = −(Q/r) dt` is the radial Coulomb
  field, `F_{rt} = Q/r²`, `F_{tr} = −Q/r²`, all other components zero.
* `rn_bianchi` (GR-21.2): `dF = 0` (homogeneous Maxwell equations) wherever `r ≠ 0`.
* `rn_maxwell` (GR-21.3): source-free Maxwell equations `∇_μ F^{μν} = 0` on `rnRegion`.
* `rn_einstein` (GR-21.4): Einstein's equations `G_{μν} = 8π T_{μν}` with the Maxwell
  stress–energy tensor, all sixteen components, on `rnRegion`.
* `rnMetric_nondegenerate` (GR-21.5): on `rnRegion` the metric is symmetric with determinant
  `−r⁴ sin²θ ≠ 0`.
* `rnMetric_zero_charge` (GR-21.6): for `Q = 0` the metric is exactly Lightlike's Schwarzschild
  metric `Lightlike.schMetric M` used by GR-07.

**Proof sketch.** GRLab's `ricci_ss` gives `R_tt = f(f″/2 + f′/r)`, `R_rr = −(f″/2 + f′/r)/f`,
`R_θθ = 1 − f − r f′`, `R_φφ = sin²θ R_θθ`; with the inverse metric one gets `R` and `G`. For the
Reissner–Nordström lapse these are explicit rational functions of `r`, and so is the Maxwell
tensor; each component is a field identity. Maxwell: `F^{tr} = Q/r²` on the region, and
`∂_r F^{rt} + (2/r) F^{rt} = 0`.

**Not covered.** Uniqueness (the charged Birkhoff theorem), horizons and their global structure,
the maximal extension, the signature of the metric, smoothness across `r = r_±` or the axis, and a
manifold-level (chart-independent) statement. The charge is purely electric (no magnetic monopole).

Catalogue id: GR-21.
-/

open GRLab Matrix Real

noncomputable section

namespace Coelestis.GeneralRelativity

/-- The Reissner–Nordström lapse `f(r) = 1 − 2M/r + Q²/r²`. -/
def rnLapse (M Q r : ℝ) : ℝ := 1 - 2 * M / r + Q ^ 2 / r ^ 2

/-- The Reissner–Nordström metric `diag(−f, f⁻¹, r², r² sin²θ)` in coordinates
`(t, r, θ, φ) = (y 0, y 1, y 2, y 3)`. -/
def rnMetric (M Q : ℝ) : MetricFn 4 := ssMetric (rnLapse M Q)

/-- The chart region `r > 0`, `f(r) ≠ 0`, `0 < θ < π`. -/
def rnRegion (M Q : ℝ) : Set (Fin 4 → ℝ) :=
  {y | 0 < y 1 ∧ rnLapse M Q (y 1) ≠ 0 ∧ 0 < y 2 ∧ y 2 < π}

/-- The Coulomb potential one-form `A = −(Q/r) dt`, components `A_μ`. -/
def rnPotential (Q : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ := ![-(Q / y 1), 0, 0, 0]

/-- The field tensor of a potential: `F_{μν} = ∂_μ A_ν − ∂_ν A_μ`. -/
def emFieldStrength {n : ℕ} (A : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  pderiv μ (fun z => A z ν) y - pderiv ν (fun z => A z μ) y

/-- Both indices raised: `F^{μν} = g^{μα} g^{νβ} F_{αβ}`. -/
def raiseBoth {n : ℕ} (g : MetricFn n) (F : (Fin n → ℝ) → Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (μ ν : Fin n) : ℝ :=
  ∑ α, ∑ β, (g y)⁻¹ μ α * (g y)⁻¹ ν β * F y α β

/-- Covariant divergence `∇_μ F^{μν} = ∂_μ F^{μν} + Γ^μ_{μκ} F^{κν} + Γ^ν_{μκ} F^{μκ}`. -/
def maxwellDivergence {n : ℕ} (g : MetricFn n) (F : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (y : Fin n → ℝ) (ν : Fin n) : ℝ :=
  ∑ μ, pderiv μ (fun z => raiseBoth g F z μ ν) y +
    ∑ μ, ∑ κ, christoffel g y μ μ κ * raiseBoth g F y κ ν +
    ∑ μ, ∑ κ, christoffel g y ν μ κ * raiseBoth g F y μ κ

/-- Components of `dF`: `∂_κ F_{μν} + ∂_μ F_{νκ} + ∂_ν F_{κμ}`. -/
def cyclicDerivative {n : ℕ} (F : (Fin n → ℝ) → Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (κ μ ν : Fin n) : ℝ :=
  pderiv κ (fun z => F z μ ν) y + pderiv μ (fun z => F z ν κ) y + pderiv ν (fun z => F z κ μ) y

/-- Maxwell stress–energy tensor in Gaussian geometrized units,
`T_{μν} = (1/4π)(F_{μα} g^{αβ} F_{νβ} − ¼ g_{μν} F_{αβ} F^{αβ})`. -/
def emStressEnergy {n : ℕ} (g : MetricFn n) (F : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (y : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  (1 / (4 * π)) * (∑ α, ∑ β, F y μ α * (g y)⁻¹ α β * F y ν β -
    (1 / 4) * g y μ ν * ∑ α, ∑ β, F y α β * raiseBoth g F y α β)

/-! ## Calculus of the lapse -/

/-- `f′(r) = 2M/r² − 2Q²/r³`. -/
def rnLapseD (M Q r : ℝ) : ℝ := 2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3

/-- `f″(r) = −4M/r³ + 6Q²/r⁴`. -/
private def rnLapseDD (M Q r : ℝ) : ℝ := -(4 * M / r ^ 3) + 6 * Q ^ 2 / r ^ 4

lemma rnLapse_eq (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    rnLapse M Q r = (r ^ 2 - 2 * M * r + Q ^ 2) / r ^ 2 := by
  unfold rnLapse; field_simp

lemma hasDerivAt_rnLapse (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (rnLapse M Q) (rnLapseD M Q r) r := by
  have h := ((hasDerivAt_const r (1 : ℝ)).sub
    ((hasDerivAt_const r (2 * M)).div (hasDerivAt_id' r) hr)).add
    ((hasDerivAt_const r (Q ^ 2)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr))
  convert h using 1
  · funext s; simp only [rnLapse, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  · simp only [rnLapseD]; field_simp; ring

lemma hasDerivAt_rnLapseD (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (rnLapseD M Q) (rnLapseDD M Q r) r := by
  have h := ((hasDerivAt_const r (2 * M)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)).sub
    ((hasDerivAt_const r (2 * Q ^ 2)).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr))
  convert h using 1
  · funext s; simp only [rnLapseD, Pi.sub_apply, Pi.div_apply]
  · simp only [rnLapseDD]; field_simp; ring

/-! ## Region plumbing -/

lemma rnRegion_facts {M Q : ℝ} {y : Fin 4 → ℝ} (hy : y ∈ rnRegion M Q) :
    y 1 ≠ 0 ∧ rnLapse M Q (y 1) ≠ 0 ∧ sin (y 2) ≠ 0 :=
  ⟨hy.1.ne', hy.2.1, (sin_pos_of_pos_of_lt_pi hy.2.2.1 hy.2.2.2).ne'⟩

private lemma rnRegion_ssGood {M Q : ℝ} {y : Fin 4 → ℝ} (hy : y ∈ rnRegion M Q) :
    y ∈ ssGood (rnLapse M Q) (rnLapseD M Q) := by
  obtain ⟨h1, h2, h3⟩ := rnRegion_facts hy
  exact ⟨h1, h2, h3, hasDerivAt_rnLapse M Q h1⟩

private lemma rn_eventually (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) (hf : rnLapse M Q r ≠ 0) :
    (∀ᶠ s in nhds r, HasDerivAt (rnLapse M Q) (rnLapseD M Q s) s) ∧
    (∀ᶠ s in nhds r, rnLapse M Q s ≠ 0) ∧ (∀ᶠ s in nhds r, s ≠ 0) := by
  have hR : ∀ᶠ s in nhds r, s ≠ 0 := eventually_ne_nhds hr
  exact ⟨hR.mono fun s hs => hasDerivAt_rnLapse M Q hs,
    (hasDerivAt_rnLapse M Q hr).continuousAt.eventually_ne hf, hR⟩

/-! ## The Coulomb field -/

/-- `F^{μν}` of the Coulomb field as a function of `r`: `F^{tr} = Q/r²`, `F^{rt} = −Q/r²`. -/
def rnUp (Q r : ℝ) (μ ν : Fin 4) : ℝ :=
  if μ = 0 ∧ ν = 1 then Q / r ^ 2 else if μ = 1 ∧ ν = 0 then -(Q / r ^ 2) else 0

/-- `∂_r F^{μν}`. -/
private def rnUpD (Q r : ℝ) (μ ν : Fin 4) : ℝ :=
  if μ = 0 ∧ ν = 1 then -(2 * Q / r ^ 3) else if μ = 1 ∧ ν = 0 then 2 * Q / r ^ 3 else 0

private lemma hasDerivAt_Q_div_sq (Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => Q / s ^ 2) (-(2 * Q / r ^ 3)) r := by
  convert (hasDerivAt_const r Q).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr) using 1
  field_simp; ring

lemma hasDerivAt_rnUp (Q : ℝ) {r : ℝ} (hr : r ≠ 0) (μ ν : Fin 4) :
    HasDerivAt (fun s => rnUp Q s μ ν) (rnUpD Q r μ ν) r := by
  have h := hasDerivAt_Q_div_sq Q hr
  fin_cases μ <;> fin_cases ν <;> simp [rnUp, rnUpD, hasDerivAt_const] <;>
    first | exact h | exact h.fun_neg.congr_deriv (neg_neg _)

/-- A function of `r` alone has `∂_b = δ_{b r} · d/dr`. -/
private lemma pderiv_fun_r {φ : ℝ → ℝ} {φ' : ℝ} {y : Fin 4 → ℝ} (hφ : HasDerivAt φ φ' (y 1))
    (b : Fin 4) : pderiv b (fun z => φ (z 1)) y = if b = 1 then φ' else 0 := by
  by_cases hb : b = 1
  · subst hb
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    exact pderiv_eq_of_hasDerivAt' (fun t => by rw [coordLine_same]) hφ
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hb)]
    exact pderiv_of_ne (Ne.symm hb) φ y

/-- **Coulomb field.** `F = dA` for `A = −(Q/r) dt` has `F_{rt} = Q/r²`, `F_{tr} = −Q/r²`, and no
other nonzero component. -/
theorem rn_fieldStrength (Q : ℝ) {y : Fin 4 → ℝ} (hr : y 1 ≠ 0) (μ ν : Fin 4) :
    emFieldStrength (rnPotential Q) y μ ν =
      if μ = 1 ∧ ν = 0 then Q / y 1 ^ 2 else if μ = 0 ∧ ν = 1 then -(Q / y 1 ^ 2) else 0 := by
  have hA : HasDerivAt (fun s : ℝ => -(Q / s)) (Q / y 1 ^ 2) (y 1) := by
    convert ((hasDerivAt_const (y 1) Q).div (hasDerivAt_id' (y 1)) hr).neg using 1
    field_simp; ring
  have h0 : ∀ b, pderiv b (fun z => rnPotential Q z 0) y = if b = 1 then Q / y 1 ^ 2 else 0 :=
    fun b => pderiv_fun_r hA b
  have hz : ∀ b (c : Fin 4), c ≠ 0 → pderiv b (fun z => rnPotential Q z c) y = 0 := by
    intro b c hc
    have : (fun z => rnPotential Q z c) = fun _ => (0 : ℝ) := by
      funext z; fin_cases c <;> simp_all [rnPotential]
    rw [this, pderiv_const]
  unfold emFieldStrength
  fin_cases μ <;> fin_cases ν <;> simp [h0, hz]

/-- Analytic form of the field tensor near any point with `r ≠ 0`. -/
lemma rn_fieldStrength_fun (Q : ℝ) (μ ν : Fin 4) {z : Fin 4 → ℝ} (hr : z 1 ≠ 0) :
    emFieldStrength (rnPotential Q) z μ ν = -rnUp Q (z 1) μ ν := by
  rw [rn_fieldStrength Q hr]
  fin_cases μ <;> fin_cases ν <;> simp [rnUp]

/-- **Homogeneous Maxwell equations** `dF = 0` for the Coulomb field, wherever `r ≠ 0`. -/
theorem rn_bianchi (Q : ℝ) {y : Fin 4 → ℝ} (hr : y 1 ≠ 0) (κ μ ν : Fin 4) :
    cyclicDerivative (emFieldStrength (rnPotential Q)) y κ μ ν = 0 := by
  have hev : ∀ b, ∀ᶠ t in nhds (y b), coordLine y b t 1 ≠ 0 := by
    intro b
    by_cases hb : b = 1
    · subst hb
      exact (eventually_ne_nhds hr).mono fun t ht => by rwa [coordLine_same]
    · exact Filter.Eventually.of_forall fun t => by rwa [coordLine_of_ne (Ne.symm hb)]
  have hP : ∀ b c d, pderiv b (fun z => emFieldStrength (rnPotential Q) z c d) y =
      if b = 1 then -rnUpD Q (y 1) c d else 0 := by
    intro b c d
    rw [pderiv_congr (G := fun z => -rnUp Q (z 1) c d)
      ((hev b).mono fun t ht => rn_fieldStrength_fun Q c d ht)]
    exact pderiv_fun_r (hasDerivAt_rnUp Q hr c d).neg b
  unfold cyclicDerivative
  rw [hP, hP, hP]
  fin_cases κ <;> fin_cases μ <;> fin_cases ν <;> simp [rnUpD]

/-! ## Maxwell's equations on the Reissner–Nordström background -/

lemma rn_raise {M Q : ℝ} {z : Fin 4 → ℝ} (hr : z 1 ≠ 0) (hf : rnLapse M Q (z 1) ≠ 0)
    (hs : sin (z 2) ≠ 0) (μ ν : Fin 4) :
    raiseBoth (rnMetric M Q) (emFieldStrength (rnPotential Q)) z μ ν = rnUp Q (z 1) μ ν := by
  unfold raiseBoth rnMetric
  rw [ssMetric_inv hf hr hs]
  simp only [Fin.sum_univ_four, rn_fieldStrength Q hr, Matrix.diagonal_apply]
  fin_cases μ <;> fin_cases ν <;> simp [rnUp] <;> field_simp

/-- **Source-free Maxwell equations** `∇_μ F^{μν} = 0` on the Reissner–Nordström background. -/
theorem rn_maxwell (M Q : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ rnRegion M Q) (ν : Fin 4) :
    maxwellDivergence (rnMetric M Q) (emFieldStrength (rnPotential Q)) y ν = 0 := by
  obtain ⟨hr, hf, hs⟩ := rnRegion_facts hy
  have hx := rnRegion_ssGood hy
  have hΓ : ∀ a b c, christoffel (rnMetric M Q) y a b c =
      ssGamma (rnLapse M Q) (rnLapseD M Q) y a b c :=
    christoffel_ss (hasDerivAt_rnLapse M Q hr) hf hr hs
  have hU : ∀ μ ν, raiseBoth (rnMetric M Q) (emFieldStrength (rnPotential Q)) y μ ν =
      rnUp Q (y 1) μ ν := rn_raise hr hf hs
  obtain ⟨hD, hF, hR⟩ := rn_eventually M Q hr hf
  have hP : ∀ b μ ν, pderiv b
      (fun z => raiseBoth (rnMetric M Q) (emFieldStrength (rnPotential Q)) z μ ν) y =
      if b = 1 then rnUpD Q (y 1) μ ν else 0 := by
    intro b μ ν
    have hev : ∀ᶠ t in nhds (y b), coordLine y b t ∈ ssGood (rnLapse M Q) (rnLapseD M Q) := by
      fin_cases b
      · exact eventually_ssGood_const 0 (by decide) (by decide) hx
      · exact eventually_ssGood_radial hD hF hR hs
      · exact eventually_ssGood_polar hx
      · exact eventually_ssGood_const 3 (by decide) (by decide) hx
    rw [pderiv_congr (G := fun z => rnUp Q (z 1) μ ν)
      (hev.mono fun t ht => rn_raise ht.1 ht.2.1 ht.2.2.1 μ ν)]
    exact pderiv_fun_r (hasDerivAt_rnUp Q hr μ ν) b
  simp only [maxwellDivergence, Fin.sum_univ_four, hP, hΓ, hU]
  fin_cases ν <;> simp [ssGamma, rnUp, rnUpD]
  field_simp
  ring

/-! ## Einstein's equations -/

/-- **Einstein–Maxwell equations** `G_{μν} = 8π T_{μν}` for the Reissner–Nordström metric and the
Coulomb field. -/
theorem rn_einstein (M Q : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ rnRegion M Q) (μ ν : Fin 4) :
    einstein (rnMetric M Q) y μ ν =
      8 * π * emStressEnergy (rnMetric M Q) (emFieldStrength (rnPotential Q)) y μ ν := by
  obtain ⟨hr, hf, hs⟩ := rnRegion_facts hy
  obtain ⟨hD, hF, hR⟩ := rn_eventually M Q hr hf
  have hRic : ∀ b d, ricci (rnMetric M Q) y b d =
      ssRicci (rnLapse M Q) (rnLapseD M Q) (rnLapseDD M Q) y b d :=
    ricci_ss hD hF hR (hasDerivAt_rnLapseD M Q hr) hs
  have hU : ∀ μ ν, raiseBoth (rnMetric M Q) (emFieldStrength (rnPotential Q)) y μ ν =
      rnUp Q (y 1) μ ν := rn_raise hr hf hs
  have hinv : (rnMetric M Q y)⁻¹ = Matrix.diagonal
      ![-(rnLapse M Q (y 1))⁻¹, rnLapse M Q (y 1), ((y 1) ^ 2)⁻¹,
        ((y 1) ^ 2 * sin (y 2) ^ 2)⁻¹] := ssMetric_inv hf hr hs
  have hN : y 1 ^ 2 - 2 * M * y 1 + Q ^ 2 ≠ 0 := by
    rw [rnLapse_eq M Q hr] at hf; exact (div_ne_zero_iff.mp hf).1
  obtain ⟨D, hDdef⟩ : ∃ D, D = y 1 ^ 2 - 2 * M * y 1 + Q ^ 2 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := hDdef ▸ hN
  have hfD : rnLapse M Q (y 1) = D / y 1 ^ 2 := by rw [rnLapse_eq M Q hr, hDdef]
  have hpi : π ≠ 0 := pi_ne_zero
  unfold einstein emStressEnergy scalarCurvature
  simp only [hRic, hU, hinv, rn_fieldStrength Q hr, Fin.sum_univ_four, Matrix.diagonal_apply]
  simp only [rnMetric, ssMetric_apply]
  fin_cases μ <;> fin_cases ν <;>
    simp [ssRicci, rnUp, rnLapseD, rnLapseDD, hfD] <;>
    field_simp <;> subst hDdef <;> ring

/-! ## The metric -/

/-- On the chart region the metric is symmetric and nondegenerate, `det g = −r⁴ sin²θ ≠ 0`. -/
theorem rnMetric_nondegenerate (M Q : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ rnRegion M Q) :
    IsSymmetricMetric (rnMetric M Q) ∧ (rnMetric M Q y).det = -(y 1 ^ 4 * sin (y 2) ^ 2) ∧
      (rnMetric M Q y).det ≠ 0 := by
  obtain ⟨hr, hf, hs⟩ := rnRegion_facts hy
  exact ⟨ssMetric_isSymm _, ssMetric_det hf, (ssMetric_isUnit_det hf hr hs).ne_zero⟩

/-- **Zero charge.** For `Q = 0` the Reissner–Nordström metric is the Schwarzschild metric of
GR-07 (`Lightlike.schMetric`). -/
theorem rnMetric_zero_charge (M : ℝ) : rnMetric M 0 = Lightlike.schMetric M := by
  funext y
  simp [rnMetric, ssMetric, Lightlike.schMetric, Lightlike.schD, rnLapse]

end Coelestis.GeneralRelativity
