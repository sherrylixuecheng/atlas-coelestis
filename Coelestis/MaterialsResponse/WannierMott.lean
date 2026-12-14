import PhyslibAlpha.QuantumMechanics.Hydrogen.Eigenfunctions
import PhyslibAlpha.QuantumMechanics.Hydrogen.RadialCompleteness

/-!
# MR-10 · Wannier–Mott exciton: hydrogenic binding energies (proofs)

**Theory (Wannier 1937; Mott 1938).** In a semiconductor or insulator with a large dielectric
constant, an electron in the conduction band and a hole in the valence band bind into an exciton
whose radius spans many lattice constants. In the effective-mass model the relative motion of the
pair is a hydrogen atom in which the mass is the reduced mass `μ = mₑ* m_h* / (mₑ* + m_h*)` and the
Coulomb attraction is screened by the static dielectric constant `ε`:

  `H = p²/(2μ) - e²/(ε r)`.

Scaling the hydrogen spectrum (`m → μ`, `e² → e²/ε`) gives the exciton series

  `E_n = -μ e⁴ / (2 ℏ² ε² n²) = -(μ/mₑ) (1/ε²) Ry / n²`,  `Ry = mₑ e⁴ / (2 ℏ²)`,

and the exciton Bohr radius `a_X = ε ℏ² / (μ e²) = ε (mₑ/μ) a₀`, `a₀ = ℏ²/(mₑ e²)`. The model is
self-consistent only when `a_X` is much larger than the lattice constant, which the ratio
`a_X / a₀ = ε mₑ / μ` makes plausible for `ε ≫ 1`, `μ ≪ mₑ`.

**Setting.** Gaussian units: the Coulomb energy of charges `e` and `-e` in a medium of dielectric
constant `ε` is `-e²/(ε r)` (in SI units read `e²` as `e²/(4π ε₀)`). `ℏ` is physlib's
`Constants.ℏ`. The relative-motion problem is a physlib three-dimensional
`QuantumMechanics.HydrogenAtom 3` with mass `μ` and coupling `k = e²/ε` (`exciton`); the
bound states are physlib's explicit hydrogen states `PhyslibAlpha.Hydrogen.boundState` (AM-02),
and the quantization of the radial problem is physlib's `radial_quantization_of_tendsto`.

**Assumptions (model, not derived).**
* The effective-mass approximation (BS-09): electron and hole move as free particles with
  isotropic, parabolic bands of effective masses `mₑ*`, `m_h*`; only `μ > 0` enters.
* The separation of the centre-of-mass motion; `H` above is the Hamiltonian of the relative
  coordinate (the exciton at rest).
* Static, isotropic screening by a single constant `ε > 0`.
The theorems therefore say: *if* the relative motion is governed by `H`, its hydrogenic states have
the energies `E_n` and the length scale `a_X`.

**Not covered.** The derivation of the effective-mass Hamiltonian and of the centre-of-mass
separation, the continuum (unbound) states and Sommerfeld enhancement, anisotropic or degenerate
bands, frequency-dependent screening and polaron effects, central-cell corrections, exchange and
spin–orbit splittings, and Frenkel (tightly bound) excitons. As for hydrogen (AM-02), the
completeness of the explicit bound states in the self-adjoint Hamiltonian is not shown: the
eigenvalue statement is pointwise off the origin, and the quantization statement concerns the
radial equation.

**Proof sketch.** The exciton is the physlib hydrogen atom with `m = μ`, `k = e²/ε`, so MR-10.1 is
physlib's `boundState_eigen` (AM-02.1) for that atom, followed by algebra on its Bohr level
`-μ k²/(2ℏ² (n + 1)²)`. For MR-10.2 the substitution `r = a_X ρ` turns the radial equation into
physlib's dimensionless one with `κ² = -2μE a_X²/ℏ²`; `radial_quantization_of_tendsto` (AM-02.3)
gives `κ = 1/n`, i.e. `E = E_n`. MR-10.3 to MR-10.6 are algebra.

The statements are in `CoelestisStatements/MaterialsResponse/WannierMott.lean`.
-/

namespace Coelestis.MaterialsResponse

open QuantumMechanics Constants Space Filter Topology MeasureTheory Set

/-- The relative-motion problem of a Wannier–Mott exciton, `H = p²/(2μ) - e²/(ε r)`, as a
physlib three-dimensional hydrogen atom with mass `μ` and coupling `k = e²/ε`. -/
noncomputable def exciton (μ e ε : ℝ) (hμ : 0 < μ) : HydrogenAtom 3 where
  m := μ
  hm := hμ
  potential := fun x => -(e ^ 2 / ε) * ‖x‖⁻¹
  k := e ^ 2 / ε
  coulomb_potential := rfl

/-- The exciton levels `E_n = -μ e⁴ / (2 ℏ² ε² n²)` (principal quantum number `n ≥ 1`). -/
noncomputable def excitonLevel (μ e ε : ℝ) (n : ℕ) : ℝ :=
  -(μ * e ^ 4) / (2 * (ℏ : ℝ) ^ 2 * ε ^ 2 * (n : ℝ) ^ 2)

/-- The Rydberg energy `Ry = mₑ e⁴ / (2 ℏ²)` of hydrogen with mass `mₑ` and charge `e`. -/
noncomputable def rydberg (mₑ e : ℝ) : ℝ := mₑ * e ^ 4 / (2 * (ℏ : ℝ) ^ 2)

/-- The exciton Bohr radius `a_X = ε ℏ² / (μ e²)`. -/
noncomputable def excitonBohrRadius (μ e ε : ℝ) : ℝ := ε * (ℏ : ℝ) ^ 2 / (μ * e ^ 2)

/-- The hydrogen Bohr radius `a₀ = ℏ² / (mₑ e²)`. -/
noncomputable def bohrRadius₀ (mₑ e : ℝ) : ℝ := (ℏ : ℝ) ^ 2 / (mₑ * e ^ 2)

/-- **MR-10.1 (hydrogenic exciton states).** Let `μ > 0`, `ε > 0`, `e ≠ 0` and let `P` be a
homogeneous (`Σᵢ yᵢ ∂ᵢP = l P`) harmonic (`ΔP = 0`) polynomial of degree `l` on `ℝ³` (a solid
harmonic `r^l Y_lm`). Then physlib's hydrogen bound state `ψ` with radial quantum number `N`, built
for mass `μ` and coupling `e²/ε`, satisfies the exciton Schrödinger equation away from the origin,

  `-ℏ²/(2μ) Δψ(x) - e²/(ε |x|) ψ(x) = E_n ψ(x)`,  `n = N + l + 1`,

with `E_n = -μ e⁴ / (2 ℏ² ε² n²)`, and this is physlib's Bohr level of the atom `exciton`. -/
theorem exciton_boundState_eigen {μ e ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (he : e ≠ 0) (N l : ℕ)
    {P : Space 3 → ℝ} (hP : ContDiff ℝ 2 P) (hE : ∀ y : Space 3, ∑ i, y i * ∂[i] P y = l * P y)
    (hΔ : ∀ y, Δ P y = 0) {x : Space 3} (hx : x ≠ 0) :
    -((ℏ : ℝ) ^ 2 / (2 * μ)) * Δ (PhyslibAlpha.Hydrogen.boundState (exciton μ e ε hμ) N l P) x
        - e ^ 2 / (ε * ‖x‖) * PhyslibAlpha.Hydrogen.boundState (exciton μ e ε hμ) N l P x =
      excitonLevel μ e ε (N + l + 1) *
        PhyslibAlpha.Hydrogen.boundState (exciton μ e ε hμ) N l P x ∧
    excitonLevel μ e ε (N + l + 1) = (exciton μ e ε hμ).energyLevel (N + l) := by
  have hlev : excitonLevel μ e ε (N + l + 1) = (exciton μ e ε hμ).energyLevel (N + l) := by
    rw [HydrogenAtom.energyLevel_eq, HydrogenAtom.rydbergEnergy_eq, HydrogenAtom.levelIndex_eq,
      excitonLevel]
    change _ = -(μ * (e ^ 2 / ε) ^ 2 / (2 * (ℏ : ℝ) ^ 2)) / _
    have hℏ : (ℏ : ℝ) ≠ 0 := ℏ_ne_zero
    push_cast
    have : (N : ℝ) + l + 1 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨?_, hlev⟩
  have hk : 0 < (exciton μ e ε hμ).k := by
    change 0 < e ^ 2 / ε
    positivity
  have h := PhyslibAlpha.Hydrogen.boundState_eigen (exciton μ e ε hμ) (by norm_num) hk N l hP hE
    hΔ hx
  rw [hlev, ← h]
  change _ = -((ℏ : ℝ) ^ 2 / (2 * μ)) * _ + (-(e ^ 2 / ε) * ‖x‖⁻¹) * _
  rw [show e ^ 2 / (ε * ‖x‖) = e ^ 2 / ε * ‖x‖⁻¹ by rw [div_mul_eq_div_div, div_eq_mul_inv]]
  ring

/-- **MR-10.2 (quantization of the exciton radial problem).** Let `μ > 0`, `ε > 0`, `e ≠ 0`,
`E < 0` and `l ∈ ℕ`. If `u` is twice differentiable on `(0, ∞)`, solves the exciton radial equation

  `-ℏ²/(2μ) u'' + (ℏ² l(l+1)/(2μ r²) - e²/(ε r)) u = E u`  for `r > 0`,

is regular at the origin (`u(r) → 0` as `r → 0⁺`), square integrable on `(0, ∞)` and not
identically zero, then `E = E_n = -μ e⁴/(2 ℏ² ε² n²)` for some integer `n > l`. -/
theorem exciton_radial_quantization {μ e ε E : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (he : e ≠ 0)
    (hE : E < 0) {l : ℕ} {u : ℝ → ℝ}
    (hd : ∀ r, 0 < r → DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r)
    (hode : ∀ r, 0 < r → -((ℏ : ℝ) ^ 2 / (2 * μ)) * deriv (deriv u) r +
      ((ℏ : ℝ) ^ 2 * ((l : ℝ) * (l + 1)) / (2 * μ * r ^ 2) - e ^ 2 / (ε * r)) * u r = E * u r)
    (h0 : Tendsto u (𝓝[>] 0) (𝓝 0)) (hint : IntegrableOn (fun r => u r ^ 2) (Ioi 0))
    (hne : ∃ r, 0 < r ∧ u r ≠ 0) :
    ∃ n : ℕ, l < n ∧ E = excitonLevel μ e ε n := by
  set k : ℝ := e ^ 2 / ε with hk
  have hk0 : 0 < k := by positivity
  have hℏ : (ℏ : ℝ) ≠ 0 := ℏ_ne_zero
  set a : ℝ := (ℏ : ℝ) ^ 2 / (μ * k) with ha
  have ha0 : 0 < a := by positivity
  set κ : ℝ := Real.sqrt (-2 * μ * E) * a / (ℏ : ℝ) with hκ
  have hsq : Real.sqrt (-2 * μ * E) ^ 2 = -2 * μ * E := Real.sq_sqrt (by nlinarith)
  have hκ0 : 0 < κ := by
    have : 0 < Real.sqrt (-2 * μ * E) := Real.sqrt_pos.mpr (by nlinarith)
    have : 0 < (ℏ : ℝ) := ℏ_pos
    positivity
  have hκsq : κ ^ 2 = -2 * μ * E * a ^ 2 / (ℏ : ℝ) ^ 2 := by
    rw [hκ, div_pow, mul_pow, hsq]
  set v : ℝ → ℝ := fun ρ => u (a * ρ) with hv
  have hdv : deriv v = fun ρ => a * deriv u (a * ρ) := by
    funext ρ
    exact deriv_comp_mul_left a u ρ
  have hddv : deriv (deriv v) = fun ρ => a * (a * deriv (deriv u) (a * ρ)) := by
    rw [hdv, deriv_const_mul_field']
    funext ρ
    rw [deriv_comp_mul_left a (deriv u) ρ, smul_eq_mul]
  have hdv' : ∀ ρ, 0 < ρ → DifferentiableAt ℝ v ρ ∧ DifferentiableAt ℝ (deriv v) ρ := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := hd (a * ρ) (by positivity)
    refine ⟨h1.comp ρ (differentiableAt_id.const_mul a), ?_⟩
    rw [hdv]
    exact (h2.comp ρ (differentiableAt_id.const_mul a)).const_mul a
  have hodev : ∀ ρ, 0 < ρ → deriv (deriv v) ρ =
      ((l : ℝ) * (l + 1) / ρ ^ 2 - 2 / ρ + κ ^ 2) * v ρ := by
    intro ρ hρ
    have h := hode (a * ρ) (by positivity)
    rw [hddv, hκsq]
    simp only [hv]
    have hρ0 := hρ.ne'
    have hμ0 := hμ.ne'
    have hk0' := hk0.ne'
    have hrel : μ * k * a = (ℏ : ℝ) ^ 2 := by rw [ha]; field_simp
    rw [show e ^ 2 / (ε * (a * ρ)) = k / (a * ρ) by rw [hk]; field_simp] at h
    field_simp at h ⊢
    linear_combination (-1 : ℝ) * h - 2 * ρ * u (a * ρ) * hrel
  have h0v : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    refine h0.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun ρ : ℝ => a * ρ) (𝓝 0) (𝓝 (a * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact mul_pos ha0 hρ
  have hintv : IntegrableOn (fun ρ => v ρ ^ 2) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun r => u r ^ 2) 0 ha0).mpr
      (by rw [mul_zero]; exact hint)
    exact this
  have hnev : ∃ ρ, 0 < ρ ∧ v ρ ≠ 0 := by
    obtain ⟨r, hr, hur⟩ := hne
    refine ⟨r / a, div_pos hr ha0, ?_⟩
    simp only [hv]
    rwa [mul_div_cancel₀ r ha0.ne']
  obtain ⟨n, hn, hκn, -⟩ := PhyslibAlpha.Hydrogen.radial_quantization_of_tendsto hκ0 hdv' hodev h0v
    hintv hnev
  refine ⟨n, hn, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le l) hn
    positivity
  have hE' : E = -((ℏ : ℝ) ^ 2 * κ ^ 2 / (2 * μ * a ^ 2)) := by
    rw [hκsq]
    field_simp
  rw [hE', hκn, excitonLevel, ha, hk]
  field_simp

/-- **MR-10.3 (exciton series in units of the hydrogen Rydberg).** For any reference mass
`mₑ > 0`, `E_n = -(μ/mₑ) (1/ε²) Ry / n²` with `Ry = mₑ e⁴/(2ℏ²)`. -/
theorem excitonLevel_eq_rydberg {μ e ε mₑ : ℝ} (hmₑ : 0 < mₑ) (n : ℕ) :
    excitonLevel μ e ε n = -(μ / mₑ) * (1 / ε ^ 2) * rydberg mₑ e / (n : ℝ) ^ 2 := by
  rw [excitonLevel, rydberg]
  rw [neg_mul, neg_mul, show μ / mₑ * (1 / ε ^ 2) * (mₑ * e ^ 4 / (2 * (ℏ : ℝ) ^ 2)) =
      μ * e ^ 4 / (2 * (ℏ : ℝ) ^ 2 * ε ^ 2) by field_simp]
  ring

/-- **MR-10.4 (exciton Bohr radius).** The length scale of the exciton states is
`a_X = ε ℏ²/(μ e²)`, physlib's Bohr radius `ℏ²/(m k)` of the atom `exciton`; in units of the
hydrogen Bohr radius `a_X = ε (mₑ/μ) a₀`, and the levels are `E_n = -e²/(2 ε a_X n²)`. -/
theorem excitonBohrRadius_eq {μ e ε mₑ : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (he : e ≠ 0)
    (hmₑ : 0 < mₑ) :
    excitonBohrRadius μ e ε = PhyslibAlpha.Hydrogen.bohrRadius (exciton μ e ε hμ) ∧
    excitonBohrRadius μ e ε = ε * (mₑ / μ) * bohrRadius₀ mₑ e ∧
    ∀ n : ℕ, excitonLevel μ e ε n = -(e ^ 2 / (2 * ε * excitonBohrRadius μ e ε * (n : ℝ) ^ 2)) := by
  have hℏ : (ℏ : ℝ) ≠ 0 := ℏ_ne_zero
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [excitonBohrRadius, PhyslibAlpha.Hydrogen.bohrRadius]
    change _ = (ℏ : ℝ) ^ 2 / (μ * (e ^ 2 / ε))
    field_simp
  · rw [excitonBohrRadius, bohrRadius₀]
    field_simp
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [excitonLevel]
    · have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [excitonLevel, excitonBohrRadius]
      field_simp

/-- **MR-10.5 (binding-energy scaling).** Compared with hydrogen of mass `mₑ` and the same charge,
every exciton level is scaled by `μ/(mₑ ε²)`: `E_n^X = (μ/(mₑ ε²)) E_n^H` with
`E_n^H = -mₑ e⁴/(2ℏ² n²)`. For `μ > 0`, `ε > 0`, `e ≠ 0`, `n ≥ 1` the binding energy `-E_n` is
positive and decreases strictly with `n`. -/
theorem excitonLevel_scaling {μ e ε mₑ : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (he : e ≠ 0)
    (hmₑ : 0 < mₑ) :
    (∀ n : ℕ, excitonLevel μ e ε n = μ / (mₑ * ε ^ 2) * excitonLevel mₑ e 1 n) ∧
    (∀ n : ℕ, 0 < n → 0 < -excitonLevel μ e ε n) ∧
    (∀ n n' : ℕ, 0 < n → n < n' → -excitonLevel μ e ε n' < -excitonLevel μ e ε n) := by
  have hℏ : (ℏ : ℝ) ≠ 0 := ℏ_ne_zero
  have hpos : ∀ n : ℕ, 0 < n → -excitonLevel μ e ε n = μ * e ^ 4 / (2 * (ℏ : ℝ) ^ 2 * ε ^ 2 * (n : ℝ) ^ 2) := by
    intro n _
    rw [excitonLevel, neg_div, neg_neg]
  refine ⟨fun n => ?_, fun n hn => ?_, fun n n' hn hnn' => ?_⟩
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [excitonLevel]
    · have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [excitonLevel, excitonLevel]
      field_simp
  · rw [hpos n hn]
    have : (0 : ℝ) < ℏ := ℏ_pos
    positivity
  · rw [hpos n hn, hpos n' (hn.trans hnn')]
    have : (0 : ℝ) < ℏ := ℏ_pos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hlt : (n : ℝ) < n' := by exact_mod_cast hnn'
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    have : (n : ℝ) ^ 2 < (n' : ℝ) ^ 2 := by nlinarith
    have : 0 < 2 * (ℏ : ℝ) ^ 2 * ε ^ 2 := by positivity
    nlinarith

/-- **MR-10.6 (Wannier–Mott validity ratio).** `a_X / a₀ = ε mₑ / μ`. In particular, if the reduced
mass does not exceed the reference mass (`μ ≤ mₑ`), the exciton is at least `ε` times larger than
hydrogen, `ε ≤ a_X / a₀`, and its ground-state binding energy is at most `Ry/ε²`; if moreover
`1 < ε` (or `μ < mₑ` with `1 ≤ ε`), then `a_X > a₀`. -/
theorem wannierMott_ratio {μ e ε mₑ : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (he : e ≠ 0)
    (hmₑ : 0 < mₑ) :
    excitonBohrRadius μ e ε / bohrRadius₀ mₑ e = ε * mₑ / μ ∧
    (μ ≤ mₑ → ε ≤ excitonBohrRadius μ e ε / bohrRadius₀ mₑ e ∧
      -excitonLevel μ e ε 1 ≤ rydberg mₑ e / ε ^ 2) ∧
    ((μ ≤ mₑ ∧ 1 < ε) ∨ (μ < mₑ ∧ 1 ≤ ε) → bohrRadius₀ mₑ e < excitonBohrRadius μ e ε) := by
  have hℏ : (ℏ : ℝ) ≠ 0 := ℏ_ne_zero
  have hratio : excitonBohrRadius μ e ε / bohrRadius₀ mₑ e = ε * mₑ / μ := by
    rw [excitonBohrRadius, bohrRadius₀]
    field_simp
  have ha₀ : 0 < bohrRadius₀ mₑ e := by
    rw [bohrRadius₀]
    have : (0 : ℝ) < ℏ := ℏ_pos
    positivity
  refine ⟨hratio, fun hle => ⟨?_, ?_⟩, fun h => ?_⟩
  · rw [hratio, le_div_iff₀ hμ]
    nlinarith
  · rw [excitonLevel, rydberg, neg_div, neg_neg]
    have : (0 : ℝ) < ℏ := ℏ_pos
    rw [div_div]
    push_cast
    rw [one_pow, mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ e ^ 4 := by positivity
    nlinarith
  · have hgt : 1 < ε * mₑ / μ := by
      rw [one_lt_div hμ]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
    rw [← hratio, one_lt_div ha₀] at hgt
    exact hgt

end Coelestis.MaterialsResponse
