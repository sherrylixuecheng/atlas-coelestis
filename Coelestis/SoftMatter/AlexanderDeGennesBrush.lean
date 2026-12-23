import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# PS-66 · Alexander–de Gennes polymer brush height h* ∝ N σ^{1/3} a^{5/3}

**Theory.** Chains of `N` monomers of size `a` are end-grafted to a flat surface at grafting
density `σ` (chains per unit area) in a good solvent. In the Alexander–de Gennes picture every
chain is stretched uniformly to the brush height `h`, and the free energy per chain (in units of
`k T`) is the Gaussian stretching energy plus the mean-field excluded-volume energy at monomer
concentration `N σ / h` with excluded volume `a³`:

  `F(h) = h² / (N a²) + a³ σ N² / h`.

For `N, a, σ > 0`, `F` has a unique minimiser on `h > 0`:

  `h* = N (σ / 2)^{1/3} a^{5/3}`,   i.e. `h*³ = N³ σ a⁵ / 2`

(`brushFreeEnergy_isMinOn`, `brushFreeEnergy_le_iff`, `hasDerivAt_brushFreeEnergy_eq_zero_iff`).
The height is linear in `N` (`brushHeight_smul_length`) and scales as `σ^{1/3}`
(`brushHeight_cube_grafting`).

**Setting and assumptions.** The step-profile (all ends at the top) Alexander–de Gennes ansatz
with Flory-type free energy; prefactors of order one are fixed to `1` in the stretching term and
excluded volume `v = a³`. `N, a, σ > 0` are explicit hypotheses; `N` is treated as a positive
real number.

**Version.** Mean-field (Flory) Alexander–de Gennes brush with exact constant `2^{-1/3}` for this
normalisation. The blob (scaling) argument gives the same exponents with unspecified prefactor.

**Not covered.** The parabolic self-consistent-field profile (Milner–Witten–Cates, Zhulina),
end-point distributions, theta and poor solvents, curved or polydisperse brushes, and the
crossover to isolated mushrooms at low `σ`.

**Proof sketch.** With `h*³ = N³σa⁵/2`, `F(h) − F(h*) = (h − h*)² (h + 2h*) / (N a² h)`.

Catalogue id: unassigned (new). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Alexander–de Gennes free energy per chain `F(h) = h²/(N a²) + a³ σ N²/h` (units of `kT`). -/
noncomputable def brushFreeEnergy (N a σ h : ℝ) : ℝ := h ^ 2 / (N * a ^ 2) + a ^ 3 * σ * N ^ 2 / h

/-- Equilibrium brush height `h* = N (σ/2)^{1/3} a^{5/3}`. -/
noncomputable def brushHeight (N a σ : ℝ) : ℝ := N * (σ / 2) ^ (1 / 3 : ℝ) * a ^ (5 / 3 : ℝ)

theorem brushHeight_pos {N a σ : ℝ} (hN : 0 < N) (ha : 0 < a) (hσ : 0 < σ) :
    0 < brushHeight N a σ := by
  unfold brushHeight; positivity

/-- `h*³ = N³ σ a⁵ / 2`. -/
theorem brushHeight_cube {N a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    brushHeight N a σ ^ 3 = N ^ 3 * σ * a ^ 5 / 2 := by
  have h1 : ((σ / 2) ^ (1 / 3 : ℝ)) ^ 3 = σ / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h2 : (a ^ (5 / 3 : ℝ)) ^ 3 = a ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  rw [brushHeight, mul_pow, mul_pow, h1, h2]
  ring

/-- Excess free energy: `F(h) − F(h*) = (h − h*)² (h + 2h*) / (N a² h)` for `h > 0`. -/
theorem brushFreeEnergy_sub {N a σ h : ℝ} (hN : 0 < N) (ha : 0 < a) (hσ : 0 < σ) (hh : 0 < h) :
    brushFreeEnergy N a σ h - brushFreeEnergy N a σ (brushHeight N a σ) =
      (h - brushHeight N a σ) ^ 2 * (h + 2 * brushHeight N a σ) / (N * a ^ 2 * h) := by
  have hH := brushHeight_pos hN ha hσ
  have hc := brushHeight_cube (N := N) ha hσ
  set H := brushHeight N a σ
  have hσ' : σ = 2 * H ^ 3 / (N ^ 3 * a ^ 5) := by
    rw [hc]; field_simp
  rw [hσ']
  simp only [brushFreeEnergy]
  field_simp
  ring

/-- **Minimum.** `h*` minimises the free energy over all positive heights. -/
theorem brushFreeEnergy_isMinOn {N a σ : ℝ} (hN : 0 < N) (ha : 0 < a) (hσ : 0 < σ) :
    IsMinOn (brushFreeEnergy N a σ) (Set.Ioi 0) (brushHeight N a σ) := fun h hh => by
  have hh : 0 < h := hh
  have hH := brushHeight_pos hN ha hσ
  have := brushFreeEnergy_sub hN ha hσ hh
  show brushFreeEnergy N a σ (brushHeight N a σ) ≤ brushFreeEnergy N a σ h
  have : 0 ≤ (h - brushHeight N a σ) ^ 2 * (h + 2 * brushHeight N a σ) / (N * a ^ 2 * h) := by
    positivity
  linarith

/-- **Uniqueness.** A positive height is a minimiser iff it equals `h*`. -/
theorem brushFreeEnergy_le_iff {N a σ h : ℝ} (hN : 0 < N) (ha : 0 < a) (hσ : 0 < σ)
    (hh : 0 < h) :
    brushFreeEnergy N a σ h ≤ brushFreeEnergy N a σ (brushHeight N a σ) ↔
      h = brushHeight N a σ := by
  have hH := brushHeight_pos hN ha hσ
  have hs := brushFreeEnergy_sub hN ha hσ hh
  constructor
  · intro hle
    by_contra hne
    have hsq : 0 < (h - brushHeight N a σ) ^ 2 := by
      have : h - brushHeight N a σ ≠ 0 := sub_ne_zero.mpr hne
      positivity
    have : 0 < (h - brushHeight N a σ) ^ 2 * (h + 2 * brushHeight N a σ) / (N * a ^ 2 * h) := by
      positivity
    linarith
  · rintro rfl; exact le_rfl

/-- `F'(h) = 2h/(N a²) − a³ σ N²/h²`. -/
theorem hasDerivAt_brushFreeEnergy {N a σ h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (brushFreeEnergy N a σ) (2 * h / (N * a ^ 2) - a ^ 3 * σ * N ^ 2 / h ^ 2) h := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / (N * a ^ 2)) (2 * h / (N * a ^ 2)) h := by
    simpa using (hasDerivAt_pow 2 h).div_const (N * a ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => a ^ 3 * σ * N ^ 2 / x) (-(a ^ 3 * σ * N ^ 2) / h ^ 2) h := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hh).const_mul (a ^ 3 * σ * N ^ 2)
  have e : brushFreeEnergy N a σ = fun x => x ^ 2 / (N * a ^ 2) + a ^ 3 * σ * N ^ 2 / x := rfl
  rw [e]
  exact HasDerivAt.congr_deriv (HasDerivAt.add h1 h2) (by ring)

/-- **Stationarity.** On `h > 0` the derivative vanishes exactly at `h*`. -/
theorem hasDerivAt_brushFreeEnergy_eq_zero_iff {N a σ h : ℝ} (hN : 0 < N) (ha : 0 < a)
    (hσ : 0 < σ) (hh : 0 < h) :
    2 * h / (N * a ^ 2) - a ^ 3 * σ * N ^ 2 / h ^ 2 = 0 ↔ h = brushHeight N a σ := by
  have hH := brushHeight_pos hN ha hσ
  have hc := brushHeight_cube (N := N) ha hσ
  have hcube : 2 * h / (N * a ^ 2) - a ^ 3 * σ * N ^ 2 / h ^ 2 = 0 ↔
      h ^ 3 = brushHeight N a σ ^ 3 := by
    rw [hc, sub_eq_zero, div_eq_div_iff (by positivity) (by positivity)]
    constructor <;> intro e <;> nlinarith
  rw [hcube]
  constructor
  · intro e
    exact (pow_left_inj₀ hh.le hH.le (by norm_num : (3 : ℕ) ≠ 0)).mp e
  · rintro rfl; rfl

/-- The brush height is linear in the chain length. -/
theorem brushHeight_smul_length (k N a σ : ℝ) :
    brushHeight (k * N) a σ = k * brushHeight N a σ := by
  simp only [brushHeight]; ring

/-- Multiplying the grafting density by `k³` multiplies the height by `k` (`h* ∝ σ^{1/3}`). -/
theorem brushHeight_cube_grafting {k : ℝ} (hk : 0 ≤ k) {N a σ : ℝ} (hσ : 0 ≤ σ) :
    brushHeight N a (k ^ 3 * σ) = k * brushHeight N a σ := by
  have : (k ^ 3 * σ / 2) ^ (1 / 3 : ℝ) = k * (σ / 2) ^ (1 / 3 : ℝ) := by
    rw [mul_div_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hk]
    norm_num
  simp only [brushHeight, this]; ring

end Coelestis.SoftMatter
