import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# MR-01 · Clausius–Mossotti relation (proof)

In one real component of the static isotropic linear dielectric model in SI units, assume
the Lorentz local-field law and the induced and macroscopic polarization laws of the statement.
Multiply the local-field equation by `3 ε₀` and substitute both expressions for the polarization.
Cancel the nonzero product `ε₀ E` to obtain `(εr − 1) (3 ε₀) = N α (εr + 2)`.
This forces `εr + 2 ≠ 0`, so the ratio follows. The Lorentz local field is assumed.
-/

namespace Coelestis.MaterialsResponse

/-- Clausius–Mossotti relation from the Lorentz local field and the two polarization laws. -/
theorem clausius_mossotti {N α ε₀ εr E Eloc P : ℝ}
    (hVacuum : 0 < ε₀) (hField : E ≠ 0)
    (hLocal : Eloc = E + P / (3 * ε₀))
    (hInduced : P = N * α * Eloc)
    (hMacro : P = ε₀ * (εr - 1) * E) :
    εr + 2 ≠ 0 ∧ (εr - 1) / (εr + 2) = N * α / (3 * ε₀) := by
  have hVacuumDenom : 3 * ε₀ ≠ 0 := mul_ne_zero (by norm_num) hVacuum.ne'
  have hScaledLocal : Eloc * (3 * ε₀) = E * (ε₀ * (εr + 2)) := calc
    Eloc * (3 * ε₀) = E * (3 * ε₀) + P := by
      rw [hLocal, add_mul, div_mul_cancel₀ _ hVacuumDenom]
    _ = E * (ε₀ * (εr + 2)) := by linear_combination hMacro
  have hBalance : (εr - 1) * (3 * ε₀) = N * α * (εr + 2) := by
    apply mul_right_cancel₀ (mul_ne_zero hVacuum.ne' hField)
    linear_combination -(3 * ε₀) * hMacro + (3 * ε₀) * hInduced + N * α * hScaledLocal
  have hRatioDenom : εr + 2 ≠ 0 := by
    intro hZero
    have hNumerator : εr - 1 = 0 := by
      rw [hZero, mul_zero] at hBalance
      exact (mul_eq_zero.mp hBalance).resolve_right hVacuumDenom
    have hImpossible : (-3 : ℝ) = 0 := by linear_combination hNumerator - hZero
    norm_num at hImpossible
  exact ⟨hRatioDenom, (div_eq_div_iff hRatioDenom hVacuumDenom).mpr hBalance⟩

/-! ## MR-01 restore: the Lorentz local field at a cubic site, derived

Added 2026-12-25 by Claude Opus 5.5 medium (host proof by GPT-6.2 Sol medium unchanged). Lorentz's
construction splits the local field at a lattice site into the macroscopic field `E`, the field
of the bound charge on the wall of a spherical cavity around the site, and the field of the
dipoles inside the cavity. The decomposition (the continuum treatment of the dipoles outside the
cavity) is an explicit hypothesis. Derived here:
* the cavity-wall field is `P/(3ε₀)` for every radius `R > 0` (iterated surface integral in
  spherical coordinates);
* the field of identical point dipoles on any cubic-symmetric finite set of simple-cubic sites
  (for example the sites inside the sphere, `latticeBall`) vanishes at the centre site;
* hence `E_loc = E + P/(3ε₀)`, and with `p = α E_loc`, `P = N p`, `P = ε₀(εᵣ − 1)E` the
  Clausius–Mossotti relation via `clausius_mossotti`. -/

section MR01Restore

open Real

/-- Outward radial unit vector `n̂(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
noncomputable def radialUnit (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Field at the centre of a spherical cavity of radius `R` cut out of a dielectric of uniform
polarization `P` (SI). The dielectric's outward normal on the cavity wall is `−n̂`, so the bound
surface charge is `σ = P·(−n̂)`; the charge `σ R² sin θ dθ dφ` at `R n̂` contributes the Coulomb
field `σ dA (0 − R n̂)/(4π ε₀ R³)` at the centre. Component `i`, as an iterated integral over
`θ ∈ [0, π]`, `φ ∈ [0, 2π]`. -/
noncomputable def lorentzCavityField (ε₀ R : ℝ) (P : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
    (-(∑ j, P j * radialUnit θ φ j)) * (R ^ 2 * Real.sin θ) * (-(R * radialUnit θ φ i)) /
      (4 * π * ε₀ * R ^ 3)

/-- A finite set of lattice vectors with the symmetry of a cubic site: closed under reversing
any one coordinate and under exchanging any two coordinates. -/
def CubicSymmetric (S : Finset (Fin 3 → ℤ)) : Prop :=
  (∀ k : Fin 3, ∀ r ∈ S, Function.update r k (-r k) ∈ S) ∧
    (∀ k l : Fin 3, ∀ r ∈ S, r ∘ Equiv.swap k l ∈ S)

/-- Field at the origin of identical point dipoles `p` placed at the simple-cubic sites `a r`,
`r ∈ S` (SI): the dipole field `(3 (p·x) x − |x|² p)/(4π ε₀ |x|⁵)` at `x = a r`, summed. -/
noncomputable def nearDipoleField (ε₀ a : ℝ) (S : Finset (Fin 3 → ℤ)) (p : Fin 3 → ℝ)
    (i : Fin 3) : ℝ :=
  ∑ r ∈ S, (3 * (∑ j, p j * (a * r j)) * (a * r i) - (∑ j, (a * r j) ^ 2) * p i) /
    (4 * π * ε₀ * Real.sqrt (∑ j, (a * r j) ^ 2) ^ 5)

/-- Sites `r ≠ 0` of the simple-cubic lattice `ℤ³` inside the Lorentz sphere `|r|² ≤ L²` (in units
of the lattice constant). -/
def latticeBall (L : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ)) L).filter
    fun r => r ≠ 0 ∧ ∑ j, r j ^ 2 ≤ (L : ℤ) ^ 2


/-- Outward unit normal of the sphere at polar angle `θ` and azimuth `φ`. -/
noncomputable def sphereNormal (θ φ : ℝ) : Fin 3 → ℝ :=
  ![sin θ * cos φ, sin θ * sin φ, cos θ]

/-- Coulomb field at the centre of a sphere carrying surface charge density `σ θ φ`:
`E_i = −(1/(4πε₀)) ∫₀^{2π} ∫₀^π σ(θ, φ) n̂_i(θ, φ) sin θ dθ dφ`
(the `R²` of the area element cancels the `1/R²` of Coulomb's law). -/
noncomputable def sphereCentreField (ε₀ : ℝ) (σ : ℝ → ℝ → ℝ) (i : Fin 3) : ℝ :=
  -(1 / (4 * π * ε₀)) *
    ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, σ θ φ * sphereNormal θ φ i * sin θ

/-- Squared length `|r|²` of a site vector. -/
def siteNormSq (r : Fin 3 → ℝ) : ℝ := ∑ j, r j ^ 2

/-- Field at the origin of a point dipole `p` at site `r` (SI):
`(3 (p·r) r − |r|² p) / (4π ε₀ |r|⁵)`. -/
noncomputable def dipoleFieldAtOrigin (ε₀ : ℝ) (p r : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (3 * (∑ j, p j * r j) * r i - siteNormSq r * p i) /
    (4 * π * ε₀ * siteNormSq r ^ ((5 : ℝ) / 2))

/-- Total field at the origin of identical dipoles `p` at the sites of `S`. -/
noncomputable def nearDipoleFieldReal (ε₀ : ℝ) (p : Fin 3 → ℝ) (S : Finset (Fin 3 → ℝ))
    (i : Fin 3) : ℝ :=
  ∑ r ∈ S, dipoleFieldAtOrigin ε₀ p r i

private lemma phi_integral (A B C D E F : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π), (A * Real.cos φ ^ 2 + B * Real.sin φ ^ 2 +
      C * (Real.sin φ ^ 1 * Real.cos φ ^ (2 * 0 + 1)) + D * Real.cos φ + E * Real.sin φ + F) =
      π * A + π * B + 2 * π * F := by
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f MeasureTheory.volume 0 (2 * π) :=
    fun f hf => hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
    integral_sin_pow_mul_cos_pow_odd, integral_cos, integral_sin, intervalIntegral.integral_const,
    Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero, intervalIntegral.integral_same,
    smul_eq_mul]
  ring

private lemma theta_integral (A B C : ℝ) :
    ∫ θ in (0 : ℝ)..π, (A * Real.sin θ ^ 3 + B * (Real.sin θ ^ 2 * Real.cos θ) +
      C * (Real.sin θ ^ (2 * 0 + 1) * Real.cos θ ^ 2)) = 4 / 3 * A + 2 / 3 * C := by
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f MeasureTheory.volume 0 π :=
    fun f hf => hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul, integral_sin_pow_three, integral_sin_sq_mul_cos,
    integral_sin_pow_odd_mul_cos_pow, Real.sin_pi, Real.cos_pi, Real.sin_zero,
    Real.cos_zero]
  norm_num
  ring

/-- **Lorentz cavity field.** For `R > 0` and `ε₀ ≠ 0`, the field at the centre of the spherical
cavity is `P/(3ε₀)`, independent of the radius. -/
theorem lorentzCavityField_eq {ε₀ R : ℝ} (hε₀ : ε₀ ≠ 0) (hR : 0 < R) (P : Fin 3 → ℝ) :
    lorentzCavityField ε₀ R P = fun i => P i / (3 * ε₀) := by
  funext i
  have hpi : π ≠ 0 := pi_pos.ne'
  have hR' : R ≠ 0 := hR.ne'
  have hpt : ∀ θ φ : ℝ, (-(∑ j, P j * radialUnit θ φ j)) * (R ^ 2 * Real.sin θ) *
      (-(R * radialUnit θ φ i)) / (4 * π * ε₀ * R ^ 3) =
      (∑ j, P j * radialUnit θ φ j) * radialUnit θ φ i * Real.sin θ / (4 * π * ε₀) := by
    intro θ φ
    field_simp
  unfold lorentzCavityField
  simp only [hpt]
  have hc : (4 * π * ε₀) ≠ 0 := by positivity
  fin_cases i
  · calc _ = ∫ θ in (0 : ℝ)..π, (P 0 / (4 * ε₀) * Real.sin θ ^ 3 + 0 * (Real.sin θ ^ 2 *
          Real.cos θ) + 0 * (Real.sin θ ^ (2 * 0 + 1) * Real.cos θ ^ 2)) := by
          refine intervalIntegral.integral_congr fun θ _ => ?_
          dsimp only
          rw [intervalIntegral.integral_congr (g := fun φ =>
            P 0 * Real.sin θ ^ 3 / (4 * π * ε₀) * Real.cos φ ^ 2 + 0 * Real.sin φ ^ 2 +
            P 1 * Real.sin θ ^ 3 / (4 * π * ε₀) * (Real.sin φ ^ 1 * Real.cos φ ^ (2 * 0 + 1)) +
            P 2 * Real.sin θ ^ 2 * Real.cos θ / (4 * π * ε₀) * Real.cos φ + 0 * Real.sin φ + 0)
            (fun φ _ => by
              simp [radialUnit, Fin.sum_univ_three]
              field_simp), phi_integral]
          field_simp
          ring
      _ = P 0 / (3 * ε₀) := by rw [theta_integral]; field_simp; ring
  · calc _ = ∫ θ in (0 : ℝ)..π, (P 1 / (4 * ε₀) * Real.sin θ ^ 3 + 0 * (Real.sin θ ^ 2 *
          Real.cos θ) + 0 * (Real.sin θ ^ (2 * 0 + 1) * Real.cos θ ^ 2)) := by
          refine intervalIntegral.integral_congr fun θ _ => ?_
          dsimp only
          rw [intervalIntegral.integral_congr (g := fun φ =>
            0 * Real.cos φ ^ 2 + P 1 * Real.sin θ ^ 3 / (4 * π * ε₀) * Real.sin φ ^ 2 +
            P 0 * Real.sin θ ^ 3 / (4 * π * ε₀) * (Real.sin φ ^ 1 * Real.cos φ ^ (2 * 0 + 1)) +
            0 * Real.cos φ + P 2 * Real.sin θ ^ 2 * Real.cos θ / (4 * π * ε₀) * Real.sin φ + 0)
            (fun φ _ => by
              simp [radialUnit, Fin.sum_univ_three]
              field_simp
              ring), phi_integral]
          field_simp
          ring
      _ = P 1 / (3 * ε₀) := by rw [theta_integral]; field_simp; ring
  · calc _ = ∫ θ in (0 : ℝ)..π, (0 * Real.sin θ ^ 3 + 0 * (Real.sin θ ^ 2 *
          Real.cos θ) + P 2 / (2 * ε₀) * (Real.sin θ ^ (2 * 0 + 1) * Real.cos θ ^ 2)) := by
          refine intervalIntegral.integral_congr fun θ _ => ?_
          dsimp only
          rw [intervalIntegral.integral_congr (g := fun φ =>
            0 * Real.cos φ ^ 2 + 0 * Real.sin φ ^ 2 + 0 * (Real.sin φ ^ 1 * Real.cos φ ^ (2 * 0 + 1)) +
            P 0 * Real.sin θ ^ 2 * Real.cos θ / (4 * π * ε₀) * Real.cos φ +
            P 1 * Real.sin θ ^ 2 * Real.cos θ / (4 * π * ε₀) * Real.sin φ +
            P 2 * Real.sin θ * Real.cos θ ^ 2 / (4 * π * ε₀))
            (fun φ _ => by
              simp [radialUnit, Fin.sum_univ_three]
              field_simp), phi_integral]
          field_simp
          ring
      _ = P 2 / (3 * ε₀) := by rw [theta_integral]; field_simp; ring

private lemma sumSq_update_neg (r : Fin 3 → ℤ) (k : Fin 3) (a : ℝ) :
    ∑ j, (a * ((Function.update r k (-r k) j : ℤ) : ℝ)) ^ 2 = ∑ j, (a * (r j : ℝ)) ^ 2 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = k
  · subst hj; simp
  · simp [Function.update_of_ne hj]

private lemma sumSq_swap (r : Fin 3 → ℤ) (k l : Fin 3) (a : ℝ) :
    ∑ j, (a * (((r ∘ Equiv.swap k l) j : ℤ) : ℝ)) ^ 2 = ∑ j, (a * (r j : ℝ)) ^ 2 :=
  Equiv.sum_comp (Equiv.swap k l) (fun j => (a * (r j : ℝ)) ^ 2)

/-- The involution reversing coordinate `k`. -/
private def flipEquiv (k : Fin 3) : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) where
  toFun r := Function.update r k (-r k)
  invFun r := Function.update r k (-r k)
  left_inv r := by funext j; by_cases hj : j = k <;> simp [hj]
  right_inv r := by funext j; by_cases hj : j = k <;> simp [hj]

/-- The involution exchanging coordinates `k` and `l`. -/
private def swapEquiv (k l : Fin 3) : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) where
  toFun r := r ∘ Equiv.swap k l
  invFun r := r ∘ Equiv.swap k l
  left_inv r := by funext j; simp
  right_inv r := by funext j; simp

/-- Off-diagonal cubic moments vanish: `Σ_S r_i r_j w(r) = 0` for `i ≠ j` and a weight `w`
invariant under coordinate reversal. -/
private lemma cubic_offdiag {S : Finset (Fin 3 → ℤ)} (hS : CubicSymmetric S)
    {w : (Fin 3 → ℤ) → ℝ} (hw : ∀ k r, w (Function.update r k (-r k)) = w r)
    {i j : Fin 3} (hij : i ≠ j) :
    ∑ r ∈ S, (r i : ℝ) * r j * w r = 0 := by
  have hmem : ∀ r, r ∈ S ↔ flipEquiv i r ∈ S := fun r =>
    ⟨hS.1 i r, fun h => by
      have := hS.1 i _ h
      simpa [flipEquiv] using this⟩
  have h := Finset.sum_equiv (flipEquiv i) hmem (f := fun r : Fin 3 → ℤ => (r i : ℝ) * r j * w r)
    (g := fun r : Fin 3 → ℤ => -((r i : ℝ) * r j * w r)) (fun r _ => by
      simp only [flipEquiv, Equiv.coe_fn_mk, hw, Function.update_self,
        Function.update_of_ne hij.symm]
      push_cast
      ring)
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- Diagonal cubic moments are equal: `Σ_S r_i² w = Σ_S r_j² w` for a weight invariant under
exchanging coordinates. -/
private lemma cubic_diag {S : Finset (Fin 3 → ℤ)} (hS : CubicSymmetric S)
    {w : (Fin 3 → ℤ) → ℝ} (hw : ∀ k l r, w (r ∘ Equiv.swap k l) = w r) (i j : Fin 3) :
    ∑ r ∈ S, (r i : ℝ) * r i * w r = ∑ r ∈ S, (r j : ℝ) * r j * w r := by
  have hmem : ∀ r, r ∈ S ↔ swapEquiv i j r ∈ S := fun r =>
    ⟨hS.2 i j r, fun h => by
      convert hS.2 i j _ h using 1
      funext x
      simp [swapEquiv]⟩
  refine Finset.sum_equiv (swapEquiv i j) hmem fun r _ => ?_
  simp only [swapEquiv, Equiv.coe_fn_mk, hw, Function.comp_apply, Equiv.swap_apply_right]

/-- **Near-field sum at a cubic site.** For a cubic-symmetric set of sites, the field at the
origin of identical dipoles vanishes. -/
theorem nearDipoleField_eq_zero {ε₀ a : ℝ} {S : Finset (Fin 3 → ℤ)} (hS : CubicSymmetric S)
    (p : Fin 3 → ℝ) : nearDipoleField ε₀ a S p = 0 := by
  funext i
  set w : (Fin 3 → ℤ) → ℝ :=
    fun r => a ^ 2 / (4 * π * ε₀ * Real.sqrt (∑ k, (a * (r k : ℝ)) ^ 2) ^ 5) with hw
  have hflip : ∀ k r, w (Function.update r k (-r k)) = w r := fun k r => by
    simp only [hw, sumSq_update_neg]
  have hswap : ∀ k l r, w (r ∘ Equiv.swap k l) = w r := fun k l r => by
    simp only [hw, sumSq_swap]
  have hterm : ∀ r : Fin 3 → ℤ,
      (3 * (∑ j, p j * (a * r j)) * (a * r i) - (∑ j, (a * r j) ^ 2) * p i) /
        (4 * π * ε₀ * Real.sqrt (∑ j, (a * r j) ^ 2) ^ 5) =
      3 * ∑ j, p j * ((r j : ℝ) * r i * w r) - p i * ∑ j, (r j : ℝ) * r j * w r := by
    intro r
    simp only [hw]
    simp only [Fin.sum_univ_three]
    ring
  simp only [nearDipoleField, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  clear_value w
  rw [Finset.sum_comm (s := S), Finset.sum_comm (s := S)]
  simp only [← Finset.mul_sum, Fin.sum_univ_three]
  have hd1 := cubic_diag hS hswap 1 0
  have hd2 := cubic_diag hS hswap 2 0
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [cubic_offdiag hS hflip (by decide : (1 : Fin 3) ≠ 0),
      cubic_offdiag hS hflip (by decide : (2 : Fin 3) ≠ 0), Pi.zero_apply, hd1, hd2]
    ring
  · simp only [Fin.mk_one, Fin.isValue]
    rw [cubic_offdiag hS hflip (by decide : (0 : Fin 3) ≠ 1),
      cubic_offdiag hS hflip (by decide : (2 : Fin 3) ≠ 1), Pi.zero_apply, hd1, hd2]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [cubic_offdiag hS hflip (by decide : (0 : Fin 3) ≠ 2),
      cubic_offdiag hS hflip (by decide : (1 : Fin 3) ≠ 2), Pi.zero_apply, hd1, hd2]
    ring

/-- The lattice sites inside a sphere centred on a lattice site have cubic symmetry. -/
theorem latticeBall_cubicSymmetric (L : ℕ) : CubicSymmetric (latticeBall L) := by
  refine ⟨fun k r hr => ?_, fun k l r hr => ?_⟩
  · simp only [latticeBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hr ⊢
    obtain ⟨hbox, hne, hsq⟩ := hr
    have hsum : ∑ j, Function.update r k (-r k) j ^ 2 = ∑ j, r j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    refine ⟨fun j => ?_, fun h0 => hne ?_, hsum ▸ hsq⟩
    · by_cases hj : j = k
      · subst hj; simp only [Function.update_self]; constructor <;> linarith [hbox j]
      · simp only [Function.update_of_ne hj]; exact hbox j
    · funext j
      have := congrFun h0 j
      by_cases hj : j = k
      · subst hj; simpa using this
      · simpa [Function.update_of_ne hj] using this
  · simp only [latticeBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hr ⊢
    obtain ⟨hbox, hne, hsq⟩ := hr
    refine ⟨fun j => hbox _, fun h0 => hne ?_, ?_⟩
    · funext j
      have := congrFun h0 (Equiv.swap k l j)
      simpa using this
    · rw [show ∑ j, (r ∘ Equiv.swap k l) j ^ 2 = ∑ j, r j ^ 2 from
        Equiv.sum_comp (Equiv.swap k l) (fun j => r j ^ 2)]
      exact hsq

/-- **Lorentz local field at a cubic site.** If the local field is the macroscopic field plus the
field of the cavity wall (radius `R > 0`) plus the near-field sum of identical dipoles `p` over a
cubic-symmetric set of sites, then `E_loc = E + P/(3ε₀)` componentwise. -/
theorem lorentz_local_field_cubic {ε₀ a R : ℝ} {S : Finset (Fin 3 → ℤ)} (hε₀ : ε₀ ≠ 0)
    (hR : 0 < R) (hS : CubicSymmetric S) {E P p Eloc : Fin 3 → ℝ}
    (hDecomp : Eloc = E + lorentzCavityField ε₀ R P + nearDipoleField ε₀ a S p) (i : Fin 3) :
    Eloc i = E i + P i / (3 * ε₀) := by
  rw [hDecomp, lorentzCavityField_eq hε₀ hR, nearDipoleField_eq_zero hS]
  simp

/-- **Clausius–Mossotti on a cubic lattice.** In the Lorentz decomposition with the cavity field
and the near-field dipole sum derived above, identical induced dipoles `p = α E_loc` at number
density `N` (`P = N p`) and the macroscopic law `P = ε₀ (εᵣ − 1) E` with some `Eᵢ ≠ 0` give
`(εᵣ − 1)/(εᵣ + 2) = N α/(3ε₀)`. -/
theorem clausius_mossotti_cubic_lattice {N α ε₀ εr a R : ℝ} {S : Finset (Fin 3 → ℤ)}
    (hVacuum : 0 < ε₀) (hR : 0 < R) (hS : CubicSymmetric S) {E P p Eloc : Fin 3 → ℝ}
    {i : Fin 3} (hField : E i ≠ 0)
    (hDecomp : Eloc = E + lorentzCavityField ε₀ R P + nearDipoleField ε₀ a S p)
    (hDipole : ∀ j, p j = α * Eloc j) (hDensity : ∀ j, P j = N * p j)
    (hMacro : ∀ j, P j = ε₀ * (εr - 1) * E j) :
    εr + 2 ≠ 0 ∧ (εr - 1) / (εr + 2) = N * α / (3 * ε₀) :=
  clausius_mossotti hVacuum hField
    (lorentz_local_field_cubic hVacuum.ne' hR hS hDecomp i)
    (by rw [hDensity, hDipole]; ring) (hMacro i)


end MR01Restore

-- ==== appended: R-POOL-4 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## MR-01.2–MR-01.5 · The Lorentz local field derived for a cubic site

Lorentz's construction splits the field at a molecule into the macroscopic field `E`, the field
of the bound charge on the wall of a spherical cavity cut out around the molecule, and the field
of the point dipoles inside the cavity. This section computes the last two.

* **Cavity field (MR-01.2).** The bound charge on the cavity wall of a dielectric uniformly
  polarized along `z` is `σ = −P cos θ` (the dielectric's outward normal points into the cavity).
  Coulomb's law integrated over the sphere gives the field `(0, 0, P/(3ε₀))` at its centre,
  for every radius (the `R²` of the area element cancels the `1/R²`).
* **Near field (MR-01.3).** For any finite set of sites closed under the sign flip of each
  coordinate and under coordinate swaps (a cubic shell, or any union of them), identical point
  dipoles `p` in any direction produce zero total field at the centre.
* **Lorentz field and Clausius–Mossotti (MR-01.4, MR-01.5).** Hence `E_loc = E + P/(3ε₀)` along
  `z`, and the Clausius–Mossotti ratio follows from MR-01.1.

Version: static fields in SI units; the decomposition `E_loc = E + E_cavity + E_near` (Lorentz's
continuum treatment of the material outside the cavity) is a hypothesis; the cavity is a sphere
and the near sites have cubic point symmetry. -/

open Real

/-- **Cavity field (MR-01.2).** The bound charge `σ = −P cos θ` on the wall of a spherical cavity
in a dielectric polarized along `z` gives the field `(0, 0, P/(3ε₀))` at the centre. -/
theorem lorentz_cavity_field {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) (P : ℝ) :
    sphereCentreField ε₀ (fun θ _ => -(P * cos θ)) = ![0, 0, P / (3 * ε₀)] := by
  have hA : ∫ θ in (0 : ℝ)..π, cos θ * sin θ ^ 2 = 0 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) π,
        HasDerivAt (fun t => sin t ^ 3 / 3) (cos x * sin x ^ 2) x := by
      intro x _
      convert ((hasDerivAt_sin x).pow 3).div_const 3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp
  have hB : ∫ θ in (0 : ℝ)..π, cos θ ^ 2 * sin θ = 2 / 3 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) π,
        HasDerivAt (fun t => -(cos t ^ 3) / 3) (cos x ^ 2 * sin x) x := by
      intro x _
      convert (((hasDerivAt_cos x).pow 3).neg).div_const 3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  have h0 : sphereCentreField ε₀ (fun θ _ => -(P * cos θ)) 0 = 0 := by
    have hin : ∀ φ : ℝ,
        ∫ θ in (0 : ℝ)..π, -(P * cos θ) * sphereNormal θ φ 0 * sin θ = 0 := by
      intro φ
      have he : (fun θ => -(P * cos θ) * sphereNormal θ φ 0 * sin θ) =
          fun θ => (-(P * cos φ)) * (cos θ * sin θ ^ 2) := by
        funext θ; simp [sphereNormal]; ring
      rw [he, intervalIntegral.integral_const_mul, hA, mul_zero]
    simp only [sphereCentreField, hin, intervalIntegral.integral_zero, mul_zero]
  have h1 : sphereCentreField ε₀ (fun θ _ => -(P * cos θ)) 1 = 0 := by
    have hin : ∀ φ : ℝ,
        ∫ θ in (0 : ℝ)..π, -(P * cos θ) * sphereNormal θ φ 1 * sin θ = 0 := by
      intro φ
      have he : (fun θ => -(P * cos θ) * sphereNormal θ φ 1 * sin θ) =
          fun θ => (-(P * sin φ)) * (cos θ * sin θ ^ 2) := by
        funext θ; simp [sphereNormal]; ring
      rw [he, intervalIntegral.integral_const_mul, hA, mul_zero]
    simp only [sphereCentreField, hin, intervalIntegral.integral_zero, mul_zero]
  have h2 : sphereCentreField ε₀ (fun θ _ => -(P * cos θ)) 2 = P / (3 * ε₀) := by
    have hin : ∀ φ : ℝ,
        ∫ θ in (0 : ℝ)..π, -(P * cos θ) * sphereNormal θ φ 2 * sin θ = -(2 * P / 3) := by
      intro φ
      have he : (fun θ => -(P * cos θ) * sphereNormal θ φ 2 * sin θ) =
          fun θ => (-P) * (cos θ ^ 2 * sin θ) := by
        funext θ; simp [sphereNormal]; ring
      rw [he, intervalIntegral.integral_const_mul, hB]
      ring
    simp only [sphereCentreField, hin, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
    ring
  funext i
  fin_cases i
  exacts [h0, h1, h2]

/-- **Near field of a cubic site (MR-01.3).** If the finite set of sites `S` is closed under
each coordinate sign flip and each coordinate swap, identical point dipoles `p` at its sites
give zero field at the origin. -/
theorem cubic_nearDipoleFieldReal_eq_zero (ε₀ : ℝ) (p : Fin 3 → ℝ) (S : Finset (Fin 3 → ℝ))
    (hFlip : ∀ r ∈ S, ∀ k : Fin 3, Function.update r k (-r k) ∈ S)
    (hSwap : ∀ r ∈ S, ∀ k l : Fin 3, r ∘ Equiv.swap k l ∈ S) :
    nearDipoleFieldReal ε₀ p S = 0 := by
  have hInv : ∀ T : (Fin 3 → ℝ) → (Fin 3 → ℝ), (∀ r ∈ S, T r ∈ S) → (∀ r, T (T r) = r) →
      ∀ g : (Fin 3 → ℝ) → ℝ, ∑ r ∈ S, g (T r) = ∑ r ∈ S, g r := by
    intro T hT hTT g
    exact Finset.sum_nbij' T T hT hT (fun r _ => hTT r) (fun r _ => hTT r) (fun _ _ => rfl)
  have hflipN : ∀ r k, siteNormSq (Function.update r k (-r k)) = siteNormSq r := by
    intro r k
    unfold siteNormSq
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h]
  have hswapN : ∀ r k l, siteNormSq (r ∘ Equiv.swap k l) = siteNormSq r := by
    intro r k l
    unfold siteNormSq
    exact Equiv.sum_comp (Equiv.swap k l) (fun j => r j ^ 2)
  let w : (Fin 3 → ℝ) → ℝ := fun r => (4 * π * ε₀ * siteNormSq r ^ ((5 : ℝ) / 2))⁻¹
  let A : Fin 3 → Fin 3 → ℝ := fun a b => ∑ r ∈ S, r a * r b * w r
  have hoff : ∀ a b, a ≠ b → A a b = 0 := by
    intro a b hab
    have h := hInv (fun r => Function.update r a (-r a)) (fun r hr => hFlip r hr a)
      (fun r => by simp) (fun r => r a * r b * w r)
    have hwflip : ∀ r, w (Function.update r a (-r a)) = w r := fun r => by
      simp only [w, hflipN]
    simp only [hwflip, Function.update_self, Function.update_of_ne hab.symm, neg_mul,
      Finset.sum_neg_distrib] at h
    change -A a b = A a b at h
    linarith
  have hdiag : ∀ a b, A a a = A b b := by
    intro a b
    have h := hInv (fun r => r ∘ Equiv.swap a b) (fun r hr => hSwap r hr a b)
      (fun r => by funext j; simp) (fun r => r b * r b * w r)
    have hwsw : ∀ r, w (r ∘ Equiv.swap a b) = w r := fun r => by
      simp only [w, hswapN]
    simp only [hwsw, Function.comp, Equiv.swap_apply_right] at h
    exact h
  have hterm : ∀ i r, dipoleFieldAtOrigin ε₀ p r i =
      3 * p 0 * (r 0 * r i * w r) + 3 * p 1 * (r 1 * r i * w r) + 3 * p 2 * (r 2 * r i * w r)
        - p i * (r 0 * r 0 * w r) - p i * (r 1 * r 1 * w r) - p i * (r 2 * r 2 * w r) := by
    intro i r
    simp only [dipoleFieldAtOrigin, w, siteNormSq, Fin.sum_univ_three, div_eq_mul_inv]
    ring
  have hsum : ∀ i, nearDipoleFieldReal ε₀ p S i =
      3 * p 0 * A 0 i + 3 * p 1 * A 1 i + 3 * p 2 * A 2 i
        - p i * A 0 0 - p i * A 1 1 - p i * A 2 2 := by
    intro i
    simp only [nearDipoleFieldReal, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rfl
  have h0 : nearDipoleFieldReal ε₀ p S 0 = 0 := by
    rw [hsum]
    linear_combination 3 * p 1 * hoff 1 0 (by decide) + 3 * p 2 * hoff 2 0 (by decide)
      + p 0 * hdiag 0 1 + p 0 * hdiag 0 2
  have h1 : nearDipoleFieldReal ε₀ p S 1 = 0 := by
    rw [hsum]
    linear_combination 3 * p 0 * hoff 0 1 (by decide) + 3 * p 2 * hoff 2 1 (by decide)
      + p 1 * hdiag 1 0 + p 1 * hdiag 1 2
  have h2 : nearDipoleFieldReal ε₀ p S 2 = 0 := by
    rw [hsum]
    linear_combination 3 * p 0 * hoff 0 2 (by decide) + 3 * p 1 * hoff 1 2 (by decide)
      + p 2 * hdiag 2 0 + p 2 * hdiag 2 1
  funext i
  fin_cases i
  exacts [h0, h1, h2]

/-- **Lorentz local field (MR-01.4).** At a cubic site, the decomposition
`E_loc = E + E_cavity + E_near` (`z` components, dielectric polarized along `z`) gives
`E_loc = E + P/(3ε₀)`. -/
theorem lorentz_local_field_cubic_real {ε₀ E P Eloc : ℝ} (hε₀ : ε₀ ≠ 0) (p : Fin 3 → ℝ)
    (S : Finset (Fin 3 → ℝ))
    (hFlip : ∀ r ∈ S, ∀ k : Fin 3, Function.update r k (-r k) ∈ S)
    (hSwap : ∀ r ∈ S, ∀ k l : Fin 3, r ∘ Equiv.swap k l ∈ S)
    (hLorentz : Eloc = E + sphereCentreField ε₀ (fun θ _ => -(P * cos θ)) 2 +
      nearDipoleFieldReal ε₀ p S 2) :
    Eloc = E + P / (3 * ε₀) := by
  rw [hLorentz, lorentz_cavity_field hε₀, cubic_nearDipoleFieldReal_eq_zero ε₀ p S hFlip hSwap]
  simp

/-- **Clausius–Mossotti at a cubic site (MR-01.5).** With the Lorentz decomposition at a cubic
site, the induced-dipole law and the macroscopic law, `(εr − 1)/(εr + 2) = N α/(3ε₀)`. -/
theorem clausius_mossotti_cubic {N α ε₀ εr E Eloc P : ℝ} (hVacuum : 0 < ε₀) (hField : E ≠ 0)
    (p : Fin 3 → ℝ) (S : Finset (Fin 3 → ℝ))
    (hFlip : ∀ r ∈ S, ∀ k : Fin 3, Function.update r k (-r k) ∈ S)
    (hSwap : ∀ r ∈ S, ∀ k l : Fin 3, r ∘ Equiv.swap k l ∈ S)
    (hLorentz : Eloc = E + sphereCentreField ε₀ (fun θ _ => -(P * cos θ)) 2 +
      nearDipoleFieldReal ε₀ p S 2)
    (hInduced : P = N * α * Eloc) (hMacro : P = ε₀ * (εr - 1) * E) :
    εr + 2 ≠ 0 ∧ (εr - 1) / (εr + 2) = N * α / (3 * ε₀) := by
  exact clausius_mossotti hVacuum hField
    (lorentz_local_field_cubic_real hVacuum.ne' p S hFlip hSwap hLorentz) hInduced hMacro

end Coelestis.MaterialsResponse
