import Mathlib

/-!
# Uniqueness for the planar Poisson–Boltzmann equation (EC-08 extension)

**Theory.** For a planar symmetric `z:z` electrolyte the dimensionless potential
`ψ = z e φ / (k_B T)` obeys the Poisson–Boltzmann (Gouy–Chapman) equation `ψ'' = κ² sinh ψ`,
with `κ` the inverse Debye length. The boundary-value problem has at most one solution: on a slab
`[0, L]` with prescribed potentials at both walls, and on the half-line `[0, ∞)` with a prescribed
wall potential and a bulk where potential and field vanish.

**Setting.** Real functions `ψ` and `dψ` on `ℝ`; the equation is written as two first-order
derivative statements, `ψ' = dψ` and `dψ' = κ² sinh ψ`, required at every point of the closed
domain (`HasDerivAt`, two-sided, also at `x = 0` and `x = L`). No `C²` regularity beyond these
derivatives is assumed, and the sign of `κ` is irrelevant (only `κ² ≥ 0` enters), so `κ` is an
arbitrary real parameter.

**Assumptions** (explicit hypotheses):
* slab: both solutions satisfy the equation on `Icc 0 L` and agree at `0` and at `L`;
* half-line: both satisfy the equation on `Ici 0`, agree at `0`, and `ψᵢ → 0`, `dψᵢ → 0` as
  `x → ∞` (zero bulk potential and vanishing field far from the wall).

**Results.**
* `planarPB_unique_interval`: two slab solutions with equal boundary values coincide on `[0, L]`.
* `planarPB_unique_halfLine`: two half-line solutions with equal wall potential and decay
  coincide on `[0, ∞)`.

**Proof sketch.** Put `w = ψ₁ - ψ₂`. Since `sinh` is increasing,
`w w'' = κ² w (sinh ψ₁ - sinh ψ₂) ≥ 0`, so `F = w w'` has `F' = w'² + w w'' ≥ 0` and is monotone.
On the slab `F(L) = 0`; on the half-line `F → 0` at infinity. Either way `F ≤ 0`, so `w²`
(derivative `2F`) is antitone; it vanishes at `0` and is nonnegative, hence `w = 0`.

**Not covered.** Existence of solutions (an explicit half-line profile is EC-24), Neumann
(surface-charge) or Robin boundary data, asymmetric electrolytes, curved (cylindrical or
spherical) geometries, the half-line problem without the field-decay hypothesis, and the
three-dimensional nonlinear PB equation.

Catalogue: extension of EC-08 (uniqueness under boundary data). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

/-- A function with a nonnegative derivative at every point of a convex set is monotone there. -/
private lemma monotoneOn_of_hasDerivAt_nonneg' {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hf : ∀ x ∈ D, ∃ f' : ℝ, HasDerivAt f f' x ∧ 0 ≤ f') : MonotoneOn f D := by
  refine monotoneOn_of_deriv_nonneg hD ?_ ?_ ?_
  · intro x hx
    obtain ⟨f', hf', -⟩ := hf x hx
    exact hf'.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨f', hf', -⟩ := hf x (interior_subset hx)
    exact hf'.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨f', hf', hNonneg⟩ := hf x (interior_subset hx)
    rw [hf'.deriv]
    exact hNonneg

/-- A function with a nonpositive derivative at every point of a convex set is antitone there. -/
private lemma antitoneOn_of_hasDerivAt_nonpos' {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hf : ∀ x ∈ D, ∃ f' : ℝ, HasDerivAt f f' x ∧ f' ≤ 0) : AntitoneOn f D := by
  refine antitoneOn_of_deriv_nonpos hD ?_ ?_ ?_
  · intro x hx
    obtain ⟨f', hf', -⟩ := hf x hx
    exact hf'.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨f', hf', -⟩ := hf x (interior_subset hx)
    exact hf'.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨f', hf', hNonpos⟩ := hf x (interior_subset hx)
    rw [hf'.deriv]
    exact hNonpos

/-- The product `F = (ψ₁ - ψ₂)(ψ₁' - ψ₂')` of two PB solutions has a nonnegative derivative. -/
private lemma flux_hasDerivAt_nonneg {κ : ℝ} {ψ₁ ψ₂ dψ₁ dψ₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : HasDerivAt ψ₁ (dψ₁ x) x) (h₂ : HasDerivAt ψ₂ (dψ₂ x) x)
    (hd₁ : HasDerivAt dψ₁ (κ ^ 2 * Real.sinh (ψ₁ x)) x)
    (hd₂ : HasDerivAt dψ₂ (κ ^ 2 * Real.sinh (ψ₂ x)) x) :
    ∃ f' : ℝ, HasDerivAt ((ψ₁ - ψ₂) * (dψ₁ - dψ₂)) f' x ∧ 0 ≤ f' := by
  refine ⟨_, (h₁.sub h₂).mul (hd₁.sub hd₂), ?_⟩
  show 0 ≤ (dψ₁ x - dψ₂ x) * (dψ₁ x - dψ₂ x)
      + (ψ₁ x - ψ₂ x) * (κ ^ 2 * Real.sinh (ψ₁ x) - κ ^ 2 * Real.sinh (ψ₂ x))
  have hKey : 0 ≤ (ψ₁ x - ψ₂ x) * (Real.sinh (ψ₁ x) - Real.sinh (ψ₂ x)) := by
    rcases le_total (ψ₂ x) (ψ₁ x) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.sinh_le_sinh.mpr hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.sinh_le_sinh.mpr hle))
  have hProd := mul_nonneg (sq_nonneg κ) hKey
  have hSq := mul_self_nonneg (dψ₁ x - dψ₂ x)
  have hEq : (ψ₁ x - ψ₂ x) * (κ ^ 2 * Real.sinh (ψ₁ x) - κ ^ 2 * Real.sinh (ψ₂ x))
      = κ ^ 2 * ((ψ₁ x - ψ₂ x) * (Real.sinh (ψ₁ x) - Real.sinh (ψ₂ x))) := by ring
  rw [hEq]
  exact add_nonneg hSq hProd

/-- Common conclusion: if `F = (ψ₁ - ψ₂)(ψ₁' - ψ₂') ≤ 0` on a convex set of nonnegative reals
containing `0`, and `ψ₁ 0 = ψ₂ 0`, then `ψ₁ = ψ₂` on the set. -/
private lemma eq_of_flux_nonpos {D : Set ℝ} (hD : Convex ℝ D) (hZero : (0 : ℝ) ∈ D)
    (hNonneg : ∀ x ∈ D, 0 ≤ x) {ψ₁ ψ₂ dψ₁ dψ₂ : ℝ → ℝ}
    (hψ₁ : ∀ x ∈ D, HasDerivAt ψ₁ (dψ₁ x) x) (hψ₂ : ∀ x ∈ D, HasDerivAt ψ₂ (dψ₂ x) x)
    (hWall : ψ₁ 0 = ψ₂ 0)
    (hFlux : ∀ x ∈ D, (ψ₁ x - ψ₂ x) * (dψ₁ x - dψ₂ x) ≤ 0) :
    ∀ x ∈ D, ψ₁ x = ψ₂ x := by
  have hAnti : AntitoneOn ((ψ₁ - ψ₂) * (ψ₁ - ψ₂)) D := by
    refine antitoneOn_of_hasDerivAt_nonpos' hD ?_
    intro x hx
    refine ⟨_, ((hψ₁ x hx).sub (hψ₂ x hx)).mul ((hψ₁ x hx).sub (hψ₂ x hx)), ?_⟩
    show (dψ₁ x - dψ₂ x) * (ψ₁ x - ψ₂ x) + (ψ₁ x - ψ₂ x) * (dψ₁ x - dψ₂ x) ≤ 0
    have hF := hFlux x hx
    have hEq : (dψ₁ x - dψ₂ x) * (ψ₁ x - ψ₂ x) + (ψ₁ x - ψ₂ x) * (dψ₁ x - dψ₂ x)
        = 2 * ((ψ₁ x - ψ₂ x) * (dψ₁ x - dψ₂ x)) := by ring
    rw [hEq]
    linarith
  intro x hx
  have hle : (ψ₁ x - ψ₂ x) * (ψ₁ x - ψ₂ x) ≤ (ψ₁ 0 - ψ₂ 0) * (ψ₁ 0 - ψ₂ 0) :=
    hAnti hZero hx (hNonneg x hx)
  have hZeroDiff : ψ₁ 0 - ψ₂ 0 = 0 := sub_eq_zero.mpr hWall
  rw [hZeroDiff, mul_zero] at hle
  have hSq : (ψ₁ x - ψ₂ x) * (ψ₁ x - ψ₂ x) = 0 := le_antisymm hle (mul_self_nonneg _)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hSq)

/-- Uniqueness on a slab: two solutions of `ψ'' = κ² sinh ψ` on `[0, L]` with the same wall
potentials at `0` and at `L` coincide on `[0, L]`. -/
theorem planarPB_unique_interval (κ L : ℝ) (ψ₁ ψ₂ dψ₁ dψ₂ : ℝ → ℝ)
    (hψ₁ : ∀ x ∈ Set.Icc 0 L, HasDerivAt ψ₁ (dψ₁ x) x)
    (hψ₂ : ∀ x ∈ Set.Icc 0 L, HasDerivAt ψ₂ (dψ₂ x) x)
    (hPB₁ : ∀ x ∈ Set.Icc 0 L, HasDerivAt dψ₁ (κ ^ 2 * Real.sinh (ψ₁ x)) x)
    (hPB₂ : ∀ x ∈ Set.Icc 0 L, HasDerivAt dψ₂ (κ ^ 2 * Real.sinh (ψ₂ x)) x)
    (hLeft : ψ₁ 0 = ψ₂ 0) (hRight : ψ₁ L = ψ₂ L) :
    ∀ x ∈ Set.Icc 0 L, ψ₁ x = ψ₂ x := by
  have hMono : MonotoneOn ((ψ₁ - ψ₂) * (dψ₁ - dψ₂)) (Set.Icc 0 L) :=
    monotoneOn_of_hasDerivAt_nonneg' (convex_Icc 0 L) fun x hx =>
      flux_hasDerivAt_nonneg (hψ₁ x hx) (hψ₂ x hx) (hPB₁ x hx) (hPB₂ x hx)
  have hFlux : ∀ x ∈ Set.Icc 0 L, (ψ₁ x - ψ₂ x) * (dψ₁ x - dψ₂ x) ≤ 0 := by
    intro x hx
    have hxL : 0 ≤ x ∧ x ≤ L := Set.mem_Icc.mp hx
    have hLmem : L ∈ Set.Icc 0 L := Set.right_mem_Icc.mpr (hxL.1.trans hxL.2)
    have hle : (ψ₁ x - ψ₂ x) * (dψ₁ x - dψ₂ x) ≤ (ψ₁ L - ψ₂ L) * (dψ₁ L - dψ₂ L) :=
      hMono hx hLmem hxL.2
    have hRightDiff : ψ₁ L - ψ₂ L = 0 := sub_eq_zero.mpr hRight
    rw [hRightDiff, zero_mul] at hle
    exact hle
  intro x hx
  have hxL : 0 ≤ x ∧ x ≤ L := Set.mem_Icc.mp hx
  exact eq_of_flux_nonpos (convex_Icc 0 L) (Set.left_mem_Icc.mpr (hxL.1.trans hxL.2))
    (fun y hy => (Set.mem_Icc.mp hy).1) hψ₁ hψ₂ hLeft hFlux x hx

/-- Uniqueness on the half-line: two solutions of `ψ'' = κ² sinh ψ` on `[0, ∞)` with the same
wall potential and with potential and field tending to zero in the bulk coincide on `[0, ∞)`. -/
theorem planarPB_unique_halfLine (κ : ℝ) (ψ₁ ψ₂ dψ₁ dψ₂ : ℝ → ℝ)
    (hψ₁ : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt ψ₁ (dψ₁ x) x)
    (hψ₂ : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt ψ₂ (dψ₂ x) x)
    (hPB₁ : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt dψ₁ (κ ^ 2 * Real.sinh (ψ₁ x)) x)
    (hPB₂ : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt dψ₂ (κ ^ 2 * Real.sinh (ψ₂ x)) x)
    (hWall : ψ₁ 0 = ψ₂ 0)
    (hBulk₁ : Filter.Tendsto ψ₁ Filter.atTop (nhds 0))
    (hBulk₂ : Filter.Tendsto ψ₂ Filter.atTop (nhds 0))
    (hField₁ : Filter.Tendsto dψ₁ Filter.atTop (nhds 0))
    (hField₂ : Filter.Tendsto dψ₂ Filter.atTop (nhds 0)) :
    ∀ x ∈ Set.Ici (0 : ℝ), ψ₁ x = ψ₂ x := by
  have hMono : MonotoneOn ((ψ₁ - ψ₂) * (dψ₁ - dψ₂)) (Set.Ici 0) :=
    monotoneOn_of_hasDerivAt_nonneg' (convex_Ici 0) fun x hx =>
      flux_hasDerivAt_nonneg (hψ₁ x hx) (hψ₂ x hx) (hPB₁ x hx) (hPB₂ x hx)
  have hLim : Filter.Tendsto (fun y => (ψ₁ y - ψ₂ y) * (dψ₁ y - dψ₂ y)) Filter.atTop
      (nhds 0) := by
    have hProd := (hBulk₁.sub hBulk₂).mul (hField₁.sub hField₂)
    rw [sub_self, mul_zero] at hProd
    exact hProd
  have hFlux : ∀ x ∈ Set.Ici (0 : ℝ), (ψ₁ x - ψ₂ x) * (dψ₁ x - dψ₂ x) ≤ 0 := by
    intro x hx
    by_contra hPos
    have hPos' : 0 < (ψ₁ x - ψ₂ x) * (dψ₁ x - dψ₂ x) := not_le.mp hPos
    obtain ⟨y, hyLt, hxy⟩ :=
      ((hLim.eventually (gt_mem_nhds hPos')).and (Filter.eventually_ge_atTop x)).exists
    have hyLt' : (ψ₁ y - ψ₂ y) * (dψ₁ y - dψ₂ y) < (ψ₁ x - ψ₂ x) * (dψ₁ x - dψ₂ x) := hyLt
    have hyMem : y ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ((Set.mem_Ici.mp hx).trans hxy)
    have hle : (ψ₁ x - ψ₂ x) * (dψ₁ x - dψ₂ x) ≤ (ψ₁ y - ψ₂ y) * (dψ₁ y - dψ₂ y) :=
      hMono hx hyMem hxy
    exact absurd hle (not_le.mpr hyLt')
  exact eq_of_flux_nonpos (convex_Ici 0) (Set.mem_Ici.mpr le_rfl) (fun y hy => Set.mem_Ici.mp hy)
    hψ₁ hψ₂ hWall hFlux

end Coelestis.Electrochemistry
