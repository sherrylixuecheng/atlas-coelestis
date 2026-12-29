import Coelestis.MaterialsResponse.ClausiusMossotti

/-! Non-vacuity and a zero-density check for the scalar Clausius–Mossotti model (MR-01). -/

set_option autoImplicit false

namespace CoelestisTest.MaterialsResponse

open Coelestis.MaterialsResponse

-- At N = 2, α = 1, ε₀ = 2, E = 3 and εr = 5/2, the equations admit P = 9 and Eloc = 9/2.
example : ∃ P Eloc : ℝ,
    Eloc = 3 + P / (3 * 2) ∧ P = 2 * 1 * Eloc ∧ P = 2 * (5 / 2 - 1) * 3 := by
  exact ⟨9, 9 / 2, by norm_num, by norm_num, by norm_num⟩

-- Witness through the theorem at the same values: `(εr - 1)/(εr + 2) = Nα/(3ε₀) = 1/3`.
example : (5 / 2 + 2 : ℝ) ≠ 0 ∧ ((5 / 2 : ℝ) - 1) / (5 / 2 + 2) = 2 * 1 / (3 * 2) :=
  clausius_mossotti (N := 2) (α := 1) (ε₀ := 2) (εr := 5 / 2) (E := 3) (Eloc := 9 / 2) (P := 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Known answer: the ratio at `εr = 5/2` is `(3/2)/(9/2) = 1/3`.
example : ((5 / 2 : ℝ) - 1) / (5 / 2 + 2) = 1 / 3 := by norm_num

-- With zero number density, the relative permittivity is unity for any nonzero field.
example {α ε₀ εr E Eloc P : ℝ}
    (hVacuum : 0 < ε₀) (hField : E ≠ 0)
    (hLocal : Eloc = E + P / (3 * ε₀))
    (hInduced : P = 0 * α * Eloc)
    (hMacro : P = ε₀ * (εr - 1) * E) : εr = 1 := by
  obtain ⟨hDenom, hRatio⟩ := clausius_mossotti hVacuum hField hLocal hInduced hMacro
  simp only [zero_mul, zero_div] at hRatio
  apply sub_eq_zero.mp
  exact (div_eq_zero_iff.mp hRatio).resolve_right hDenom

end CoelestisTest.MaterialsResponse

/-! ### MR-01 restore tests (Claude Opus 5.5 medium, 2026-12-25)

* **Hypotheses hold together**: the 6 nearest neighbours `±e_i` and every Lorentz-sphere set
  `latticeBall L` are cubic-symmetric, so the near-field sum vanishes for them.
* **Known answers**: the cavity field of `P = (3, 0, 0)` with `ε₀ = 1` is `(1, 0, 0)`; a single
  dipole `p = e_z` at the site `e_z` alone (not cubic-symmetric) gives the nonzero field
  `2/(4π ε₀ a³)` along `z` at `a = ε₀ = 1`, so the symmetry hypothesis is not idle. -/

namespace CoelestisTest.MaterialsResponse

open Coelestis.MaterialsResponse Real

/-- The six nearest neighbours of a simple-cubic site. -/
private def nearestSix : Finset (Fin 3 → ℤ) :=
  {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]}

private theorem nearestSix_cubic : CubicSymmetric nearestSix := by
  refine ⟨fun k r hr => ?_, fun k l r hr => ?_⟩ <;>
  · simp only [nearestSix, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases k <;>
      (try fin_cases l) <;> decide

example (ε₀ a : ℝ) (p : Fin 3 → ℝ) : nearDipoleField ε₀ a nearestSix p = 0 :=
  nearDipoleField_eq_zero nearestSix_cubic p

example (ε₀ a : ℝ) (p : Fin 3 → ℝ) : nearDipoleField ε₀ a (latticeBall 3) p = 0 :=
  nearDipoleField_eq_zero (latticeBall_cubicSymmetric 3) p

example : lorentzCavityField 1 1 ![3, 0, 0] = ![1, 0, 0] := by
  rw [lorentzCavityField_eq one_ne_zero one_pos]
  funext i; fin_cases i <;> norm_num

/-- A lone site breaks cubic symmetry and its dipole field does not vanish. -/
example : nearDipoleField 1 1 {![0, 0, 1]} ![0, 0, 1] 2 = 2 / (4 * π) := by
  simp [nearDipoleField, Fin.sum_univ_three]
  norm_num

-- ==== appended: R-POOL-4 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- The eight corners `(±1, ±1, ±1)` of a cube, a site set with cubic symmetry. -/
noncomputable def cubeCorners : Finset (Fin 3 → ℝ) :=
  Finset.univ.image fun s : Fin 3 → Bool => fun i => if s i then 1 else -1

theorem cubeCorners_flip :
    ∀ r ∈ cubeCorners, ∀ k : Fin 3, Function.update r k (-r k) ∈ cubeCorners := by
  intro r hr k
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hr
  refine Finset.mem_image.mpr ⟨Function.update s k (!s k), Finset.mem_univ _, ?_⟩
  funext j
  by_cases h : j = k
  · subst h; cases hs : s j <;> simp [hs]
  · simp [Function.update_of_ne h]

theorem cubeCorners_swap :
    ∀ r ∈ cubeCorners, ∀ k l : Fin 3, r ∘ Equiv.swap k l ∈ cubeCorners := by
  intro r hr k l
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hr
  exact Finset.mem_image.mpr ⟨s ∘ Equiv.swap k l, Finset.mem_univ _, rfl⟩

-- Non-vacuity: the cube corners satisfy both symmetry hypotheses, so the near field vanishes,
-- and the Lorentz decomposition holds at the values of the first example above.
example : ∃ Eloc : ℝ, Eloc = 3 + sphereCentreField 2 (fun θ _ => -(9 * Real.cos θ)) 2 +
    nearDipoleFieldReal 2 ![0, 0, 1] cubeCorners 2 ∧
    (5 / 2 + 2 : ℝ) ≠ 0 ∧ ((5 / 2 : ℝ) - 1) / (5 / 2 + 2) = 2 * 1 / (3 * 2) := by
  refine ⟨_, rfl, ?_⟩
  refine clausius_mossotti_cubic (N := 2) (α := 1) (ε₀ := 2) (E := 3) (P := 9) (by norm_num)
    (by norm_num) ![0, 0, 1] cubeCorners cubeCorners_flip cubeCorners_swap rfl ?_ (by norm_num)
  rw [lorentz_cavity_field (by norm_num),
    cubic_nearDipoleFieldReal_eq_zero 2 _ cubeCorners cubeCorners_flip cubeCorners_swap]
  norm_num

-- Known answer: the cavity field of `σ = −3 cos θ` at `ε₀ = 1` is `(0, 0, 1)`.
example : sphereCentreField 1 (fun θ _ => -(3 * Real.cos θ)) = ![0, 0, 1] := by
  rw [lorentz_cavity_field one_ne_zero]; norm_num

-- Known answer: the axial field of a unit dipole `p = ẑ` at `r = ẑ` is `2/(4πε₀)`.
example (ε₀ : ℝ) : dipoleFieldAtOrigin ε₀ ![0, 0, 1] ![0, 0, 1] 2 = 2 / (4 * Real.pi * ε₀) := by
  simp [dipoleFieldAtOrigin, siteNormSq, Fin.sum_univ_three]
  norm_num

-- The symmetry hypotheses matter: one site on the `z` axis gives a nonzero near field.
example : nearDipoleFieldReal 1 ![0, 0, 1] {![0, 0, 1]} 2 ≠ 0 := by
  norm_num [nearDipoleFieldReal, dipoleFieldAtOrigin, siteNormSq, Fin.sum_univ_three, Real.pi_ne_zero]

end CoelestisTest.MaterialsResponse
