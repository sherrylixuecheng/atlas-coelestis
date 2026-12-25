import Coelestis.ChemicalEngineering.GraetzInletLimit

open Coelestis.ChemicalEngineering Set Filter Topology SturmLiouville

-- Known answer: the decay factor at the inlet is `1`.
example (i : GraetzIndex) : graetzDecay 0 i = 1 := by
  simp [graetzDecay]

-- Known answer: upstream of the inlet (`z < 0`) the decay factor is also clamped to `1`.
example (i : GraetzIndex) : graetzDecay (-1) i = 1 := by
  simp [graetzDecay]

-- Non-vacuity: the index type is inhabited by the first Graetz eigenvalue, and its basis vector
-- is a unit vector that decays as `e^{−q z}` and returns to itself at the inlet.
example : ∃ i : GraetzIndex, ‖graetzBasis i‖ = 1 ∧
    graetzFlow 1 (graetzUnitMode i) = Real.exp (-i.1) • graetzUnitMode i ∧
    Tendsto (fun z => graetzFlow z (graetzUnitMode i)) (𝓝[>] 0) (𝓝 (graetzUnitMode i)) := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  refine ⟨⟨q, hWall⟩, graetzBasis.orthonormal.1 _, ?_, graetz_inlet_limit _⟩
  simpa using graetzFlow_mode zero_le_one ⟨q, hWall⟩

-- Known answer: the flow from the inlet at `z = 0` is the identity.
example (F : HL) : graetzFlow 0 F = F := graetzFlow_zero F

-- Non-vacuity of unboundedness: a second Graetz eigenvalue lies above the first one.
example : ∃ q q' : ℝ, graetzSeries q 1 = 0 ∧ graetzSeries q' 1 = 0 ∧ q < q' := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  obtain ⟨q', hq', hlt⟩ := graetz_eigenvalues_unbounded q
  exact ⟨q, q', hWall, hq', hlt⟩

-- The Graetz Hilbert basis is not indexed by a finite type.
example : ¬ Finite GraetzIndex := not_finite_iff_infinite.mpr graetz_eigenvalues_infinite
