import Coelestis.ChemicalEngineering.GraetzCompleteness

open Coelestis.ChemicalEngineering Set SturmLiouville

-- Known answer: the Volterra kernel vanishes at the axis `s = 0` and on the diagonal `s = x`.
example (x : ℝ) : graetzVolterraKernel x 0 = 0 := by
  simp [graetzVolterraKernel]

example (x : ℝ) : graetzVolterraKernel x x = 0 := by
  simp [graetzVolterraKernel]

-- Known answer: for `Φ(y) = 1 − y²` the source `−(y Φ')' = (2y²)'` is `4y`.
example (y : ℝ) : graetzTestSource (fun y => 1 - y ^ 2) y = 4 * y := by
  have h1 : deriv (fun y : ℝ => 1 - y ^ 2) = fun y => -(2 * y) := by
    ext t; simp
  have h2 : deriv (fun y : ℝ => -(2 * y)) = fun _ => -2 := by
    ext t; simp
  simp only [graetzTestSource, h1, h2]
  ring

-- Known answer: the logarithmic potential of the source `4y` is `1 − x²`.
example {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, graetzLogKernel x y * graetzTestSource (fun y => 1 - y ^ 2) y) =
      1 - x ^ 2 :=
  graetz_logKernel_inverts (Φ := fun y => 1 - y ^ 2) (by fun_prop) (by norm_num) hx

-- Non-vacuity of the Volterra form for the first Graetz mode at `x = 1/2`.
example : ∃ q : ℝ, graetzSeries q 1 = 0 ∧ graetzMode q (1 / 2) =
    1 + q * ∫ s in (0 : ℝ)..(1 / 2), graetzVolterraKernel (1 / 2) s * graetzMode q s := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  exact ⟨q, hWall, graetz_mode_volterra q (by norm_num)⟩

-- Non-vacuity of axis uniqueness: the eigenvector of the first mode is identified with that
-- mode, and the identifying coefficient is nonzero.
example : ∃ q : ℝ, graetzSeries q 1 = 0 ∧ ∃ c : ℝ,
    graetzSymMode q = c • graetzSymMode (1 / (1 / q)) ∧ c * graetzSeries (1 / (1 / q)) 1 = 0 := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  have hq : 0 < q := by linarith [graetz_series_eigenvalue_gt q hWall]
  exact ⟨q, hWall, graetzOp_eigenvector_mode (one_div_ne_zero hq.ne')
    (graetzOp_mode_eigen q hWall)⟩

-- Completeness is about a nonempty family: the span contains a nonzero mode.
example : Submodule.span ℝ (Set.range fun q : {q : ℝ // graetzSeries q 1 = 0} =>
    graetzSymMode q.1) ≠ ⊥ := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  intro h
  have hmem : graetzSymMode q ∈ Submodule.span ℝ (Set.range fun q : {q : ℝ // graetzSeries q 1 = 0} =>
      graetzSymMode q.1) := Submodule.subset_span ⟨⟨q, hWall⟩, rfl⟩
  rw [h, Submodule.mem_bot] at hmem
  exact graetzSymMode_ne_zero q hmem

-- The completeness theorem itself.
example : (Submodule.span ℝ (Set.range fun q : {q : ℝ // graetzSeries q 1 = 0} =>
    graetzSymMode q.1)).topologicalClosure = ⊤ := graetz_modes_dense
