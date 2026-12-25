import Coelestis.CondensedMatter.LiebMattisSpinSMarshall

/-!
CD-22 · Checks of the spin-S Marshall–Perron–Frobenius step.

Known answers on the spin-one dimer (`d x = 3`, sites `0 ∈ A` and `1 ∉ A`):
* the Marshall sign of `(1, 0)` is `(-1)^1 = -1` and that of `(0, 1)` is `+1`;
* the sector with `n = 5` lowerings is empty, since at most `2 + 2 = 4` fit.

Non-vacuity: the dimer with unit exchange satisfies every hypothesis of `lm_marshall_spin_s`;
for the sector `n = 2` (`S^z = 0`) it yields a simple ground level with a Marshall-positive
ground vector, in particular a ground vector with nonzero component on `(1, 1)`.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite Coelestis.CondensedMatter

private abbrev d3 : Fin 2 → ℕ := fun _ => 3

/-- The configuration with lowering counts `a` on site `0` and `b` on site `1`. -/
private def cfg (a b : Fin 3) : LMCfg d3 := fun x => (![a, b] x : Fin 3)

-- Known answers: Marshall signs.
example : lmSign ({0} : Finset (Fin 2)) (cfg 1 0) = -1 := by
  simp [cfg, lmSign]

example : lmSign ({0} : Finset (Fin 2)) (cfg 0 1) = 1 := by
  simp [cfg, lmSign]

-- Known answer: no configuration of two spin-one sites has five lowerings.
example : IsEmpty (LMSector d3 5) := by
  refine ⟨fun c => ?_⟩
  have h := c.2
  have h0 := (c.1 0).2
  have h1 := (c.1 1).2
  simp only [Fin.sum_univ_two] at h
  simp only [d3] at h0 h1
  omega

private lemma dimer_hAB : ∀ x y : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj x y →
    (x ∈ ({0} : Finset (Fin 2)) ↔ y ∉ ({0} : Finset (Fin 2))) := by decide

-- Non-vacuity: Marshall-positive simple ground level of the `S^z = 0` sector.
example : ∃ u : LMSector d3 2 → ℝ,
    lmSectorHam (d := d3) ⊤ {0} (fun _ _ => 1) 2 *ᵥ u =
      groundEnergy (complexMatrix (lmSectorHam (d := d3) ⊤ {0} (fun _ _ => 1) 2)) • u ∧
    u ⟨(cfg 1 1), by simp [cfg, Fin.sum_univ_two]⟩ ≠ 0 := by
  obtain ⟨⟨u, -, hu, hpos⟩, -⟩ := lm_marshall_spin_s (d := d3) (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} dimer_hAB (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun _ => by norm_num [d3]) 2 (by simp [cfg, Fin.sum_univ_two])
  refine ⟨u, hu, fun h => ?_⟩
  have := hpos ⟨(cfg 1 1), by simp [cfg, Fin.sum_univ_two]⟩
  rw [h, mul_zero] at this
  exact lt_irrefl _ this
