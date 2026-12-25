import Coelestis.CondensedMatter.LiebMattisSpinSModel

/-!
CD-22 · Checks of the many-site spin-S model.

Known answers on two spin-one sites (`d x = 3`):
* the all-top configuration `(0, 0)` has total `S^z = 1 + 1 = 2`;
* the exchange `S_0 · S_1` has diagonal entry `1` on `(0, 0)` (`m_0 m_1 = 1`);
* `S⁺_0 S⁻_1` takes `(1, 0)` to `(0, 1)` with amplitude `√2 · √2 = 2`, so the bond
  `S_0 · S_1` has entry `1` between them.

Non-vacuity: the commutation theorems apply to the antiferromagnetic spin-one dimer, and the
total-spin relation `[S⁺, S⁻] = 2 S^z` gives the diagonal entry `4` on the top state.
-/

set_option autoImplicit false
open Matrix Finset QM.ManyBody Coelestis.CondensedMatter

private abbrev d3 : Fin 2 → ℕ := fun _ => 3

/-- The configuration with lowering counts `a` on site `0` and `b` on site `1`. -/
private def cfg (a b : Fin 3) : LMCfg d3 := fun x => (![a, b] x : Fin 3)

private def top : LMCfg d3 := (cfg 0 0)
private def c10 : LMCfg d3 := (cfg 1 0)
private def c01 : LMCfg d3 := (cfg 0 1)

-- Known answer: total `S^z` of the all-top spin-one dimer is `2`.
example : lmTotZ d3 top top = 2 := by
  simp only [lmTotZ, Matrix.sum_apply, Fin.sum_univ_two, lmSiteOp, spinZ, top, cfg]
  simp
  norm_num

-- Known answer: the diagonal exchange entry on `(0, 0)` is `1 · 1 = 1`.
example : lmBond (d := d3) 0 1 top top = 1 := by
  rw [lmBond, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply,
    lm_siteOp_mul_ne_apply (by decide), lm_siteOp_mul_ne_apply (by decide),
    lm_siteOp_mul_ne_apply (by decide)]
  simp [cfg, spinZ, spinPlus, spinMinus, top]
  norm_num

-- Known answer: the exchange entry between `(0, 1)` and `(1, 0)` is `½ · √2 · √2 = 1`.
example : lmBond (d := d3) 0 1 c01 c10 = 1 := by
  rw [lmBond, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply,
    lm_siteOp_mul_ne_apply (by decide), lm_siteOp_mul_ne_apply (by decide),
    lm_siteOp_mul_ne_apply (by decide)]
  simp [cfg, spinZ, spinPlus, spinMinus, c01, c10]
  norm_num

-- Non-vacuity: the antiferromagnetic spin-one dimer Hamiltonian commutes with `S⁺` and `S^z`.
example : lmHeisenberg (d := d3) ⊤ {0} (fun _ _ => 1) * lmTotPlus d3 =
      lmTotPlus d3 * lmHeisenberg (d := d3) ⊤ {0} (fun _ _ => 1) ∧
    lmHeisenberg (d := d3) ⊤ {0} (fun _ _ => 1) * lmTotZ d3 =
      lmTotZ d3 * lmHeisenberg (d := d3) ⊤ {0} (fun _ _ => 1) :=
  ⟨lm_heisenberg_commute_plus _ _ _, lm_heisenberg_commute_z _ _ _⟩

-- Derived known answer: `([S⁺, S⁻])_{top,top} = 2 · 2 = 4` on the spin-one dimer.
example : (lmTotPlus d3 * lmTotMinus d3 - lmTotMinus d3 * lmTotPlus d3) top top = 4 := by
  rw [lm_tot_plus_minus, Matrix.smul_apply, smul_eq_mul]
  simp only [lmTotZ, Matrix.sum_apply, Fin.sum_univ_two, lmSiteOp, spinZ, top, cfg]
  simp
  norm_num
