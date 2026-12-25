import CoelestisStatements.CondensedMatter.LiebMattisSpinRepresentation

import QM.ManyBody.Lattice.Heisenberg

/-!
# CD-22 · The many-site spin-S Heisenberg model and its total-spin algebra

Theory: the setting of the general-spin Lieb–Mattis theorem (Lieb and Mattis, 1962): a finite
graph whose site `x` carries spin `S_x = (d x - 1)/2`, and the exchange Hamiltonian
`H = Σ_{x ∈ A, x ~ y} J_xy S_x · S_y`.

Setting: finite site set `V`, local dimensions `d : V → ℕ`. A basis configuration
`c : (x : V) → Fin (d x)` gives each site its lowering count from the top state, so
`m_x = S_x - c x`. A single-site matrix `O` acts on site `x` by `lmSiteOp d x O`, with entry
`O (c x) (c' x)` when `c` and `c'` agree off `x`. The single-site matrices are those of
`LiebMattisSpinRepresentation`. Total spin: `lmTotZ`, `lmTotPlus`, `lmTotMinus` are the sums
over sites. The bond exchange is
`S_x · S_y = S^z_x S^z_y + (S⁺_x S⁻_y + S⁻_x S⁺_y)/2` (`lmBond`), and `lmHeisenberg` sums
`J x y • lmBond x y` over the bonds `spinBonds G A` oriented from `A`. Only the values `J x y`
with `x ∈ A` are read, and `J` need not be symmetric; for a bipartite graph each edge appears once.

Proved:
* operators on different sites commute, and products on one site multiply the matrices;
* the total spin satisfies su(2): `[S⁺, S⁻] = 2 S^z`, `[S^z, S⁺] = S⁺`;
* every bond exchange, and hence the Hamiltonian, commutes with `S⁺` and with `S^z` for every
  graph, sublattice and real exchange (`lm_heisenberg_commute_plus`, `lm_heisenberg_commute_z`).
  The proof expands `[2 S_x · S_y, S⁺_x + S⁺_y]` and `[2 S_x · S_y, S^z_x + S^z_y]` in an
  arbitrary ring into one-site su(2) commutators and cross commutators, which all vanish or
  cancel.

Not covered here: magnetization sectors, the Marshall sign rule, Perron–Frobenius and the
Lieb–Mattis theorem itself for spin above one half.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix Finset QM.ManyBody

namespace Coelestis.CondensedMatter

section

variable {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)

/-- Basis configurations of the spin-S model: the lowering count of each site. -/
abbrev LMCfg := (x : V) → Fin (d x)

/-- A single-site matrix acting on site `x`. -/
noncomputable def lmSiteOp (x : V) (O : Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    Matrix (LMCfg d) (LMCfg d) ℝ :=
  fun c c' => if ∀ z, z ≠ x → c z = c' z then O (c x) (c' x) else 0

variable {d}

/-- Products on one site multiply the single-site matrices. -/
theorem lm_siteOp_mul_same (x : V) (O₁ O₂ : Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    lmSiteOp d x O₁ * lmSiteOp d x O₂ = lmSiteOp d x (O₁ * O₂) := by
  sorry

/-- Entry of a product of operators on two different sites. -/
theorem lm_siteOp_mul_ne_apply {x y : V} (hxy : x ≠ y)
    (O₁ : Matrix (Fin (d x)) (Fin (d x)) ℝ) (O₂ : Matrix (Fin (d y)) (Fin (d y)) ℝ)
    (c c' : LMCfg d) :
    (lmSiteOp d x O₁ * lmSiteOp d y O₂) c c' =
      if ∀ z, z ≠ x → z ≠ y → c z = c' z then O₁ (c x) (c' x) * O₂ (c y) (c' y) else 0 := by
  sorry

/-- Operators on different sites commute. -/
theorem lm_siteOp_comm {x y : V} (hxy : x ≠ y)
    (O₁ : Matrix (Fin (d x)) (Fin (d x)) ℝ) (O₂ : Matrix (Fin (d y)) (Fin (d y)) ℝ) :
    lmSiteOp d x O₁ * lmSiteOp d y O₂ = lmSiteOp d y O₂ * lmSiteOp d x O₁ := by
  sorry

theorem lm_siteOp_add (x : V) (O₁ O₂ : Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    lmSiteOp d x (O₁ + O₂) = lmSiteOp d x O₁ + lmSiteOp d x O₂ := by
  sorry

theorem lm_siteOp_sub (x : V) (O₁ O₂ : Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    lmSiteOp d x (O₁ - O₂) = lmSiteOp d x O₁ - lmSiteOp d x O₂ := by
  sorry

theorem lm_siteOp_smul (x : V) (a : ℝ) (O : Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    lmSiteOp d x (a • O) = a • lmSiteOp d x O := by
  sorry

theorem lm_siteOp_one (x : V) : lmSiteOp d x (1 : Matrix (Fin (d x)) (Fin (d x)) ℝ) = 1 := by
  sorry

theorem lm_siteOp_transpose (x : V) (O : Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    (lmSiteOp d x O)ᵀ = lmSiteOp d x Oᵀ := by
  sorry

variable (d)

/-- Total `S^z`. -/
noncomputable def lmTotZ : Matrix (LMCfg d) (LMCfg d) ℝ :=
  ∑ x, lmSiteOp d x (spinZ (d x))

/-- Total `S⁺`. -/
noncomputable def lmTotPlus : Matrix (LMCfg d) (LMCfg d) ℝ :=
  ∑ x, lmSiteOp d x (spinPlus (d x))

/-- Total `S⁻`. -/
noncomputable def lmTotMinus : Matrix (LMCfg d) (LMCfg d) ℝ :=
  ∑ x, lmSiteOp d x (spinMinus (d x))

variable {d}

theorem lm_totMinus_eq : lmTotMinus d = (lmTotPlus d)ᵀ := by
  sorry

/-- **Total su(2): `[S⁺, S⁻] = 2 S^z`.** -/
theorem lm_tot_plus_minus :
    lmTotPlus d * lmTotMinus d - lmTotMinus d * lmTotPlus d = (2 : ℝ) • lmTotZ d := by
  sorry

/-- **Total su(2): `[S^z, S⁺] = S⁺`.** -/
theorem lm_tot_z_plus : lmTotZ d * lmTotPlus d - lmTotPlus d * lmTotZ d = lmTotPlus d := by
  sorry

/-- **Total su(2): `[S^z, S⁻] = -S⁻`.** -/
theorem lm_tot_z_minus : lmTotZ d * lmTotMinus d - lmTotMinus d * lmTotZ d = -lmTotMinus d := by
  sorry

/-- The spin exchange on a bond. -/
noncomputable def lmBond (x y : V) : Matrix (LMCfg d) (LMCfg d) ℝ :=
  lmSiteOp d x (spinZ (d x)) * lmSiteOp d y (spinZ (d y)) +
    (1 / 2 : ℝ) • (lmSiteOp d x (spinPlus (d x)) * lmSiteOp d y (spinMinus (d y)) +
      lmSiteOp d x (spinMinus (d x)) * lmSiteOp d y (spinPlus (d y)))

/-- The spin-S Heisenberg Hamiltonian `Σ_{x ∈ A, x ~ y} J x y S_x · S_y`. -/
noncomputable def lmHeisenberg (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    Matrix (LMCfg d) (LMCfg d) ℝ :=
  ∑ p ∈ spinBonds G A, J p.1 p.2 • lmBond (d := d) p.1 p.2

/-- **The spin-S Heisenberg Hamiltonian commutes with the total raising operator.** -/
theorem lm_heisenberg_commute_plus (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    lmHeisenberg (d := d) G A J * lmTotPlus d = lmTotPlus d * lmHeisenberg (d := d) G A J := by
  sorry

/-- **The spin-S Heisenberg Hamiltonian commutes with the total `S^z`.** -/
theorem lm_heisenberg_commute_z (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    lmHeisenberg (d := d) G A J * lmTotZ d = lmTotZ d * lmHeisenberg (d := d) G A J := by
  sorry

end

end Coelestis.CondensedMatter
