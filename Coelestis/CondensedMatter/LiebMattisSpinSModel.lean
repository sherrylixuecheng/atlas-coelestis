import Coelestis.CondensedMatter.LiebMattisSpinRepresentation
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

private lemma agree_iff_update (x : V) (c b : LMCfg d) :
    (∀ z, z ≠ x → c z = b z) ↔ Function.update c x (b x) = b := by
  rw [Function.update_eq_iff]
  exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

private lemma sum_agree (x : V) (c : LMCfg d) (f : LMCfg d → ℝ) :
    (∑ b : LMCfg d, if ∀ z, z ≠ x → c z = b z then f b else 0) =
      ∑ i : Fin (d x), f (Function.update c x i) := by
  rw [← Finset.sum_filter]
  have hset : (univ.filter fun b : LMCfg d => ∀ z, z ≠ x → c z = b z) =
      univ.image (Function.update c x) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      exact ⟨b x, (agree_iff_update x c b).mp h⟩
    · rintro ⟨i, rfl⟩ z hz
      rw [Function.update_of_ne hz]
  rw [hset, sum_image]
  intro i _ j _ hij
  have := congrFun hij x
  simpa using this

/-- Products on one site multiply the single-site matrices. -/
theorem lm_siteOp_mul_same (x : V) (O₁ O₂ : Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    lmSiteOp d x O₁ * lmSiteOp d x O₂ = lmSiteOp d x (O₁ * O₂) := by
  ext c c'
  rw [Matrix.mul_apply]
  simp only [lmSiteOp, ite_mul, zero_mul]
  rw [sum_agree x c (fun b => O₁ (c x) (b x) *
    (if ∀ z, z ≠ x → b z = c' z then O₂ (b x) (c' x) else 0))]
  simp only [Function.update_self, Matrix.mul_apply]
  by_cases h : ∀ z, z ≠ x → c z = c' z
  · rw [if_pos h]
    apply sum_congr rfl
    intro i _
    rw [if_pos (fun z hz => by rw [Function.update_of_ne hz]; exact h z hz)]
  · rw [if_neg h]
    apply sum_eq_zero
    intro i _
    rw [if_neg (fun h' => h (fun z hz => by
      have := h' z hz; rwa [Function.update_of_ne hz] at this)), mul_zero]

/-- Entry of a product of operators on two different sites. -/
theorem lm_siteOp_mul_ne_apply {x y : V} (hxy : x ≠ y)
    (O₁ : Matrix (Fin (d x)) (Fin (d x)) ℝ) (O₂ : Matrix (Fin (d y)) (Fin (d y)) ℝ)
    (c c' : LMCfg d) :
    (lmSiteOp d x O₁ * lmSiteOp d y O₂) c c' =
      if ∀ z, z ≠ x → z ≠ y → c z = c' z then O₁ (c x) (c' x) * O₂ (c y) (c' y) else 0 := by
  rw [Matrix.mul_apply]
  simp only [lmSiteOp, ite_mul, zero_mul]
  rw [sum_agree x c (fun b => O₁ (c x) (b x) *
    (if ∀ z, z ≠ y → b z = c' z then O₂ (b y) (c' y) else 0))]
  simp only [Function.update_self, Function.update_of_ne hxy.symm]
  rw [Finset.sum_eq_single (c' x)]
  · by_cases h : ∀ z, z ≠ x → z ≠ y → c z = c' z
    · rw [if_pos h, if_pos]
      intro z hz
      by_cases hzx : z = x
      · subst hzx; rw [Function.update_self]
      · rw [Function.update_of_ne hzx]; exact h z hzx hz
    · rw [if_neg h, if_neg, mul_zero]
      intro h'
      apply h
      intro z hzx hzy
      have := h' z hzy
      rwa [Function.update_of_ne hzx] at this
  · intro i _ hi
    rw [if_neg, mul_zero]
    intro h'
    apply hi
    have := h' x hxy
    rwa [Function.update_self] at this
  · intro h; exact absurd (mem_univ _) h

/-- Operators on different sites commute. -/
theorem lm_siteOp_comm {x y : V} (hxy : x ≠ y)
    (O₁ : Matrix (Fin (d x)) (Fin (d x)) ℝ) (O₂ : Matrix (Fin (d y)) (Fin (d y)) ℝ) :
    lmSiteOp d x O₁ * lmSiteOp d y O₂ = lmSiteOp d y O₂ * lmSiteOp d x O₁ := by
  ext c c'
  rw [lm_siteOp_mul_ne_apply hxy, lm_siteOp_mul_ne_apply hxy.symm]
  have hiff : (∀ z, z ≠ x → z ≠ y → c z = c' z) ↔ (∀ z, z ≠ y → z ≠ x → c z = c' z) :=
    ⟨fun h z h1 h2 => h z h2 h1, fun h z h1 h2 => h z h2 h1⟩
  by_cases h : ∀ z, z ≠ x → z ≠ y → c z = c' z
  · rw [if_pos h, if_pos (hiff.mp h), mul_comm]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

theorem lm_siteOp_add (x : V) (O₁ O₂ : Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    lmSiteOp d x (O₁ + O₂) = lmSiteOp d x O₁ + lmSiteOp d x O₂ := by
  ext c c'
  simp only [lmSiteOp, Matrix.add_apply]
  split_ifs <;> simp

theorem lm_siteOp_sub (x : V) (O₁ O₂ : Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    lmSiteOp d x (O₁ - O₂) = lmSiteOp d x O₁ - lmSiteOp d x O₂ := by
  ext c c'
  simp only [lmSiteOp, Matrix.sub_apply]
  split_ifs <;> simp

theorem lm_siteOp_smul (x : V) (a : ℝ) (O : Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    lmSiteOp d x (a • O) = a • lmSiteOp d x O := by
  ext c c'
  simp only [lmSiteOp, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem lm_siteOp_one (x : V) : lmSiteOp d x (1 : Matrix (Fin (d x)) (Fin (d x)) ℝ) = 1 := by
  ext c c'
  simp only [lmSiteOp, Matrix.one_apply]
  by_cases h : c = c'
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd (funext fun z => by
        by_cases hz : z = x
        · subst hz; exact h2
        · exact h1 z hz) h
    · rfl
    · rfl

theorem lm_siteOp_transpose (x : V) (O : Matrix (Fin (d x)) (Fin (d x)) ℝ) :
    (lmSiteOp d x O)ᵀ = lmSiteOp d x Oᵀ := by
  ext c c'
  simp only [transpose_apply, lmSiteOp]
  have hiff : (∀ z, z ≠ x → c' z = c z) ↔ (∀ z, z ≠ x → c z = c' z) :=
    ⟨fun h z hz => (h z hz).symm, fun h z hz => (h z hz).symm⟩
  by_cases h : ∀ z, z ≠ x → c z = c' z
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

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

/-- Commutator of two sums of site operators that commute across different sites. -/
private lemma sum_commutator (A B : V → Matrix (LMCfg d) (LMCfg d) ℝ)
    (hAB : ∀ x y, x ≠ y → A x * B y = B y * A x) :
    (∑ x, A x) * (∑ y, B y) - (∑ y, B y) * (∑ x, A x) = ∑ x, (A x * B x - B x * A x) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun y x => B y * A x),
    ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
  · intro y _ hyx
    rw [hAB x y (Ne.symm hyx), sub_self]
  · intro h; exact absurd (mem_univ _) h

theorem lm_totMinus_eq : lmTotMinus d = (lmTotPlus d)ᵀ := by
  simp only [lmTotMinus, lmTotPlus, Matrix.transpose_sum, lm_siteOp_transpose, spinMinus]

/-- **Total su(2): `[S⁺, S⁻] = 2 S^z`.** -/
theorem lm_tot_plus_minus :
    lmTotPlus d * lmTotMinus d - lmTotMinus d * lmTotPlus d = (2 : ℝ) • lmTotZ d := by
  unfold lmTotPlus lmTotMinus lmTotZ
  rw [sum_commutator _ _ (fun x y hxy => lm_siteOp_comm hxy _ _), Finset.smul_sum]
  apply sum_congr rfl
  intro x _
  rw [lm_siteOp_mul_same, lm_siteOp_mul_same, ← lm_siteOp_sub, spin_plus_minus_commutator,
    lm_siteOp_smul]

/-- **Total su(2): `[S^z, S⁺] = S⁺`.** -/
theorem lm_tot_z_plus : lmTotZ d * lmTotPlus d - lmTotPlus d * lmTotZ d = lmTotPlus d := by
  unfold lmTotPlus lmTotZ
  rw [sum_commutator _ _ (fun x y hxy => lm_siteOp_comm hxy _ _)]
  apply sum_congr rfl
  intro x _
  rw [lm_siteOp_mul_same, lm_siteOp_mul_same, ← lm_siteOp_sub, spin_z_plus_commutator]

/-- **Total su(2): `[S^z, S⁻] = -S⁻`.** -/
theorem lm_tot_z_minus : lmTotZ d * lmTotMinus d - lmTotMinus d * lmTotZ d = -lmTotMinus d := by
  unfold lmTotMinus lmTotZ
  rw [sum_commutator _ _ (fun x y hxy => lm_siteOp_comm hxy _ _), ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  rw [lm_siteOp_mul_same, lm_siteOp_mul_same, ← lm_siteOp_sub, spin_z_minus_commutator]
  ext c c'
  simp only [lmSiteOp, Matrix.neg_apply]
  split_ifs <;> simp

/-- The spin exchange on a bond. -/
noncomputable def lmBond (x y : V) : Matrix (LMCfg d) (LMCfg d) ℝ :=
  lmSiteOp d x (spinZ (d x)) * lmSiteOp d y (spinZ (d y)) +
    (1 / 2 : ℝ) • (lmSiteOp d x (spinPlus (d x)) * lmSiteOp d y (spinMinus (d y)) +
      lmSiteOp d x (spinMinus (d x)) * lmSiteOp d y (spinPlus (d y)))

/-- The spin-S Heisenberg Hamiltonian `Σ_{x ∈ A, x ~ y} J x y S_x · S_y`. -/
noncomputable def lmHeisenberg (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    Matrix (LMCfg d) (LMCfg d) ℝ :=
  ∑ p ∈ spinBonds G A, J p.1 p.2 • lmBond (d := d) p.1 p.2

private lemma siteOp_neg (w : V) (O : Matrix (Fin (d w)) (Fin (d w)) ℝ) :
    lmSiteOp d w (-O) = -lmSiteOp d w O := by
  ext c c'; simp only [lmSiteOp, Matrix.neg_apply]; split_ifs <;> simp

private lemma site_comm_rel (w : V) (O₁ O₂ O₃ : Matrix (Fin (d w)) (Fin (d w)) ℝ)
    (h : O₁ * O₂ - O₂ * O₁ = O₃) :
    lmSiteOp d w O₁ * lmSiteOp d w O₂ - lmSiteOp d w O₂ * lmSiteOp d w O₁ = lmSiteOp d w O₃ := by
  rw [lm_siteOp_mul_same, lm_siteOp_mul_same, ← lm_siteOp_sub, h]

/-- A bond exchange commutes with every operator on a third site. -/
private lemma bond_commute_other {x y z : V} (hzx : z ≠ x) (hzy : z ≠ y)
    (Oz : Matrix (Fin (d z)) (Fin (d z)) ℝ) :
    Commute (lmBond (d := d) x y) (lmSiteOp d z Oz) := by
  have cx : ∀ O : Matrix (Fin (d x)) (Fin (d x)) ℝ, Commute (lmSiteOp d x O) (lmSiteOp d z Oz) :=
    fun O => lm_siteOp_comm (Ne.symm hzx) O Oz
  have cy : ∀ O : Matrix (Fin (d y)) (Fin (d y)) ℝ, Commute (lmSiteOp d y O) (lmSiteOp d z Oz) :=
    fun O => lm_siteOp_comm (Ne.symm hzy) O Oz
  unfold lmBond
  exact ((cx _).mul_left (cy _)).add_left
    ((((cx _).mul_left (cy _)).add_left ((cx _).mul_left (cy _))).smul_left _)

/-- Ring-level bond identity: with `x`-operators commuting with `y`-operators and the su(2)
relations on each site, the doubled exchange `2 Z_x Z_y + P_x M_y + M_x P_y` commutes with
`P_x + P_y` and `Z_x + Z_y`. -/
private lemma bond_ring {R : Type*} [Ring R] (Px Mx Zx Py My Zy : R)
    (cPxPy : Px * Py - Py * Px = 0) (cPxMy : Px * My - My * Px = 0)
    (cPxZy : Px * Zy - Zy * Px = 0) (cMxPy : Mx * Py - Py * Mx = 0)
    (cMxZy : Mx * Zy - Zy * Mx = 0) (cZxPy : Zx * Py - Py * Zx = 0)
    (cZxMy : Zx * My - My * Zx = 0) (cZxZy : Zx * Zy - Zy * Zx = 0)
    (e1 : Zx * Px - Px * Zx - Px = 0) (e2 : Zy * Py - Py * Zy - Py = 0)
    (e3 : Px * Mx - Mx * Px - (Zx + Zx) = 0) (e4 : Py * My - My * Py - (Zy + Zy) = 0)
    (e5 : Zx * Mx - Mx * Zx + Mx = 0) (e6 : Zy * My - My * Zy + My = 0) :
    Commute (Zx * Zy + Zx * Zy + (Px * My + Mx * Py)) (Px + Py) ∧
      Commute (Zx * Zy + Zx * Zy + (Px * My + Mx * Py)) (Zx + Zy) := by
  constructor
  · have key : (Zx * Zy + Zx * Zy + (Px * My + Mx * Py)) * (Px + Py) -
        (Px + Py) * (Zx * Zy + Zx * Zy + (Px * My + Mx * Py)) =
        (-(Zx * (Px * Zy - Zy * Px)) + (Zx * Px - Px * Zx - Px) * Zy +
            Zx * (Zy * Py - Py * Zy - Py) + (Zx * Py - Py * Zx) * Zy) +
          (-(Zx * (Px * Zy - Zy * Px)) + (Zx * Px - Px * Zx - Px) * Zy +
            Zx * (Zy * Py - Py * Zy - Py) + (Zx * Py - Py * Zx) * Zy) +
          (-(Px * (Px * My - My * Px)) - Px * (Py * My - My * Py - (Zy + Zy)) +
            (Px * Py - Py * Px) * My - Mx * (Px * Py - Py * Px) -
            (Px * Mx - Mx * Px - (Zx + Zx)) * Py + (Mx * Py - Py * Mx) * Py) := by
      noncomm_ring
    rw [cPxPy, cPxMy, cPxZy, cMxPy, cZxPy, e1, e2, e3, e4] at key
    simp only [mul_zero, zero_mul, neg_zero, add_zero, sub_zero] at key
    exact sub_eq_zero.mp key
  · have key : (Zx * Zy + Zx * Zy + (Px * My + Mx * Py)) * (Zx + Zy) -
        (Zx + Zy) * (Zx * Zy + Zx * Zy + (Px * My + Mx * Py)) =
        (-(Zx * (Zx * Zy - Zy * Zx)) + (Zx * Zy - Zy * Zx) * Zy) +
          (-(Zx * (Zx * Zy - Zy * Zx)) + (Zx * Zy - Zy * Zx) * Zy) +
          (-(Px * (Zx * My - My * Zx)) - (Zx * Px - Px * Zx - Px) * My -
            Px * (Zy * My - My * Zy + My) + (Px * Zy - Zy * Px) * My) +
          (-(Mx * (Zx * Py - Py * Zx)) - (Zx * Mx - Mx * Zx + Mx) * Py -
            Mx * (Zy * Py - Py * Zy - Py) + (Mx * Zy - Zy * Mx) * Py) := by
      noncomm_ring
    rw [cZxZy, cZxMy, cPxZy, cZxPy, cMxZy, e1, e2, e5, e6] at key
    simp only [mul_zero, zero_mul, neg_zero, add_zero, sub_zero] at key
    exact sub_eq_zero.mp key

/-- A bond exchange commutes with the two-site raising operator and `S^z`. -/
private lemma bond_commute_pair {x y : V} (hxy : x ≠ y) :
    Commute (lmBond (d := d) x y)
        (lmSiteOp d x (spinPlus (d x)) + lmSiteOp d y (spinPlus (d y))) ∧
      Commute (lmBond (d := d) x y)
        (lmSiteOp d x (spinZ (d x)) + lmSiteOp d y (spinZ (d y))) := by
  have hc : ∀ (Ox : Matrix (Fin (d x)) (Fin (d x)) ℝ) (Oy : Matrix (Fin (d y)) (Fin (d y)) ℝ),
      lmSiteOp d x Ox * lmSiteOp d y Oy - lmSiteOp d y Oy * lmSiteOp d x Ox = 0 :=
    fun Ox Oy => sub_eq_zero.mpr (lm_siteOp_comm hxy Ox Oy)
  have sPMx := site_comm_rel x _ _ _ (spin_plus_minus_commutator (d x))
  have sPMy := site_comm_rel y _ _ _ (spin_plus_minus_commutator (d y))
  have sZPx := site_comm_rel x _ _ _ (spin_z_plus_commutator (d x))
  have sZPy := site_comm_rel y _ _ _ (spin_z_plus_commutator (d y))
  have sZMx := site_comm_rel x _ _ _ (spin_z_minus_commutator (d x))
  have sZMy := site_comm_rel y _ _ _ (spin_z_minus_commutator (d y))
  rw [lm_siteOp_smul, two_smul] at sPMx sPMy
  rw [siteOp_neg] at sZMx sZMy
  have h := bond_ring (lmSiteOp d x (spinPlus (d x))) (lmSiteOp d x (spinMinus (d x)))
    (lmSiteOp d x (spinZ (d x))) (lmSiteOp d y (spinPlus (d y)))
    (lmSiteOp d y (spinMinus (d y))) (lmSiteOp d y (spinZ (d y)))
    (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (hc _ _)
    (by rw [sZPx, sub_self]) (by rw [sZPy, sub_self]) (by rw [sPMx, sub_self])
    (by rw [sPMy, sub_self]) (by rw [sZMx, neg_add_cancel]) (by rw [sZMy, neg_add_cancel])
  have hB : lmBond (d := d) x y = (1 / 2 : ℝ) •
      (lmSiteOp d x (spinZ (d x)) * lmSiteOp d y (spinZ (d y)) +
        lmSiteOp d x (spinZ (d x)) * lmSiteOp d y (spinZ (d y)) +
        (lmSiteOp d x (spinPlus (d x)) * lmSiteOp d y (spinMinus (d y)) +
          lmSiteOp d x (spinMinus (d x)) * lmSiteOp d y (spinPlus (d y)))) := by
    unfold lmBond
    rw [smul_add (1 / 2 : ℝ) (_ + _), ← two_smul ℝ, smul_smul]
    norm_num
  rw [hB]
  exact ⟨h.1.smul_left _, h.2.smul_left _⟩

private lemma split_sum {x y : V} (hxy : x ≠ y) (O : (w : V) → Matrix (Fin (d w)) (Fin (d w)) ℝ) :
    ∑ w, lmSiteOp d w (O w) = (lmSiteOp d x (O x) + lmSiteOp d y (O y)) +
      ∑ w ∈ (univ.erase x).erase y, lmSiteOp d w (O w) := by
  rw [← Finset.add_sum_erase _ _ (mem_univ x),
    ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hxy, mem_univ y⟩)]
  abel

private lemma bond_commute_total {x y : V} (hxy : x ≠ y)
    (O : (w : V) → Matrix (Fin (d w)) (Fin (d w)) ℝ)
    (hpair : Commute (lmBond (d := d) x y) (lmSiteOp d x (O x) + lmSiteOp d y (O y))) :
    Commute (lmBond (d := d) x y) (∑ w, lmSiteOp d w (O w)) := by
  rw [split_sum hxy O]
  refine hpair.add_right (Commute.sum_right _ _ _ fun w hw => ?_)
  obtain ⟨hwy, hw'⟩ := mem_erase.mp hw
  exact bond_commute_other (mem_erase.mp hw').1 hwy (O w)

private lemma bond_adj {G : SimpleGraph V} {A : Finset V} {p : V × V} (hp : p ∈ spinBonds G A) :
    G.Adj p.1 p.2 := by
  classical
  exact (mem_filter.mp hp).2.2

/-- **The spin-S Heisenberg Hamiltonian commutes with the total raising operator.** -/
theorem lm_heisenberg_commute_plus (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    lmHeisenberg (d := d) G A J * lmTotPlus d = lmTotPlus d * lmHeisenberg (d := d) G A J := by
  unfold lmHeisenberg
  refine Commute.sum_left _ _ _ fun p hp => ?_
  have hne := (bond_adj hp).ne
  exact (bond_commute_total hne (fun w => spinPlus (d w)) (bond_commute_pair hne).1).smul_left _

/-- **The spin-S Heisenberg Hamiltonian commutes with the total `S^z`.** -/
theorem lm_heisenberg_commute_z (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    lmHeisenberg (d := d) G A J * lmTotZ d = lmTotZ d * lmHeisenberg (d := d) G A J := by
  unfold lmHeisenberg
  refine Commute.sum_left _ _ _ fun p hp => ?_
  have hne := (bond_adj hp).ne
  exact (bond_commute_total hne (fun w => spinZ (d w)) (bond_commute_pair hne).2).smul_left _

end

end Coelestis.CondensedMatter
