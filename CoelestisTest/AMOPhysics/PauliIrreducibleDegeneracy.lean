import Coelestis.AMOPhysics.PauliIrreducibleDegeneracy

/-!
# Checks for the exact Pauli degeneracy (AM-62)

The ground Bohr level `E₀ = -m k² / (2 ℏ²)` with `L = A = 0` and `H = E₀` is a Pauli system on
any complex vector space. On `ℂ` it is irreducible and satisfies every hypothesis of the
headline theorem, which then gives dimension `1 = (0 + 1)²`. On `ℂ × ℂ` (two copies of the
ground level) it is not irreducible: the first axis is a proper invariant line. This is the
known counterexample to exact degeneracy without irreducibility, since `2` is not a square.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics.PauliIrreducibleDegeneracyTest

open PhyslibAlpha PhyslibAlpha.Hydrogen QuantumMechanics Constants Coelestis.AMOPhysics

/-- `2 m E₀ ℏ² + m² k² = 0` at the ground Bohr level. -/
lemma ground_scalar (Hy : HydrogenAtom 3) :
    (2 * Hy.m : ℂ) * (((Hy.energyLevel 0 : ℝ) : ℂ) * ((ℏ : ℝ) ^ 2 : ℂ)) +
      (Hy.m : ℂ) ^ 2 * (Hy.k : ℂ) ^ 2 = 0 := by
  have hℏ : ((ℏ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ℏ_pos.ne'
  simp only [HydrogenAtom.energyLevel_eq, HydrogenAtom.levelIndex_eq,
    HydrogenAtom.rydbergEnergy_eq]
  push_cast
  field_simp
  ring

/-- The ground Bohr level with vanishing `L` and `A`, on any complex vector space. -/
noncomputable def groundPauli (V : Type*) [AddCommGroup V] [Module ℂ V]
    (Hy : HydrogenAtom 3) : PauliSystem V Hy where
  L _ := 0
  A _ := 0
  H := ((Hy.energyLevel 0 : ℝ) : ℂ) • 1
  comm_L_L _ := by simp
  comm_L_A_self _ := by simp
  comm_L_A_succ _ := by simp
  comm_L_A_pred _ := by simp
  comm_A_A _ := by simp
  comm_H_L _ := by simp
  comm_H_A _ := by simp
  A_sq := by
    have hs := ground_scalar Hy
    simp only [mul_zero, Finset.sum_const_zero, zero_add, smul_mul_assoc, one_mul, smul_smul,
      ← add_smul]
    rw [hs, zero_smul]
  L_dot_A := by simp

/-- Non-vacuity: on `ℂ` the ground system satisfies every hypothesis of the headline theorem,
which then gives a one-dimensional Bohr level. -/
example (Hy : HydrogenAtom 3) (hk : Hy.k ≠ 0) :
    ∃ n : ℕ, Hy.energyLevel 0 = Hy.energyLevel n ∧ Module.finrank ℂ ℂ = (n + 1) ^ 2 := by
  have hIrr : PauliIrreducible (groundPauli ℂ Hy) := fun W _ _ => Ideal.eq_bot_or_top W
  exact pauli_irreducible_finrank_eq (groundPauli ℂ Hy)
    (HydrogenAtom.energyLevel_neg Hy (by norm_num) hk 0) rfl hIrr

/-- Known answer: two copies of the ground level are not irreducible. -/
example (Hy : HydrogenAtom 3) : ¬ PauliIrreducible (groundPauli (ℂ × ℂ) Hy) := by
  intro hIrr
  have hinv : ∀ _i : Fin 3, ∀ v ∈ Submodule.span ℂ {((1 : ℂ), (0 : ℂ))},
      (0 : Module.End ℂ (ℂ × ℂ)) v ∈ Submodule.span ℂ {((1 : ℂ), (0 : ℂ))} :=
    fun _ _ _ => Submodule.zero_mem _
  rcases hIrr (Submodule.span ℂ {((1 : ℂ), (0 : ℂ))}) hinv hinv with hbot | htop
  · have h := Submodule.span_singleton_eq_bot.mp hbot
    simp at h
  · have hmem : ((0 : ℂ), (1 : ℂ)) ∈ Submodule.span ℂ {((1 : ℂ), (0 : ℂ))} := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have := congrArg Prod.snd ha
    simp at this

end Coelestis.AMOPhysics.PauliIrreducibleDegeneracyTest
