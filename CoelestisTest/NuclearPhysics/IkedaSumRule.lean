import Coelestis.NuclearPhysics.IkedaSumRule

/-!
# Tests for NP-19 · Fermi and Gamow–Teller (Ikeda) sum rules

One orbital (`K = 1`), so four modes: `0 = p↑`, `1 = n↑`, `2 = p↓`, `3 = n↓` (`label4`).
The state `ψ = c_{n↑}† |0⟩` is a single spin-up neutron.

1. **The hypotheses can hold together**: `ψ` is normalized, `N̂ ψ = 1 · ψ` and `Ẑ ψ = 0 · ψ`, so
   `fermi_sum_rule` and `ikeda_sum_rule` apply with `N = 1`, `Z = 0`.
2. **Known answers computed directly** (not through the sum rules), for every orthonormal basis of
   final states: the Fermi strengths are `S_F(β⁻) = 1` (`n↑ → p↑`) and `S_F(β⁺) = 0`; the
   Gamow–Teller strengths summed over `μ` are `S_GT(β⁻) = 3` (`σ_x`, `σ_y` flip the spin, `σ_z`
   keeps it) and `S_GT(β⁺) = 0`. They agree with `N − Z = 1` and `3 (N − Z) = 3`.
3. **Known answer for the convention**: `t₊ = |p⟩⟨n|` maps the NP-03 neutron to the proton.
-/

namespace Coelestis.NuclearPhysics.Test

open Matrix Complex QM.ManyBody
open scoped Kronecker InnerProductSpace

/-- Four modes of one orbital: `0 = p↑`, `1 = n↑`, `2 = p↓`, `3 = n↓`. -/
def label4 : Fin 4 ≃ NucleonLabel 1 where
  toFun := ![(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1)]
  invFun x := ⟨2 * x.2.1.val + x.2.2.val, by omega⟩
  left_inv := by decide
  right_inv := by decide

theorem label4_0 : label4 0 = (0, 0, 0) := rfl
theorem label4_1 : label4 1 = (0, 0, 1) := rfl
theorem label4_2 : label4 2 = (0, 1, 0) := rfl
theorem label4_3 : label4 3 = (0, 1, 1) := rfl

/-- A single spin-up neutron, `c_{n↑}† |0⟩`. -/
noncomputable def oneNeutron : Fock 4 := EuclideanSpace.single ({1} : Finset (Fin 4)) (1 : ℂ)

/-- A one-body operator acts on the one-particle state `c_a† |0⟩` as its matrix. -/
theorem oneBody_single {M : ℕ} (m : Matrix (Fin M) (Fin M) ℂ) (a : Fin M) :
    toFockCLM (oneBody m) (EuclideanSpace.single ({a} : Finset (Fin M)) (1 : ℂ)) =
      ∑ b, m b a • EuclideanSpace.single ({b} : Finset (Fin M)) (1 : ℂ) := by
  have hslater : ∀ i : Fin M, slaterVec ![i] = Pi.single ({i} : Finset (Fin M)) (1 : ℂ) := by
    intro i
    rw [slaterVec_succ, slaterVec_zero, cre_mulVec_single]
    simp [jwSign, below]
  have hupd : ∀ i : Fin M, Function.update ![a] (0 : Fin 1) i = ![i] := by
    intro i; funext k; fin_cases k; simp
  have hmv : oneBody m *ᵥ Pi.single ({a} : Finset (Fin M)) (1 : ℂ) =
      ∑ b, m b a • Pi.single ({b} : Finset (Fin M)) (1 : ℂ) := by
    rw [← hslater, oneBody_mulVec_slaterVec]
    simp [hupd, hslater]
  change WithLp.toLp 2 (oneBody m *ᵥ Pi.single ({a} : Finset (Fin M)) (1 : ℂ)) = _
  rw [hmv]
  ext u
  simp [Pi.single_apply]

/-- Norm of a combination of one-particle states: `‖Σ_b c_b c_b† |0⟩‖² = Σ_b |c_b|²`. -/
theorem norm_sq_sum_single {M : ℕ} (c : Fin M → ℂ) :
    ‖∑ b, c b • EuclideanSpace.single ({b} : Finset (Fin M)) (1 : ℂ)‖ ^ 2 = ∑ b, ‖c b‖ ^ 2 := by
  have hv : Orthonormal ℂ fun b : Fin M => EuclideanSpace.single ({b} : Finset (Fin M)) (1 : ℂ) :=
    EuclideanSpace.orthonormal_single.comp _ (Finset.singleton_injective)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_smul_left, hv.inner_right_fintype, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp

/-- The strength from `oneNeutron`, for any orthonormal basis, is a sum over the four modes. -/
theorem strength_oneNeutron {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Fock 4))
    (s t : Matrix (Fin 2) (Fin 2) ℂ) :
    transitionStrength b (nucleonOneBody label4 s t) oneNeutron =
      ∑ x : Fin 4, ‖s (label4 x).2.1 0 * t (label4 x).2.2 1‖ ^ 2 := by
  rw [transitionStrength, b.sum_sq_norm_inner_right, nucleonOneBody, oneNeutron, oneBody_single,
    norm_sq_sum_single]
  refine Finset.sum_congr rfl fun x _ => ?_
  fin_cases x <;> simp [kroneckerMap_apply, label4_0, label4_1, label4_2, label4_3]

/-- **Convention.** `t₊` maps the NP-03 neutron `(0, 1)` to the proton `(1, 0)`. -/
example : isospinRaise *ᵥ neutronState = protonState := by
  rw [isospinRaise_lower_eq.1]
  ext a; fin_cases a <;> simp [neutronState, protonState, Matrix.mulVec, dotProduct]

/-- **Non-vacuity.** `oneNeutron` is normalized, with `N = 1` and `Z = 0`. -/
theorem oneNeutron_hypotheses :
    ‖oneNeutron‖ = 1 ∧
      toFockCLM (neutronNumber label4) oneNeutron = ((1 : ℕ) : ℂ) • oneNeutron ∧
      toFockCLM (protonNumber label4) oneNeutron = ((0 : ℕ) : ℂ) • oneNeutron := by
  refine ⟨by simp [oneNeutron], ?_, ?_⟩
  · rw [neutronNumber, nucleonOneBody, oneNeutron, oneBody_single,
      Fin.sum_univ_four]
    simp only [submatrix_apply]
    rw [label4_0, label4_1, label4_2, label4_3]
    simp [kroneckerMap_apply, neutronProjector]
  · rw [protonNumber, nucleonOneBody, oneNeutron, oneBody_single,
      Fin.sum_univ_four]
    simp only [submatrix_apply]
    rw [label4_0, label4_1, label4_2, label4_3]
    simp [kroneckerMap_apply, protonProjector]

/-- **Known answer.** One neutron: `S_F(β⁻) = 1`, `S_F(β⁺) = 0`. -/
theorem oneNeutron_fermi {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Fock 4)) :
    transitionStrength b (fermiRaise label4) oneNeutron = 1 ∧
      transitionStrength b (fermiLower label4) oneNeutron = 0 := by
  rw [fermiRaise, fermiLower, strength_oneNeutron, strength_oneNeutron, Fin.sum_univ_four,
    Fin.sum_univ_four, label4_0, label4_1, label4_2, label4_3, isospinRaise_lower_eq.1,
    isospinRaise_lower_eq.2]
  simp

/-- **Known answer.** One neutron: `Σ_μ S_GT^μ(β⁻) = 3`, `Σ_μ S_GT^μ(β⁺) = 0`. -/
theorem oneNeutron_gamowTeller {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Fock 4)) :
    ∑ μ, transitionStrength b (gamowTellerRaise label4 μ) oneNeutron = 3 ∧
      ∑ μ, transitionStrength b (gamowTellerLower label4 μ) oneNeutron = 0 := by
  simp only [gamowTellerRaise, gamowTellerLower, strength_oneNeutron, Fin.sum_univ_three]
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
    Fin.sum_univ_four, Fin.sum_univ_four, label4_0, label4_1, label4_2, label4_3,
    isospinRaise_lower_eq.1, isospinRaise_lower_eq.2]
  simp [pauli]
  norm_num

/-- The direct known answers agree with the sum rules at `N = 1`, `Z = 0`. -/
example {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Fock 4)) :
    transitionStrength b (fermiRaise label4) oneNeutron -
        transitionStrength b (fermiLower label4) oneNeutron = (1 : ℕ) - (0 : ℕ) ∧
      ∑ μ, transitionStrength b (gamowTellerRaise label4 μ) oneNeutron -
        ∑ μ, transitionStrength b (gamowTellerLower label4 μ) oneNeutron =
          3 * (((1 : ℕ) : ℝ) - (0 : ℕ)) :=
  ⟨fermi_sum_rule label4 b oneNeutron 1 0 oneNeutron_hypotheses.1 oneNeutron_hypotheses.2.1
      oneNeutron_hypotheses.2.2,
    ikeda_sum_rule label4 b oneNeutron 1 0 oneNeutron_hypotheses.1 oneNeutron_hypotheses.2.1
      oneNeutron_hypotheses.2.2⟩

end Coelestis.NuclearPhysics.Test
