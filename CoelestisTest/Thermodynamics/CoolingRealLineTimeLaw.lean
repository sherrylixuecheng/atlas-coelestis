import Coelestis.Thermodynamics.CoolingRealLineTimeLaw
import CoelestisTest.Thermodynamics.CoolingRealLineWeight

set_option autoImplicit false
open Finset MeasureTheory
open scoped Kronecker Matrix MatrixOrder ComplexOrder

namespace Coelestis.Thermodynamics

/-! Round 19 tests. -/

/-- Known answer: with `D = {0}`, `V_0 = 1` the reduced map is the identity on any joint space. -/
theorem r19_identity_output {Y : Type*} [Fintype Y] [DecidableEq Y] (M : Matrix Y Y ℂ) :
    moRealOutput ({0} : Finset ℝ) (fun _ => (1 : Matrix Y Y ℂ)) r14Psi M = M := by
  rw [mo_real_output_kernel, Finset.sum_singleton, Finset.sum_singleton, r14_coeff_diag]
  simp

/-- A diagonal system state times the bath Gibbs state has quantum excited population equal to
the round-2 excited population after the identity transition. -/
theorem r19_excited_diag {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (G : Finset σ) (lam : σ → ℝ) (β : ℝ) (E : ι → ℝ) :
    moQuantumExcited G (Matrix.diagonal (fun s => (lam s : ℂ)) ⊗ₖ moBathGibbs β E) =
      moFinalExcited β lam E G 1 := by
  rw [mo_quantum_excited_eq_sum, moFinalExcited]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y (fun x _ hx => by rw [Matrix.one_apply_ne (Ne.symm hx)]; ring)
    (by simp)]
  rw [Matrix.one_apply_eq, mul_one]
  simp only [Matrix.kroneckerMap_apply, moBathGibbs, Matrix.diagonal_apply_eq, moInitial]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- Loewner bound for a diagonal state with entries at least `m`. -/
theorem r19_loewner {σ : Type*} [Fintype σ] [DecidableEq σ] (lam : σ → ℝ) {m : ℝ}
    (h : ∀ s, m ≤ lam s) :
    (m : ℂ) • (1 : Matrix σ σ ℂ) ≤ Matrix.diagonal (fun s => (lam s : ℂ)) := by
  rw [Matrix.le_iff]
  have hd : Matrix.diagonal (fun s => (lam s : ℂ)) - (m : ℂ) • (1 : Matrix σ σ ℂ) =
      Matrix.diagonal fun s => ((lam s - m : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hd]
  exact Matrix.PosSemidef.diagonal fun s => Complex.zero_le_real.2 (sub_nonneg.2 (h s))

/-- Joint witness for `mo_floor_radiation_eventual_time_bound` (round-6 data, identity protocol):
the floor inequality comes from round 2's floor for the identity transition. -/
theorem r19_floor_time_law_witness (D : ℕ) (hD : 1 ≤ D) : ∃ t₁ : ℝ, ∀ t : ℝ, t₁ ≤ t →
    1 / (2 * 1 * 1 ^ D *
        (2 * Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2)) * 1 /
          Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ 1 := by
  obtain ⟨t₁, -, h⟩ := mo_radiation_witness_hypotheses D hD
  refine ⟨t₁, fun t ht => ?_⟩
  have h' := h t ht
  dsimp only at h'
  obtain ⟨hlamMin, hlam, hGround, hGap, hTop, hWork, hFinal, hα, hJw, hdg, hLow, hUp, ht0, hVol,
    hWT, hJT, hc, hlogZ, hV₀V, hGrow, ht₀⟩ := h'
  refine mo_floor_radiation_eventual_time_bound moWitnessEps _ moWitnessGround D hD rfl
    one_pos one_pos one_pos hlamMin ⟨0, by simp [moWitnessGround]⟩ hGround hGap ?_ hα hJw
    two_pos hdg rfl hLow hUp ht0 one_pos one_pos hVol hWT hJT hc hlogZ one_pos hV₀V one_pos hGrow
    ht₀
  exact (mo_excited_population_floor moWitnessEps _ moWitnessLam moWitnessGround 1 zero_le_one
    hlamMin.le hlam (fun y x => by rw [Matrix.one_apply]; split_ifs <;> norm_num)
    (fun y => by simp [Matrix.one_apply]) (fun x => by simp [Matrix.one_apply, eq_comm])
    hGround hTop hWork).trans hFinal.le

/-- Joint witness for `mo_real_radiation_eventual_time_bound_tsum`: round-6 system and bath,
diagonal (Gibbs) system state, real-line weight in the indicator state `1_{[0,1]}`, protocol
`D = {0}`, `V_0 = 1`. Every hypothesis is discharged for every `D ≥ 1` and every large `t`. The
protocol does not cool (`T' = 1`), so this checks joint satisfiability only. -/
theorem r19_real_time_law_witness (D : ℕ) (hD : 1 ≤ D) : ∃ t₁ : ℝ, ∀ t : ℝ, t₁ ≤ t →
    1 / (2 * 1 * 1 ^ D *
        (2 * Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2)) * 1 /
          Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ 1 := by
  obtain ⟨t₁, ht₁, h⟩ := mo_radiation_witness_hypotheses D hD
  refine ⟨t₁, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := ht₁.trans ht
  have h' := h t ht
  dsimp only at h'
  obtain ⟨hlamMin, hlam, hGround, hGap, hTop, -, hFinal, hα, hJw, hdg, hLow, hUp, ht0, hVol,
    hWT, hJT, hc, hlogZ, hV₀V, hGrow, ht₀⟩ := h'
  refine mo_real_radiation_eventual_time_bound_tsum moWitnessEps _ moWitnessGround
    (Matrix.diagonal fun s => (moWitnessLam s : ℂ)) ({0} : Finset ℝ) (fun _ => 1)
    (fun _ : Unit => (1 : ℝ)) (fun _ => r14Psi) (J := 1) (w := t - 1) D hD rfl
    one_pos one_pos one_pos hlamMin (r19_loewner _ hlam) ?_ ?_ ?_ (fun _ => zero_le_one)
    (by simp) (fun _ => r14_psi_norm)
    ⟨0, by simp [moWitnessGround]⟩ hGround hGap hTop ?_ hα hJw two_pos hdg rfl hLow hUp ht0
    one_pos one_pos hVol hWT hJT hc hlogZ one_pos hV₀V one_pos hGrow ht₀
  · intro e
    by_cases he : e = 0
    · subst he; simp [Finset.filter_eq']
    · simp [he, Ne.symm he]
  · intro d hd y x hyx
    rw [Finset.mem_singleton] at hd
    subst hd
    by_cases hxy : y = x
    · subst hxy; simp
    · exact absurd (Matrix.one_apply_ne hxy) hyx
  · intro d hd
    rw [Finset.mem_singleton] at hd
    subst hd
    linarith
  · simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_one,
      one_smul, r19_identity_output, r19_excited_diag]
    exact hFinal

end Coelestis.Thermodynamics
