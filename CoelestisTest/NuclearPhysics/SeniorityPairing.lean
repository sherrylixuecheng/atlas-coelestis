import Coelestis.NuclearPhysics.SeniorityPairing

/-!
# NP-23 · Known-answer and non-vacuity tests

The Jordan–Wigner Fock space on `2Ω` modes realizes every hypothesis (CAR, phases with
`σ_p² = 1`, a nonzero vacuum annihilated by all `a_i`). Known answers:

* `Ω = 1` (`j = 1/2`) and `Ω = 2` (`j = 3/2`): the pair state `S₊|0⟩` (`n = 2`, `v = 0`) is nonzero
  with energy `-GΩ`, i.e. `-G` and `-2G`.
* `Ω = 2`, the filled shell `S₊²|0⟩` (`n = 4`, `v = 0`) is nonzero with energy `-2G`, and the
  pair state carries quasispin `s = 1` (`S² = 2`).
* `Ω = 2`, one unpaired nucleon `c_{m}†|0⟩` is a seniority-1 state; adding a pair (`n = 3`) gives
  energy `-G`, and it carries quasispin `s = 1/2` (`S² = 3/4`).
-/

namespace Coelestis.NuclearPhysics

open QM.ManyBody

/-- Labelling of the `j = 1/2` shell modes by two Fock modes. -/
private def modes1 (x : Fin 1 × Bool) : Fin 2 := if x.2 then 0 else 1

private lemma modes1_injective : Function.Injective modes1 := by decide

/-- Labelling of the `j = 3/2` shell modes by four Fock modes. -/
private def modes2 (x : Fin 2 × Bool) : Fin 4 :=
  ⟨2 * x.1.val + if x.2 then 0 else 1, by have := x.1.isLt; split_ifs <;> omega⟩

private lemma modes2_injective : Function.Injective modes2 := by decide

private noncomputable abbrev vac (M : ℕ) : Finset (Fin M) → ℂ := Pi.single ∅ 1

/-- `Ω = 1`: the pair state is nonzero and has energy `-G`. -/
example (G : ℂ) :
    (quasiSpinPlus (jShellPhase 1) (fockCre modes1)) (vac 2) ≠ 0 ∧
      pairingHamiltonian G (jShellPhase 1) (fockAnn modes1) (fockCre modes1)
          ((quasiSpinPlus (jShellPhase 1) (fockCre modes1)) (vac 2)) =
        (-G) • (quasiSpinPlus (jShellPhase 1) (fockCre modes1)) (vac 2) := by
  have hCAR := fock_isCAR modes1 modes1_injective
  have hSign := jShellPhase_mul_self (K := ℂ) 1
  obtain ⟨hNe, hVac⟩ := fock_vacuum_annihilated (P := Fin 1) modes1
  obtain ⟨hLow, hNum, hE⟩ := pairing_pair_energy G hCAR hSign hVac
  refine ⟨?_, by simpa using hE⟩
  have := seniority_descendant_ne_zero (v := 0) hCAR hSign hLow (by simpa using hNum) hNe 1
    (by simp)
  simpa using this

section Omega2

private noncomputable abbrev a2 := fockAnn modes2
private noncomputable abbrev c2 := fockCre modes2
private noncomputable abbrev Sp := quasiSpinPlus (jShellPhase (K := ℂ) 2) c2

private lemma car2 : IsCAR a2 c2 := fock_isCAR modes2 modes2_injective

private lemma sign2 : ∀ p, jShellPhase (K := ℂ) 2 p * jShellPhase 2 p = 1 :=
  jShellPhase_mul_self 2

private lemma vac2 : vac 4 ≠ 0 ∧ ∀ i, a2 i (vac 4) = 0 := fock_vacuum_annihilated modes2

private lemma low2 : quasiSpinMinus (jShellPhase 2) a2 (vac 4) = 0 ∧
    nucleonNumber a2 c2 (vac 4) = ((0 : ℕ) : ℂ) • vac 4 := by
  obtain ⟨h1, h2, -⟩ := pairing_pair_energy 0 car2 sign2 vac2.2
  exact ⟨h1, by simpa using h2⟩

/-- `Ω = 2`: the pair state `n = 2, v = 0` is nonzero with energy `-2G` and quasispin
`s = 1` (`S² = s(s+1) = 2`). -/
example (G : ℂ) :
    Sp (vac 4) ≠ 0 ∧
      pairingHamiltonian G (jShellPhase 2) a2 c2 (Sp (vac 4)) = (-2 * G) • Sp (vac 4) ∧
      quasiSpinCasimir (jShellPhase 2) a2 c2 (Sp (vac 4)) = (2 : ℂ) • Sp (vac 4) := by
  have hNe := seniority_descendant_ne_zero car2 sign2 low2.1 low2.2 vac2.1 1 (by simp)
  have hE := seniority_pairing_energy G car2 sign2 low2.1 low2.2 1
  have hC := seniority_casimir car2 sign2 low2.1 low2.2 1
  simp only [pow_one] at hNe hE hC
  refine ⟨hNe, ?_, ?_⟩
  · rw [hE]; congr 1; simp; ring
  · rw [hC]; congr 1; simp; norm_num

/-- `Ω = 2`: the filled shell `n = 4, v = 0` is nonzero with energy `-2G`. -/
example (G : ℂ) :
    (Sp ^ 2) (vac 4) ≠ 0 ∧
      pairingHamiltonian G (jShellPhase 2) a2 c2 ((Sp ^ 2) (vac 4)) =
        (-2 * G) • (Sp ^ 2) (vac 4) := by
  refine ⟨seniority_descendant_ne_zero car2 sign2 low2.1 low2.2 vac2.1 2 (by simp), ?_⟩
  rw [seniority_pairing_energy G car2 sign2 low2.1 low2.2 2]
  congr 1; simp; ring

/-- `Ω = 2`: one nucleon in `m = 1/2` is a seniority-1 state (`S₋ ψ = 0`, `N ψ = ψ`); adding a
pair (`n = 3`) gives energy `-G` and quasispin `s = 1/2` (`S² = 3/4`). -/
example (G : ℂ) :
    let ψ := c2 (0, true) (vac 4)
    quasiSpinMinus (jShellPhase 2) a2 ψ = 0 ∧ nucleonNumber a2 c2 ψ = ((1 : ℕ) : ℂ) • ψ ∧
      Sp ψ ≠ 0 ∧
      pairingHamiltonian G (jShellPhase 2) a2 c2 (Sp ψ) = (-G) • Sp ψ ∧
      quasiSpinCasimir (jShellPhase 2) a2 c2 (Sp ψ) = (3 / 4 : ℂ) • Sp ψ := by
  intro ψ
  -- `a_j c_i |0⟩ = δ_ij |0⟩`
  have hAC : ∀ j, a2 j ψ = if (0, true) = j then vac 4 else 0 := by
    intro j
    have e := congrArg (fun T : Module.End ℂ _ => T (vac 4)) (car2.ann_cre j (0, true))
    simp only [LinearMap.add_apply, mul_apply_eq_comp, vac2.2, map_zero, add_zero] at e
    rw [show ψ = c2 (0, true) (vac 4) from rfl, e]
    split_ifs with h1 h2 h2 <;> first | rfl | simp_all
  have hLow : quasiSpinMinus (jShellPhase 2) a2 ψ = 0 := by
    simp only [quasiSpinMinus, pairAnn, LinearMap.sum_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, hAC]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs <;> simp [vac2.2]
  have hNum : nucleonNumber a2 c2 ψ = ((1 : ℕ) : ℂ) • ψ := by
    have e := congrArg (fun T : Module.End ℂ _ => T (vac 4)) (number_mul_cre car2 (0, true))
    simp only [LinearMap.add_apply, mul_apply_eq_comp] at e
    rw [show ψ = c2 (0, true) (vac 4) from rfl, e, (by simpa using low2.2 :
      nucleonNumber a2 c2 (vac 4) = 0), map_zero, zero_add, Nat.cast_one, one_smul]
  have hψ : ψ ≠ 0 := by
    intro h0
    have := hAC (0, true)
    rw [h0, map_zero] at this
    exact vac2.1 (by simpa using this.symm)
  have hNe := seniority_descendant_ne_zero car2 sign2 hLow hNum hψ 1 (by simp)
  have hE := seniority_pairing_energy G car2 sign2 hLow hNum 1
  have hC := seniority_casimir car2 sign2 hLow hNum 1
  simp only [pow_one] at hNe hE hC
  refine ⟨hLow, hNum, hNe, ?_, ?_⟩
  · rw [hE]; congr 1; simp; ring
  · rw [hC]; congr 1; simp; norm_num

end Omega2

end Coelestis.NuclearPhysics
