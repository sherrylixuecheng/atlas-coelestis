import Coelestis.GeneralRelativity.LovelockPairCyclicVanishing

/-!
GR-15 tests for repeated-index vanishing from pair symmetries.

The witness is the two-pair coefficient
`T(ab|cd) = δ_ab δ_cd − (δ_ac δ_bd + δ_ad δ_bc)/2` in two coordinates. It is
symmetric in each pair and under the pair exchange, satisfies the cyclic
identity, and is not identically zero: `T(00|11) = 1`. With four slots and two
coordinates the cutoff `n < m` does not apply, and the theorem forces only the
components with a triple repeat to vanish, e.g. `T(00|01) = 0`.
-/

namespace Coelestis.GeneralRelativity

private noncomputable def kd (i j : Fin 2) : ℝ := if i = j then 1 else 0

private noncomputable def twoPairT (a b c d : Fin 2) : ℝ :=
  kd a b * kd c d - (kd a c * kd b d + kd a d * kd b c) / 2

private noncomputable def twoPairC (x : Fin 2 → Fin 2 × Fin 2) : ℝ :=
  twoPairT (x 0).1 (x 0).2 (x 1).1 (x 1).2

private theorem twoPairC_swap (x : Fin 2 → Fin 2 × Fin 2) (r : Fin 2) :
    twoPairC (Function.update x r (x r).swap) = twoPairC x := by
  fin_cases r
  · simp only [twoPairC, Fin.zero_eta, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    generalize x 0 = p
    generalize x 1 = q
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [twoPairT, kd]
  · simp only [twoPairC, Fin.mk_one, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    generalize x 0 = p
    generalize x 1 = q
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [twoPairT, kd]

private theorem twoPairC_perm (x : Fin 2 → Fin 2 × Fin 2) (σ : Equiv.Perm (Fin 2)) :
    twoPairC (x ∘ σ) = twoPairC x := by
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  simp only [twoPairC, Function.comp_apply]
  generalize σ 0 = i at hne ⊢
  generalize σ 1 = j at hne ⊢
  generalize hp : x 0 = p
  generalize hq : x 1 = q
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  fin_cases i <;> fin_cases j <;> simp_all
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [twoPairT, kd]

private theorem twoPairC_cyclic : LovelockPairCyclic twoPairC 0 1 := by
  intro x
  simp only [twoPairC, Function.update_self,
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  generalize x 0 = p
  generalize x 1 = q
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [twoPairT, kd]

/-- Non-vacuity: the hypotheses hold for a coefficient with a nonzero value. -/
example : twoPairC ![(0, 0), (1, 1)] = 1 := by
  norm_num [twoPairC, twoPairT, kd]

/-- Known answer from the theorem: index `0` fills three slots, so the component vanishes. -/
example : twoPairC ![(0, 0), (0, 1)] = 0 :=
  lovelockPair_repeat_zero twoPairC twoPairC_swap
    (lovelockPair_cyclic_of_perm twoPairC twoPairC_perm 0 1 (by decide) twoPairC_cyclic)
    ![(0, 0), (0, 1)] (0, 0) (0, 1) (1, 0) (by decide) (by decide) (by decide) 0
    (by simp [lovelockPairSlot]) (by simp [lovelockPairSlot]) (by simp [lovelockPairSlot])

/-- The same value computed directly agrees. -/
example : twoPairC ![(0, 0), (0, 1)] = 0 := by
  norm_num [twoPairC, twoPairT, kd]

/-- The dimension cutoff in one coordinate: the restriction of the same formula
to `Fin 1` has two pairs and one coordinate, so it vanishes. -/
example (C : (Fin 2 → Fin 1 × Fin 1) → ℝ)
    (hSwap : ∀ (x : Fin 2 → Fin 1 × Fin 1) (r : Fin 2),
      C (Function.update x r (x r).swap) = C x)
    (hPerm : ∀ (x : Fin 2 → Fin 1 × Fin 1) (σ : Equiv.Perm (Fin 2)), C (x ∘ σ) = C x)
    (hCycle : LovelockPairCyclic C 0 1) (x : Fin 2 → Fin 1 × Fin 1) : C x = 0 :=
  lovelockPair_dimension_cutoff (by decide) C hSwap hPerm 0 1 (by decide) hCycle x

/-- The normal-fiber corollary on the affine map `z ↦ 3 + z` with zero Hessian. -/
example : ∀ x : ℝ, (fun z : ℝ => 3 + z) x =
    (fun z : ℝ => 3 + z) 0 + (ContinuousLinearMap.id ℝ ℝ) x :=
  lovelock_normal_fiber_affine_of_pair_symmetries (fun z : ℝ => 3 + z)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 0)
    (fun _ => (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.const_add 3)
    (fun _ => hasFDerivAt_const _ _)
    (fun _ _ => 0) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => by simp) (fun _ _ _ => ⟨fun _ => 0, by simp⟩)

end Coelestis.GeneralRelativity
