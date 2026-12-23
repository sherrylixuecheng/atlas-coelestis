import Coelestis.CondensedMatter.BetheManyMagnonContact

open Coelestis.CondensedMatter

example :
    betheBulkWave (fun _ : Fin 2 => (1 : ℂ)) (fun _ => 1) (fun _ => 0) +
      betheBulkWave (fun _ : Fin 2 => (1 : ℂ)) (fun _ => 1)
        (Function.update (Function.update (fun _ => 0) 1 1) 0 1) =
      2 * betheBulkWave (fun _ : Fin 2 => (1 : ℂ)) (fun _ => 1)
        (Function.update (fun _ => 0) 1 1) := by
  exact bethe_many_magnon_contact (fun _ => 1) (by simp) (fun _ => 1) (fun _ => 0)
    0 1 (by decide) rfl (by intro σ; norm_num)

/-! Two magnons with distinct momenta `k₁ = π/2`, `k₂ = -π/2` (`z = (i, -i)`), both at
site `3`. The Bethe amplitudes `c(id) = 1 - i`, `c(swap) = -(1 + i)` solve the two-body
scattering relation for both permutations, so the contact identity holds at a
configuration with non-unit amplitudes. -/
private noncomputable def magnonZ : Fin 2 → ℂ := ![Complex.I, -Complex.I]

private noncomputable def magnonC (σ : Equiv.Perm (Fin 2)) : ℂ :=
  if σ 0 = 0 then 1 - Complex.I else -(1 + Complex.I)

example :
    betheBulkWave magnonZ magnonC (fun _ => 3) +
      betheBulkWave magnonZ magnonC
        (Function.update (Function.update (fun _ => 3) 1 4) 0 4) =
      2 * betheBulkWave magnonZ magnonC (Function.update (fun _ => 3) 1 4) := by
  have hz : ∀ i, magnonZ i ≠ 0 := by
    intro i
    fin_cases i <;> simp [magnonZ, Complex.I_ne_zero]
  have key : ∀ p q : Fin 2, p ≠ q → (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by decide
  refine bethe_many_magnon_contact magnonZ hz magnonC (fun _ => 3) 0 1 (by decide) rfl ?_
  intro σ
  rcases key (σ 0) (σ 1) (σ.injective.ne (by decide)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp only [magnonC, magnonZ, Equiv.trans_apply, Equiv.swap_apply_left, h0, h1]
    simp
    ring
  · simp only [magnonC, magnonZ, Equiv.trans_apply, Equiv.swap_apply_left, h0, h1]
    simp
    ring
