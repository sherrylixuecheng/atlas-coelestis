import Coelestis.ClassicalMechanics.MoserDarbouxAssembly
namespace Coelestis.ClassicalMechanics

example (t : ℝ) :
    ((fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) t)ᵀ *
      (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) t *
      (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) t = 1 := by
  have hJ : ∀ s, HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 1) s := by
    intro s
    simpa using (hasDerivAt_const s (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hΩ : ∀ s, HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 s :=
    fun s => hasDerivAt_const s (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hJT : ∀ s, HasDerivAt
      (fun _ : ℝ => ((1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ)
      (((1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ) s := by
    intro s
    simpa using (hasDerivAt_const s ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ))
  have hMoser : ∀ s : ℝ, (0 : Matrix (Fin 1) (Fin 1) ℝ) +
      (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 + 1 * 0 = 0 := by
    intro s
    simp
  simpa using moser_darboux_assembly
    (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ : ℝ => (0 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ : ℝ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) hJ hJT hΩ hMoser rfl rfl t
end Coelestis.ClassicalMechanics
