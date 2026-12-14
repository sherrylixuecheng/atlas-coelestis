import ChemPaperLib.QuantumChemistry.DeterminantExpansion
import Mathlib.LinearAlgebra.StdBasis
import QM.Spin.ClebschGordan

/-!
# Two-electron open-shell configuration state functions (CR-12)

Fix two distinct, singly occupied basis orbitals in a finite orthonormal spatial-orbital
basis. First-quantized states have real amplitudes indexed by the two spatial and two spin
labels. Use units with ℏ = 1. Antisymmetrizing a two-spin amplitude puts its coefficients
in the fixed-occupation Slater-determinant space. The spatially ordered coefficient
recovers the original spin amplitude. Spin exchange commutes with both total-spin
operators, so the two-spin singlet and triplet basis carries over to this space.

This construction gives unnormalized CSFs for one two-electron open-shell occupation.
Closed shells, arbitrary electron counts, complex coefficients and spatial symmetry
adaptation are outside its scope. See Helgaker, Jørgensen and Olsen, §2.5.
-/

namespace Coelestis.Correlation

open QM.Spin
open ChemPaperLib.QuantumChemistry.DeterminantExpansion

/-- Two-electron amplitudes in a finite spatial-orbital basis, with spin labels in the fiber. -/
abbrev TwoElectronAmplitudes (m : ℕ) := (Fin 2 → Fin m) → SpinC 1 → ℝ

variable {m : ℕ}

/-- Antisymmetrize the product of the ordered spatial occupation `(p, q)` and a spin amplitude. -/
noncomputable def openShellAmplitude (p q : Fin m) :
    (SpinC 1 → ℝ) →ₗ[ℝ] TwoElectronAmplitudes m where
  toFun f x s :=
    (if x 0 = p ∧ x 1 = q then f s else 0) -
      (if x 0 = q ∧ x 1 = p then f (s ∘ Equiv.swap 0 1) else 0)
  map_add' f g := by
    funext x s
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    funext x s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The unnormalized Slater determinant with columns `pσ₀`, `qσ₁`, in that order. -/
def openShellDeterminant (p q : Fin m) (σ : SpinC 1) : TwoElectronAmplitudes m :=
  fun x s => slaterDeterminant fun i j =>
    if x i = (![p, q] : Fin 2 → Fin m) j ∧ s i = σ j then 1 else 0

/-- Antisymmetrizing a spin product gives its corresponding Slater determinant. -/
theorem openShellAmplitude_single (p q : Fin m) (σ : SpinC 1) :
    openShellAmplitude p q (Pi.single σ 1) = openShellDeterminant p q σ := by
  funext x s
  have spinEq (a b : SpinC 1) : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  simp only [openShellAmplitude, LinearMap.coe_mk, AddHom.coe_mk, openShellDeterminant,
    slaterDeterminant, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.single_apply, spinEq, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  have indicator_mul (a b : Prop) [Decidable a] [Decidable b] :
      (if a then (1 : ℝ) else 0) * (if b then 1 else 0) = if a ∧ b then 1 else 0 := by
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  erw [indicator_mul, indicator_mul]
  simp only [← ite_and]
  congr 1 <;> congr 1 <;> apply propext <;> tauto

private theorem openShellAmplitude_injective (p q : Fin m) (hpq : p ≠ q) :
    Function.Injective (openShellAmplitude p q) := by
  intro f g h
  funext s
  have hordered (u : SpinC 1 → ℝ) : openShellAmplitude p q u ![p, q] s = u s := by
    simp [openShellAmplitude, hpq]
  simpa only [hordered] using congrFun (congrFun h ![p, q]) s

private theorem spinProjection_swap (s : SpinC 1) :
    Mz (s ∘ Equiv.swap 0 1) = Mz s := by
  rw [spinC1_eq s, swap2]
  simp only [Mz, nup2]
  rw [add_comm (if s 1 then 1 else 0)]

/-- The unnormalized singlet and three triplet CSFs are a simultaneous `S², S_z` eigenbasis
of the fixed open-shell determinant span. The triplet has `(S²,S_z)` equal to `(2,1)`,
`(2,0)`, `(2,-1)`; the singlet has `(0,0)`. -/
theorem openShell_csf_basis (p q : Fin m) (hpq : p ≠ q) :
    LinearIndependent ℝ (openShellAmplitude p q ∘ twoSpin) ∧
      Submodule.span ℝ (Set.range (openShellAmplitude p q ∘ twoSpin)) =
        Submodule.span ℝ (Set.range (openShellDeterminant p q)) ∧
      ∀ (k : Fin 4) (x : Fin 2 → Fin m),
        S2 (openShellAmplitude p q (twoSpin k) x) =
          twoSpinS2 k • openShellAmplitude p q (twoSpin k) x ∧
        Sz (openShellAmplitude p q (twoSpin k) x) =
          twoSpinSz k • openShellAmplitude p q (twoSpin k) x := by
  refine ⟨triplet_singlet_basis.1.map' _ (LinearMap.ker_eq_bot.mpr (openShellAmplitude_injective p q hpq)), ?_, ?_⟩
  · have hdet : openShellDeterminant p q = openShellAmplitude p q ∘
        (Pi.basisFun ℝ (SpinC 1)) := by
      funext σ
      rw [Function.comp_apply, Pi.basisFun_apply, openShellAmplitude_single]
    rw [hdet, Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span,
      triplet_singlet_basis.2, Module.Basis.span_eq]
  · intro k x
    obtain ⟨hS2, hSz⟩ := triplet_singlet k
    constructor
    · funext s
      have hfirst := congrFun hS2 s
      have hsecond := congrFun hS2 (s ∘ Equiv.swap 0 1)
      simp only [S2_two, Pi.smul_apply, smul_eq_mul, Function.comp_def,
        Equiv.swap_apply_self] at hfirst hsecond ⊢
      simp only [openShellAmplitude, LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_def, Equiv.swap_apply_self]
      split_ifs <;> linarith
    · funext s
      have hfirst := congrFun hSz s
      have hsecond := congrFun hSz (s ∘ Equiv.swap 0 1)
      simp only [Sz_apply, Pi.smul_apply, smul_eq_mul, spinProjection_swap] at hfirst hsecond ⊢
      simp only [openShellAmplitude, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs <;> linarith

end Coelestis.Correlation
