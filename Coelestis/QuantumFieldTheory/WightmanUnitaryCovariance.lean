import Coelestis.QuantumFieldTheory.WightmanCyclicUniqueness

/-!
# QF-09 · Unitary implementation of Wightman covariance

A symmetry action on test-algebra labels preserving the cyclic vacuum Gram
form acts by unitaries on the reconstructed Hilbert space. Multiplicativity
follows on the dense cyclic domain and extends by continuity. A fixed vacuum
label gives an invariant vacuum, and compatibility with label multiplication
gives covariance of the field action on the cyclic domain. For Wightman
distributions, Gram invariance is the input furnished by spacetime covariance.
Strong continuity and the translation spectrum condition remain separate.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- Reconstruct a unitary group action from an action on cyclic orbit labels. -/
theorem wightman_unitary_covariance
    {G A H : Type*} [Monoid G] [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* (A ≃ₗ[ℂ] A)) (j : A →ₗ[ℂ] H) (hj : DenseRange j)
    (hGram : ∀ g a b, ⟪j (ρ g a), j (ρ g b)⟫_ℂ = ⟪j a, j b⟫_ℂ) :
    ∃ U : G →* (H ≃ₗᵢ[ℂ] H), ∀ g a, U g (j a) = j (ρ g a) := by
  have hLift (g : G) : ∃ U : H ≃ₗᵢ[ℂ] H, ∀ a, U (j a) = j (ρ g a) := by
    obtain ⟨V, hV, _⟩ := wightman_cyclic_unique_unitary j (j.comp (ρ g).toLinearMap) hj
      (by
        intro v
        apply closure_mono _ (hj v)
        rintro _ ⟨a, rfl⟩
        obtain ⟨b, rfl⟩ := (ρ g).surjective a
        exact ⟨b, rfl⟩)
      (fun a b => (hGram g a b).symm)
    exact ⟨V, hV⟩
  classical
  choose V hV using hLift
  refine ⟨{ toFun := V, map_one' := ?_, map_mul' := ?_ }, hV⟩
  · apply LinearIsometryEquiv.ext
    intro v
    refine hj.induction_on (p := fun x => V 1 x = (1 : H ≃ₗᵢ[ℂ] H) x) v
      (isClosed_eq (V 1).continuous
      ((1 : H ≃ₗᵢ[ℂ] H).continuous)) ?_
    intro a
    rw [hV, map_one]
    rfl
  · intro g h
    apply LinearIsometryEquiv.ext
    intro v
    refine hj.induction_on (p := fun x => V (g * h) x = (V g * V h) x) v
      (isClosed_eq (V (g * h)).continuous
      ((V g * V h).continuous)) ?_
    intro a
    change V (g * h) (j a) = V g (V h (j a))
    rw [hV, hV, hV, map_mul]
    rfl

/-- A vacuum label and left multiplication are transported by the same reconstructed action. -/
theorem wightman_field_covariance_on_orbit
    {G A H : Type*} [Monoid G] [MulOneClass A] [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* (A ≃ₗ[ℂ] A)) (j : A →ₗ[ℂ] H) (hj : DenseRange j)
    (act : A → H → H) (hAct : ∀ a b, act a (j b) = j (a * b))
    (hGram : ∀ g a b, ⟪j (ρ g a), j (ρ g b)⟫_ℂ = ⟪j a, j b⟫_ℂ)
    (hUnit : ∀ g, ρ g 1 = 1) (hMul : ∀ g a b, ρ g (a * b) = ρ g a * ρ g b) :
    ∃ U : G →* (H ≃ₗᵢ[ℂ] H), (∀ g, U g (j 1) = j 1) ∧
      ∀ g a b, U g (act a (j b)) = act (ρ g a) (U g (j b)) := by
  obtain ⟨U, hU⟩ := wightman_unitary_covariance ρ j hj hGram
  refine ⟨U, fun g => by rw [hU, hUnit], fun g a b => ?_⟩
  rw [hAct, hU, hU, hAct, hMul]

theorem wightman_covariance_vacuum_fixed
    {G A H : Type*} [Monoid G] [MulOneClass A] [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* (A ≃ₗ[ℂ] A)) (j : A →ₗ[ℂ] H) (hj : DenseRange j)
    (act : A → H → H) (hAct : ∀ a b, act a (j b) = j (a * b))
    (hGram : ∀ g a b, ⟪j (ρ g a), j (ρ g b)⟫_ℂ = ⟪j a, j b⟫_ℂ)
    (hUnit : ∀ g, ρ g 1 = 1) (hMul : ∀ g a b, ρ g (a * b) = ρ g a * ρ g b) :
    ∃ U : G →* (H ≃ₗᵢ[ℂ] H), ∀ g, U g (act 1 (j 1)) = act 1 (j 1) := by
  obtain ⟨U, hFix, hCov⟩ := wightman_field_covariance_on_orbit ρ j hj act hAct hGram hUnit hMul
  refine ⟨U, fun g => ?_⟩
  rw [hCov g 1 1, hUnit]
  rw [hAct, hFix g, hAct]

end Coelestis.QuantumFieldTheory
