import Mathlib

/-!
# QF-08 · Wick reconstruction on a common invariant domain

For fields split into creation and annihilation parts on an algebraic
vacuum domain, assume the mixed commutator is scalar, the vacuum is
annihilated on the right by the annihilation part, and on the left by
the creation part. Moving the annihilator through an ordered word
gives the Wick recursion, with the scalar kernel equal to the vacuum
two-point function. It determines every ordered vacuum moment. The
frequency split and mixed CCR for a field satisfying the Klein–Gordon
equation still have to be derived from QFT domain and spectral hypotheses.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- Apply the leftmost field last to the vector obtained from the remaining word. -/
def haagFieldWord {F V : Type*} (field : F → V → V) (vacuum : V) : List F → V
  | [] => vacuum
  | f :: rest => field f (haagFieldWord field vacuum rest)

/-- Collect all contractions of a fixed first label with one label in the
remaining ordered word. The uncontracted labels retain their order. -/
def haagWickContract {F : Type*} (C : F → F → ℂ) (f : F) (moment : List F → ℂ) :
    List F → ℂ
  | [] => 0
  | g :: rest => C f g * moment rest +
      haagWickContract C f (fun word => moment (g :: word)) rest

/-- Bosonic Wick recursion from the scalar mixed commutator and vacuum conditions. -/
theorem haag_wick_recursion {F V : Type*} [AddCommGroup V] [Module ℂ V]
    (φ a : F → Module.End ℂ V) (Ω : V) (vac : V →ₗ[ℂ] ℂ) (C : F → F → ℂ)
    (hRight : ∀ f, a f Ω = 0)
    (hLeft : ∀ f x, vac (φ f x) = vac (a f x))
    (hComm : ∀ f g x, a f (φ g x) = φ g (a f x) + C f g • x)
    (f : F) (word : List F) :
    vac (haagFieldWord (fun g x => φ g x) Ω (f :: word)) =
      haagWickContract C f (fun w => vac (haagFieldWord (fun g x => φ g x) Ω w)) word := by
  change vac (φ f (haagFieldWord (fun g x => φ g x) Ω word)) = _
  rw [hLeft]
  generalize hB : vac = B
  clear hB
  induction word generalizing B with
  | nil => simp [haagFieldWord, haagWickContract, hRight]
  | cons g rest ih =>
      simp only [haagFieldWord, haagWickContract]
      rw [hComm, map_add, map_smul, smul_eq_mul]
      have h := ih (B.comp (φ g))
      simp only [LinearMap.comp_apply] at h
      rw [h, add_comm]

private theorem haag_wick_contract_congr {F : Type*} (C : F → F → ℂ) (f : F)
    (m₁ m₂ : List F → ℂ) (word : List F)
    (h : ∀ w : List F, w.length < word.length → m₁ w = m₂ w) :
    haagWickContract C f m₁ word = haagWickContract C f m₂ word := by
  induction word generalizing m₁ m₂ with
  | nil => rfl
  | cons g rest ih =>
      change C f g * m₁ rest + haagWickContract C f (fun w => m₁ (g :: w)) rest =
        C f g * m₂ rest + haagWickContract C f (fun w => m₂ (g :: w)) rest
      rw [h rest (by simp), ih _ _ (fun w hw => h (g :: w) (by simpa using hw))]

/-- The scalar commutator kernel is the vacuum two-point function, with the
annihilator on the right killing the vacuum and the vacuum functional normalized. -/
theorem haag_wick_two_point {F V : Type*} [AddCommGroup V] [Module ℂ V]
    (φ a : F → Module.End ℂ V) (Ω : V) (vac : V →ₗ[ℂ] ℂ) (C : F → F → ℂ)
    (hVac : vac Ω = 1) (hRight : ∀ f, a f Ω = 0)
    (hLeft : ∀ f x, vac (φ f x) = vac (a f x))
    (hComm : ∀ f g x, a f (φ g x) = φ g (a f x) + C f g • x)
    (f g : F) :
    vac (haagFieldWord (fun g x => φ g x) Ω [f, g]) = C f g := by
  rw [haag_wick_recursion φ a Ω vac C hRight hLeft hComm]
  simp [haagWickContract, haagFieldWord, hVac]

/-- The same scalar two-point kernel fixes all ordered moments of any two
split vacuum realizations. The carriers can be different invariant domains. -/
theorem haag_wick_moments_unique {F V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φ a : F → Module.End ℂ V) (ψ b : F → Module.End ℂ W)
    (Ω : V) (Ξ : W) (vac : V →ₗ[ℂ] ℂ) (ref : W →ₗ[ℂ] ℂ) (C : F → F → ℂ)
    (hVac : vac Ω = 1) (hRef : ref Ξ = 1)
    (hRight : ∀ f, a f Ω = 0) (hRightRef : ∀ f, b f Ξ = 0)
    (hLeft : ∀ f x, vac (φ f x) = vac (a f x))
    (hLeftRef : ∀ f x, ref (ψ f x) = ref (b f x))
    (hComm : ∀ f g x, a f (φ g x) = φ g (a f x) + C f g • x)
    (hCommRef : ∀ f g x, b f (ψ g x) = ψ g (b f x) + C f g • x)
    (word : List F) :
    vac (haagFieldWord (fun g x => φ g x) Ω word) =
      ref (haagFieldWord (fun g x => ψ g x) Ξ word) := by
  suffices h : ∀ n (w : List F), w.length = n →
      vac (haagFieldWord (fun g x => φ g x) Ω w) =
        ref (haagFieldWord (fun g x => ψ g x) Ξ w) from h _ word rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro w hw
      cases w with
      | nil => simpa [haagFieldWord, hVac, hRef]
      | cons f rest =>
          rw [haag_wick_recursion φ a Ω vac C hRight hLeft hComm,
            haag_wick_recursion ψ b Ξ ref C hRightRef hLeftRef hCommRef]
          apply haag_wick_contract_congr
          intro u hu
          apply ih u.length _ u rfl
          simp only [List.length_cons] at hw
          omega

end Coelestis.QuantumFieldTheory
