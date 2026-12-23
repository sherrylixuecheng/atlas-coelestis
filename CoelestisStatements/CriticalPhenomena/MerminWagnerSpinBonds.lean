import Mathlib

/-!
# CP-11 · Heisenberg bond dispersion in the transverse spin channel

Take the Fourier sum of the X components with arbitrary complex weights.
From the site Lie brackets alone, the exchange double commutator of a
ferromagnetic bond has coefficient |uᵢ-uⱼ|². A uniform longitudinal
field contributes |uᵢ|² Zᵢ. No assumption on a Gibbs state is used.
-/

set_option autoImplicit false
open Matrix Complex
open scoped Matrix ComplexConjugate
namespace Coelestis.CriticalPhenomena

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V ι : Type*} [Fintype V] [Fintype ι]

noncomputable def mwSpinMode (u : V → ℂ) (X : V → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ i, u i • X i

structure MWSpinSites (X Y Z : V → Matrix ι ι ℂ) : Prop where
  herm : ∀ i, (X i)ᴴ = X i
  xx : ∀ i j, ⁅X i,X j⁆ = 0
  xy : ∀ i, ⁅X i,Y i⁆ = I • Z i
  xz : ∀ i, ⁅X i,Z i⁆ = (-I) • Y i
  xy_off : ∀ i j, i ≠ j → ⁅X i,Y j⁆ = 0
  xz_off : ∀ i j, i ≠ j → ⁅X i,Z j⁆ = 0

theorem mw_mode_site (u : V → ℂ) (X : V → Matrix ι ι ℂ) (B : Matrix ι ι ℂ)
    (j : V) (h : ∀ i, i ≠ j → ⁅X i,B⁆ = 0) :
    ⁅mwSpinMode u X,B⁆ = u j • ⁅X j,B⁆ := by
  sorry

theorem mw_mode_product (C A B : Matrix ι ι ℂ) :
    ⁅C,A * B⁆ = ⁅C,A⁆ * B + A * ⁅C,B⁆ := by
  sorry

variable {X Y Z : V → Matrix ι ι ℂ}

theorem mw_mode_actions (s : MWSpinSites X Y Z) (u : V → ℂ) (i : V) :
    ⁅mwSpinMode u X,X i⁆ = 0 ∧
    ⁅mwSpinMode u X,Y i⁆ = (u i * I) • Z i ∧
    ⁅mwSpinMode u X,Z i⁆ = (u i * -I) • Y i := by
  sorry

theorem mw_mode_adjoint (s : MWSpinSites X Y Z) (u : V → ℂ) :
    (mwSpinMode u X)ᴴ = mwSpinMode (fun i => conj (u i)) X := by
  sorry

theorem mw_order_commutator (s : MWSpinSites X Y Z) (u : V → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) :
    ⁅mwSpinMode u X,mwSpinMode (fun i => conj (u i)) Y⁆ = I • ∑ i, Z i := by
  sorry

theorem mw_exchange_rotation (s : MWSpinSites X Y Z) (u : V → ℂ) (i j : V) :
    ⁅mwSpinMode u X, X i * X j + Y i * Y j + Z i * Z j⁆ =
      ((u i - u j) * I) • (Z i * Y j - Y i * Z j) := by
  sorry

theorem mw_bond_double (s : MWSpinSites X Y Z) (u : V → ℂ) (i j : V) :
    ⁅mwSpinMode u X, ⁅-(X i * X j + Y i * Y j + Z i * Z j), (mwSpinMode u X)ᴴ⁆⁆ =
      ((‖u i - u j‖ ^ 2 : ℝ) : ℂ) • (Y i * Y j + Z i * Z j) := by
  sorry

theorem mw_field_double (s : MWSpinSites X Y Z) (u : V → ℂ) (i : V) :
    ⁅mwSpinMode u X, ⁅-Z i, (mwSpinMode u X)ᴴ⁆⁆ = ((‖u i‖ ^ 2 : ℝ) : ℂ) • Z i := by
  sorry

end Coelestis.CriticalPhenomena
