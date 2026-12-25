import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.NormNum
import CoelestisShared.NP12PairSwap
import CoelestisShared.NP12OrbitalParity

/-!
# NP-12 · Generalized Pauli principle for two nucleons

In the isospin model, proton and neutron are two states of one fermion. At fixed orbital angular
momentum `L`, spin `S` and isospin `T`, simultaneous exchange acts on the tensor product of the
three channel spaces. We take the orbital, spin and isospin exchange eigenvalues on those
spaces, `(-1)^L`, `(-1)^(S+1)` and `(-1)^(T+1)`, as hypotheses. Applying the tensor product of
the linear exchange maps multiplies the signs on pure tensors, and linearity extends this to
every state in the channel. For a nonzero state this gives fermionic antisymmetry exactly when
`L + S + T` is odd.

For the deuteron, take its `J = 1` and positive parity as inputs. The two spin-½ and two
isospin-½ couplings allow `S,T ∈ {0,1}`. The orbital parity law gives even `L`, and coupling `L`
and `S` to `J = 1` imposes the triangle inequalities. These constraints and antisymmetry allow
exactly `(L,S,T) = (0,1,0)` and `(2,1,0)`, the ³S₁ and ³D₁ channels. This calculation gives
channel labels. The representation-theoretic derivation of the input signs, deuteron binding,
and the amplitudes of the two channels are outside its scope.
-/

namespace Coelestis.NuclearPhysics

open scoped TensorProduct

variable {O Spin Iso : Type*}
  [AddCommGroup O] [Module ℂ O] [AddCommGroup Spin] [Module ℂ Spin]
  [AddCommGroup Iso] [Module ℂ Iso]

/-- Simultaneous exchange of the orbital, spin and isospin factors. -/
noncomputable def twoNucleonExchange (orbital : O →ₗ[ℂ] O) (spin : Spin →ₗ[ℂ] Spin)
    (isospin : Iso →ₗ[ℂ] Iso) : O ⊗[ℂ] (Spin ⊗[ℂ] Iso) →ₗ[ℂ] O ⊗[ℂ] (Spin ⊗[ℂ] Iso) :=
  TensorProduct.map orbital (TensorProduct.map spin isospin)

/-- The three exchange eigenvalues combine to give `(-1)^(L+S+T)` on the whole channel. -/
theorem twoNucleonExchange_eq_sign {L S T : ℕ}
    {orbital : O →ₗ[ℂ] O} {spin : Spin →ₗ[ℂ] Spin} {isospin : Iso →ₗ[ℂ] Iso}
    (hOrbital : ∀ x, orbital x = ((-1 : ℂ) ^ L) • x)
    (hSpin : ∀ x, spin x = ((-1 : ℂ) ^ (S + 1)) • x)
    (hIsospin : ∀ x, isospin x = ((-1 : ℂ) ^ (T + 1)) • x)
    (ψ : O ⊗[ℂ] (Spin ⊗[ℂ] Iso)) :
    twoNucleonExchange orbital spin isospin ψ = ((-1 : ℂ) ^ (L + S + T)) • ψ := by
  have hSign : (-1 : ℂ) ^ L * (-1) ^ (S + 1) * (-1) ^ (T + 1) = (-1) ^ (L + S + T) := by
    rw [← pow_add, ← pow_add, show L + (S + 1) + (T + 1) = L + S + T + 2 by omega, pow_add]
    norm_num
  have hInternal (u : Spin ⊗[ℂ] Iso) :
      TensorProduct.map spin isospin u = ((-1 : ℂ) ^ (S + 1) * (-1) ^ (T + 1)) • u := by
    induction u using TensorProduct.inductionOn with
    | tmul s t => rw [TensorProduct.map_tmul, hSpin, hIsospin, TensorProduct.smul_tmul_smul]
    | add u v hu hv => rw [map_add, hu, hv, smul_add]
  induction ψ using TensorProduct.inductionOn with
  | tmul x u =>
    rw [twoNucleonExchange, TensorProduct.map_tmul, hOrbital, hInternal,
      TensorProduct.smul_tmul_smul, ← mul_assoc, hSign]
  | add u v hu hv => rw [map_add, hu, hv, smul_add]

/-- A nonzero state in a fixed channel is antisymmetric under exchange iff `L+S+T` is odd. -/
theorem twoNucleonExchange_antisymmetric_iff {L S T : ℕ}
    {orbital : O →ₗ[ℂ] O} {spin : Spin →ₗ[ℂ] Spin} {isospin : Iso →ₗ[ℂ] Iso}
    (hOrbital : ∀ x, orbital x = ((-1 : ℂ) ^ L) • x)
    (hSpin : ∀ x, spin x = ((-1 : ℂ) ^ (S + 1)) • x)
    (hIsospin : ∀ x, isospin x = ((-1 : ℂ) ^ (T + 1)) • x)
    {ψ : O ⊗[ℂ] (Spin ⊗[ℂ] Iso)} (hψ : ψ ≠ 0) :
    twoNucleonExchange orbital spin isospin ψ = -ψ ↔ Odd (L + S + T) := by
  rw [twoNucleonExchange_eq_sign hOrbital hSpin hIsospin, ← neg_one_smul ℂ ψ,
    smul_left_inj hψ, neg_one_pow_eq_neg_one_iff_odd (by norm_num)]

/-- Allowed deuteron channels from the spin and isospin ranges, positive parity, the `J = 1`
triangle inequalities, and the Pauli selection rule. -/
theorem deuteron_channels_iff (L S T : ℕ) :
    (S ≤ 1 ∧ T ≤ 1 ∧ Even L ∧ L ≤ S + 1 ∧ S ≤ L + 1 ∧ 1 ≤ L + S ∧ Odd (L + S + T)) ↔
      S = 1 ∧ T = 0 ∧ (L = 0 ∨ L = 2) := by
  rw [Nat.even_iff, Nat.odd_iff]
  omega

end Coelestis.NuclearPhysics

/-!
## NP-12 · Spin and isospin exchange signs derived from the two-spin-½ swap

NP-12 (`NuclearPhysics.TwoNucleonExchange`) takes the spin and isospin exchange eigenvalues
`(-1)^(S+1)` and `(-1)^(T+1)` as hypotheses on arbitrary linear maps. Here the spin (and,
identically, isospin) exchange is the actual swap of the two factors of `ℂ² ⊗ ℂ²`
(`CoelestisShared.NP12PairSwap`), restricted to the `S = 1` triplet or the `S = 0` singlet
spanned by the Clebsch–Gordan vectors. The swap acts as `(-1)^(1+1) = +1` on the triplet and
`(-1)^(0+1) = -1` on the singlet, so the NP-12 sign hypotheses for spin and isospin are now
theorems, and the generalized Pauli principle holds in each of the four spin–isospin channels
with only the orbital parity `(-1)^L` assumed.

Setting: an arbitrary complex orbital space with an exchange map acting as `(-1)^L`; spin and
isospin spaces the triplet or singlet subspaces of `ℂ² ⊗ ℂ²`. Assumption: the orbital parity
law. Not covered: the parity of the spherical harmonics `Y_LM` under `r ↦ -r`, and the
identification of the spans with the eigenspaces of total `S²`.

Proof sketch: the swap is `TensorProduct.comm`; it fixes the three triplet generators and negates
the singlet generator, hence fixes (negates) the spans. Then apply NP-12.2 with `S, T ∈ {0, 1}`.

Entry: NP-12. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open scoped TensorProduct
open CoelestisShared.NP12PairSwap

/-- The swap acts on the spin triplet with the NP-12 sign `(-1)^(S+1)` at `S = 1`. -/
theorem np12_tripletSwap_sign (x : triplet) : tripletSwap x = ((-1 : ℂ) ^ (1 + 1)) • x := by
  rw [tripletSwap_apply]
  norm_num

/-- The swap acts on the spin singlet with the NP-12 sign `(-1)^(S+1)` at `S = 0`. -/
theorem np12_singletSwap_sign (x : singlet) : singletSwap x = ((-1 : ℂ) ^ (0 + 1)) • x := by
  rw [singletSwap_apply, zero_add, pow_one]
  exact (neg_one_smul ℂ x).symm

/-- Spin triplet, isospin singlet (the deuteron-type np channel).
A nonzero state is antisymmetric under exchange iff `L + 1 + 0` is odd. -/
theorem np12_spinTriplet_isospinSinglet_antisymmetric_iff
    {O : Type*} [AddCommGroup O] [Module ℂ O] {L : ℕ} {orbital : O →ₗ[ℂ] O}
    (hOrbital : ∀ x, orbital x = ((-1 : ℂ) ^ L) • x)
    {ψ : O ⊗[ℂ] (↥triplet ⊗[ℂ] ↥singlet)} (hψ : ψ ≠ 0) :
    twoNucleonExchange (Spin := ↥triplet) (Iso := ↥singlet) orbital tripletSwap singletSwap ψ =
        -ψ ↔ Odd (L + 1 + 0) := by
  exact twoNucleonExchange_antisymmetric_iff hOrbital
    np12_tripletSwap_sign np12_singletSwap_sign hψ

/-- Spin singlet, isospin triplet (the ¹S₀-type channel open to pp, nn and np).
A nonzero state is antisymmetric under exchange iff `L + 0 + 1` is odd. -/
theorem np12_spinSinglet_isospinTriplet_antisymmetric_iff
    {O : Type*} [AddCommGroup O] [Module ℂ O] {L : ℕ} {orbital : O →ₗ[ℂ] O}
    (hOrbital : ∀ x, orbital x = ((-1 : ℂ) ^ L) • x)
    {ψ : O ⊗[ℂ] (↥singlet ⊗[ℂ] ↥triplet)} (hψ : ψ ≠ 0) :
    twoNucleonExchange (Spin := ↥singlet) (Iso := ↥triplet) orbital singletSwap tripletSwap ψ =
        -ψ ↔ Odd (L + 0 + 1) := by
  exact twoNucleonExchange_antisymmetric_iff hOrbital
    np12_singletSwap_sign np12_tripletSwap_sign hψ

/-- Spin triplet, isospin triplet.
A nonzero state is antisymmetric under exchange iff `L + 1 + 1` is odd. -/
theorem np12_spinTriplet_isospinTriplet_antisymmetric_iff
    {O : Type*} [AddCommGroup O] [Module ℂ O] {L : ℕ} {orbital : O →ₗ[ℂ] O}
    (hOrbital : ∀ x, orbital x = ((-1 : ℂ) ^ L) • x)
    {ψ : O ⊗[ℂ] (↥triplet ⊗[ℂ] ↥triplet)} (hψ : ψ ≠ 0) :
    twoNucleonExchange (Spin := ↥triplet) (Iso := ↥triplet) orbital tripletSwap tripletSwap ψ =
        -ψ ↔ Odd (L + 1 + 1) := by
  exact twoNucleonExchange_antisymmetric_iff hOrbital
    np12_tripletSwap_sign np12_tripletSwap_sign hψ

/-- Spin singlet, isospin singlet.
A nonzero state is antisymmetric under exchange iff `L + 0 + 0` is odd. -/
theorem np12_spinSinglet_isospinSinglet_antisymmetric_iff
    {O : Type*} [AddCommGroup O] [Module ℂ O] {L : ℕ} {orbital : O →ₗ[ℂ] O}
    (hOrbital : ∀ x, orbital x = ((-1 : ℂ) ^ L) • x)
    {ψ : O ⊗[ℂ] (↥singlet ⊗[ℂ] ↥singlet)} (hψ : ψ ≠ 0) :
    twoNucleonExchange (Spin := ↥singlet) (Iso := ↥singlet) orbital singletSwap singletSwap ψ =
        -ψ ↔ Odd (L + 0 + 0) := by
  exact twoNucleonExchange_antisymmetric_iff hOrbital
    np12_singletSwap_sign np12_singletSwap_sign hψ

end Coelestis.NuclearPhysics

/-!
## NP-12 · Orbital parity derived: the Pauli principle with all three exchange signs derived

Here the orbital factor is the span of the partial waves `R(‖r‖) · p(r)` with `p` a harmonic
polynomial homogeneous of degree `L` (`CoelestisShared.NP12OrbitalParity`), and its exchange is
the space inversion `r ↦ -r` of the relative coordinate restricted to that span. It acts as
`(-1)^L`, so with the spin and isospin swaps of NP-12.4/NP-12.5 every exchange sign of NP-12.1
is a theorem. In each of the four spin–isospin channels a nonzero state is antisymmetric under
the full two-nucleon exchange exactly when `L + S + T` is odd.

Setting: orbital wave functions on `ℝ³` (no square-integrability needed for the algebra), spin
and isospin the Clebsch–Gordan triplet or singlet subspaces of `ℂ² ⊗ ℂ²`. Not covered: the
identification of the spans with the eigenspaces of `L²` and total `S²`.

Proof sketch: `orbitalParity_apply`, `tripletSwap_apply`, `singletSwap_apply` give the three
signs; NP-12.2 combines them.

Entry: NP-12. Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.NuclearPhysics

open scoped TensorProduct
open CoelestisShared.NP12PairSwap CoelestisShared.NP12OrbitalParity

/-- Exchange of the two nucleons sends `r` to `-r`, which acts as `(-1)^L` on partial waves. -/
theorem np12_orbitalParity_sign (L : ℕ) (x : partialWave L) :
    orbitalParity L x = ((-1 : ℂ) ^ L) • x :=
  orbitalParity_apply L x

/-- Spin triplet, isospin singlet, all exchange signs derived: antisymmetric iff `L + 1 + 0` is
odd. -/
theorem np12_partialWave_spinTriplet_isospinSinglet_antisymmetric_iff {L : ℕ}
    {ψ : ↥(partialWave L) ⊗[ℂ] (↥triplet ⊗[ℂ] ↥singlet)} (hψ : ψ ≠ 0) :
    twoNucleonExchange (O := ↥(partialWave L)) (Spin := ↥triplet) (Iso := ↥singlet)
      (orbitalParity L) tripletSwap singletSwap ψ = -ψ ↔ Odd (L + 1 + 0) :=
  twoNucleonExchange_antisymmetric_iff (np12_orbitalParity_sign L)
    np12_tripletSwap_sign np12_singletSwap_sign hψ

/-- Spin singlet, isospin triplet, all exchange signs derived: antisymmetric iff `L + 0 + 1` is
odd. -/
theorem np12_partialWave_spinSinglet_isospinTriplet_antisymmetric_iff {L : ℕ}
    {ψ : ↥(partialWave L) ⊗[ℂ] (↥singlet ⊗[ℂ] ↥triplet)} (hψ : ψ ≠ 0) :
    twoNucleonExchange (O := ↥(partialWave L)) (Spin := ↥singlet) (Iso := ↥triplet)
      (orbitalParity L) singletSwap tripletSwap ψ = -ψ ↔ Odd (L + 0 + 1) :=
  twoNucleonExchange_antisymmetric_iff (np12_orbitalParity_sign L)
    np12_singletSwap_sign np12_tripletSwap_sign hψ

/-- Spin triplet, isospin triplet, all exchange signs derived: antisymmetric iff `L + 1 + 1` is
odd. -/
theorem np12_partialWave_spinTriplet_isospinTriplet_antisymmetric_iff {L : ℕ}
    {ψ : ↥(partialWave L) ⊗[ℂ] (↥triplet ⊗[ℂ] ↥triplet)} (hψ : ψ ≠ 0) :
    twoNucleonExchange (O := ↥(partialWave L)) (Spin := ↥triplet) (Iso := ↥triplet)
      (orbitalParity L) tripletSwap tripletSwap ψ = -ψ ↔ Odd (L + 1 + 1) :=
  twoNucleonExchange_antisymmetric_iff (np12_orbitalParity_sign L)
    np12_tripletSwap_sign np12_tripletSwap_sign hψ

/-- Spin singlet, isospin singlet, all exchange signs derived: antisymmetric iff `L + 0 + 0` is
odd. -/
theorem np12_partialWave_spinSinglet_isospinSinglet_antisymmetric_iff {L : ℕ}
    {ψ : ↥(partialWave L) ⊗[ℂ] (↥singlet ⊗[ℂ] ↥singlet)} (hψ : ψ ≠ 0) :
    twoNucleonExchange (O := ↥(partialWave L)) (Spin := ↥singlet) (Iso := ↥singlet)
      (orbitalParity L) singletSwap singletSwap ψ = -ψ ↔ Odd (L + 0 + 0) :=
  twoNucleonExchange_antisymmetric_iff (np12_orbitalParity_sign L)
    np12_singletSwap_sign np12_singletSwap_sign hψ

end Coelestis.NuclearPhysics
