import CoelestisStatements.CondensedMatter.OneHoleSectorGroundRay
import CoelestisStatements.CondensedMatter.SpinHalfSymmetricCasimir

/-!
# CD-85 · Saturation in connected fixed-population one-hole sectors (part of CD-11)

A hole hop preserves the number of down spins. In a nonempty population
sector connected by allowed positive hops, every real minimizing vector
is a lifted site ground vector. In any enumeration of the occupied
sites, its zero-extended spin amplitude depends only on the spin
population and therefore has saturated total spin. This is stated for
the sign-definite projected occupation Hamiltonian and assumes its
configuration-space connectivity.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- Number of down spins in the occupied orbitals of a one-hole configuration. -/
def oneHoleDownCount {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (σ : oneHoleSpinConfig i) : ℕ :=
  ∑ j, if σ j then 1 else 0

/-- A hole hop conserves the down-spin population. -/
theorem oneHole_hop_down_count {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι)
    (σ : oneHoleSpinConfig i) :
    oneHoleDownCount j (oneHoleSpinHop i j σ) = oneHoleDownCount i σ := by
  sorry

/-- The population sector with `r` down spins. -/
abbrev OneHoleDownSector {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ) :=
  OneHoleSector (fun (i : ι) (σ : oneHoleSpinConfig i) => oneHoleDownCount i σ = r)

/-- Decode a numbered spin configuration in the occupied sites of a hole fiber. -/
def oneHoleDecodeSpin {ι : Type*} [DecidableEq ι] {N : ℕ} {i : ι}
    (enum : Fin N ≃ {j : ι // j ≠ i}) (s : Config N) : oneHoleSpinConfig i :=
  fun j => decide (s (enum.symm j) = 1)

/-- Express the occupation vector on an enumerated spin fiber, filling
all configurations outside its fixed population with zero. -/
noncomputable def oneHoleFiberAmplitude {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N r : ℕ} (v : OneHoleDownSector (ι := ι) r → ℝ) (i : ι)
    (enum : Fin N ≃ {j : ι // j ≠ i}) (s : Config N) : ℂ :=
  if h : oneHoleDownCount i (oneHoleDecodeSpin enum s) = r then
    (v ⟨i, ⟨oneHoleDecodeSpin enum s, h⟩⟩ : ℂ)
  else 0

/-- In a connected fixed-population sector, the real ground ray has maximal
total spin on each occupied spin fiber of the projected hopping model. -/
theorem oneHole_connected_sector_saturated_spin {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (N r : ℕ)
    [Nonempty (OneHoleDownSector (ι := ι) r)]
    (W : ι → ι → ℝ) (enum : ∀ i : ι, Fin N ≃ {j : ι // j ≠ i})
    (hsym : ∀ i j, W i j = W j i) (hW : ∀ i j, 0 ≤ W i j)
    (hsite : ∀ i j, Relation.ReflTransGen (fun a b => 0 < W a b) i j)
    (hconn : ∀ x y : OneHoleDownSector (ι := ι) r,
      Relation.ReflTransGen
        (fun a b : OneHoleDownSector (ι := ι) r =>
          0 < W a.1 b.1 ∧ b.2.val = oneHoleSpinHop a.1 b.1 a.2.val) x y) :
    ∃ (k : ℝ) (p : ι → ℝ), (∀ i, 0 < p i) ∧
      (∀ i, ∑ j, W i j * p j = k * p i) ∧
      ∀ v : OneHoleDownSector (ι := ι) r → ℝ,
        let q := ∑ x, ∑ y, oneHoleSectorWeight W x y * v x * v y
        q ≤ k * (∑ x, v x ^ 2) ∧
          (q = k * (∑ x, v x ^ 2) ↔ ∃ c : ℝ, ∀ x, v x = c * p x.1) ∧
          (q = k * (∑ x, v x ^ 2) → ∀ i,
            totalSpinSq (oneHoleFiberAmplitude v i (enum i)) =
              (((N : ℂ) / 2) * ((N : ℂ) / 2 + 1)) • oneHoleFiberAmplitude v i (enum i)) := by
  sorry

end Coelestis.CondensedMatter
