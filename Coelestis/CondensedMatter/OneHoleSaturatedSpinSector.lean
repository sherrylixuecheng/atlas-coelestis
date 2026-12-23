import Coelestis.CondensedMatter.OneHoleSectorGroundRay
import Coelestis.CondensedMatter.SpinHalfSymmetricCasimir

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
  exact (oneHoleOccupiedSwap i j).symm.sum_comp (fun k => if σ k then (1 : ℕ) else 0)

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

private theorem oneHole_decode_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} {i : ι} (enum : Fin N ≃ {j : ι // j ≠ i}) (s : Config N) :
    oneHoleDownCount i (oneHoleDecodeSpin enum s) =
      ∑ j, if s j = 1 then (1 : ℕ) else 0 := by
  simpa [oneHoleDownCount, oneHoleDecodeSpin] using
    enum.symm.sum_comp (fun j : Fin N => if s j = 1 then (1 : ℕ) else 0)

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
  let P : ∀ i : ι, oneHoleSpinConfig i → Prop := fun i σ => oneHoleDownCount i σ = r
  have hP (i j : ι) (σ : oneHoleSpinConfig i) (hs : P i σ) :
      P j (oneHoleSpinHop i j σ) := (oneHole_hop_down_count i j σ).trans hs
  have hsector (x y : OneHoleDownSector (ι := ι) r) :
      Relation.ReflTransGen
        (fun a b : OneHoleDownSector (ι := ι) r => 0 < oneHoleSectorWeight W a b) x y := by
    induction hconn x y with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      apply Relation.ReflTransGen.tail ih
      have hhop := hab.2
      simpa [oneHoleSectorWeight, oneHoleConfigWeight, hhop] using hab.1
  obtain ⟨k, p, hp, he, hg⟩ := oneHole_sector_ground_ray W P hsym hW hsite hP hsector
  refine ⟨k, p, hp, he, fun v => ⟨(hg v).1, (hg v).2, ?_⟩⟩
  intro hEq i
  obtain ⟨c, hc⟩ := (hg v).2.mp hEq
  apply spin_half_symmetric_casimir
  intro a b
  funext s
  change oneHoleFiberAmplitude v i (enum i) (s ∘ Equiv.swap a b) =
    oneHoleFiberAmplitude v i (enum i) s
  have hpop : oneHoleDownCount i (oneHoleDecodeSpin (enum i) (s ∘ Equiv.swap a b)) =
      oneHoleDownCount i (oneHoleDecodeSpin (enum i) s) := by
    simp only [oneHole_decode_count]
    exact Equiv.sum_comp (Equiv.swap a b) (fun j => if s j = 1 then (1 : ℕ) else 0)
  by_cases h : oneHoleDownCount i (oneHoleDecodeSpin (enum i) s) = r
  · simp only [oneHoleFiberAmplitude, dif_pos h, dif_pos (hpop.trans h), hc]
  · have hs : oneHoleDownCount i (oneHoleDecodeSpin (enum i) (s ∘ Equiv.swap a b)) ≠ r :=
      fun he => h (hpop.symm.trans he)
    simp only [oneHoleFiberAmplitude, dif_neg h, dif_neg hs]

end Coelestis.CondensedMatter
