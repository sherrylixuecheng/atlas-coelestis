import Coelestis.CondensedMatter.LiebMattisGlobalOrdering
import Coelestis.CondensedMatter.LiebMattisSpinFlip
import Coelestis.CondensedMatter.LiebMattisCasimirExchange
import Coelestis.CondensedMatter.LiebMattisSpinRepresentation
import Coelestis.CondensedMatter.LiebMattisSpinSModel
import Coelestis.CondensedMatter.LiebMattisSpinSConnectivity
import Coelestis.CondensedMatter.LiebMattisSpinSMarshall
import Coelestis.CondensedMatter.LiebMattisSpinSReference
import Coelestis.CondensedMatter.LiebMattisSpinSOrdering
import Coelestis.CondensedMatter.LiebMattisSpinSFlip
import Coelestis.CondensedMatter.LiebMattisSpinSLevels
import Coelestis.CondensedMatter.LiebMattisSpinSMultiplet

/-!
# CD-22 · Lieb–Mattis theorem: assembly

**Theory.** Lieb and Mattis (1962): for a Heisenberg antiferromagnet on a finite connected
bipartite graph with sublattices `A` and `B`, the ground level has total spin `|S_A − S_B|`, and
the lowest energy `E(S)` of total spin `S` increases strictly for `S ≥ |S_A − S_B|`.

This module re-exposes, under one module, the results proved in `LiebMattisGlobalOrdering`,
`LiebMattisSpinFlip`, `LiebMattisCasimirExchange` (spin one-half, on the CD-68 sector model),
`LiebMattisSpinRepresentation` (single-site spin-S matrices) and the spin-S chain
`LiebMattisSpinSModel`, `…Connectivity`, `…Marshall`, `…Reference`, `…Ordering`, `…Flip`,
`…Levels` and `…Multiplet`. Each theorem below wraps one theorem with its hypotheses intact;
nothing new is derived here.

**Version.** A finite connected exchange graph, bipartite with respect to `A`
(`hAB : G.Adj x y → (x ∈ A ↔ y ∉ A)`), with antiferromagnetic exchange `J > 0` on every edge;
site spins `S_x = (d x − 1)/2 ≥ 1/2` in the spin-S part. Total spin is the ladder-form Casimir
`S⁻S⁺ + S^z(S^z + 1)`, proved equal to `(Σ_x S_x)²` (CD-22.9 for spin one-half, CD-22.27 and
CD-22.28 for arbitrary spins). Only `J x y` with `x ∈ A` is read; `J` need not be symmetric.

**Not covered.** Ferromagnetic bonds inside a sublattice (allowed by the 1962 theorem, with
`J ≥ 0` between the sublattices); infinite lattices. The spin-one-half model of CD-22.1–CD-22.9
(CD-68 sectors) and the `d = 2` case of the spin-S model are separate models: no equivalence
between them is proved. CD-22.10–CD-22.13 and CD-22.29 are infrastructure, not Lieb–Mattis
statements.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-! ## Spin one-half (CD-22.1–CD-22.9) -/

section spin_half
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- CD-22.1. **Lieb–Mattis sector ordering (CD-22), spin one-half.** With `r* = min(|A|, |B|)`, the
sector ground energies `E_r` decrease strictly for `r ≤ r*` and do not decrease for
`r ≥ r*`. -/
theorem lm_half_sector_energy_order (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) :
    (∀ r : ℕ, r + 1 ≤ min A.card Aᶜ.card →
      groundEnergy (complexMatrix (heisenberg G A J (r + 1))) <
        groundEnergy (complexMatrix (heisenberg G A J r))) ∧
    (∀ r : ℕ, min A.card Aᶜ.card ≤ r → r + 1 ≤ Fintype.card V →
      groundEnergy (complexMatrix (heisenberg G A J r)) ≤
        groundEnergy (complexMatrix (heisenberg G A J (r + 1)))) := 
  Coelestis.CondensedMatter.lieb_mattis_sector_energy_order G hG A hAB J hJ

/-- CD-22.2. **Lieb–Mattis global ground sector (CD-22), spin one-half.** Every eigenvalue of the
Heisenberg Hamiltonian in every magnetization sector is at least the ground energy of the
sector `S^z = |S_A - S_B|` (`r* = min(|A|, |B|)` down spins), and strictly above it in every
sector with `S^z > |S_A - S_B|`. -/
theorem lm_half_global_ground (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) :
    let rs := min A.card Aᶜ.card
    (∀ r : ℕ, r ≤ Fintype.card V → ∀ (u : SpinSector V r → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J r *ᵥ u = a • u →
        groundEnergy (complexMatrix (heisenberg G A J rs)) ≤ a) ∧
    (∀ r : ℕ, r < rs → ∀ (u : SpinSector V r → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J r *ᵥ u = a • u →
        groundEnergy (complexMatrix (heisenberg G A J rs)) < a) := 
  Coelestis.CondensedMatter.lieb_mattis_global_ground G hG A hAB J hJ

/-- CD-22.3. **Lieb–Mattis spin levels (CD-22), spin one-half.** For `r ≤ min(|A|, |B|)` and
`S = N/2 - r ≥ |S_A - S_B|`, the ground vector of the sector `S^z = S` is strictly
Marshall-positive with total spin `S`, and no eigenvector of total spin `S` in a sector with
`-S ≤ S^z ≤ S` lies below it: the sector ground energy is the lowest energy `E(S)` of total
spin `S`. By `lieb_mattis_sector_energy_order`, `E(S)` increases strictly with `S`. -/
theorem lm_half_spin_level (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) (r : ℕ)
    (hr : r ≤ min A.card Aᶜ.card) :
    let S := liebMattisSz V r
    let E := groundEnergy (complexMatrix (heisenberg G A J r))
    (∃ v : SpinSector V r → ℝ, v ⬝ᵥ v = 1 ∧ heisenberg G A J r *ᵥ v = E • v ∧
      (∀ j, 0 < marshallSign A j * v j) ∧
      liebMattisCasimir V r *ᵥ v = (S * (S + 1)) • v) ∧
    ∀ n : ℕ, 2 * r + n ≤ Fintype.card V → ∀ (u : SpinSector V (r + n) → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J (r + n) *ᵥ u = a • u →
      liebMattisCasimir V (r + n) *ᵥ u = (S * (S + 1)) • u → E ≤ a := 
  Coelestis.CondensedMatter.lieb_mattis_spin_level G hG A hAB J hJ r hr

/-- CD-22.4. **Spin-flip symmetry.** Flipping all spins carries an eigenvector of the sector with `r`
down spins to a nonzero eigenvector of the sector with `N - r` down spins, same eigenvalue. -/
theorem lm_half_spin_flip_eigen (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (r : ℕ) (hr : r ≤ Fintype.card V) (u : SpinSector V r → ℝ) (a : ℝ) (hu : u ≠ 0)
    (hH : heisenberg G A J r *ᵥ u = a • u) :
    ∃ u' : SpinSector V (Fintype.card V - r) → ℝ, u' ≠ 0 ∧
      heisenberg G A J (Fintype.card V - r) *ᵥ u' = a • u' := 
  Coelestis.CondensedMatter.lieb_mattis_spin_flip_eigen G A J r hr u a hu hH

/-- CD-22.5. **Spin-flip symmetry of ground energies.** The sectors with `r` and `N - r` down spins
have the same ground energy. -/
theorem lm_half_spin_flip_ground_energy (G : SimpleGraph V) (A : Finset V)
    (J : V → V → ℝ) (r : ℕ) (hr : r ≤ Fintype.card V) :
    groundEnergy (complexMatrix (heisenberg G A J (Fintype.card V - r))) =
      groundEnergy (complexMatrix (heisenberg G A J r)) := 
  Coelestis.CondensedMatter.lieb_mattis_spin_flip_ground_energy G A J r hr

/-- CD-22.6. **Lieb–Mattis, two-sided strict exclusion (spin one-half).** Every eigenvalue in a sector
with `|S^z| > |S_A - S_B|` (fewer than `r*` or more than `N - r*` down spins) lies strictly
above the ground energy of the sector `S^z = |S_A - S_B|`. -/
theorem lm_half_global_ground_two_sided (G : SimpleGraph V) (hG : G.Connected)
    (A : Finset V) (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) :
    let rs := min A.card Aᶜ.card
    ∀ r : ℕ, r ≤ Fintype.card V → (r < rs ∨ Fintype.card V - rs < r) →
      ∀ (u : SpinSector V r → ℝ) (a : ℝ), u ≠ 0 → heisenberg G A J r *ᵥ u = a • u →
        groundEnergy (complexMatrix (heisenberg G A J rs)) < a := 
  Coelestis.CondensedMatter.lieb_mattis_global_ground_two_sided G hG A hAB J hJ

/-- CD-22.7. **Magnetization range of a total-spin multiplet.** A nonzero vector of Casimir eigenvalue
`S(S + 1)`, `S ≥ 0`, in any sector has `|S^z| ≤ S`. -/
theorem lm_half_casimir_sz_bound (r : ℕ) (v : SpinSector V r → ℝ) (hv : v ≠ 0)
    (S : ℝ) (hS : 0 ≤ S) (hC : liebMattisCasimir V r *ᵥ v = (S * (S + 1)) • v) :
    |liebMattisSz V r| ≤ S := 
  Coelestis.CondensedMatter.lieb_mattis_casimir_sz_bound r v hv S hS hC

/-- CD-22.8. **Lieb–Mattis lowest level of each spin, all sectors (spin one-half).** For
`r ≤ min(|A|, |B|)` and `S = N/2 - r`, every energy eigenvector of total spin `S`, in any
sector, has energy at least the ground energy of the sector `S^z = S`. -/
theorem lm_half_spin_level_all_sectors (G : SimpleGraph V) (hG : G.Connected)
    (A : Finset V) (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) (r : ℕ)
    (hr : r ≤ min A.card Aᶜ.card) :
    let S := liebMattisSz V r
    ∀ (k : ℕ) (u : SpinSector V k → ℝ) (a : ℝ), u ≠ 0 →
      heisenberg G A J k *ᵥ u = a • u →
      liebMattisCasimir V k *ᵥ u = (S * (S + 1)) • u →
      groundEnergy (complexMatrix (heisenberg G A J r)) ≤ a := 
  Coelestis.CondensedMatter.lieb_mattis_spin_level_all_sectors G hG A hAB J hJ r hr

/-- CD-22.9. **Ladder Casimir equals the squared total spin (spin one-half).** On every sector,
`S⁻S⁺ + S^z(S^z + 1) = Σ_{x ≠ y} S_x · S_y + (3/4) N`, the exchange-sum form of
`(Σ_x S_x)²` with `S_x² = 3/4`. -/
theorem lm_half_casimir_exchange (r : ℕ) :
    liebMattisCasimir V r =
      ∑ x : V, ∑ y ∈ (univ : Finset V).erase x, spinHalfBond (r := r) x y +
        ((3 / 4 : ℝ) * Fintype.card V) • (1 : Matrix (SpinSector V r) (SpinSector V r) ℝ) := 
  Coelestis.CondensedMatter.lieb_mattis_casimir_exchange r

end spin_half

/-! ## Single-site spin-S representation (infrastructure, CD-22.10–CD-22.13) -/

/-- CD-22.10. **su(2): `[S⁺, S⁻] = 2 S^z`.** -/
theorem su2_rep_plus_minus_commutator (d : ℕ) :
    spinPlus d * spinMinus d - spinMinus d * spinPlus d = (2 : ℝ) • spinZ d := 
  Coelestis.CondensedMatter.spin_plus_minus_commutator d

/-- CD-22.11. **su(2): `[S^z, S⁺] = S⁺`.** -/
theorem su2_rep_z_plus_commutator (d : ℕ) :
    spinZ d * spinPlus d - spinPlus d * spinZ d = spinPlus d := 
  Coelestis.CondensedMatter.spin_z_plus_commutator d

/-- CD-22.12. **su(2): `[S^z, S⁻] = -S⁻`.** -/
theorem su2_rep_z_minus_commutator (d : ℕ) :
    spinZ d * spinMinus d - spinMinus d * spinZ d = -spinMinus d := 
  Coelestis.CondensedMatter.spin_z_minus_commutator d

/-- CD-22.13. **Casimir of the spin-S representation:** `S⁻S⁺ + S^z(S^z + 1) = S(S + 1)`,
`S = (d - 1)/2`. -/
theorem su2_rep_casimir (d : ℕ) :
    spinMinus d * spinPlus d + spinZ d * (spinZ d + 1) =
      ((((d : ℝ) - 1) / 2) * (((d : ℝ) - 1) / 2 + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) := 
  Coelestis.CondensedMatter.spin_casimir d

/-! ## Arbitrary site spins (CD-22.14–CD-22.34) -/

section spin_s
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- CD-22.14. **The spin-S Heisenberg Hamiltonian commutes with the total raising operator.** -/
theorem lm_s_heisenberg_commute_plus (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    lmHeisenberg (d := d) G A J * lmTotPlus d = lmTotPlus d * lmHeisenberg (d := d) G A J := 
  Coelestis.CondensedMatter.lm_heisenberg_commute_plus G A J

/-- CD-22.15. **The spin-S Heisenberg Hamiltonian commutes with the total `S^z`.** -/
theorem lm_s_heisenberg_commute_z (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) :
    lmHeisenberg (d := d) G A J * lmTotZ d = lmTotZ d * lmHeisenberg (d := d) G A J := 
  Coelestis.CondensedMatter.lm_heisenberg_commute_z G A J

/-- CD-22.16. **Exchange moves connect every magnetization sector.** On a connected graph with all local
dimensions at least two, any two configurations with the same total lowering count are joined
by exchange moves. -/
theorem lm_s_exchange_connected (G : SimpleGraph V) (hG : G.Connected) (hd : ∀ x, 2 ≤ d x) (c t : LMCfg d)
    (hsum : ∑ x, (c x : ℕ) = ∑ x, (t x : ℕ)) : Relation.ReflTransGen (LMStep G) c t := 
  Coelestis.CondensedMatter.lm_reach G hG hd c t hsum

/-- CD-22.17. **Simple, Marshall-positive sector ground states for spin S.** On a connected bipartite
graph with antiferromagnetic exchange and site spins at least one half, every nonempty
magnetization sector has a simple complex ground eigenvalue, with a normalized real ground
vector `u` satisfying `lmSign A c * u c > 0` for every configuration `c`. -/
theorem lm_s_marshall_simple_ground (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hn : n ≤ ∑ x, (d x - 1)) :
    let H := lmSectorHam (d := d) G A J n
    let e := groundEnergy (complexMatrix H)
    (∃ u : LMSector d n → ℝ, u ⬝ᵥ u = 1 ∧ H *ᵥ u = e • u ∧ ∀ c, 0 < lmSign A c.1 * u c) ∧
      Module.finrank ℂ (Module.End.eigenspace (complexMatrix H).mulVecLin (e : ℂ)) = 1 := 
  Coelestis.CondensedMatter.lm_marshall_spin_s G hG A hAB J hJ hd n hn

/-- CD-22.18. **Marshall-nonnegative highest-weight reference vectors.** For
`n ≤ min(2 S_A, 2 S_B)` there is a nonzero vector supported on the sector with `n` lowerings,
annihilated by the total `S⁺`, whose components have the Marshall sign. -/
theorem lm_s_reference_vector (A : Finset V) (hd : ∀ x, 1 ≤ d x) (n : ℕ)
    (hnA : n ≤ ∑ x ∈ A, (d x - 1)) (hnB : n ≤ ∑ x ∈ Aᶜ, (d x - 1)) :
    ∃ w : LMCfg d → ℝ, lmTotPlus d *ᵥ w = 0 ∧ (∀ c, w c ≠ 0 → ∑ x, (c x : ℕ) = n) ∧
      (∀ c, 0 ≤ lmSign A c * w c) ∧ w ≠ 0 := 
  Coelestis.CondensedMatter.lm_reference_vector A hd n hnA hnB

/-- CD-22.19. **Sector ground states up to `n*` are highest weight.** -/
theorem lm_s_highest_weight (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hnA : n ≤ ∑ x ∈ A, (d x - 1)) (hnB : n ≤ ∑ x ∈ Aᶜ, (d x - 1))
    {v : LMCfg d → ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hE : lmHeisenberg (d := d) G A J *ᵥ v = lmGround (d := d) G A J n • v) :
    lmTotPlus d *ᵥ v = 0 := 
  Coelestis.CondensedMatter.lm_spin_s_highest_weight G hG A hAB J hJ hd n hnA hnB hv hE

/-- CD-22.20. **Spin of the sector ground states up to `n*`.** The ladder Casimir has eigenvalue
`M(M+1)` with `M = Σ S_x - n`. -/
theorem lm_s_sector_ground_casimir (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) (n : ℕ)
    (hnA : n ≤ ∑ x ∈ A, (d x - 1)) (hnB : n ≤ ∑ x ∈ Aᶜ, (d x - 1))
    {v : LMCfg d → ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hE : lmHeisenberg (d := d) G A J *ᵥ v = lmGround (d := d) G A J n • v) :
    lmCasimir d *ᵥ v = ((lmSpinMax d - n) * (lmSpinMax d - n + 1)) • v := 
  Coelestis.CondensedMatter.lm_spin_s_ground_casimir G hG A hAB J hJ hd n hnA hnB hv hE

/-- CD-22.21. **Lieb–Mattis sector ordering for spin S.** -/
theorem lm_s_sector_order (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    (∀ n : ℕ, n + 1 ≤ ns → lmGround (d := d) G A J (n + 1) < lmGround (d := d) G A J n) ∧
    (∀ n : ℕ, ns ≤ n → n + 1 ≤ ∑ x, (d x - 1) →
      lmGround (d := d) G A J n ≤ lmGround (d := d) G A J (n + 1)) := 
  Coelestis.CondensedMatter.lm_spin_s_sector_order G hG A hAB J hJ hd

/-- CD-22.22. **Lieb–Mattis global ground level for spin S.** Every eigenvalue of every magnetization
sector `n ≤ 2(S_A + S_B)` is at least the ground energy of the sector `n* = min(2S_A, 2S_B)`
(`S^z = |S_A - S_B|`), and strictly above it in every sector with `n < n*`
(`S^z > |S_A - S_B|`). -/
theorem lm_s_global_ground (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    (∀ n : ℕ, n ≤ ∑ x, (d x - 1) → ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSectorHam (d := d) G A J n *ᵥ u = a • u → lmGround (d := d) G A J ns ≤ a) ∧
    (∀ n : ℕ, n < ns → ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
      lmSectorHam (d := d) G A J n *ᵥ u = a • u → lmGround (d := d) G A J ns < a) := 
  Coelestis.CondensedMatter.lm_spin_s_global_ground G hG A hAB J hJ hd

/-- CD-22.23. **Spin-flip symmetry of sector ground energies for spin S.** For every graph, sublattice
and real exchange, and site dimensions `d x ≥ 1`, the sectors with `n` and `N - n` lowerings
(`S^z` and `-S^z`) have the same ground energy. -/
theorem lm_s_flip_ground_energy (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (hd : ∀ x, 1 ≤ d x) {n : ℕ} (hn : n ≤ ∑ x, (d x - 1)) :
    lmGround (d := d) G A J (∑ x, (d x - 1) - n) = lmGround (d := d) G A J n := 
  Coelestis.CondensedMatter.lm_flip_ground_energy G A J hd hn

/-- CD-22.24. **Two-sided Lieb–Mattis bound for spin S.** Under the Lieb–Mattis hypotheses, every
eigenvalue of every magnetization sector with `|S^z| > |S_A - S_B|`, that is `n < n*` or
`N - n* < n`, lies strictly above the ground energy of the sector `n*`. -/
theorem lm_s_global_ground_two_sided (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ n : ℕ, n ≤ ∑ x, (d x - 1) → (n < ns ∨ ∑ x, (d x - 1) - ns < n) →
      ∀ (u : LMSector d n → ℝ) (a : ℝ), u ≠ 0 →
        lmSectorHam (d := d) G A J n *ᵥ u = a • u → lmGround (d := d) G A J ns < a := 
  Coelestis.CondensedMatter.lm_spin_s_global_ground_two_sided G hG A hAB J hJ hd

/-- CD-22.25. **A vector of total spin `S` has `|S^z| ≤ S`.** -/
theorem lm_s_casimir_sz_bound {v : LMCfg d → ℝ} {k : ℕ}
    (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = k) (hvne : v ≠ 0) (S : ℝ) (hS : 0 ≤ S)
    (hC : lmCasimir d *ᵥ v = (S * (S + 1)) • v) : |lmSpinMax d - k| ≤ S := 
  Coelestis.CondensedMatter.lm_spin_s_casimir_sz_bound hv hvne S hS hC

/-- CD-22.26. **Lowest energy of total spin `S`, over all vectors.** For every graph, sublattice and
real exchange, and `2n ≤ Σ(d x - 1)` (`S = Σ S_x - n ≥ 0`), every nonzero eigenvector of the
Hamiltonian with Casimir eigenvalue `S(S+1)`, with no restriction on its magnetization, has
energy at least the ground energy `E_n` of the sector `S^z = S`. -/
theorem lm_s_spin_level (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ)
    (n : ℕ) (hn : 2 * n ≤ ∑ x, (d x - 1)) (hd : ∀ x, 1 ≤ d x) :
    let S := lmSpinMax d - n
    ∀ (v : LMCfg d → ℝ) (a : ℝ), v ≠ 0 →
      lmHeisenberg (d := d) G A J *ᵥ v = a • v → lmCasimir d *ᵥ v = (S * (S + 1)) • v →
      lmGround (d := d) G A J n ≤ a := 
  Coelestis.CondensedMatter.lm_spin_s_spin_level_general G A J n hn hd

/-- CD-22.27. **The ladder Casimir is the square of the total spin.** -/
theorem lm_s_casimir_eq_bond_sum : lmCasimir d = ∑ x, ∑ y, lmBond (d := d) x y := 
  Coelestis.CondensedMatter.lm_casimir_eq_bond_sum

/-- CD-22.28. **On-site value of the exchange: `S_x · S_x = S_x (S_x + 1)`.** -/
theorem lm_s_bond_self (x : V) :
    lmBond (d := d) x x =
      ((((d x : ℝ) - 1) / 2) * (((d x : ℝ) - 1) / 2 + 1)) • (1 : Matrix (LMCfg d) (LMCfg d) ℝ) := 
  Coelestis.CondensedMatter.lm_bond_self x

end spin_s

/-! ## Generic Marshall–Perron–Frobenius simplicity (infrastructure, CD-22.29) -/

section engine
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- CD-22.29. **Marshall–Perron–Frobenius engine.** A real symmetric matrix `H`, signs `ε` with
`ε² = 1`, sign-changed off-diagonal entries `≤ 0`, strictly negative along a relation `Step`
whose reflexive–transitive closure joins every pair of basis states: the complex ground
eigenvalue is simple and has a normalized real eigenvector with `ε c * u c > 0` for all `c`. -/
theorem marshall_sign_simple_ground [Nonempty C] {H : Matrix C C ℝ} (hH : H.IsSymm) (ε : C → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hoff : ∀ i j, i ≠ j → signedMatrix H ε i j ≤ 0)
    (Step : C → C → Prop) (hstep : ∀ i j, Step i j → signedMatrix H ε i j < 0)
    (hconn : ∀ i j, Relation.ReflTransGen Step i j) :
    let e := groundEnergy (complexMatrix H)
    (∃ u : C → ℝ, u ⬝ᵥ u = 1 ∧ H *ᵥ u = e • u ∧ ∀ c, 0 < ε c * u c) ∧
      Module.finrank ℂ (Module.End.eigenspace (complexMatrix H).mulVecLin (e : ℂ)) = 1 := 
  Coelestis.CondensedMatter.lm_marshall_engine hH ε hε hoff Step hstep hconn

end engine

/-! ## The ground multiplet for arbitrary site spins (CD-22.30–CD-22.34) -/

section spin_s
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- CD-22.30. **Ground energies of the ground multiplet sectors.** Under the Lieb–Mattis hypotheses, every
sector with `n* ≤ n ≤ N - n*` (that is `|S^z| ≤ |S_A - S_B|`) has the ground energy of the
sector `n*`. -/
theorem lm_s_multiplet_energy (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ n : ℕ, ns ≤ n → n ≤ ∑ x, (d x - 1) - ns →
      lmGround (d := d) G A J n = lmGround (d := d) G A J ns := 
  Coelestis.CondensedMatter.lm_spin_s_multiplet_energy G hG A hAB J hJ hd

/-- CD-22.31. **Lieb–Mattis ground level of the full Hamiltonian.** Every eigenvalue of the full
spin-S Hamiltonian is at least `E_{n*}`. -/
theorem lm_s_full_ground (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ (v : LMCfg d → ℝ) (a : ℝ), v ≠ 0 → lmHeisenberg (d := d) G A J *ᵥ v = a • v →
      lmGround (d := d) G A J ns ≤ a := 
  Coelestis.CondensedMatter.lm_spin_s_full_ground G hG A hAB J hJ hd

/-- CD-22.32. **Every ground vector has total spin `|S_A - S_B|`.** Under the Lieb–Mattis hypotheses,
every eigenvector of the full Hamiltonian with the energy `E_{n*}`, with no restriction on its
magnetization, has Casimir eigenvalue `M(M+1)` with `M = Σ S_x - n* = |S_A - S_B|`. -/
theorem lm_s_ground_spin (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ v : LMCfg d → ℝ, lmHeisenberg (d := d) G A J *ᵥ v = lmGround (d := d) G A J ns • v →
      lmCasimir d *ᵥ v = ((lmSpinMax d - ns) * (lmSpinMax d - ns + 1)) • v := 
  Coelestis.CondensedMatter.lm_spin_s_ground_spin G hG A hAB J hJ hd

/-- CD-22.33. **Degeneracy of the Lieb–Mattis ground level.** Under the Lieb–Mattis hypotheses the
eigenspace of the full Hamiltonian at the ground energy `E_{n*}` has dimension
`N - 2n* + 1 = 2|S_A - S_B| + 1`: it is exactly one spin-`|S_A - S_B|` multiplet. -/
theorem lm_s_ground_degeneracy (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (lmHeisenberg (d := d) G A J))
      (lmGround (d := d) G A J ns)) = ∑ x, (d x - 1) - 2 * ns + 1 := 
  Coelestis.CondensedMatter.lm_spin_s_ground_degeneracy G hG A hAB J hJ hd

/-- CD-22.34. **The ground spin is `|S_A - S_B|`.** With `S_A = Σ_{x ∈ A} S_x` and `S_B = Σ_{x ∉ A} S_x`,
`Σ S_x - n* = |S_A - S_B|`. -/
theorem lm_s_ground_spin_value (A : Finset V) (hd : ∀ x, 1 ≤ d x) :
    lmSpinMax d - ((min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1)) : ℕ) : ℝ) =
      |∑ x ∈ A, (((d x : ℝ) - 1) / 2) - ∑ x ∈ Aᶜ, (((d x : ℝ) - 1) / 2)| := 
  Coelestis.CondensedMatter.lm_spin_s_ground_spin_value A hd

end spin_s

end Coelestis.CondensedMatter
