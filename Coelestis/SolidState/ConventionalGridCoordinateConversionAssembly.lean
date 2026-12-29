import Coelestis.SolidState.BravaisExactRepresentativeAssembly

/-!
# Conventional half-grid and doubled integer coordinates (SS-11)

An integer coordinate equals twice its integer quotient by two plus the
appropriate half-grid residue. Thus ordinary conventional half-grid
coordinates and doubled integer coordinates describe the same point sets,
with centring offsets carried by the three residues modulo two.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false

namespace Coelestis.SolidState

local notation "V3" => (Fin 3 → ℝ)
local notation "Parity" => (Fin 3 → Fin 2)

private def halfResidue (n : ℤ) : Fin 2 := if n % 2 = 0 then 0 else 1

private lemma half_value (r : Fin 2) : orthoHalf r = (r.val : ℝ) / 2 := by
  fin_cases r <;> norm_num [orthoHalf]

private lemma integer_split_by_two (n : ℤ) :
    (n : ℝ) = 2 * (((n / 2 : ℤ) : ℝ) + orthoHalf (halfResidue n)) := by
  by_cases h : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    have he' : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) := by exact_mod_cast he
    simpa [halfResidue, h, orthoHalf] using he'
  · have he : n = 2 * (n / 2) + 1 := by omega
    have he' : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast he
    rw [halfResidue, if_neg h, half_value]
    norm_num
    linarith

private lemma integer_join_half (n : ℤ) (r : Fin 2) :
    halfResidue (2 * n + r.val) = r ∧
      ((2 * n + r.val : ℤ) : ℝ) = 2 * ((n : ℝ) + orthoHalf r) := by
  have hCast : ((2 * n + r.val : ℤ) : ℝ) = 2 * ((n : ℝ) + orthoHalf r) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, half_value]
    ring
  refine ⟨?_, hCast⟩
  fin_cases r
  · have h : (2 * n + 0) % 2 = 0 := by omega
    change (if (2 * n + 0) % 2 = 0 then (0 : Fin 2) else 1) = 0
    rw [if_pos h]
  · have h : (2 * n + 1) % 2 ≠ 0 := by omega
    change (if (2 * n + 1) % 2 = 0 then (0 : Fin 2) else 1) = 1
    rw [if_neg h]

/-- The cubic doubled-coordinate grid is twice its ordinary coordinate half-grid.
The statement applies to every offset set, including the P, I and F centring subgroups. -/
theorem cubic_doubled_grid_as_half_grid (S : Set OrthoParity) :
    cubicIndexedPoint '' cubicDoubledGrid S =
      (fun x : V3 => (2 : ℝ) • x) '' orthoNormalizedGrid (orthoIndexedResidue '' S) := by
  ext p
  constructor
  · rintro ⟨_, ⟨⟨i,j,k⟩, hu, rfl⟩, rfl⟩
    let x : V3 := ![(i : ℝ) / 2, j / 2, k / 2]
    let u : OrthoParity := cubicCoordinateResidues (i,j,k)
    refine ⟨x, ⟨![i/2, j/2, k/2], orthoIndexedResidue u, ⟨u, hu, rfl⟩, ?_⟩, ?_⟩
    · intro l
      fin_cases l
      · change (i : ℝ) / 2 = ((i / 2 : ℤ) : ℝ) + orthoHalf (halfResidue i)
        linarith [integer_split_by_two i]
      · change (j : ℝ) / 2 = ((j / 2 : ℤ) : ℝ) + orthoHalf (halfResidue j)
        linarith [integer_split_by_two j]
      · change (k : ℝ) / 2 = ((k / 2 : ℤ) : ℝ) + orthoHalf (halfResidue k)
        linarith [integer_split_by_two k]
    · funext l
      fin_cases l <;> norm_num [x, cubicIndexedPoint] <;> ring
  · rintro ⟨x, ⟨n, _, ⟨u, hu, rfl⟩, hx⟩, rfl⟩
    let p : HexTriple := (2 * n 0 + u.1.val, 2 * n 1 + u.2.1.val, 2 * n 2 + u.2.2.val)
    obtain ⟨hi, hi'⟩ := integer_join_half (n 0) u.1
    obtain ⟨hj, hj'⟩ := integer_join_half (n 1) u.2.1
    obtain ⟨hk, hk'⟩ := integer_join_half (n 2) u.2.2
    refine ⟨((p.1 : ℝ), p.2.1, p.2.2), ⟨p, ?_, rfl⟩, ?_⟩
    · change (halfResidue (2 * n 0 + u.1.val), halfResidue (2 * n 1 + u.2.1.val),
        halfResidue (2 * n 2 + u.2.2.val)) ∈ S
      rwa [hi, hj, hk]
    · funext l
      fin_cases l
      · change ((2 * n 0 + u.1.val : ℤ) : ℝ) = 2 * x 0
        rw [hi', hx 0]
        rfl
      · change ((2 * n 1 + u.2.1.val : ℤ) : ℝ) = 2 * x 1
        rw [hj', hx 1]
        rfl
      · change ((2 * n 2 + u.2.2.val : ℤ) : ℝ) = 2 * x 2
        rw [hk', hx 2]
        rfl

/-- The zero-offset conventional half-grid is the integer grid. -/
theorem primitive_conventional_half_grid_eq :
    orthoNormalizedGrid ({0} : Set Parity) = conventionalIntegerGrid := by
  ext x
  constructor
  · rintro ⟨n, u, hu, hx⟩
    obtain rfl : u = 0 := Set.mem_singleton_iff.mp hu
    exact ⟨n, funext fun i => by simpa [orthoHalf] using hx i⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, 0, by simp, fun i => by simp [orthoHalf]⟩

end Coelestis.SolidState
