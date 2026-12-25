import Coelestis.Inorganic.SkeletalElectronPairs
import Coelestis.Inorganic.SquarePyramidSkeletalModel
import Coelestis.Inorganic.PentagonalBipyramidSkeletalModel

/-!
# Polyhedral skeletal electron pair (Wade–Mingos) rules: assembly (IC-09)

**The empirical rule.** Wade (1971) and Mingos (1972): closo, nido and arachno cages with `n`
vertices have `n + 1`, `n + 2` and `n + 3` skeletal electron pairs. The structural rule itself is
empirical and is not formalized.

**What is formalized (theoretical models).** This module gathers, under one catalogue module, the
results of five files, with hypotheses unchanged:
* `SkeletalElectronPairs`: the decoupled radial–tangential model (complete-graph radial block,
  pairing-symmetric tangential block) giving `n + 1` bonding levels for every closo cage, the
  closo electron count, and the nido/arachno counts under Wade's explicit parent hypothesis;
* `OctahedralSkeletalModel`: a geometric Slater–Koster Hückel model of the octahedron with
  radial–tangential mixing, giving exactly seven bonding levels on an open parameter region and
  `B₆H₆²⁻`;
* `SquarePyramidSkeletalModel`: the same model with one vertex deleted, giving seven bonding
  levels (`n + 2`, parent count kept) and `B₅H₉`, which discharges the parent hypothesis for
  this cage;
* `TrigonalBipyramidSkeletalModel`: the same geometric model for the trigonal bipyramid, giving
  exactly six bonding levels on an open parameter region, `B₅H₅²⁻` and neutral `1,5-C₂B₃H₅`;
* `PentagonalBipyramidSkeletalModel`: the same geometric model for the pentagonal bipyramid,
  giving exactly eight bonding levels on an open parameter region, `B₇H₇²⁻` and neutral
  `C₂B₅H₇`.

Each theorem below restates one result of those files verbatim under a `wadeMingos_` name.

Catalogue id: IC-09. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Matrix

/-- **Radial count.** With `β < 0` and at least two vertices, the complete-graph radial block has
exactly one bonding level. -/
theorem wadeMingos_radial_one_bonding {n : ℕ} {β : ℝ} (hNeg : β < 0) (hTwo : 2 ≤ n) :
    bondingCount (radialHamiltonian n β) = 1 :=
  radial_one_bonding hNeg hTwo

/-- **Tangential count.** A real symmetric matrix anticommuting with an invertible matrix (up to
conjugation) and with no zero eigenvalue has exactly half of its levels bonding. -/
theorem wadeMingos_chiral_half_bonding {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix ι ι ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0) : 2 * bondingCount T = Fintype.card ι :=
  chiral_half_bonding hHerm hChiral hNonsing

/-- A pairing tangential block with nonsingular coupling has exactly `n` bonding levels out of
`2n`. -/
theorem wadeMingos_chiralTangential_bonding {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hDet : B.det
    ≠ 0) :
    bondingCount (chiralTangential B) = n :=
  chiralTangential_bonding B hDet

/-- **Closo count.** In the skeletal MO model a closo deltahedron with `n` vertices has exactly
`n + 1` bonding skeletal levels. -/
theorem wadeMingos_closo_skeletal_pairs {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin n ⊕ κ) (Fin n ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (hNeg : β < 0) (hTwo : 2 ≤ n) (hCard : Fintype.card κ = 2 * n)
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hDecoupled : H = Matrix.fromBlocks (radialHamiltonian n β) 0 0 T) :
    bondingCount H = n + 1 :=
  closo_skeletal_pairs H T hNeg hTwo hCard hHerm hChiral hNonsing hDecoupled

/-- **Closo electron count.** If the skeletal electrons of a BH/CH cage with `n` vertices exactly
fill the bonding levels of the closo skeletal model, there are `2n + 2` skeletal electrons. -/
theorem wadeMingos_closo_electron_count {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin n ⊕ κ) (Fin n ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (boron carbon extraH : ℕ) (charge : ℤ)
    (hNeg : β < 0) (hTwo : 2 ≤ n) (hCard : Fintype.card κ = 2 * n)
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hDecoupled : H = Matrix.fromBlocks (radialHamiltonian n β) 0 0 T)
    (hClosedShell : skeletalElectrons boron carbon extraH charge = 2 * (bondingCount H : ℤ)) :
    skeletalElectrons boron carbon extraH charge = 2 * (n : ℤ) + 2 :=
  closo_electron_count H T boron carbon extraH charge hNeg hTwo hCard hHerm hChiral hNonsing
      hDecoupled hClosedShell

/-- **Closo boranes are dianions.** An all-BH closo cage `BₙHₙ^q` that fills exactly the bonding
skeletal levels has charge `q = -2`. -/
theorem wadeMingos_closo_borane_dianion {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin n ⊕ κ) (Fin n ⊕ κ) ℝ) (T : Matrix κ κ ℝ) (charge : ℤ)
    (hNeg : β < 0) (hTwo : 2 ≤ n) (hCard : Fintype.card κ = 2 * n)
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hDecoupled : H = Matrix.fromBlocks (radialHamiltonian n β) 0 0 T)
    (hClosedShell : skeletalElectrons n 0 0 charge = 2 * (bondingCount H : ℤ)) :
    charge = -2 :=
  closo_borane_dianion H T charge hNeg hTwo hCard hHerm hChiral hNonsing hDecoupled hClosedShell

/-- **Parent-cage count (nido, arachno).** Under Wade's parent hypothesis, a cage with `n`
vertices whose skeletal levels are those of a closo parent with `n + k` vertices needs
`n + k + 1` skeletal electron pairs when it fills exactly the bonding levels. -/
theorem wadeMingos_parent_cage_electron_count {n k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {β : ℝ}
    (H : Matrix (Fin (n + k) ⊕ κ) (Fin (n + k) ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (boron carbon extraH : ℕ) (charge : ℤ)
    (hVertices : boron + carbon = n)
    (hNeg : β < 0) (hTwo : 2 ≤ n + k) (hCard : Fintype.card κ = 2 * (n + k))
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hParent : H = Matrix.fromBlocks (radialHamiltonian (n + k) β) 0 0 T)
    (hClosedShell : skeletalElectrons boron carbon extraH charge = 2 * (bondingCount H : ℤ)) :
    skeletalElectrons boron carbon extraH charge = 2 * ((boron + carbon : ℕ) + k + 1 : ℤ) :=
  parent_cage_electron_count H T boron carbon extraH charge hVertices hNeg hTwo hCard hHerm
      hChiral hNonsing hParent hClosedShell

/-- **Nido count.** A cage with `n` vertices on a closo parent with `n + 1` vertices needs
`n + 2` skeletal electron pairs. -/
theorem wadeMingos_nido_electron_count {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin (n + 1) ⊕ κ) (Fin (n + 1) ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (boron carbon extraH : ℕ) (charge : ℤ)
    (hVertices : boron + carbon = n)
    (hNeg : β < 0) (hTwo : 2 ≤ n + 1) (hCard : Fintype.card κ = 2 * (n + 1))
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hParent : H = Matrix.fromBlocks (radialHamiltonian (n + 1) β) 0 0 T)
    (hClosedShell : skeletalElectrons boron carbon extraH charge = 2 * (bondingCount H : ℤ)) :
    skeletalElectrons boron carbon extraH charge = 2 * ((n : ℤ) + 2) :=
  nido_electron_count H T boron carbon extraH charge hVertices hNeg hTwo hCard hHerm hChiral
      hNonsing hParent hClosedShell

/-- **Arachno count.** A cage with `n` vertices on a closo parent with `n + 2` vertices needs
`n + 3` skeletal electron pairs. -/
theorem wadeMingos_arachno_electron_count {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {β : ℝ}
    (H : Matrix (Fin (n + 2) ⊕ κ) (Fin (n + 2) ⊕ κ) ℝ) (T : Matrix κ κ ℝ)
    (boron carbon extraH : ℕ) (charge : ℤ)
    (hVertices : boron + carbon = n)
    (hNeg : β < 0) (hTwo : 2 ≤ n + 2) (hCard : Fintype.card κ = 2 * (n + 2))
    (hHerm : T.IsHermitian) (hChiral : ∃ S : (Matrix κ κ ℝ)ˣ, S.val * T * S.val⁻¹ = -T)
    (hNonsing : T.det ≠ 0)
    (hParent : H = Matrix.fromBlocks (radialHamiltonian (n + 2) β) 0 0 T)
    (hClosedShell : skeletalElectrons boron carbon extraH charge = 2 * (bondingCount H : ℤ)) :
    skeletalElectrons boron carbon extraH charge = 2 * ((n : ℤ) + 3) :=
  arachno_electron_count H T boron carbon extraH charge hVertices hNeg hTwo hCard hHerm hChiral
      hNonsing hParent hClosedShell

/-- **Octahedral closo count.** In the geometric skeletal Hückel model of the octahedron, with
`βr < 0`, `π < 0`, `γ ≠ 0` and `σ ≠ π`, exactly `7 = n + 1` of the 18 skeletal levels are
bonding. -/
theorem wadeMingos_octahedron_seven_bonding {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) :
    bondingCount (octahedronHamiltonian βr σ π γ) = 7 :=
  octahedron_seven_bonding hRadial hPi hMix hSigmaPi

/-- **`B₆H₆²⁻`.** If the skeletal electrons of `B₆H₆^q` exactly fill the bonding levels of the
geometric octahedral model, then `q = -2`. -/
theorem wadeMingos_octahedron_borane_dianion {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) (charge : ℤ)
    (hClosedShell : skeletalElectrons 6 0 0 charge =
      2 * (bondingCount (octahedronHamiltonian βr σ π γ) : ℤ)) :
    charge = -2 :=
  octahedron_borane_dianion hRadial hPi hMix hSigmaPi charge hClosedShell

/-- **Nido square pyramid.** In the geometric skeletal Hückel model restricted to the square
pyramid, with `βr < 0`, `π < 0`, `γ ≠ 0` and `σ ≠ π`, exactly `7 = n + 2` of the 15 skeletal
levels are bonding (`n = 5`). -/
theorem wadeMingos_squarePyramid_seven_bonding {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) :
    bondingCount (pyramidHamiltonian βr σ π γ) = 7 :=
  squarePyramid_seven_bonding hRadial hPi hMix hSigmaPi

/-- **Parent hypothesis discharged for the octahedron.** Deleting one vertex of the octahedral
cage leaves the number of bonding skeletal levels unchanged. -/
theorem wadeMingos_squarePyramid_keeps_parent_count {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) :
    bondingCount (pyramidHamiltonian βr σ π γ) =
      bondingCount (octahedronHamiltonian βr σ π γ) :=
  squarePyramid_keeps_parent_count hRadial hPi hMix hSigmaPi

/-- **`B₅H₉`.** A neutral square-pyramidal borane `B₅H_(5+h)` whose skeletal electrons exactly
fill the bonding levels of the model has `h = 4` extra hydrogens. -/
theorem wadeMingos_squarePyramid_borane_extra_hydrogens {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi :
    π < 0)
    (hMix : γ ≠ 0) (hSigmaPi : σ ≠ π) (extraH : ℕ)
    (hClosedShell : skeletalElectrons 5 0 extraH 0 =
      2 * (bondingCount (pyramidHamiltonian βr σ π γ) : ℤ)) :
    extraH = 4 :=
  squarePyramid_borane_extra_hydrogens hRadial hPi hMix hSigmaPi extraH hClosedShell

/-- **Trigonal-bipyramidal closo count.** In the geometric skeletal Hückel model of the trigonal
bipyramid, with `βr < 0`, `π < 0`, `γ ≠ 0` and `0 ≤ σ ≤ -9π`, exactly `6 = n + 1` of the 15
skeletal levels are bonding (`n = 5`). -/
theorem wadeMingos_trigonalBipyramid_six_bonding {βr σ π γ : ℝ} (hRadial : βr < 0) (hPi : π < 0)
    (hMix : γ ≠ 0) (hSigma : 0 ≤ σ) (hSigmaPi : σ ≤ -9 * π) :
    bondingCount (trigonalBipyramidHamiltonian βr σ π γ) = 6 :=
  trigonalBipyramid_six_bonding hRadial hPi hMix hSigma hSigmaPi

/-- **`B₅H₅²⁻`.** If the skeletal electrons of `B₅H₅^q` exactly fill the bonding levels of the
geometric trigonal-bipyramid model, then `q = -2`. -/
theorem wadeMingos_trigonalBipyramid_borane_dianion {βr σ π γ : ℝ} (hRadial : βr < 0)
    (hPi : π < 0) (hMix : γ ≠ 0) (hSigma : 0 ≤ σ) (hSigmaPi : σ ≤ -9 * π) (charge : ℤ)
    (hClosedShell : skeletalElectrons 5 0 0 charge =
      2 * (bondingCount (trigonalBipyramidHamiltonian βr σ π γ) : ℤ)) :
    charge = -2 :=
  trigonalBipyramid_borane_dianion hRadial hPi hMix hSigma hSigmaPi charge hClosedShell

/-- **`1,5-C₂B₃H₅`.** A dicarbaborane `C₂B₃H₅^q` whose skeletal electrons exactly fill the
bonding levels of the trigonal-bipyramid model is neutral. -/
theorem wadeMingos_trigonalBipyramid_carborane_neutral {βr σ π γ : ℝ} (hRadial : βr < 0)
    (hPi : π < 0) (hMix : γ ≠ 0) (hSigma : 0 ≤ σ) (hSigmaPi : σ ≤ -9 * π) (charge : ℤ)
    (hClosedShell : skeletalElectrons 3 2 0 charge =
      2 * (bondingCount (trigonalBipyramidHamiltonian βr σ π γ) : ℤ)) :
    charge = 0 :=
  trigonalBipyramid_carborane_neutral hRadial hPi hMix hSigma hSigmaPi charge hClosedShell

/-- **Pentagonal-bipyramidal closo count.** In the geometric skeletal Hückel model of the
pentagonal bipyramid, with `βr < 0`, `π < 0`, `0 ≤ σ` and `βr π < 6 γ²`, exactly `8 = n + 1` of
the 21 skeletal levels are bonding (`n = 7`). -/
theorem wadeMingos_pentagonalBipyramid_eight_bonding {βr σ π γ : ℝ} (hRadial : βr < 0)
    (hPi : π < 0) (hSigma : 0 ≤ σ) (hMix : βr * π < 6 * γ ^ 2) :
    bondingCount (pentagonalBipyramidHamiltonian βr σ π γ) = 8 :=
  pentagonalBipyramid_eight_bonding hRadial hPi hSigma hMix

/-- **`B₇H₇²⁻`.** If the skeletal electrons of `B₇H₇^q` exactly fill the bonding levels of the
geometric pentagonal-bipyramid model, then `q = -2`. -/
theorem wadeMingos_pentagonalBipyramid_borane_dianion {βr σ π γ : ℝ} (hRadial : βr < 0)
    (hPi : π < 0) (hSigma : 0 ≤ σ) (hMix : βr * π < 6 * γ ^ 2) (charge : ℤ)
    (hClosedShell : skeletalElectrons 7 0 0 charge =
      2 * (bondingCount (pentagonalBipyramidHamiltonian βr σ π γ) : ℤ)) :
    charge = -2 :=
  pentagonalBipyramid_borane_dianion hRadial hPi hSigma hMix charge hClosedShell

/-- **`C₂B₅H₇`.** A dicarbaborane `C₂B₅H₇^q` whose skeletal electrons exactly fill the bonding
levels of the pentagonal-bipyramid model is neutral. -/
theorem wadeMingos_pentagonalBipyramid_carborane_neutral {βr σ π γ : ℝ} (hRadial : βr < 0)
    (hPi : π < 0) (hSigma : 0 ≤ σ) (hMix : βr * π < 6 * γ ^ 2) (charge : ℤ)
    (hClosedShell : skeletalElectrons 5 2 0 charge =
      2 * (bondingCount (pentagonalBipyramidHamiltonian βr σ π γ) : ℤ)) :
    charge = 0 :=
  pentagonalBipyramid_carborane_neutral hRadial hPi hSigma hMix charge hClosedShell

end Coelestis.Inorganic
