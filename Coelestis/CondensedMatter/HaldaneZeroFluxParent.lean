import Coelestis.CondensedMatter.HaldaneProjectorChern
import Mathlib.Analysis.Complex.Trigonometric

/-!
# CD-14 · Real-space zero flux and the Haldane occupied-band Chern number

Use integer coordinates in the two primitive Bravais directions of the honeycomb
lattice. A and B are the two sites per cell and B lies at one third of the sum
of the primitive directions relative to A. The three B-to-A nearest hoppings
have displacements zero, e₁ and e₂ and real amplitude one. The oriented
same-sublattice hops along e₁, −e₂ and e₂−e₁ have amplitude t, with opposite
Peierls phases on the two sublattices and reversed phases on the reverse links.

The oriented primitive hexagon is divided into the central A triangle and its
three ear triangles. Adding their signed path phases cancels the internal
chords and gives the boundary phase exactly in ℝ. The Fourier sum of the same
hoppings has scalar diagonal shift and the Pauli coefficients of the existing
Haldane projector with c = t sin φ. The occupied-band Chern number has magnitude
one in the opposite-mass region and is zero in the gapped exterior. The sign
uses the (k₁,k₂) phase-angle orientation of the projector theorem.

Link phases are lifted real angles in radians. Dividing a signed path angle
by 2π gives oriented flux in flux-quantum units. The real primitive boundary
sum is exactly zero. Berry curvature is a quantity in momentum space.
-/

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- In a honeycomb site, false labels A and true labels B. -/
abbrev HaldanePeierlsSite := Bool × (ℤ × ℤ)

/-- The three oriented next-nearest directions are e₁, −e₂ and e₂−e₁. -/
def haldanePeierlsDirection (d : ℤ × ℤ) : ℤ :=
  if d = (1, 0) ∨ d = (0, -1) ∨ d = (-1, 1) then 1
  else if d = (-1, 0) ∨ d = (0, 1) ∨ d = (1, -1) then -1 else 0

/-- The lift to real phases on directed links, in the periodic Peierls gauge. -/
def haldanePeierlsPhase (φ : ℝ) (p q : HaldanePeierlsSite) : ℝ :=
  if p.1 = q.1 then
    (if p.1 then 1 else -1) *
      (haldanePeierlsDirection (q.2.1 - p.2.1, q.2.2 - p.2.2) : ℝ) * φ
  else 0

/-- Sum a closed path with starting vertex p and the subsequent vertices in order. -/
def haldanePeierlsPath (φ : ℝ) (p : HaldanePeierlsSite) (rest : List HaldanePeierlsSite) : ℝ :=
  (((p :: rest).zip (rest ++ [p])).map (fun (u, v) => haldanePeierlsPhase φ u v)).sum

/-- Four clockwise subplaquettes in the scaled affine coordinates of one hexagon. -/
def haldanePeierlsCellPieces (φ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (haldanePeierlsPath φ (false, (0, 0)) [(false, (1, 0)), (false, (1, -1))],
   haldanePeierlsPath φ (false, (0, 0)) [(true, (0, 0)), (false, (1, 0))],
   haldanePeierlsPath φ (false, (1, 0)) [(true, (1, -1)), (false, (1, -1))],
   haldanePeierlsPath φ (false, (1, -1)) [(true, (0, -1)), (false, (0, 0))])

/-- Signed lifted phase around the nearest-neighbour perimeter of the primitive hexagon. -/
def haldanePeierlsCellFlux (φ : ℝ) : ℝ :=
  haldanePeierlsPath φ (false, (0, 0))
    [(true, (0, 0)), (false, (1, 0)), (true, (1, -1)), (false, (1, -1)), (true, (0, -1))]

/-- The complex phase factor in sine-cosine coordinates. -/
noncomputable def haldanePeierlsCis (a : ℝ) : ℂ := ⟨Real.cos a, Real.sin a⟩

/-- The row-to-column hopping kernel in cell-displacement coordinates. -/
noncomputable def haldanePeierlsHopping (m t φ : ℝ) (s u : Bool) (d : ℤ × ℤ) : ℂ :=
  if s = u then
    if d = (0, 0) then (if s then -m else m : ℝ)
    else if haldanePeierlsDirection d = 0 then 0
    else (t : ℂ) * haldanePeierlsCis (haldanePeierlsPhase φ (s, (0, 0)) (u, d))
  else
    let q := if s then d else (-d.1, -d.2)
    if q = (0, 0) ∨ q = (1, 0) ∨ q = (0, 1) then 1 else 0

/-- Support of the hopping kernel, including the onsite displacement. -/
def haldanePeierlsDisplacement (i : Fin 7) : ℤ × ℤ :=
  ![(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, 1), (1, -1)] i

/-- Fourier transform of the periodic real-space hopping, with convention e^(i k·d). -/
noncomputable def haldanePeierlsBloch (m t φ : ℝ) (k : ℝ × ℝ) : Matrix Bool Bool ℂ :=
  fun s u => ∑ i : Fin 7,
    let d := haldanePeierlsDisplacement i
    haldanePeierlsHopping m t φ s u d *
      haldanePeierlsCis ((d.1 : ℝ) * k.1 + (d.2 : ℝ) * k.2)

/-- The scalar term in the two-band Bloch matrix. -/
noncomputable def haldanePeierlsShift (t φ : ℝ) (k : ℝ × ℝ) : ℝ :=
  2 * t * Real.cos φ * (Real.cos k.1 + Real.cos k.2 + Real.cos (k.2 - k.1))

/-- Occupied-band Chern integral from the Pauli coefficients of the Fourier-transformed hopping. -/
noncomputable def haldanePeierlsOccupiedChern (m t φ : ℝ) : ℝ :=
  let H := haldanePeierlsBloch m t φ
  let X (k : ℝ × ℝ) := (H k true false).re
  let Y (k : ℝ × ℝ) := (H k true false).im
  let Z (k : ℝ × ℝ) := ((H k false false).re - (H k true true).re) / 2
  let R (k : ℝ × ℝ) := Real.sqrt (X k ^ 2 + Y k ^ 2 + Z k ^ 2)
  (1 / (2 * Real.pi)) *
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      haldaneProjectorBerryCurvature (fun k => X k / R k) (fun k => Y k / R k)
        (fun k => Z k / R k) (x, y))

/-- In the periodic real lift, the signed subplaquette phases add up to the zero boundary phase. -/
theorem haldane_peierls_primitive_flux (φ : ℝ) :
    haldanePeierlsCellPieces φ = (-3 * φ, φ, φ, φ) ∧
    (let f := haldanePeierlsCellPieces φ
     f.1 + f.2.1 + f.2.2.1 + f.2.2.2 = haldanePeierlsCellFlux φ) ∧
    haldanePeierlsCellFlux φ = 0 := by
  have hPieces : haldanePeierlsCellPieces φ = (-3 * φ, φ, φ, φ) := by
    ext <;> norm_num [haldanePeierlsCellPieces, haldanePeierlsPath, haldanePeierlsPhase,
      haldanePeierlsDirection] <;> ring
  have hBoundary : haldanePeierlsCellFlux φ = 0 := by
    norm_num [haldanePeierlsCellFlux, haldanePeierlsPath, haldanePeierlsPhase]
  refine ⟨hPieces, ?_, hBoundary⟩
  rw [hPieces, hBoundary]
  ring

set_option maxHeartbeats 1000000 in
/-- Fourier transformation of the same hoppings gives the Hermitian Haldane Bloch matrix. -/
theorem haldane_peierls_bloch_coefficients (m t φ : ℝ) (k : ℝ × ℝ) :
    let H := haldanePeierlsBloch m t φ k
    let z := haldaneAngleZ m (t * Real.sin φ) k
    H true false = ⟨haldaneAngleX k, haldaneAngleY k⟩ ∧
    H false true = star (H true false) ∧
    H false false = ((haldanePeierlsShift t φ k + z : ℝ) : ℂ) ∧
    H true true = ((haldanePeierlsShift t φ k - z : ℝ) : ℂ) := by
  dsimp only
  have hLower : haldanePeierlsBloch m t φ k true false =
      ⟨haldaneAngleX k, haldaneAngleY k⟩ := by
    apply Complex.ext <;>
      norm_num [haldanePeierlsBloch, haldanePeierlsDisplacement, haldanePeierlsHopping,
        haldanePeierlsCis, Fin.sum_univ_succ, haldaneAngleX, haldaneAngleY,
        Complex.add_re, Complex.add_im] <;> ring
  refine ⟨hLower, ?_, ?_, ?_⟩
  · rw [hLower]
    apply Complex.ext <;>
      norm_num [haldanePeierlsBloch, haldanePeierlsDisplacement, haldanePeierlsHopping,
        haldanePeierlsCis, Fin.sum_univ_succ, haldaneAngleX, haldaneAngleY,
        Complex.add_re, Complex.add_im, Complex.star_def] <;> ring
  · apply Complex.ext <;>
      simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
      norm_num [haldanePeierlsBloch, haldanePeierlsDisplacement, haldanePeierlsHopping,
        haldanePeierlsPhase, haldanePeierlsDirection, haldanePeierlsCis, Fin.sum_univ_succ,
        haldanePeierlsShift, haldaneAngleZ, haldaneMass, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add,
        sub_eq_add_neg] <;> ring
  · apply Complex.ext <;>
      simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
      norm_num [haldanePeierlsBloch, haldanePeierlsDisplacement, haldanePeierlsHopping,
        haldanePeierlsPhase, haldanePeierlsDirection, haldanePeierlsCis, Fin.sum_univ_succ,
        haldanePeierlsShift, haldaneAngleZ, haldaneMass, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add,
        sub_eq_add_neg] <;> ring

/-- The same hoppings give zero primitive-cell flux and the full gapped Chern phase diagram. -/
theorem haldane_peierls_zero_flux_chern (m t φ : ℝ)
    (hgap : m ^ 2 ≠ 27 * (t * Real.sin φ) ^ 2) :
    haldanePeierlsCellFlux φ = 0 ∧
    haldanePeierlsOccupiedChern m t φ =
      if m ^ 2 < 27 * (t * Real.sin φ) ^ 2 then
        (if 0 < t * Real.sin φ then 1 else -1) else 0 := by
  refine ⟨(haldane_peierls_primitive_flux φ).2.2, ?_⟩
  let c := t * Real.sin φ
  let H := haldanePeierlsBloch m t φ
  have hX : (fun k => (H k true false).re) = haldaneAngleX := by
    funext k
    exact congrArg Complex.re (haldane_peierls_bloch_coefficients m t φ k).1
  have hY : (fun k => (H k true false).im) = haldaneAngleY := by
    funext k
    exact congrArg Complex.im (haldane_peierls_bloch_coefficients m t φ k).1
  have hZ : (fun k => ((H k false false).re - (H k true true).re) / 2) = haldaneAngleZ m c := by
    funext k
    obtain ⟨_, _, hA, hB⟩ := haldane_peierls_bloch_coefficients m t φ k
    change ((haldanePeierlsBloch m t φ k false false).re -
      (haldanePeierlsBloch m t φ k true true).re) / 2 = _
    rw [hA, hB]
    simp only [Complex.ofReal_re]
    change (haldanePeierlsShift t φ k + haldaneAngleZ m c k -
      (haldanePeierlsShift t φ k - haldaneAngleZ m c k)) / 2 = _
    ring
  unfold haldanePeierlsOccupiedChern
  -- Rewrite the coefficient functions before expanding the projector integral.
  change (let X := fun k => (H k true false).re
          let Y := fun k => (H k true false).im
          let Z := fun k => ((H k false false).re - (H k true true).re) / 2
          let R := fun k => Real.sqrt (X k ^ 2 + Y k ^ 2 + Z k ^ 2)
          (1 / (2 * Real.pi)) * (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            haldaneProjectorBerryCurvature (fun k => X k / R k)
              (fun k => Y k / R k) (fun k => Z k / R k) (x, y))) = _
  rw [hX, hY, hZ]
  change (1 / (2 * Real.pi)) *
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      haldaneProjectorBerryCurvature
        (fun k => haldaneAngleX k / haldaneAngleRadius m c k)
        (fun k => haldaneAngleY k / haldaneAngleRadius m c k)
        (fun k => haldaneAngleZ m c k / haldaneAngleRadius m c k) (x, y)) = _
  rw [haldane_projector_chern_eq_valley_index m c hgap, haldane_north_valley_index m c hgap]
  change ((if m ^ 2 < 27 * c ^ 2 then (if 0 < c then 1 else -1) else 0 : ℤ) : ℝ) =
    (if m ^ 2 < 27 * c ^ 2 then (if 0 < c then 1 else -1) else 0)
  by_cases h : m ^ 2 < 27 * c ^ 2
  · by_cases hc : 0 < c <;> simp [h, hc]
  · simp [h]

end Coelestis.CondensedMatter
