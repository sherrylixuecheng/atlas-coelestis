import TrineBound.FreeGroup

namespace TrineBound

namespace Certificate

/-- The 4 even basis polynomials for `M₁` (orthogonal to the trine kernel at `u = -1`). -/
def u1E0 : Poly := [([], Z3.s3), ([.a], 1), ([.b], 1)]
def u1E1 : Poly := [([], 1), ([.a, .b], ⟨-1, 0⟩), ([.b, .a], ⟨-1, 0⟩)]
def u1E2 : Poly := [([], ⟨2, 0⟩), ([.a, .c], 1), ([.b, .c], ⟨-1, 0⟩), ([.c, .a], 1), ([.c, .b], ⟨-1, 0⟩)]
def u1E3 : Poly := [([.a, .c], 1), ([.b, .c], ⟨-1, 0⟩), ([.c, .a], ⟨-1, 0⟩), ([.c, .b], 1)]

/-- The 3 odd basis polynomials for `M₁` (orthogonal to the trine kernel at `u = -1`). -/
def u1O0 : Poly := [([.a], 1), ([.b], ⟨-1, 0⟩), ([.c], 1)]
def u1O1 : Poly := [([.a], Z3.s3), ([.b], -Z3.s3), ([.a, .b], 1), ([.b, .a], ⟨-1, 0⟩)]
def u1O2 : Poly := [([.a, .c], 1), ([.b, .c], 1), ([.c, .a], 1), ([.c, .b], 1)]

/-- The 4 even basis polynomials for `S₂ = M₁ - (a + b - (√3 - 4/3))/2` (trine kernel at `u = +1`). -/
def u2E0 : Poly := [([], -Z3.s3), ([.a], 1), ([.b], 1)]
def u2E1 : Poly := u1E1
def u2E2 : Poly := u1E2
def u2E3 : Poly := u1E3

/-- The 3 odd basis polynomials for `S₂` (trine kernel at `u = +1`). -/
def u2O0 : Poly := u1O0
def u2O1 : Poly := [([.a], -Z3.s3), ([.b], Z3.s3), ([.a, .b], 1), ([.b, .a], ⟨-1, 0⟩)]
def u2O2 : Poly := u1O2

def u1E : Fin 4 → Poly
  | ⟨0, _⟩ => u1E0
  | ⟨1, _⟩ => u1E1
  | ⟨2, _⟩ => u1E2
  | ⟨3, _⟩ => u1E3

def u1O : Fin 3 → Poly
  | ⟨0, _⟩ => u1O0
  | ⟨1, _⟩ => u1O1
  | ⟨2, _⟩ => u1O2

def u2E : Fin 4 → Poly
  | ⟨0, _⟩ => u2E0
  | ⟨1, _⟩ => u2E1
  | ⟨2, _⟩ => u2E2
  | ⟨3, _⟩ => u2E3

def u2O : Fin 3 → Poly
  | ⟨0, _⟩ => u2O0
  | ⟨1, _⟩ => u2O1
  | ⟨2, _⟩ => u2O2

/-- Exact `ℤ[√3]` Gram block `1296 · A₁` (4×4). -/
def A1 : Fin 4 → Fin 4 → Z3
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨84, -12⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨-90, 40⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨-27, 16⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨63, -36⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨-90, 40⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨-48, 36⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨3, 0⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨-6, 6⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨-27, 16⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨3, 0⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨-24, 15⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨48, -27⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨63, -36⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨-6, 6⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨48, -27⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨-30, 21⟩

/-- Exact `ℤ[√3]` Gram block `216 · B₁` (3×3; multiplied by 6 in `1296 · M₁`). -/
def B1 : Fin 3 → Fin 3 → Z3
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨4, -2⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨-2, 2⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨-4, 2⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨-4, 2⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨2, -1⟩

/-- Exact `ℤ[√3]` Gram block `1296 · A₂` (4×4). -/
def A2 : Fin 4 → Fin 4 → Z3
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨-78, 96⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨-18, 34⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨-27, 16⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨-9, 12⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨-18, 34⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨-30, 36⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨3, 0⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨-6, 6⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨-27, 16⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨3, 0⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨24, -12⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨-9, 12⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨-6, 6⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨18, -6⟩

/-- Exact `ℤ[√3]` Gram block `216 · B₂` (3×3; multiplied by 6 in `1296 · S₂`). -/
def B2 : Fin 3 → Fin 3 → Z3
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨4, -2⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, 2⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨-4, 2⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨-4, 2⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨2, -1⟩

/-- Quadratic form polynomial `∑_{i,j} G(i,j) · u(i)* · u(j)` for 4×4 and 3×3 blocks. -/
def quadRow4 (G : Fin 4 → Fin 4 → Z3) (u : Fin 4 → Poly) (i : Fin 4) : Poly :=
  Poly.add
    (Poly.add (Poly.smul (G i 0) (Poly.mul (Poly.star (u i)) (u 0)))
              (Poly.smul (G i 1) (Poly.mul (Poly.star (u i)) (u 1))))
    (Poly.add (Poly.smul (G i 2) (Poly.mul (Poly.star (u i)) (u 2)))
              (Poly.smul (G i 3) (Poly.mul (Poly.star (u i)) (u 3))))

def quadPoly4 (G : Fin 4 → Fin 4 → Z3) (u : Fin 4 → Poly) : Poly :=
  Poly.add
    (Poly.add (quadRow4 G u 0) (quadRow4 G u 1))
    (Poly.add (quadRow4 G u 2) (quadRow4 G u 3))

def quadRow3 (G : Fin 3 → Fin 3 → Z3) (u : Fin 3 → Poly) (i : Fin 3) : Poly :=
  Poly.add
    (Poly.smul (G i 0) (Poly.mul (Poly.star (u i)) (u 0)))
    (Poly.add (Poly.smul (G i 1) (Poly.mul (Poly.star (u i)) (u 1)))
              (Poly.smul (G i 2) (Poly.mul (Poly.star (u i)) (u 2))))

def quadPoly3 (G : Fin 3 → Fin 3 → Z3) (u : Fin 3 → Poly) : Poly :=
  Poly.add (quadRow3 G u 0) (Poly.add (quadRow3 G u 1) (quadRow3 G u 2))

/-- The scaled POVM polynomial `1296 · M₁` constructed directly from its Gram blocks `A₁, B₁`. -/
def M1_raw : Poly :=
  Poly.add (quadPoly4 A1 u1E) (Poly.smul ⟨6, 0⟩ (quadPoly3 B1 u1O))

/-- The scaled margin polynomial `1296 · S₂` constructed directly from its Gram blocks `A₂, B₂`. -/
def S2_raw : Poly :=
  Poly.add (quadPoly4 A2 u2E) (Poly.smul ⟨6, 0⟩ (quadPoly3 B2 u2O))

/-- Explicit 41-term canonical form of `1296 · M₁`. -/
def M1_canon : Poly := [
  ([], ⟨432, 0⟩),
  ([.a], ⟨-108, 208⟩),
  ([.b], ⟨-108, 208⟩),
  ([.a, .b], ⟨102, -24⟩),
  ([.a, .c], ⟨51, -12⟩),
  ([.b, .a], ⟨102, -24⟩),
  ([.b, .c], ⟨-51, 12⟩),
  ([.c, .a], ⟨51, -12⟩),
  ([.c, .b], ⟨-51, 12⟩),
  ([.a, .b, .a], ⟨108, -56⟩),
  ([.a, .b, .c], ⟨0, -4⟩),
  ([.a, .c, .a], ⟨-108, 56⟩),
  ([.b, .a, .b], ⟨108, -56⟩),
  ([.b, .a, .c], ⟨0, 4⟩),
  ([.b, .c, .b], ⟨108, -56⟩),
  ([.c, .a, .b], ⟨0, 4⟩),
  ([.c, .b, .a], ⟨0, -4⟩),
  ([.a, .b, .a, .b], ⟨-36, 24⟩),
  ([.a, .b, .a, .c], ⟨27, -18⟩),
  ([.a, .b, .c, .a], ⟨15, -6⟩),
  ([.a, .b, .c, .b], ⟨33, -18⟩),
  ([.a, .c, .a, .b], ⟨-33, 18⟩),
  ([.a, .c, .a, .c], ⟨18, -12⟩),
  ([.a, .c, .b, .a], ⟨15, -6⟩),
  ([.a, .c, .b, .c], ⟨6, 0⟩),
  ([.b, .a, .b, .a], ⟨-36, 24⟩),
  ([.b, .a, .b, .c], ⟨-27, 18⟩),
  ([.b, .a, .c, .a], ⟨-33, 18⟩),
  ([.b, .a, .c, .b], ⟨-15, 6⟩),
  ([.b, .c, .a, .b], ⟨-15, 6⟩),
  ([.b, .c, .a, .c], ⟨6, 0⟩),
  ([.b, .c, .b, .a], ⟨33, -18⟩),
  ([.b, .c, .b, .c], ⟨18, -12⟩),
  ([.c, .a, .b, .a], ⟨27, -18⟩),
  ([.c, .a, .b, .c], ⟨-30, 12⟩),
  ([.c, .a, .c, .a], ⟨18, -12⟩),
  ([.c, .a, .c, .b], ⟨6, 0⟩),
  ([.c, .b, .a, .b], ⟨-27, 18⟩),
  ([.c, .b, .a, .c], ⟨-30, 12⟩),
  ([.c, .b, .c, .a], ⟨6, 0⟩),
  ([.c, .b, .c, .b], ⟨18, -12⟩)
]

/-- Explicit 41-term canonical form of `1296 · S₂`. -/
def S2_canon : Poly := [
  ([], ⟨-432, 648⟩),
  ([.a], ⟨-756, 208⟩),
  ([.b], ⟨-756, 208⟩),
  ([.a, .b], ⟨102, -24⟩),
  ([.a, .c], ⟨51, -12⟩),
  ([.b, .a], ⟨102, -24⟩),
  ([.b, .c], ⟨-51, 12⟩),
  ([.c, .a], ⟨51, -12⟩),
  ([.c, .b], ⟨-51, 12⟩),
  ([.a, .b, .a], ⟨108, -56⟩),
  ([.a, .b, .c], ⟨0, -4⟩),
  ([.a, .c, .a], ⟨-108, 56⟩),
  ([.b, .a, .b], ⟨108, -56⟩),
  ([.b, .a, .c], ⟨0, 4⟩),
  ([.b, .c, .b], ⟨108, -56⟩),
  ([.c, .a, .b], ⟨0, 4⟩),
  ([.c, .b, .a], ⟨0, -4⟩),
  ([.a, .b, .a, .b], ⟨-36, 24⟩),
  ([.a, .b, .a, .c], ⟨27, -18⟩),
  ([.a, .b, .c, .a], ⟨15, -6⟩),
  ([.a, .b, .c, .b], ⟨33, -18⟩),
  ([.a, .c, .a, .b], ⟨-33, 18⟩),
  ([.a, .c, .a, .c], ⟨18, -12⟩),
  ([.a, .c, .b, .a], ⟨15, -6⟩),
  ([.a, .c, .b, .c], ⟨6, 0⟩),
  ([.b, .a, .b, .a], ⟨-36, 24⟩),
  ([.b, .a, .b, .c], ⟨-27, 18⟩),
  ([.b, .a, .c, .a], ⟨-33, 18⟩),
  ([.b, .a, .c, .b], ⟨-15, 6⟩),
  ([.b, .c, .a, .b], ⟨-15, 6⟩),
  ([.b, .c, .a, .c], ⟨6, 0⟩),
  ([.b, .c, .b, .a], ⟨33, -18⟩),
  ([.b, .c, .b, .c], ⟨18, -12⟩),
  ([.c, .a, .b, .a], ⟨27, -18⟩),
  ([.c, .a, .b, .c], ⟨-30, 12⟩),
  ([.c, .a, .c, .a], ⟨18, -12⟩),
  ([.c, .a, .c, .b], ⟨6, 0⟩),
  ([.c, .b, .a, .b], ⟨-27, 18⟩),
  ([.c, .b, .a, .c], ⟨-30, 12⟩),
  ([.c, .b, .c, .a], ⟨6, 0⟩),
  ([.c, .b, .c, .b], ⟨18, -12⟩)
]

/-- Canonicalized row-by-row quadratic forms (shallow recursion, identical evaluation). -/
def canonAdd (p q : Poly) : Poly := Poly.canon (Poly.add p q)

def quadRow4C (G : Fin 4 → Fin 4 → Z3) (u : Fin 4 → Poly) (i : Fin 4) : Poly :=
  canonAdd
    (canonAdd (Poly.canon (Poly.smul (G i 0) (Poly.mul (Poly.star (u i)) (u 0))))
              (Poly.canon (Poly.smul (G i 1) (Poly.mul (Poly.star (u i)) (u 1)))))
    (canonAdd (Poly.canon (Poly.smul (G i 2) (Poly.mul (Poly.star (u i)) (u 2))))
              (Poly.canon (Poly.smul (G i 3) (Poly.mul (Poly.star (u i)) (u 3)))))

def quadPoly4C (G : Fin 4 → Fin 4 → Z3) (u : Fin 4 → Poly) : Poly :=
  canonAdd (canonAdd (quadRow4C G u 0) (quadRow4C G u 1))
           (canonAdd (quadRow4C G u 2) (quadRow4C G u 3))

def quadRow3C (G : Fin 3 → Fin 3 → Z3) (u : Fin 3 → Poly) (i : Fin 3) : Poly :=
  canonAdd
    (Poly.canon (Poly.smul (G i 0) (Poly.mul (Poly.star (u i)) (u 0))))
    (canonAdd (Poly.canon (Poly.smul (G i 1) (Poly.mul (Poly.star (u i)) (u 1))))
              (Poly.canon (Poly.smul (G i 2) (Poly.mul (Poly.star (u i)) (u 2)))))

def quadPoly3C (G : Fin 3 → Fin 3 → Z3) (u : Fin 3 → Poly) : Poly :=
  canonAdd (quadRow3C G u 0) (canonAdd (quadRow3C G u 1) (quadRow3C G u 2))

/-- Kernel-verified polynomial identity: canonicalized `M1_raw` equals `M1_canon`. -/
theorem M1_canon_eq :
    canonAdd (quadPoly4C A1 u1E) (Poly.canon (Poly.smul ⟨6, 0⟩ (quadPoly3C B1 u1O))) = M1_canon := by
  decide

/-- Kernel-verified polynomial identity: canonicalized `S2_raw` equals `S2_canon`. -/
theorem S2_canon_eq :
    canonAdd (quadPoly4C A2 u2E) (Poly.canon (Poly.smul ⟨6, 0⟩ (quadPoly3C B2 u2O))) = S2_canon := by
  decide

/-- Kernel-verified exact POVM partition of unity: `1296·(M₁ + M₂ + M₃) = 1296·1`. -/
theorem povm_sum_canon_eq :
    Poly.canon (Poly.add M1_canon (Poly.add (Poly.sigma M1_canon) (Poly.sigma (Poly.sigma M1_canon)))) =
    [([], ⟨1296, 0⟩)] := by decide

/-- Kernel-verified exact margin identity:
    `1296·M₁ - 1296·S₂ = (864 - 648√3)·1 + 648·a + 648·b`. -/
theorem margin_canon_eq :
    Poly.canon (Poly.add M1_canon (Poly.smul ⟨-1, 0⟩ S2_canon)) =
    [([], ⟨864, -648⟩), ([.a], ⟨648, 0⟩), ([.b], ⟨648, 0⟩)] := by decide

/-! ### Exact Bareiss fraction-free `ℤ[√3]` SOS certificates for `A₁`, `A₂`, `B₁`, `B₂` -/

def scaleA1 : Z3 := ⟨-1064829798820572975936, 614779770993854907456⟩

def coeffsA1 : Fin 4 → Z3
  | ⟨0, _⟩ => ⟨-10162082026743561792, 5867080793725382928⟩
  | ⟨1, _⟩ => ⟨275140551017664, -158852471073876⟩
  | ⟨2, _⟩ => ⟨12941927604, -7471998252⟩
  | ⟨3, _⟩ => ⟨-1919952, 1125936⟩

def rowsA1 : Fin 4 → Fin 4 → Z3
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨84, -12⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨-90, 40⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨-27, 16⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨63, -36⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨-18228, 10800⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨-4098, 2484⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨9270, -5184⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨1113984, -642996⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨-2227446, 1285812⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨123509961, -71308080⟩

def scaleA2 : Z3 := ⟨-72587369559202680960, 41908340963071944000⟩

def coeffsA2 : Fin 4 → Z3
  | ⟨0, _⟩ => ⟨297152076226438080, -171560790324793440⟩
  | ⟨1, _⟩ => ⟨17849277579600, -10305250696440⟩
  | ⟨2, _⟩ => ⟨-4153802310, 2399159736⟩
  | ⟨3, _⟩ => ⟨-1981080, 1204128⟩

def rowsA2 : Fin 4 → Fin 4 → Z3
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨-78, 96⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨-18, 34⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨-27, 16⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨-9, 12⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨8916, -4464⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨-2352, 1494⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨810, -522⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨526320, -302040⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨38268, -22014⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨17017317, -9814068⟩

/-- Direct single-digit 3-term SOS for `B₁` (scale = 1). -/
def coeffsB1 : Fin 3 → Z3
  | ⟨0, _⟩ => ⟨4, -2⟩
  | ⟨1, _⟩ => ⟨2, -1⟩
  | ⟨2, _⟩ => ⟨-10, 6⟩

def rowsB1 : Fin 3 → Fin 3 → Z3
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨-2, 0⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨1, 0⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨1, 0⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨0, 0⟩

/-- Direct single-digit 3-term SOS for `B₂` (scale = 1). -/
def coeffsB2 : Fin 3 → Z3
  | ⟨0, _⟩ => ⟨4, -2⟩
  | ⟨1, _⟩ => ⟨2, -1⟩
  | ⟨2, _⟩ => ⟨-7, 6⟩

def rowsB2 : Fin 3 → Fin 3 → Z3 := rowsB1

def sosSum4 (coeffs : Fin 4 → Z3) (rows : Fin 4 → Fin 4 → Z3) (i j : Fin 4) : Z3 :=
  coeffs 0 * rows 0 i * rows 0 j +
  coeffs 1 * rows 1 i * rows 1 j +
  coeffs 2 * rows 2 i * rows 2 j +
  coeffs 3 * rows 3 i * rows 3 j

def sosSum3 (coeffs : Fin 3 → Z3) (rows : Fin 3 → Fin 3 → Z3) (i j : Fin 3) : Z3 :=
  coeffs 0 * rows 0 i * rows 0 j +
  coeffs 1 * rows 1 i * rows 1 j +
  coeffs 2 * rows 2 i * rows 2 j

theorem scaleA1_pos : scaleA1.isPos = true := by decide
theorem coeffsA1_pos : ∀ r : Fin 4, (coeffsA1 r).isPos = true := by decide
theorem A1_sos_eq : ∀ i j : Fin 4, scaleA1 * A1 i j = sosSum4 coeffsA1 rowsA1 i j := by decide

theorem scaleA2_pos : scaleA2.isPos = true := by decide
theorem coeffsA2_pos : ∀ r : Fin 4, (coeffsA2 r).isPos = true := by decide
theorem A2_sos_eq : ∀ i j : Fin 4, scaleA2 * A2 i j = sosSum4 coeffsA2 rowsA2 i j := by decide

theorem coeffsB1_pos : ∀ r : Fin 3, (coeffsB1 r).isPos = true := by decide
theorem B1_sos_eq : ∀ i j : Fin 3, B1 i j = sosSum3 coeffsB1 rowsB1 i j := by decide

theorem coeffsB2_pos : ∀ r : Fin 3, (coeffsB2 r).isPos = true := by decide
theorem B2_sos_eq : ∀ i j : Fin 3, B2 i j = sosSum3 coeffsB2 rowsB2 i j := by decide

end Certificate

end TrineBound
