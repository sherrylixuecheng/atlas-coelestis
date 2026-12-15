import HodgeVol3.AlgHelpers

namespace HodgeVol3

def starEuclidVec (v : Vec6) : Vec6 :=
  { v0 := v.v5, v1 := -v.v4, v2 := v.v3,
    v3 := v.v2, v4 := -v.v1, v5 := v.v0 }

def starLorentzVec (v : Vec6) : Vec6 :=
  { v0 := -v.v5, v1 := v.v4, v2 := -v.v3,
    v3 := v.v2, v4 := -v.v1, v5 := v.v0 }

def pntIntertwinerR (v : Vec6) : Vec6 :=
  { v0 := v.v0, v1 := v.v1, v2 := v.v2,
    v3 := v.v5, v4 := -v.v4, v5 := v.v3 }

def starPntVec (v : Vec6) : Vec6 :=
  { v0 := v.v3, v1 := v.v4, v2 := v.v5,
    v3 := v.v0, v4 := v.v1, v5 := v.v2 }

def eta2MetricVec (v : Vec6) : Vec6 :=
  { v0 := -v.v0, v1 := -v.v1, v2 := -v.v2,
    v3 := v.v3, v4 := v.v4, v5 := v.v5 }

-- Blueprint Theorem 1 (Exact Published Signature)
theorem HodgeStar4D.involution_intertwiner_and_helicity
    (v : Vec6) (e1 e2 e3 b1 b2 b3 : Int) :
    let zRe : Vec6 := { v0 := e1, v1 := e2, v2 := e3,
                        v3 := b3, v4 := -b2, v5 := b1 }
    let zIm : Vec6 := { v0 := b1, v1 := b2, v2 := b3,
                        v3 := -e3, v4 := e2, v5 := -e1 }
    And (starEuclidVec (starEuclidVec v) = v)
        (And (pntIntertwinerR (starPntVec (pntIntertwinerR v)) =
                starEuclidVec v)
             (And (starLorentzVec zRe =
                     { v0 := -b1, v1 := -b2, v2 := -b3,
                       v3 := e3, v4 := -e2, v5 := e1 })
                  (starLorentzVec zIm = zRe))) := by
  cases v
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [starEuclidVec] <;> (apply AlgHelpers.vec6_eq <;> omega)
  · dsimp [pntIntertwinerR, starPntVec, starEuclidVec] <;> (apply AlgHelpers.vec6_eq <;> omega)
  · dsimp [starLorentzVec] <;> (apply AlgHelpers.vec6_eq <;> omega)
  · dsimp [starLorentzVec] <;> (apply AlgHelpers.vec6_eq <;> omega)

theorem HodgeStar4D.lorentz_complex_structure (v : Vec6) :
    starLorentzVec (starLorentzVec v) = neg6 v := by
  cases v
  dsimp [starLorentzVec, neg6] <;> (apply AlgHelpers.vec6_eq <;> omega)

theorem HodgeStar4D.lorentz_minkowski_selfadjoint (u v : Vec6) :
    dot6 (starLorentzVec u) (eta2MetricVec v) =
    dot6 u (eta2MetricVec (starLorentzVec v)) := by
  cases u
  cases v
  dsimp [dot6, starLorentzVec, eta2MetricVec]
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  omega

theorem HodgeStar4D.riemann_silberstein_minus_helicity
    (e1 e2 e3 b1 b2 b3 : Int) :
    let zRe : Vec6 := { v0 := e1, v1 := e2, v2 := e3,
                        v3 := b3, v4 := -b2, v5 := b1 }
    let zNegIm : Vec6 := { v0 := -b1, v1 := -b2, v2 := -b3,
                           v3 := e3, v4 := -e2, v5 := e1 }
    And (starLorentzVec zRe = zNegIm) (starLorentzVec zNegIm = neg6 zRe) := by
  constructor
  · dsimp [starLorentzVec] <;> (apply AlgHelpers.vec6_eq <;> omega)
  · dsimp [starLorentzVec, neg6] <;> (apply AlgHelpers.vec6_eq <;> omega)

theorem HodgeStar4D.star_euclid_symmetric_and_isometry (u v : Vec6) :
    (dot6 (starEuclidVec u) v = dot6 u (starEuclidVec v)) ∧
    (dot6 (starEuclidVec u) (starEuclidVec v) = dot6 u v) := by
  cases u
  cases v
  constructor
  · dsimp [dot6, starEuclidVec]
    simp only [Int.neg_mul, Int.mul_neg]
    omega
  · dsimp [dot6, starEuclidVec]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

theorem HodgeStar4D.star_lorentz_skew_isometry_and_null (u v : Vec6) :
    (dot6 (starLorentzVec u) v = -dot6 u (starLorentzVec v)) ∧
    (dot6 (starLorentzVec u) (starLorentzVec v) = dot6 u v) ∧
    (dot6 (starLorentzVec v) v = 0) := by
  rcases u with ⟨u0,u1,u2,u3,u4,u5⟩
  rcases v with ⟨v0,v1,v2,v3,v4,v5⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp [dot6, starLorentzVec]
    simp only [Int.neg_mul, Int.mul_neg]
    omega
  · dsimp [dot6, starLorentzVec]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega
  · dsimp [dot6, starLorentzVec]
    simp only [Int.neg_mul]
    have h05 : v5 * v0 = v0 * v5 := Int.mul_comm v5 v0
    have h14 : v4 * v1 = v1 * v4 := Int.mul_comm v4 v1
    have h23 : v3 * v2 = v2 * v3 := Int.mul_comm v3 v2
    omega

theorem HodgeStar4D.pnt_intertwiner_isometry_and_involution (u v : Vec6) :
    (pntIntertwinerR (pntIntertwinerR v) = v) ∧
    (dot6 (pntIntertwinerR u) (pntIntertwinerR v) = dot6 u v) := by
  cases u
  cases v
  constructor
  · dsimp [pntIntertwinerR] <;> (apply AlgHelpers.vec6_eq <;> omega)
  · dsimp [dot6, pntIntertwinerR]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

end HodgeVol3
