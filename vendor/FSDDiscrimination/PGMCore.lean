import WalshPOVM

noncomputable section
open Matrix FiniteRecords
open scoped ComplexOrder
namespace WordDecisions
set_option linter.unusedSectionVars false

variable {H : Type*} [Fintype H] [DecidableEq H]

theorem evSym (A B : Mat H) : ev A B = ev B A :=
  congrArg Complex.re (trace_mul_comm A B)

theorem evSquareNonneg {B : Mat H} (hb : B.IsHermitian) : 0 ≤ ev B B := by
  simpa [ev] using ev_nonneg (M := (1:Mat H)) Matrix.PosSemidef.one (squarePSD hb)

theorem hermScale (c : ℝ) {A : Mat H} (h : A.IsHermitian) : (scale c A).IsHermitian := by
  change ((c:ℂ) • A)ᴴ=_
  simp [Matrix.conjTranspose_smul,h.eq,scale]

theorem hermSand {A B : Mat H} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A*B*A).IsHermitian := by
  change (A*B*A)ᴴ=_
  simp [Matrix.conjTranspose_mul,hA.eq,hB.eq,mul_assoc]

theorem evSand (A B C : Mat H) : ev (A*B*A) C = ev B (A*C*A) := by
  unfold ev
  congr 1
  rw [show A*B*A*C=A*(B*(A*C)) by noncomm_ring, trace_mul_comm A]
  congr 1
  noncomm_ring

theorem hilbertSchmidtUnit {B C : Mat H} (hb : B.IsHermitian) (hc : C.IsHermitian)
    (hs : ev C C ≤ 1) : (ev C B)^2 ≤ ev B B := by
  let g := ev C B
  have h := evSquareNonneg (hb.sub (hermScale g hc))
  rw [ev_sub,ev_sub_right,ev_sub_right,ev_rightScale,ev_rightScale] at h
  simp only [scale,ev_scale] at h
  rw [evSym B C] at h
  have eh := mul_le_mul_of_nonneg_left hs (sq_nonneg g)
  change 0 ≤ _ - g*g - (g*g-g*(g*ev C C)) at h
  change g^2 ≤ _
  nlinarith only [h, eh]

 
theorem binarySandwichPGM {T O Δ : Mat H} (ht : T.IsHermitian) (ho : O.IsHermitian)
    (hd : Δ.IsHermitian) (hi : O*O=1) (hn : ev (T*T) (T*T)=1) :
    (ev O (T*Δ*T))^2 ≤ ev Δ Δ := by
  let S := T*T
  let U := O*S*O
  have hs : S.IsHermitian := by change (T*T)ᴴ=_; simp [Matrix.conjTranspose_mul,ht.eq,S]
  have hu : U.IsHermitian := hermSand ho hs
  have en : ev U U=1 := by
    unfold U
    rw [evSand,show O*(O*S*O)*O=(O*O)*S*(O*O) by noncomm_ring,hi,one_mul,mul_one]
    exact hn
  have hh := evSquareNonneg (hs.sub hu)
  rw [ev_sub,ev_sub_right,ev_sub_right,en,evSym U S] at hh
  have h1 : ev (T*O*T) (T*O*T) = ev S U := by
    rw [evSand,show T*(T*O*T)*T=S*O*S by unfold S; noncomm_ring,←evSand]
    change (trace (S*O*S*O)).re=(trace (S*(O*S*O))).re
    rw [show S*O*S*O = S*(O*S*O) by noncomm_ring]
  rw [←evSand]
  apply hilbertSchmidtUnit hd (hermSand ht ho)
  rw [h1]
  change ev S S=1 at hn
  linarith

#print axioms binarySandwichPGM
end WordDecisions
