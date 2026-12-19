import LandauDamping.Limit.Forcing.QuadError

/-!
# P22 moment-cancellation Layer D, part 4 — `eq:P08-Sin` and `eq:P08-Sout`

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §6, item D2, rows 2–5.)

Both mismatch families reduce to **one** estimate. After the slot move
`Limit.coeffPairing_gevreyMul_symbMul_symm` has put the mismatch constant and symbol into the
second slot (`𝒮^{in}`; in `𝒮^{out}` they are there already), each family is

    ⟪𝖡 x , 𝖡 (c·π_γ·Sh'_β)⟫ ,   Sh'_β = shearDot t 𝓕 (dtMoment t w β) ,

with `x = a_{α−γ}`, `β = α` for `𝒮^{in}` and `x = a_α`, `β = α−γ` for `𝒮^{out}`, and with `c` the
mismatch constant `C(α,γ)(−i)^{|γ|}` — conjugated in the `𝒮^{in}` case, which is exactly
`eq:P08-Sindef`'s `conj(i^{|β|})`.

`abs_re_pairing_symbShear_le` proves that estimate once. Its proof is the `1 + d` Leibniz split of
`Limit.shearDot_dtMoment_eq`, the outer factor `c·π_γ` slid into each piece's multiplier by
`Limit.constSymbMul_shearMulCoeff`, and `Limit.abs_re_shearMul_pairing_le` applied `1 + d` times.

## Where the `⟨t⟩²` comes from, and why `γ ≠ 0` is essential

The transport piece's multiplier is `c·π_γ·𝒟ₜ`, whose bound is `‖c‖Σ^{(|γ|)}⟨t⟩` — the mismatch
symbol paying for the streaming symbol's growth, `eq:P08-symbol-pays`, **available only at
`γ ≠ 0`**. Multiplied by `lem:P08-T0`'s own `⟨t⟩` this is `⟨t⟩²`. The `d` drop pieces have constant
multipliers of size `‖c‖Σ^{(|γ|)}β_j` and only one `⟨t⟩`, padded by `⟨t⟩ ≤ ⟨t⟩²`. The total weight
is `‖c‖Σ^{(|γ|)}(1 + |β|)`, which is `eq:P08-Sin`/`eq:P08-Sout`'s own.

At `γ = 0` the transport bound is **false** — the left side grows like `⟨k,η⟩` — and the `γ = 0`
row is exactly the one `lem:P08-drift`(ii) eats. That is the whole architecture of
`prop:P08-decomp`.

## Interval and regime

Every `d`, `P`, `ε > 0`, potential with `ass:P08-W` at `γ_W ≥ 1`, real `t`, `|β| ≤ ⌊m⌋₊`, every
`γ ≠ 0` and every complex constant `c`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-Sin`, `eq:P08-Sout`,
`eq:P08-Sindef`, `eq:P08-Soutdef` and `eq:P08-symbol-pays`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The per-row arithmetic -/

/-- **The product comparison one row of the mismatch table needs.** `lem:P08-T0` delivers
`K·S·L·S_q·⟨t⟩·𝖱·n_x·n_y`; the row wants it at `⟨t⟩²` and with the *right* norm factor replaced by
its `Γ_m𝖤` majorant, the left one kept. Pure real arithmetic. -/
theorem mul_row_le {K S L Sq T1 T2 R nx ny G : ℝ}
    (hK : 0 ≤ K) (hS : 0 ≤ S) (hL : 0 ≤ L) (hSq : 0 ≤ Sq) (hT1 : 0 ≤ T1) (hR : 0 ≤ R)
    (hnx : 0 ≤ nx) (hny : 0 ≤ ny) (hT : T1 ≤ T2) (hy : ny ≤ G) :
    K * S * L * Sq * T1 * R * nx * ny ≤ K * S * L * Sq * T2 * R * nx * G := by
  have hT2 : (0 : ℝ) ≤ T2 := le_trans hT1 hT
  have hbase : (0 : ℝ) ≤ K * S * L * Sq := by positivity
  have e1 : K * S * L * Sq * T1 * R * nx * ny = (K * S * L * Sq) * ((T1 * R * nx) * ny) := by
    ring
  have e2 : K * S * L * Sq * T2 * R * nx * G = (K * S * L * Sq) * ((T2 * R * nx) * G) := by
    ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ hbase
  have h3 : T1 * R * nx ≤ T2 * R * nx :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT hR) hnx
  exact mul_le_mul h3 hy hny (mul_nonneg (mul_nonneg hT2 hR) hnx)

/-! ## The `1 + d` split of a symbol-weighted transport -/

/-- **The mismatch symbol slides into each piece of the Leibniz split.**

    c·π_γ·Sh'_β = (Ê ⋆_t (c·π_γ·𝒟ₜ)·w_β) + Σ_j (Ê ⋆_t (c·π_γ·δ_{·j}β_j)·w_{β−e_j}) .

`Limit.shearDot_dtMoment_eq` for the split and `Limit.constSymbMul_shearMulCoeff` for the slide;
the latter is available exactly because `Limit.shearMulCoeff` evaluates its multiplier at the
**outer** frequency, which is where `eq:P08-Soutdef` puts `π_γ`. -/
theorem symbMul_shearDot_dtMoment_eq (c : ℂ) {ε : ℝ} (γ : Fin d → ℕ) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (w : (Fin d → ℕ) → MixedCoeffField d d) (β : Fin d → ℕ)
    (hLeib : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (Summable fun l : LatticeVec d => ∑ j : Fin d,
          E l j * Nonlinear.dtSymbol t k η j * w β (k - l) (η - t • latticeToEuclidean l))
        ∧ ∀ j : Fin d, Summable fun l : LatticeVec d =>
            E l j * (β j : ℂ)
              * w (β - Pi.single j 1) (k - l) (η - t • latticeToEuclidean l)) :
    (fun k η => c * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)
        * shearDot t E (dtMoment t w β) k η)
      = fun k η =>
          shearMulCoeff t E
              (fun k' η' j => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
                * Nonlinear.dtSymbol t k' η' j) (w β) k η
            + ∑ j : Fin d,
                shearMulCoeff t E
                  (fun k' η' j' => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
                    * (if j' = j then (β j : ℂ) else 0)) (w (β - Pi.single j 1)) k η := by
  classical
  funext k η
  rw [shearDot_dtMoment_eq t E w β k η (hLeib k η).1 (hLeib k η).2, mul_add]
  congr 1
  · exact congrFun (congrFun (constSymbMul_shearMulCoeff c (Nonlinear.sepsDerivSymbol ε γ) t E
      (fun k' η' j => Nonlinear.dtSymbol t k' η' j) (w β)) k) η
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrFun (congrFun (constSymbMul_shearMulCoeff c (Nonlinear.sepsDerivSymbol ε γ) t E
      (fun _ _ j' => if j' = j then (β j : ℂ) else 0) (w (β - Pi.single j 1))) k) η

/-! ## Item D2, rows 2–5 — one estimate for both mismatch families -/

/-- **`eq:P08-Sin` and `eq:P08-Sout`'s common estimate.**

    |Re ⟪𝖡 x , 𝖡 (c·π_γ·Sh'_β)⟫|
      ≤ ‖c‖·Σ^{(|γ|)}·(1 + |β|)·P_reg·L_W·S_q·⟨t⟩²·𝖱(t)·‖𝖡x‖·Γ_m𝖤(t) .

The `1 + d` Leibniz pieces, each one application of `Limit.abs_re_shearMul_pairing_le`: the
transport piece at multiplier bound `‖c‖Σ^{(|γ|)}⟨t⟩` (`eq:P08-symbol-pays`, **`γ ≠ 0`**), the `d`
drop pieces at `‖c‖Σ^{(|γ|)}β_j`.

Regime: every `d`, `P`, `ε > 0`, `γ ≠ 0`, `|β| ≤ ⌊m⌋₊`, real `t`, complex `c`.

Faithfulness: exact relative to `Limit.abs_re_shearMul_pairing_le`; the source's own weight
`C(α,γ)Σ^{(|γ|)}(1 + |β|)` appears at `c = C(α,γ)(−i)^{|γ|}`. -/
theorem abs_re_pairing_symbShear_le (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hLic : QuadEstLicence P ε W t a) (c : ℂ) {γ : Fin d → ℕ} (hγ : γ ≠ 0)
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d (Nat.floor P.m))
    (x : MixedCoeffField d d)
    (hmx : ∀ k : LatticeVec d,
      AEStronglyMeasurable (x k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfinx : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry x) ≠ ⊤)
    (hLeib : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (Summable fun l : LatticeVec d => ∑ j : Fin d,
          fieldCoeff ε W (a 0) t l j * Nonlinear.dtSymbol t k η j
            * sepsMoment ε a β (k - l) (η - t • latticeToEuclidean l))
        ∧ ∀ j : Fin d, Summable fun l : LatticeVec d =>
            fieldCoeff ε W (a 0) t l j * (β j : ℂ)
              * sepsMoment ε a (β - Pi.single j 1) (k - l) (η - t • latticeToEuclidean l))
    (hspT : PairingSplit (gevreyMul P t (P.sigma + 1) x)
      (gevreyMul P t (P.sigma + 1)
        (shearMulCoeff t (fieldCoeff ε W (a 0) t)
          (fun k' η' j => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
            * Nonlinear.dtSymbol t k' η' j) (sepsMoment ε a β))))
    (hspD : ∀ j : Fin d, PairingSplit (gevreyMul P t (P.sigma + 1) x)
      (gevreyMul P t (P.sigma + 1)
        (shearMulCoeff t (fieldCoeff ε W (a 0) t)
          (fun k' η' j' => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
            * (if j' = j then (β j : ℂ) else 0)) (sepsMoment ε a (β - Pi.single j 1)))))
    (habsT : ShearPairAbs P t (fieldCoeff ε W (a 0) t)
      (fun k' η' j => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
        * Nonlinear.dtSymbol t k' η' j) x (sepsMoment ε a β))
    (habsD : ∀ j : Fin d, ShearPairAbs P t (fieldCoeff ε W (a 0) t)
      (fun k' η' j' => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
        * (if j' = j then (β j : ℂ) else 0)) x (sepsMoment ε a (β - Pi.single j 1))) :
    |(coeffPairing (gevreyMul P t (P.sigma + 1) x)
          (gevreyMul P t (P.sigma + 1)
            (fun k η => c * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)
              * shearDot t (fieldCoeff ε W (a 0) t)
                  (dtMoment t (sepsMoment ε a) β) k η))).re|
      ≤ ‖c‖ * GaussianSymbol.SigmaConst d (∑ i, γ i) * (1 + ∑ j : Fin d, (β j : ℝ))
          * shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d
          * jbr t ^ (2 : ℝ) * traceRof P (fun _ => Jeps ε (a 0)) t
          * gevreyNormB P t (mixedCoeffUncurry x)
          * (Nonlinear.GammaConst d (Nat.floor P.m)
              * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t) := by
  classical
  set G : ℝ := Nonlinear.GammaConst d (Nat.floor P.m)
    * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t with hGdef
  set S : ℝ := shearPieceConst P with hSdef
  set L : ℝ := latticeFieldConst d C_W gamma with hLdef
  set Sq : ℝ := Nonlinear.Sq d with hSqdef
  set R : ℝ := traceRof P (fun _ => Jeps ε (a 0)) t with hRdef
  set nx : ℝ := gevreyNormB P t (mixedCoeffUncurry x) with hnxdef
  set Sig : ℝ := GaussianSymbol.SigmaConst d (∑ i, γ i) with hSigdef
  have hSnn : (0 : ℝ) ≤ S := shearPieceConst_nonneg P
  have hLnn : (0 : ℝ) ≤ L := latticeFieldConst_nonneg d hCW
  have hSqnn : (0 : ℝ) ≤ Sq := (Nonlinear.Sq_pos d).le
  have hRnn : (0 : ℝ) ≤ R := traceRof_nonneg P (fun _ => Jeps ε (a 0)) t
  have hnxnn : (0 : ℝ) ≤ nx := gevreyNormB_nonneg P t _
  have hSignn : (0 : ℝ) ≤ Sig := GaussianSymbol.SigmaConst_nonneg d _
  have hcnn : (0 : ℝ) ≤ ‖c‖ := norm_nonneg c
  -- the `1 + d` split
  have hsplit := symbMul_shearDot_dtMoment_eq c (ε := ε) γ t (fieldCoeff ε W (a 0) t)
    (sepsMoment ε a) β hLeib
  rw [hsplit, gevreyMul_add, gevreyMul_finsetSum,
    coeffPairing_add_right _ _ _ hspT
      (PairingSplit.finsetSum _ _ _ fun j _ => hspD j),
    coeffPairing_finsetSum_right Finset.univ _ _ (fun j _ => hspD j),
    Complex.add_re, Complex.re_sum]
  -- the transport row
  have hT : |(coeffPairing (gevreyMul P t (P.sigma + 1) x)
        (gevreyMul P t (P.sigma + 1)
          (shearMulCoeff t (fieldCoeff ε W (a 0) t)
            (fun k' η' j => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
              * Nonlinear.dtSymbol t k' η' j) (sepsMoment ε a β)))).re|
      ≤ ‖c‖ * Sig * S * L * Sq * jbr t ^ (2 : ℝ) * R * nx * G := by
    have hB5 := abs_re_shearMul_pairing_le P hCW hgam W hW t (Jeps ε (a 0))
      (K := ‖c‖ * (Sig * jbr t))
      (mul_nonneg hcnn (mul_nonneg hSignn (jbr_pos t).le))
      (fun k' η' j => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
        * Nonlinear.dtSymbol t k' η' j)
      (fun k' η' j => norm_symbMul_dtSymbol_le c hε hγ t k' η' j)
      x (sepsMoment ε a β) hLic.hrho hmx
      (aestronglyMeasurable_sepsMoment_of_licence P W t a hLic β)
      habsT hfinx
      (weightedCoeffSq_sepsMoment_ne_top_of_licence P hε W t a hLic hβ)
    refine le_trans hB5 ?_
    have hrow := mul_row_le (K := ‖c‖ * (Sig * jbr t)) (S := S) (L := L) (Sq := Sq)
      (T1 := jbr t) (T2 := jbr t) (R := R) (nx := nx)
      (ny := gevreyNormB P t (mixedCoeffUncurry (sepsMoment ε a β))) (G := G)
      (mul_nonneg hcnn (mul_nonneg hSignn (jbr_pos t).le)) hSnn hLnn hSqnn
      (jbr_pos t).le hRnn hnxnn (gevreyNormB_nonneg P t _) le_rfl
      (gevreyNormB_sepsMoment_le_of_licence P hε W t a hLic hβ)
    refine le_trans hrow (le_of_eq ?_)
    have hsq : jbr t * jbr t = jbr t ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.rpow_add (jbr_pos t), Real.rpow_one]
    calc ‖c‖ * (Sig * jbr t) * S * L * Sq * jbr t * R * nx * G
        = ‖c‖ * Sig * S * L * Sq * (jbr t * jbr t) * R * nx * G := by ring
      _ = ‖c‖ * Sig * S * L * Sq * jbr t ^ (2 : ℝ) * R * nx * G := by rw [hsq]
  -- the `d` drop rows
  have hD : ∀ j : Fin d,
      |(coeffPairing (gevreyMul P t (P.sigma + 1) x)
          (gevreyMul P t (P.sigma + 1)
            (shearMulCoeff t (fieldCoeff ε W (a 0) t)
              (fun k' η' j' => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
                * (if j' = j then (β j : ℂ) else 0))
              (sepsMoment ε a (β - Pi.single j 1))))).re|
        ≤ ‖c‖ * Sig * (β j : ℝ) * S * L * Sq * jbr t ^ (2 : ℝ) * R * nx * G := by
    intro j
    have hβj : β - Pi.single j 1 ∈ multiIndexLeDeg d (Nat.floor P.m) :=
      mem_multiIndexLeDeg_sub_single hβ j
    have hB5 := abs_re_shearMul_pairing_le P hCW hgam W hW t (Jeps ε (a 0))
      (K := ‖c‖ * (Sig * (β j : ℝ)))
      (mul_nonneg hcnn (mul_nonneg hSignn (Nat.cast_nonneg _)))
      (fun k' η' j' => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
        * (if j' = j then (β j : ℂ) else 0))
      (fun k' η' j' => norm_symbMul_drop_le c hε γ β j k' η' j')
      x (sepsMoment ε a (β - Pi.single j 1)) hLic.hrho hmx
      (aestronglyMeasurable_sepsMoment_of_licence P W t a hLic (β - Pi.single j 1))
      (habsD j) hfinx
      (weightedCoeffSq_sepsMoment_ne_top_of_licence P hε W t a hLic hβj)
    refine le_trans hB5 ?_
    have hrow := mul_row_le (K := ‖c‖ * (Sig * (β j : ℝ))) (S := S) (L := L) (Sq := Sq)
      (T1 := jbr t) (T2 := jbr t ^ (2 : ℝ)) (R := R) (nx := nx)
      (ny := gevreyNormB P t (mixedCoeffUncurry (sepsMoment ε a (β - Pi.single j 1))))
      (G := G)
      (mul_nonneg hcnn (mul_nonneg hSignn (Nat.cast_nonneg _))) hSnn hLnn hSqnn
      (jbr_pos t).le hRnn hnxnn (gevreyNormB_nonneg P t _) (jbr_le_jbr_sq t)
      (gevreyNormB_sepsMoment_le_of_licence P hε W t a hLic hβj)
    refine le_trans hrow (le_of_eq ?_)
    ring
  -- assemble
  have hbase : (0 : ℝ) ≤ S * L * Sq * jbr t ^ (2 : ℝ) * R * nx * G := by
    have hG : (0 : ℝ) ≤ G := by
      rw [hGdef]
      exact mul_nonneg (Nonlinear.GammaConst_pos d _).le
        (EnergyBootstrap.enerFun_nonneg P _ t)
    have ht2 : (0 : ℝ) ≤ jbr t ^ (2 : ℝ) := Real.rpow_nonneg (jbr_pos t).le _
    positivity
  calc |(coeffPairing (gevreyMul P t (P.sigma + 1) x)
            (gevreyMul P t (P.sigma + 1)
              (shearMulCoeff t (fieldCoeff ε W (a 0) t)
                (fun k' η' j => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
                  * Nonlinear.dtSymbol t k' η' j) (sepsMoment ε a β)))).re
          + ∑ j : Fin d, (coeffPairing (gevreyMul P t (P.sigma + 1) x)
              (gevreyMul P t (P.sigma + 1)
                (shearMulCoeff t (fieldCoeff ε W (a 0) t)
                  (fun k' η' j' => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
                    * (if j' = j then (β j : ℂ) else 0))
                  (sepsMoment ε a (β - Pi.single j 1))))).re|
      ≤ |(coeffPairing (gevreyMul P t (P.sigma + 1) x)
            (gevreyMul P t (P.sigma + 1)
              (shearMulCoeff t (fieldCoeff ε W (a 0) t)
                (fun k' η' j => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
                  * Nonlinear.dtSymbol t k' η' j) (sepsMoment ε a β)))).re|
          + |∑ j : Fin d, (coeffPairing (gevreyMul P t (P.sigma + 1) x)
              (gevreyMul P t (P.sigma + 1)
                (shearMulCoeff t (fieldCoeff ε W (a 0) t)
                  (fun k' η' j' => c * ((Nonlinear.sepsDerivSymbol ε γ k' η' : ℝ) : ℂ)
                    * (if j' = j then (β j : ℂ) else 0))
                  (sepsMoment ε a (β - Pi.single j 1))))).re| := abs_add_le _ _
    _ ≤ ‖c‖ * Sig * S * L * Sq * jbr t ^ (2 : ℝ) * R * nx * G
        + ∑ j : Fin d, ‖c‖ * Sig * (β j : ℝ) * S * L * Sq * jbr t ^ (2 : ℝ) * R * nx * G := by
        refine add_le_add hT ?_
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hD j)
    _ = ‖c‖ * Sig * (1 + ∑ j : Fin d, (β j : ℝ))
          * (S * L * Sq * jbr t ^ (2 : ℝ) * R * nx * G) := by
        have hsum : (∑ j : Fin d,
              ‖c‖ * Sig * (β j : ℝ) * S * L * Sq * jbr t ^ (2 : ℝ) * R * nx * G)
            = (∑ j : Fin d, (β j : ℝ))
              * (‖c‖ * Sig * (S * L * Sq * jbr t ^ (2 : ℝ) * R * nx * G)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]
        ring
    _ = _ := by ring


/-! ## The two family bounds -/

/-- `Q·n·G ≤ Q·G·G` when `n ≤ G` — the last step of every row, replacing the *left* norm factor
by its `Γ_m𝖤` majorant. -/
theorem mul_nx_le {Q nx G : ℝ} (hQ : 0 ≤ Q) (hG : 0 ≤ G) (h : nx ≤ G) :
    Q * nx * G ≤ Q * G * G :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hQ) hG

/-- A single data moment is below `Γ_m·𝖤(t)`, since `Γ_m ≥ 1` (`eq:P08-Gamma`'s `β = 0` term). -/
theorem gevreyNormB_le_gammaEner (P : LDParameters d) (t : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) {β : Fin d → ℕ}
    (hβ : β ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    gevreyNormB P t (mixedCoeffUncurry (a β))
      ≤ Nonlinear.GammaConst d (Nat.floor P.m)
        * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t := by
  refine le_trans (gevreyNormB_le_enerFun P t a hβ) ?_
  nlinarith [Nonlinear.one_le_GammaConst d (Nat.floor P.m),
    EnergyBootstrap.enerFun_nonneg P (fun _ β => mixedCoeffUncurry (a β)) t]

/-- **`eq:P08-Sout` on the coefficient carrier.**

    |Re Σ_{0≠γ≤α} ⟪𝖡 a_α , 𝖡 (C(α,γ)(−i)^{|γ|}π_γ·Sh'_{α−γ})⟫|
      ≤ (Σ_{0≠γ≤α} C(α,γ)Σ^{(|γ|)}(1+|α−γ|))·P_reg·L_W·S_q·⟨t⟩²·𝖱(t)·(Γ_m𝖤(t))² .

One application of `abs_re_pairing_symbShear_le` per `γ`, at `x = a_α`, `β = α−γ` and
`c = C(α,γ)(−i)^{|γ|}` (norm `C(α,γ)`, `Limit.norm_sepsMomentConst`). The mismatch symbol is
already in the second slot here, which is what distinguishes `𝒮^{out}` from `𝒮^{in}`
(`eq:P08-Soutdef` versus `eq:P08-Sindef`).

Faithfulness: exact relative to `Limit.abs_re_shearMul_pairing_le` — the source's own weight, with
`eq:P08-M`'s `P` spelled as three carrier-side factors. -/
theorem abs_re_pairing_Sout_le (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hLic : QuadEstLicence P ε W t a) (hRLic : RegQuadLicence P ε W t a)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    |∑ γ ∈ (Finset.Iic α).erase 0,
        (coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
          (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ
            (shearDot t (fieldCoeff ε W (a 0) t)
              (dtMoment t (sepsMoment ε a) (α - γ)))))).re|
      ≤ (∑ γ ∈ (Finset.Iic α).erase 0,
            ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ i, γ i)
              * (1 + ∑ j : Fin d, ((α - γ) j : ℝ)))
          * shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d
          * jbr t ^ (2 : ℝ) * traceRof P (fun _ => Jeps ε (a 0)) t
          * (Nonlinear.GammaConst d (Nat.floor P.m)
              * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t)
          * (Nonlinear.GammaConst d (Nat.floor P.m)
              * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t) := by
  classical
  set G : ℝ := Nonlinear.GammaConst d (Nat.floor P.m)
    * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t with hGdef
  set Cb : ℝ := shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d
    * jbr t ^ (2 : ℝ) * traceRof P (fun _ => Jeps ε (a 0)) t with hCbdef
  have hGnn : (0 : ℝ) ≤ G := by
    rw [hGdef]
    exact mul_nonneg (Nonlinear.GammaConst_pos d _).le
      (EnergyBootstrap.enerFun_nonneg P _ t)
  have hCbnn : (0 : ℝ) ≤ Cb := by
    have h1 := shearPieceConst_nonneg P
    have h2 := latticeFieldConst_nonneg d (gamma := gamma) hCW
    have h3 := (Nonlinear.Sq_pos d).le
    have h4 := traceRof_nonneg P (fun _ => Jeps ε (a 0)) t
    have h5 : (0 : ℝ) ≤ jbr t ^ (2 : ℝ) := Real.rpow_nonneg (jbr_pos t).le _
    rw [hCbdef]
    positivity
  have hrow : ∀ γ ∈ (Finset.Iic α).erase 0,
      |(coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
          (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ
            (shearDot t (fieldCoeff ε W (a 0) t)
              (dtMoment t (sepsMoment ε a) (α - γ)))))).re|
        ≤ (((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ i, γ i)
            * (1 + ∑ j : Fin d, ((α - γ) j : ℝ))) * Cb * G * G := by
    intro γ hγmem
    have hγ0 : γ ≠ 0 := (Finset.mem_erase.mp hγmem).1
    have hγIic : γ ∈ Finset.Iic α := (Finset.mem_erase.mp hγmem).2
    have hαγ : α - γ ∈ multiIndexLeDeg d (Nat.floor P.m) := Nonlinear.mem_multiIndexLeDeg_sub γ hα
    rw [sepsMomentTerm_eq_constSymbMul]
    have hmain := abs_re_pairing_symbShear_le P hCW hgam W hW hε t a hLic
      (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ i, γ i)) hγ0 hαγ
      (a α) (fun k => hLic.hmeas α k) (hLic.hfin α hα)
      (hRLic.hLeib (α - γ) hαγ)
      (hLic.hspOt α hα γ hγIic) (fun j => hLic.hspOd α hα γ hγIic j)
      (hLic.habsOt α hα γ hγIic) (fun j => hLic.habsOd α hα γ hγIic j)
    rw [norm_sepsMomentConst] at hmain
    refine le_trans hmain ?_
    have hQ : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
        * GaussianSymbol.SigmaConst d (∑ i, γ i)
        * (1 + ∑ j : Fin d, ((α - γ) j : ℝ)) * Cb := by
      have hSig := GaussianSymbol.SigmaConst_nonneg d (∑ i, γ i)
      have hsum : (0 : ℝ) ≤ ∑ j : Fin d, ((α - γ) j : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hC : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) := Nat.cast_nonneg _
      positivity
    have hstep := mul_nx_le (Q := ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
        * GaussianSymbol.SigmaConst d (∑ i, γ i)
        * (1 + ∑ j : Fin d, ((α - γ) j : ℝ)) * Cb)
      hQ hGnn (gevreyNormB_le_gammaEner P t a hα)
    refine le_trans (le_of_eq ?_) (le_trans hstep (le_of_eq ?_))
    · rw [hCbdef]; ring
    · ring
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ γ ∈ (Finset.Iic α).erase 0,
        |(coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
          (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ
            (shearDot t (fieldCoeff ε W (a 0) t)
              (dtMoment t (sepsMoment ε a) (α - γ)))))).re|
      ≤ ∑ γ ∈ (Finset.Iic α).erase 0,
          (((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ i, γ i)
            * (1 + ∑ j : Fin d, ((α - γ) j : ℝ))) * Cb * G * G :=
        Finset.sum_le_sum hrow
    _ = (∑ γ ∈ (Finset.Iic α).erase 0,
          ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ i, γ i)
            * (1 + ∑ j : Fin d, ((α - γ) j : ℝ))) * (Cb * G * G) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun γ _ => by ring
    _ = _ := by rw [hCbdef]; ring

/-- **`eq:P08-Sin` on the coefficient carrier.**

    |Re Σ_{0≠γ≤α} ⟪𝖡 (C(α,γ)(−i)^{|γ|}π_γ·a_{α−γ}) , 𝖡 Sh'_α⟫|
      ≤ (Σ_{0≠γ≤α} C(α,γ)Σ^{(|γ|)}(1+|α|))·P_reg·L_W·S_q·⟨t⟩²·𝖱(t)·(Γ_m𝖤(t))² .

The mismatch symbol starts in slot **one** here (`eq:P08-Sindef`), so
`Limit.coeffPairing_gevreyMul_symbMul_symm` moves it to slot two first, the constant arriving
conjugated — `conj((−i)^{|γ|}) = i^{|γ|}`, the label's own factor — after which the row is
`abs_re_pairing_symbShear_le` at `x = a_{α−γ}`, `β = α`.

Faithfulness: exact relative to `Limit.abs_re_shearMul_pairing_le`. -/
theorem abs_re_pairing_Sin_le (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hLic : QuadEstLicence P ε W t a) (hRLic : RegQuadLicence P ε W t a)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    |∑ γ ∈ (Finset.Iic α).erase 0,
        (coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ (a (α - γ))))
          (gevreyMul P t (P.sigma + 1)
            (shearDot t (fieldCoeff ε W (a 0) t)
              (dtMoment t (sepsMoment ε a) α)))).re|
      ≤ (∑ γ ∈ (Finset.Iic α).erase 0,
            ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ i, γ i)
              * (1 + ∑ j : Fin d, (α j : ℝ)))
          * shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d
          * jbr t ^ (2 : ℝ) * traceRof P (fun _ => Jeps ε (a 0)) t
          * (Nonlinear.GammaConst d (Nat.floor P.m)
              * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t)
          * (Nonlinear.GammaConst d (Nat.floor P.m)
              * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t) := by
  classical
  set G : ℝ := Nonlinear.GammaConst d (Nat.floor P.m)
    * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t with hGdef
  set Cb : ℝ := shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d
    * jbr t ^ (2 : ℝ) * traceRof P (fun _ => Jeps ε (a 0)) t with hCbdef
  have hGnn : (0 : ℝ) ≤ G := by
    rw [hGdef]
    exact mul_nonneg (Nonlinear.GammaConst_pos d _).le
      (EnergyBootstrap.enerFun_nonneg P _ t)
  have hCbnn : (0 : ℝ) ≤ Cb := by
    have h1 := shearPieceConst_nonneg P
    have h2 := latticeFieldConst_nonneg d (gamma := gamma) hCW
    have h3 := (Nonlinear.Sq_pos d).le
    have h4 := traceRof_nonneg P (fun _ => Jeps ε (a 0)) t
    have h5 : (0 : ℝ) ≤ jbr t ^ (2 : ℝ) := Real.rpow_nonneg (jbr_pos t).le _
    rw [hCbdef]
    positivity
  have hrow : ∀ γ ∈ (Finset.Iic α).erase 0,
      |(coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ (a (α - γ))))
          (gevreyMul P t (P.sigma + 1)
            (shearDot t (fieldCoeff ε W (a 0) t)
              (dtMoment t (sepsMoment ε a) α)))).re|
        ≤ (((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ i, γ i)
            * (1 + ∑ j : Fin d, (α j : ℝ))) * Cb * G * G := by
    intro γ hγmem
    have hγ0 : γ ≠ 0 := (Finset.mem_erase.mp hγmem).1
    have hγIic : γ ∈ Finset.Iic α := (Finset.mem_erase.mp hγmem).2
    have hαγ : α - γ ∈ multiIndexLeDeg d (Nat.floor P.m) := Nonlinear.mem_multiIndexLeDeg_sub γ hα
    rw [sepsMomentTerm_eq_constSymbMul,
      coeffPairing_gevreyMul_symbMul_symm P t (P.sigma + 1)
        (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ i, γ i))
        (Nonlinear.sepsDerivSymbol ε γ) (a (α - γ))
        (shearDot t (fieldCoeff ε W (a 0) t) (dtMoment t (sepsMoment ε a) α))]
    have hmain := abs_re_pairing_symbShear_le P hCW hgam W hW hε t a hLic
      ((starRingEnd ℂ) (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ i, γ i)))
      hγ0 hα (a (α - γ)) (fun k => hLic.hmeas (α - γ) k) (hLic.hfin (α - γ) hαγ)
      (hRLic.hLeib α hα)
      (hLic.hspIt α hα γ hγIic) (fun j => hLic.hspId α hα γ hγIic j)
      (hLic.habsIt α hα γ hγIic) (fun j => hLic.habsId α hα γ hγIic j)
    rw [norm_conj_sepsMomentConst] at hmain
    refine le_trans hmain ?_
    have hQ : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
        * GaussianSymbol.SigmaConst d (∑ i, γ i)
        * (1 + ∑ j : Fin d, (α j : ℝ)) * Cb := by
      have hSig := GaussianSymbol.SigmaConst_nonneg d (∑ i, γ i)
      have hsum : (0 : ℝ) ≤ ∑ j : Fin d, (α j : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hC : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) := Nat.cast_nonneg _
      positivity
    have hstep := mul_nx_le (Q := ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
        * GaussianSymbol.SigmaConst d (∑ i, γ i)
        * (1 + ∑ j : Fin d, (α j : ℝ)) * Cb)
      hQ hGnn (gevreyNormB_le_gammaEner P t a hαγ)
    refine le_trans (le_of_eq ?_) (le_trans hstep (le_of_eq ?_))
    · rw [hCbdef]; ring
    · ring
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ γ ∈ (Finset.Iic α).erase 0,
        |(coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ (a (α - γ))))
          (gevreyMul P t (P.sigma + 1)
            (shearDot t (fieldCoeff ε W (a 0) t)
              (dtMoment t (sepsMoment ε a) α)))).re|
      ≤ ∑ γ ∈ (Finset.Iic α).erase 0,
          (((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ i, γ i)
            * (1 + ∑ j : Fin d, (α j : ℝ))) * Cb * G * G :=
        Finset.sum_le_sum hrow
    _ = (∑ γ ∈ (Finset.Iic α).erase 0,
          ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ i, γ i)
            * (1 + ∑ j : Fin d, (α j : ℝ))) * (Cb * G * G) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun γ _ => by ring
    _ = _ := by rw [hCbdef]; ring

end

end Limit

end LandauDamping
