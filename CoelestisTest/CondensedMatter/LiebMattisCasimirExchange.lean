import Coelestis.CondensedMatter.LiebMattisCasimirExchange

/-!
CD-22 · Checks of the identification of the ladder Casimir with the squared total spin.

Known answer: on the fully polarized sector of the spin-half dimer the ladder Casimir is
`S(S + 1) = 2` (triplet). Applying the identity to that sector gives the exchange-sum value
`2 (S_0 · S_1) + 2 · 3/4 = 2`, so the bond exchange of the polarized dimer is `1/4`.
-/

set_option autoImplicit false
open Matrix QM.ManyBody Coelestis.CondensedMatter

private def allUp' : SpinSector (Fin 2) 0 :=
  ⟨∅, show (∅ : Finset (Fin 2)).card = 0 from Finset.card_empty⟩

-- Known answer: the ladder Casimir on the polarized dimer is `2`.
example : liebMattisCasimir (Fin 2) 0 allUp' allUp' = 2 := by
  simp only [liebMattisCasimir, liebMattisSz, Fintype.card_fin, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul]
  norm_num

-- The identity evaluated on the polarized dimer: the exchange sum plus `3/2` equals `2`.
example : (∑ x : Fin 2, ∑ y ∈ (Finset.univ : Finset (Fin 2)).erase x,
      spinHalfBond (r := 0) x y + ((3 / 4 : ℝ) * 2) • (1 : Matrix (SpinSector (Fin 2) 0)
        (SpinSector (Fin 2) 0) ℝ)) allUp' allUp' = 2 := by
  have h := congrFun (congrFun (lieb_mattis_casimir_exchange (V := Fin 2) 0) allUp') allUp'
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  rw [← h]
  simp only [liebMattisCasimir, liebMattisSz, Fintype.card_fin, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul]
  norm_num
