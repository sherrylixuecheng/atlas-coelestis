import CoelestisStatements.CriticalPhenomena.IsingSquaredSymbolDeterminant
import CoelestisStatements.CriticalPhenomena.IsingDiagonalSymbol
import CoelestisStatements.CriticalPhenomena.YangMagnetization

/-!
# CP-06 · Fourier identification and Szegő constant of the squared symbol

The exponential of twice the existing ordered-phase Ising log symbol
is the rational function (1−k z⁻¹)/(1−k z). Expand the denominator
geometrically and identify its Fourier coefficients using AddCircle.
The resulting Toeplitz determinants match the exact rational-symbol
formula. Their limit agrees with the previously computed logarithmic
Szegő series multiplied by four. This applies to the squared symbol,
which is distinct from the symbol used in the spin correlation.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace CoelestisStatements.CriticalPhenomena

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def isingSquaredSymbol (k : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  (1 - (k : ℂ) * AddCircle.fourier (-1) x) / (1 - (k : ℂ) * AddCircle.fourier 1 x)

private theorem squared_symbol_den_ne {k : ℝ} (hk : |k| < 1)
    (s : ℤ) (x : AddCircle (1 : ℝ)) :
    (1 : ℂ) - (k : ℂ) * AddCircle.fourier s x ≠ 0 := by
  have hn : ‖(k : ℂ) * AddCircle.fourier s x‖ < 1 := by
    simpa [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, Complex.norm_real] using hk
  intro h
  have he : (k : ℂ) * AddCircle.fourier s x = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hn
  exact (lt_irrefl 1) hn

theorem ising_squared_symbol_eq_exp {k : ℝ} (hk : |k| < 1) (x : AddCircle (1 : ℝ)) :
    isingSquaredSymbol k x = Complex.exp (2 * isingDiagonalLogSymbol k x) := by
  rw [isingDiagonalLogSymbol, show
    (2 : ℂ) * ((Complex.log (1 - (k : ℂ) * AddCircle.fourier (-1) x) -
      Complex.log (1 - (k : ℂ) * AddCircle.fourier 1 x)) / 2) =
     (Complex.log (1 - (k : ℂ) * AddCircle.fourier (-1) x) -
      Complex.log (1 - (k : ℂ) * AddCircle.fourier 1 x)) by ring]
  rw [Complex.exp_sub, Complex.exp_log (squared_symbol_den_ne hk (-1) x),
    Complex.exp_log (squared_symbol_den_ne hk 1 x)]
  rfl

private noncomputable def squared_symbol_geom_coeff (k : ℝ) (s : ℤ) : ℤ → ℂ :=
  Function.extend (fun n : ℕ => (n : ℤ) + s) (fun n => (k : ℂ) ^ n) 0

private theorem squared_symbol_shifted_coeff {k : ℝ} (hk : |k| < 1) (s : ℤ) :
    AddCircle.fourierCoeff (fun x : AddCircle (1 : ℝ) =>
      AddCircle.fourier s x / (1 - (k : ℂ) * AddCircle.fourier 1 x)) =
      squared_symbol_geom_coeff k s := by
  apply AddCircle.fourierCoeff_eq_of_hasSum
  intro x
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ) + s) := by
    intro a b hab
    exact_mod_cast (add_right_cancel hab : (a : ℤ) = b)
  have hn : ‖(k : ℂ) * AddCircle.fourier 1 x‖ < 1 := by
    simpa [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, Complex.norm_real] using hk
  have hpow (n : ℕ) : AddCircle.fourier (n : ℤ) x = AddCircle.fourier 1 x ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, AddCircle.fourier_add, ih, pow_succ]
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro i hi
    rw [squared_symbol_geom_coeff, Function.extend_apply' _ _ _ hi, Pi.zero_apply, smul_zero]
  · have hterm (n : ℕ) : AddCircle.fourier ((n : ℤ) + s) x •
        squared_symbol_geom_coeff k s ((n : ℤ) + s) =
          AddCircle.fourier s x * ((k : ℂ) * AddCircle.fourier 1 x) ^ n := by
      rw [squared_symbol_geom_coeff, Function.Injective.extend_apply hinj,
        AddCircle.fourier_add, hpow, mul_pow, smul_eq_mul]
      ring
    simp only [Function.comp_def, hterm, div_eq_mul_inv]
    exact (hasSum_geometric_of_norm_lt_one hn).mul_left (AddCircle.fourier s x)

private theorem squared_symbol_geom_on (k : ℝ) (s : ℤ) (n : ℕ) :
    squared_symbol_geom_coeff k s ((n : ℤ) + s) = (k : ℂ) ^ n := by
  apply Function.Injective.extend_apply
  intro a b hab
  exact_mod_cast (add_right_cancel hab : (a : ℤ) = b)

private theorem squared_symbol_geom_off (k : ℝ) (s d : ℤ) (h : d < s) :
    squared_symbol_geom_coeff k s d = 0 := by
  have hd : ¬∃ n : ℕ, (n : ℤ) + s = d := by
    rintro ⟨n, hn⟩
    omega
  exact Function.extend_apply' _ _ _ hd

theorem ising_squared_symbol_fourier {k : ℝ} (hk : |k| < 1) (d : ℤ) :
    AddCircle.fourierCoeff (isingSquaredSymbol k) d =
      if 0 ≤ d then (1 - (k : ℂ) ^ 2) * (k : ℂ) ^ d.toNat
      else if d = -1 then -(k : ℂ) else 0 := by
  let F (s : ℤ) (x : AddCircle (1 : ℝ)) :=
    AddCircle.fourier s x / (1 - (k : ℂ) * AddCircle.fourier 1 x)
  have hF (s : ℤ) : Integrable (F s) AddCircle.haarAddCircle := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    exact (AddCircle.fourier s).continuous.div
      (continuous_const.sub (continuous_const.mul (AddCircle.fourier 1).continuous))
      (squared_symbol_den_ne hk 1)
  have hsplit : isingSquaredSymbol k = F 0 + (fun x => -(k : ℂ) * F (-1) x) := by
    funext x
    simp only [isingSquaredSymbol, F, Pi.add_apply, AddCircle.fourier_zero,
      Pi.one_apply, div_eq_mul_inv]
    ring
  rw [hsplit, AddCircle.fourierCoeff_add (hF 0) ((hF (-1)).const_mul _)]
  simp only [Pi.add_apply, AddCircle.fourierCoeff_const_mul]
  change AddCircle.fourierCoeff (F 0) d + -(k : ℂ) * AddCircle.fourierCoeff (F (-1)) d = _
  have h₀ : AddCircle.fourierCoeff (F 0) = squared_symbol_geom_coeff k 0 :=
    squared_symbol_shifted_coeff hk 0
  have h₁ : AddCircle.fourierCoeff (F (-1)) = squared_symbol_geom_coeff k (-1) :=
    squared_symbol_shifted_coeff hk (-1)
  rw [h₀, h₁]
  by_cases hd : 0 ≤ d
  · rw [if_pos hd]
    have hd₀ : ((d.toNat : ℕ) : ℤ) + 0 = d := by omega
    have hd₁ : (((d.toNat + 1 : ℕ) : ℤ)) + (-1) = d := by omega
    have hc₀ : squared_symbol_geom_coeff k 0 d = (k : ℂ) ^ d.toNat :=
      hd₀ ▸ squared_symbol_geom_on k 0 d.toNat
    have hc₁ : squared_symbol_geom_coeff k (-1) d = (k : ℂ) ^ (d.toNat + 1) :=
      (congrArg (squared_symbol_geom_coeff k (-1)) hd₁.symm).trans
        (squared_symbol_geom_on k (-1) (d.toNat + 1))
    rw [hc₀, hc₁, pow_succ]
    ring
  · rw [if_neg hd, squared_symbol_geom_off _ _ _ (lt_of_not_ge hd)]
    by_cases h1 : d = -1
    · have hAtMinusOne : squared_symbol_geom_coeff k (-1) (-1) = 1 := by
        simpa using squared_symbol_geom_on k (-1) 0
      rw [if_pos h1, h1, hAtMinusOne, mul_one, zero_add]
    · rw [if_neg h1, squared_symbol_geom_off _ _ _ (by omega), mul_zero, zero_add]

theorem ising_squared_symbol_toeplitz_limit {k : ℝ} (hk : |k| < 1) :
    Tendsto
      (fun N : ℕ => (Matrix.of (fun i j : Fin (N + 1) =>
        AddCircle.fourierCoeff (isingSquaredSymbol k) ((i.val : ℤ) - (j.val : ℤ)))).det)
      atTop (𝓝 ((Real.exp (4 * ∑' m, isingDiagonalSzegoTerm k m) : ℝ) : ℂ)) := by
  have hmat (N : ℕ) :
      (Matrix.of (fun i j : Fin (N + 1) =>
        AddCircle.fourierCoeff (isingSquaredSymbol k) ((i.val : ℤ) - (j.val : ℤ)))) =
      (isingSquaredToeplitz k (N + 1)).map Complex.ofReal := by
    ext i j
    rw [Matrix.of_apply, ising_squared_symbol_fourier hk, Matrix.map_apply]
    unfold isingSquaredToeplitz
    by_cases h : j.val ≤ i.val
    · have hZ : 0 ≤ (i.val : ℤ) - (j.val : ℤ) := by omega
      have hN : ((i.val : ℤ) - (j.val : ℤ)).toNat = i.val - j.val := by omega
      rw [if_pos h, if_pos hZ, hN]
      push_cast <;> rfl
    · have hZ : ¬0 ≤ (i.val : ℤ) - (j.val : ℤ) := by omega
      have hneg : (i.val : ℤ) - (j.val : ℤ) = -1 ↔ j.val = i.val + 1 := by omega
      simp only [if_neg h, if_neg hZ, hneg]
      split <;> simp
  have hD (N : ℕ) :
      (Matrix.of (fun i j : Fin (N + 1) =>
        AddCircle.fourierCoeff (isingSquaredSymbol k) ((i.val : ℤ) - (j.val : ℤ)))).det =
      ((1 - k ^ 2 : ℝ) : ℂ) := by
    rw [hmat]
    change (Complex.ofRealHom.mapMatrix (isingSquaredToeplitz k (N + 1))).det = _
    rw [← RingHom.map_det, ising_squared_toeplitz_det]
    rfl
  have hpos : 0 < 1 - k ^ 2 := by
    have h := mul_pos (sub_pos.mpr hk) (by positivity : 0 < 1 + |k|)
    nlinarith [sq_abs k]
  simp_rw [hD]
  rw [(ising_diagonal_szego_hasSum hk).tsum_eq, show
    4 * (Real.log (1 - k ^ 2) / 4) = Real.log (1 - k ^ 2) by ring, Real.exp_log hpos]
  exact tendsto_const_nhds

end CoelestisStatements.CriticalPhenomena

namespace CoelestisStatements.CriticalPhenomena

theorem ising_squared_symbol_toeplitz_limit_zero :
    Tendsto
      (fun N : ℕ => (Matrix.of (fun i j : Fin (N + 1) =>
        AddCircle.fourierCoeff (isingSquaredSymbol 0) ((i.val : ℤ) - (j.val : ℤ)))).det)
      atTop (𝓝 (1 : ℂ)) := by
  have hlim := ising_squared_symbol_toeplitz_limit (k := 0) (by norm_num)
  rw [(ising_diagonal_szego_hasSum (k := 0) (by norm_num)).tsum_eq] at hlim
  norm_num at hlim
  exact hlim

end CoelestisStatements.CriticalPhenomena
