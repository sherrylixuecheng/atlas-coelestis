import LandauDamping.Parameters

/-!
# `sec:P09-absorb` — the absorption (D) at every time, and the pointwise forcing bound

`thm:P09-master` takes P08's absorption hypothesis

    (D)    C_♭·λ(τ)·⟨τ⟩^{2−κ}·𝖱(τ) ≤ ½(−λ̇(τ))

as a hypothesis. P09, unlike P08, integrates from `0`, so it needs (D) at **every** `τ ∈ [0,T]`,
including `τ = 0`. This module proves that (Λ) + (T) + one smallness delivers exactly that
(`prop:P09-D-holds`, `cor:P09-closing`), and that (D) is what turns the two imported pointwise
estimates into `EnergyScalars.forcing` (`prop:P09-pointwise`).

## `κ ≥ 4` is a genuine hypothesis

`rem:P09-kappa`: `κ = σ − q` and P01's `σ > b + d + 10`, `b > 6` give `κ > b + d/2 + 9 > 15 ≥ 4`,
so the hypothesis costs nothing — **but no other step of P09 uses `σ` beyond `σ ≥ q`**, so it must
be stated, and a formalization that omits it finds the absorption unprovable. It is exactly what
converts `⟨t⟩^{2−κ} ≤ ⟨t⟩^{−2}` into the shape (Λ) can meet.

## Abstract scalars again, and the interval discipline

Every sign clause below is stated **on `Set.Icc 0 T`**, matching `ass:P09-SR` and matching
`EnergyScalars`' own fields. That is not tidiness: the intended substitution
`dotlam := fun t => -deriv (lam P) t` is nonnegative only for `0 ≤ t`, so a global `∀ t` would make
these lemmas inapplicable at the real radius.

`lamv` is `λ`, `dotlam` is `−λ̇`, `clam` is `c_λ` of (Λ), `CT` is `C_T` of (T), and `R`, `E` are
`𝖱`, `𝖤`. Nothing here names `LandauDamping.lam`, so this layer is independent of the P01 radius
change: (Λ) enters only as the hypothesis `clam * jbr t ^ (-2 : ℝ) ≤ dotlam t`, with a **free**
`c_λ`, exactly as the intake notes ask.

## Exponent discipline

`jbr t ^ (2 - kap)` and `jbr t ^ (-2 : ℝ)` are `Real.rpow`. `forcing_bound_absorbed` carries the
bracket square as a **free real** `jt2` rather than `jt ^ (2 : ℕ)`, so that instantiating it at
`jt2 := jbr t ^ (2 : ℝ)` matches `EnergyScalars.forcing` on the nose; a `2 : ℕ` there would not
rewrite against the `2 : ℝ` in the structure field.
-/

namespace LandauDamping.EnergyBootstrap

/-- **`prop:P09-D-holds` (`eq:P09-Dsmall` ⇒ `eq:P09-D`) — (D) holds at every time.**

Given `κ ≥ 4`, the quantitative dissipation lower bound (Λ) `c_λ⟨t⟩^{-2} ≤ −λ̇(t)`, the trace
bound (T) `𝖱(t) ≤ C_T𝖤(t)`, a ceiling `𝖤(t) ≤ 𝒦` on `[0,T]`, and the smallness
`eq:P09-Dsmall` `C_♭λ(0)C_T𝒦 ≤ ½c_λ`, the absorption (D) holds at **every** `t ∈ [0,T]`.

Four monotonicities, in the source's order: `λ(t) ≤ λ(0)`; `⟨t⟩^{2−κ} ≤ ⟨t⟩^{−2}` (this is where
`κ ≥ 4` and `⟨t⟩ ≥ 1` are used); `𝖱(t) ≤ C_T𝒦`; then `eq:P09-Dsmall` and (Λ). Every factor is
nonnegative, so the chain multiplies. -/
theorem absorption_of_trace {T Cflat kap clam CT K : ℝ} {lamv R E dotlam : ℝ → ℝ}
    (hkap : 4 ≤ kap) (hCflat : 0 ≤ Cflat) (hCT : 0 ≤ CT) (_hK : 0 ≤ K)
    (hlamnn : ∀ t, 0 ≤ lamv t) (hlamono : ∀ t ∈ Set.Icc 0 T, lamv t ≤ lamv 0)
    (hRnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ R t)
    (hLambda : ∀ t ∈ Set.Icc 0 T, clam * jbr t ^ (-2 : ℝ) ≤ dotlam t)
    (hTr : ∀ t ∈ Set.Icc 0 T, R t ≤ CT * E t)
    (hEK : ∀ t ∈ Set.Icc 0 T, E t ≤ K)
    (hsmall : Cflat * lamv 0 * CT * K ≤ (1 / 2) * clam) :
    ∀ t ∈ Set.Icc 0 T, Cflat * lamv t * jbr t ^ (2 - kap) * R t ≤ (1 / 2) * dotlam t := by
  intro t ht
  -- `⟨t⟩^{2-κ} ≤ ⟨t⟩^{-2}`, the step that consumes `κ ≥ 4`
  have hexp : jbr t ^ (2 - kap) ≤ jbr t ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_jbr t) (by linarith)
  have h1nn : (0 : ℝ) ≤ jbr t ^ (2 - kap) := Real.rpow_nonneg (jbr_pos t).le _
  have h2nn : (0 : ℝ) ≤ jbr t ^ (-2 : ℝ) := Real.rpow_nonneg (jbr_pos t).le _
  -- `𝖱(t) ≤ C_T 𝒦` and `λ(t) ≤ λ(0)`
  have hR : R t ≤ CT * K :=
    le_trans (hTr t ht) (mul_le_mul_of_nonneg_left (hEK t ht) hCT)
  have hbase0 : (0 : ℝ) ≤ Cflat * lamv 0 := mul_nonneg hCflat (hlamnn 0)
  have hlamle : Cflat * lamv t ≤ Cflat * lamv 0 :=
    mul_le_mul_of_nonneg_left (hlamono t ht) hCflat
  -- assemble the chain
  have hA : Cflat * lamv t * jbr t ^ (2 - kap) * R t
      ≤ Cflat * lamv 0 * jbr t ^ (-2 : ℝ) * (CT * K) := by
    calc Cflat * lamv t * jbr t ^ (2 - kap) * R t
        ≤ Cflat * lamv 0 * jbr t ^ (-2 : ℝ) * R t :=
          mul_le_mul_of_nonneg_right (mul_le_mul hlamle hexp h1nn hbase0) (hRnn t ht)
      _ ≤ Cflat * lamv 0 * jbr t ^ (-2 : ℝ) * (CT * K) :=
          mul_le_mul_of_nonneg_left hR (mul_nonneg hbase0 h2nn)
  have hB : Cflat * lamv 0 * jbr t ^ (-2 : ℝ) * (CT * K)
      = (Cflat * lamv 0 * CT * K) * jbr t ^ (-2 : ℝ) := by ring
  have hC : (Cflat * lamv 0 * CT * K) * jbr t ^ (-2 : ℝ)
      ≤ ((1 / 2) * clam) * jbr t ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hsmall h2nn
  have hD : ((1 / 2) * clam) * jbr t ^ (-2 : ℝ) = (1 / 2) * (clam * jbr t ^ (-2 : ℝ)) := by ring
  have hE := hLambda t ht
  rw [hB] at hA
  rw [hD] at hC
  linarith

/-- **`cor:P09-closing` (`eq:P09-eps1`) — the closing hypothesis list.**

With `𝒦 := 4K_Eε₀` — legitimate because `𝖤(t) ≤ Ener_ε(T) ≤ 4K_Eε₀` for every `t ∈ [0,T]`, which
is where `le_csSup` needs `bddE` — the smallness `eq:P09-Dsmall` **is** `eq:P09-eps1`,

    ε₀ ≤ c_λ / (8·C_♭·λ(0)·C_T·K_E) ,

after clearing the positive denominator. So (Λ) + (T) + `eq:P09-eps1` + the energy half of the
bootstrap hypothesis give (D) at every `t ∈ [0,T]`.

`eq:P09-eps1-inst`'s three instantiations name `λ†`, `λ̃` and P01's `λ`, so they belong to the P01
radius slice, not here; and "P01's `λ`: none exists" is a non-statement, not a theorem. -/
theorem absorption_of_bootstrap {T Cflat kap clam CT KE eps0 : ℝ} {lamv R E dotlam : ℝ → ℝ}
    (hkap : 4 ≤ kap) (hCflat : 0 ≤ Cflat) (hCT : 0 ≤ CT) (hKE : 1 ≤ KE) (heps0 : 0 < eps0)
    (hlamnn : ∀ t, 0 ≤ lamv t) (hlamono : ∀ t ∈ Set.Icc 0 T, lamv t ≤ lamv 0)
    (hRnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ R t)
    (hLambda : ∀ t ∈ Set.Icc 0 T, clam * jbr t ^ (-2 : ℝ) ≤ dotlam t)
    (hTr : ∀ t ∈ Set.Icc 0 T, R t ≤ CT * E t)
    (hbddE : BddAbove (E '' Set.Icc 0 T))
    (heps1 : eps0 ≤ clam / (8 * Cflat * lamv 0 * CT * KE))
    (hEner : sSup (E '' Set.Icc 0 T) ≤ 4 * KE * eps0) :
    ∀ t ∈ Set.Icc 0 T, Cflat * lamv t * jbr t ^ (2 - kap) * R t ≤ (1 / 2) * dotlam t := by
  have hKE0 : (0 : ℝ) ≤ KE := le_trans zero_le_one hKE
  have hK : (0 : ℝ) ≤ 4 * KE * eps0 := by positivity
  -- the ceiling `𝒦 := 4 K_E ε₀`, via `le_csSup` (this is what `bddE` is for)
  have hEK : ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ 4 * KE * eps0 :=
    fun t ht => le_trans (le_csSup hbddE ⟨t, ht, rfl⟩) hEner
  -- `eq:P09-eps1` clears to `eq:P09-Dsmall`
  have hden : (0 : ℝ) ≤ 8 * Cflat * lamv 0 * CT * KE :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCflat) (hlamnn 0)) hCT) hKE0
  have hclear : (8 * Cflat * lamv 0 * CT * KE) * eps0 ≤ clam := by
    rcases eq_or_lt_of_le hden with hz | hpos
    · -- a vanishing denominator makes `eq:P09-eps1` read `ε₀ ≤ 0`, contradicting `ε₀ > 0`
      rw [← hz] at heps1
      simp only [div_zero] at heps1
      exact absurd heps1 (not_le.mpr heps0)
    · rw [mul_comm]
      exact (le_div_iff₀ hpos).mp heps1
  have hsmall : Cflat * lamv 0 * CT * (4 * KE * eps0) ≤ (1 / 2) * clam := by nlinarith [hclear]
  exact absorption_of_trace hkap hCflat hCT hK hlamnn hlamono hRnn hLambda hTr hEK hsmall

/-- **`prop:P09-pointwise` (`eq:P09-pointwise`, `eq:P09-pointwise-abs`) — the forcing bound with
the dissipation absorbed.**

Given P07's background estimate `|Λ| ≤ C_⋆⟨t⟩𝖱𝖤`, P08's nonlinear estimate
`|𝒩| ≤ C_♯⟨t⟩²𝖱𝖰 + C_♭λ⟨t⟩^{2−κ}𝖱𝖣`, and the absorption (D) at `t`,

    2(|Λ| + |𝒩|) ≤ 2C_⋆⟨t⟩𝖱𝖤 + 2C_♯⟨t⟩²𝖱𝖰 + (−λ̇)𝖣 .

The whole content is: multiply (D) by `𝖣 ≥ 0`, substitute, and multiply by `2`. This is what
supplies `EnergyScalars.forcing` at `G := |Λ| + |𝒩|` — and it is the first-pass
`prop:P09-diff-verbatim`'s right-hand side, exactly, with the implicit constants named `2C_⋆`,
`2C_♯`, with `c = 1`, and with the dissipation term moved to the left.

`jt`, `jt2` and `jtk` stand for `⟨t⟩`, `⟨t⟩²` and `⟨t⟩^{2−κ}`; carrying `jt2` as its own real is
what makes the instantiation at `jbr t ^ (2 : ℝ)` a syntactic match. -/
theorem forcing_bound_absorbed
    {Cstar Csharp Cflat lamv jt jt2 jtk R E Q D dotlam Lam NL : ℝ}
    (hD : 0 ≤ D) (_hR : 0 ≤ R)
    (hLam : |Lam| ≤ Cstar * jt * R * E)
    (hNL : |NL| ≤ Csharp * jt2 * R * Q + Cflat * lamv * jtk * R * D)
    (habs : Cflat * lamv * jtk * R ≤ (1 / 2) * dotlam) :
    2 * (|Lam| + |NL|)
      ≤ 2 * Cstar * jt * R * E + 2 * Csharp * jt2 * R * Q + dotlam * D := by
  have hmul : Cflat * lamv * jtk * R * D ≤ ((1 / 2) * dotlam) * D :=
    mul_le_mul_of_nonneg_right habs hD
  have hring : ((1 / 2) * dotlam) * D = (1 / 2) * (dotlam * D) := by ring
  rw [hring] at hmul
  linarith

end LandauDamping.EnergyBootstrap
