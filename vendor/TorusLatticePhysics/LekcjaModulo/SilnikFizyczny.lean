/-
Copyright (c) 2026 Szymon Fiedorowicz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Szymon Fiedorowicz
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Formalna weryfikacja fizycznego silnika geometrycznego (`SilnikModulo`)

Moduł spina matematykę Ksiąg IV–VIII z kodem `silnik_modulo/`:
1. **Cechowanie `U(1)` w konwencji `torus_fiz`:** kowariantna różnica
   `Ψ_{x+1} − U_x Ψ_x` i energia krawędzi są dokładnie niezmiennicze przy lokalnych
   obrotach fazy.
2. **Symetria `SU(2)` Manakova i wynik `zad. 43`:** transformacja `SU(2)` zachowuje
   normę dubletu, a gęstość Manakova `(|z₁|² + |z₂|²)²` nie zależy od kąta `χ`.
3. **Dynamiczne pole Maxwella 3D (`T3KernelEM`):** aktualizacja Ampère'a–Maxwella z
   równaniem ciągłości zachowuje prawo Gaussa `div E − ρ` dokładnie w każdym węźle.
4. **Warstwa B (silnik relatywistyczny):** ścisła odwracalność kroku Verleta dla
   dowolnej siły nieliniowej oraz dwa przeciwne znaki gęstości ładunku `±ω·A²`.
5. **Zakaz Derricka vs stabilizacja Skyrme'a w 3D:** czysto gradientowo-potencjałowa
   grudka nie ma minimum dodatniej skali, a człon 4. rzędu wymusza jednoznaczny
   promień równowagi `λ_* = √(E₄ / E₂)`.
6. **Kąt Koidego i kosmologia `Φ(t)`:** równoważność przechylenia o `⅛` obrotu z `Q = ⅔`
   oraz składanie kosmologicznego przesunięcia ku czerwieni `1 + z = exp(Φ₂ − Φ₁)`.
-/

set_option autoImplicit false

namespace LekcjaModulo.SilnikFizyczny

open Complex Real Finset

/-! ## 1. Cechowanie `U(1)` na sieci (konwencja `torus_fiz`) -/

/-- Kowariantna różnica dubletu wzdłuż krawędzi `(x, x + 1)` w kanonicznej konwencji
`Ψ_{x+1} − U_x · Ψ_x`. -/
def kowRoznica {N : ℕ} (Ψ : ZMod N → ℂ × ℂ) (U : ZMod N → ℂ)
    (x : ZMod N) : ℂ × ℂ :=
  ((Ψ (x + 1)).1 - U x * (Ψ x).1, (Ψ (x + 1)).2 - U x * (Ψ x).2)

/-- Energia sprzężenia wzdłuż krawędzi pierścienia `ZMod N`. -/
noncomputable def energiaLinkow {N : ℕ} [NeZero N]
    (Ψ : ZMod N → ℂ × ℂ) (U : ZMod N → ℂ) : ℝ :=
  ∑ x : ZMod N, (‖(kowRoznica Ψ U x).1‖ ^ 2 + ‖(kowRoznica Ψ U x).2‖ ^ 2)

/-- Przy lokalnej transformacji cechowania `Ψ'_x = g_x · Ψ_x` oraz
`U'_x = g_{x+1} · U_x · conj(g_x)` kowariantna różnica obraca się czystą fazą `g_{x+1}`. -/
theorem kowRoznica_cechowanie {N : ℕ} (Ψ : ZMod N → ℂ × ℂ) (U g : ZMod N → ℂ)
    (hg : ∀ x, ‖g x‖ = 1) (x : ZMod N) :
    let Ψ' : ZMod N → ℂ × ℂ := fun y => (g y * (Ψ y).1, g y * (Ψ y).2)
    let U' : ZMod N → ℂ := fun y => g (y + 1) * U y * star (g y)
    kowRoznica Ψ' U' x =
      (g (x + 1) * (kowRoznica Ψ U x).1, g (x + 1) * (kowRoznica Ψ U x).2) := by
  dsimp only
  unfold kowRoznica
  dsimp only
  have hunit : star (g x) * g x = 1 := by
    have hns : Complex.normSq (g x) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hg x, one_pow]
    have hmc : star (g x) * g x = (Complex.normSq (g x) : ℂ) := by
      rw [mul_comm]
      exact Complex.mul_conj (g x)
    rw [hmc, hns, Complex.ofReal_one]
  ext <;> dsimp only
  · calc
      g (x + 1) * (Ψ (x + 1)).1 - g (x + 1) * U x * star (g x) * (g x * (Ψ x).1)
        = g (x + 1) * (Ψ (x + 1)).1 - g (x + 1) * U x * (star (g x) * g x) * (Ψ x).1 := by ring
      _ = g (x + 1) * (Ψ (x + 1)).1 - g (x + 1) * U x * 1 * (Ψ x).1 := by rw [hunit]
      _ = g (x + 1) * ((Ψ (x + 1)).1 - U x * (Ψ x).1) := by ring
  · calc
      g (x + 1) * (Ψ (x + 1)).2 - g (x + 1) * U x * star (g x) * (g x * (Ψ x).2)
        = g (x + 1) * (Ψ (x + 1)).2 - g (x + 1) * U x * (star (g x) * g x) * (Ψ x).2 := by ring
      _ = g (x + 1) * (Ψ (x + 1)).2 - g (x + 1) * U x * 1 * (Ψ x).2 := by rw [hunit]
      _ = g (x + 1) * ((Ψ (x + 1)).2 - U x * (Ψ x).2) := by ring

/-- Energia krawędzi sieci jest ściśle niezmiennicza względem lokalnej transformacji
cechowania `U(1)`. -/
theorem energiaLinkow_niezmiennicza {N : ℕ} [NeZero N]
    (Ψ : ZMod N → ℂ × ℂ) (U g : ZMod N → ℂ) (hg : ∀ x, ‖g x‖ = 1) :
    let Ψ' : ZMod N → ℂ × ℂ := fun y => (g y * (Ψ y).1, g y * (Ψ y).2)
    let U' : ZMod N → ℂ := fun y => g (y + 1) * U y * star (g y)
    energiaLinkow Ψ' U' = energiaLinkow Ψ U := by
  dsimp only
  unfold energiaLinkow
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hkr := kowRoznica_cechowanie Ψ U g hg x
  dsimp only at hkr
  rw [hkr]
  dsimp only
  rw [norm_mul, norm_mul, hg (x + 1), one_mul, one_mul]

/-! ## 2. Symetria `SU(2)` Manakova i niezależność od kąta `χ` (`zad. 43`) -/

/-- Transformacja unitarna `SU(2)` w parametrach Cayleya–Kleina zachowuje normę dubletu
oraz kwadrat gęstości oddziaływania Manakova. -/
theorem su2_zachowuje_norme_dubletu (a b z₁ z₂ : ℂ)
    (hdet : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    let z₁' := a * z₁ - star b * z₂
    let z₂' := b * z₁ + star a * z₂
    ‖z₁'‖ ^ 2 + ‖z₂'‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 ∧
    (‖z₁'‖ ^ 2 + ‖z₂'‖ ^ 2) ^ 2 = (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) ^ 2 := by
  dsimp only
  have hns : Complex.normSq a + Complex.normSq b = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact hdet
  have h1 :
      Complex.normSq (a * z₁ - star b * z₂) + Complex.normSq (b * z₁ + star a * z₂) =
        (Complex.normSq a + Complex.normSq b) * (Complex.normSq z₁ + Complex.normSq z₂) := by
    simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hnorm : ‖a * z₁ - star b * z₂‖ ^ 2 + ‖b * z₁ + star a * z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq z₁, ← Complex.normSq_eq_norm_sq z₂, h1, hns, one_mul]
  exact ⟨hnorm, by rw [hnorm]⟩

/-- Gęstość Manakova dubletu `(|z₁|² + |z₂|²)²` na sferze `S³` o promieniu `R`
nie zależy od kąta mieszania `χ`: sama symetria `SU(2)` nie wybiera jeszcze `χ = ⅛`. -/
theorem manakov_energia_niezalezna_od_chi (R χ : ℝ) :
    ((R * Real.cos (2 * Real.pi * χ)) ^ 2 +
      (R * Real.sin (2 * Real.pi * χ)) ^ 2) ^ 2 = R ^ 4 := by
  have hsc : Real.cos (2 * Real.pi * χ) ^ 2 + Real.sin (2 * Real.pi * χ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * Real.pi * χ)
  calc
    ((R * Real.cos (2 * Real.pi * χ)) ^ 2 + (R * Real.sin (2 * Real.pi * χ)) ^ 2) ^ 2
      = (R ^ 2 * (Real.cos (2 * Real.pi * χ) ^ 2 + Real.sin (2 * Real.pi * χ) ^ 2)) ^ 2 := by
          ring
    _ = (R ^ 2 * 1) ^ 2 := by rw [hsc]
    _ = R ^ 4 := by ring

/-! ## 3. Sieciowe Prawo Gaussa w dynamicznym polu Maxwella 3D -/

/-- Węzeł okresowej siatki trójwymiarowej `T³` o boku `N`. -/
abbrev Krata3D (N : ℕ) := ZMod N × ZMod N × ZMod N

/-- Dyskretna dywergencja wsteczna pola krawędziowego `F` w węźle `x ∈ Krata3D N`. -/
def div3D {N : ℕ} (F : Krata3D N → Fin 3 → ℝ) (x : Krata3D N) : ℝ :=
  (F x 0 - F (x.1 - 1, x.2.1, x.2.2) 0) +
  (F x 1 - F (x.1, x.2.1 - 1, x.2.2) 1) +
  (F x 2 - F (x.1, x.2.1, x.2.2 - 1) 2)

/-- Aktualizacja Ampère'a–Maxwella z równaniem ciągłości prądu `ρ' = ρ − dt·div J`
zachowuje dokładnie lokalne odstępstwo od Prawa Gaussa `div E − ρ` w każdym węźle `x`. -/
theorem zachowanie_prawa_gaussa_3d {N : ℕ} (E J : Krata3D N → Fin 3 → ℝ)
    (ρ : Krata3D N → ℝ) (dt : ℝ) (x : Krata3D N) :
    let E' : Krata3D N → Fin 3 → ℝ := fun y μ => E y μ - dt * J y μ
    let ρ' : Krata3D N → ℝ := fun y => ρ y - dt * div3D J y
    div3D E' x - ρ' x = div3D E x - ρ x := by
  dsimp only
  unfold div3D
  dsimp only
  ring

/-! ## 4. Warstwa B: odwracalność Verleta i dwa znaki ładunku -/

/-- Jeden krok symplektycznego schematu Störmera–Verleta dla dowolnej siły `F`. -/
noncomputable def krokVerleta (dt : ℝ) (F : ℝ → ℝ) (qp : ℝ × ℝ) : ℝ × ℝ :=
  let p_half := qp.2 + (dt / 2) * F qp.1
  let q' := qp.1 + dt * p_half
  let p' := p_half + (dt / 2) * F q'
  (q', p')

/-- Schemat Störmera–Verleta jest dokładnie odwracalny w czasie (`+dt` po nim `−dt`)
dla dowolnej nieliniowej siły `F`. -/
theorem krokVerleta_odwracalnosc (dt : ℝ) (F : ℝ → ℝ) (q p : ℝ) :
    krokVerleta (-dt) F (krokVerleta dt F (q, p)) = (q, p) := by
  unfold krokVerleta
  dsimp only
  have hq :
      q + dt * (p + dt / 2 * F q) +
          -dt * (p + dt / 2 * F q + dt / 2 * F (q + dt * (p + dt / 2 * F q)) +
            -dt / 2 * F (q + dt * (p + dt / 2 * F q))) = q := by
    ring
  ext
  · exact hq
  · rw [hq]
    ring

/-- Gęstość ładunku Noether dla kowariantnego równania fazy 2. rzędu w czasie:
przeciwne częstości `±ω` dają przeciwne znaki ładunku i sumują się do zera. -/
def ladunekNoether (ω A_kw : ℝ) : ℝ :=
  ω * A_kw

/-- Dwa przeciwne kierunki biegu fazy w czasie (`+ω` oraz `−ω`) niosą dokładnie
przeciwne znaki ładunku Noether przy zachowanej amplitudzie `A_kw > 0`. -/
theorem relatywistyczny_ladunek_dwa_znaki (ω A_kw : ℝ) (hω : 0 < ω) (hA : 0 < A_kw) :
    0 < ladunekNoether ω A_kw ∧
    ladunekNoether (-ω) A_kw = -ladunekNoether ω A_kw ∧
    ladunekNoether (-ω) A_kw < 0 ∧
    ladunekNoether ω A_kw + ladunekNoether (-ω) A_kw = 0 := by
  unfold ladunekNoether
  refine ⟨mul_pos hω hA, by ring, ?_, by ring⟩
  nlinarith

/-! ## 5. Zakaz Derricka i stabilizacja 3D przez człon Skyrme'a -/

/-- Energia skalowana 3D bez członu 4. rzędu (tylko gradient `E₂` i potencjał `E₀`). -/
def E_derrick (E2 E0 lam : ℝ) : ℝ :=
  lam * E2 + lam ^ 3 * E0

/-- Energia skalowana 3D z członem krzywizny 4. rzędu Faddeeva–Skyrme'a `E₄`. -/
noncomputable def E_skyrme (E2 E4 lam : ℝ) : ℝ :=
  lam * E2 + E4 / lam

/-- W 3D energia bez członu 4. rzędu jest ściśle rosnącą funkcją skali `λ > 0`
(brak minimum: każda statyczna grudka chce się skurczyć), natomiast dodanie członu
4. rzędu `E₄/λ` wymusza globalne minimum przy jednym rozmiarze `λ = √(E₄/E₂)`. -/
theorem derrick_zakaz_3d_i_stabilizacja_skyrme (E2 E0 E4 : ℝ)
    (hE2 : 0 < E2) (hE0 : 0 ≤ E0) (hE4 : 0 < E4) :
    (∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ →
      E_derrick E2 E0 lam₁ < E_derrick E2 E0 lam₂) ∧
    (∀ lam : ℝ, 0 < lam →
      2 * Real.sqrt (E2 * E4) ≤ E_skyrme E2 E4 lam ∧
      (E_skyrme E2 E4 lam = 2 * Real.sqrt (E2 * E4) ↔ lam = Real.sqrt (E4 / E2))) := by
  refine ⟨?_, ?_⟩
  · intro lam₁ lam₂ hl1 hlt
    unfold E_derrick
    have hpow : lam₁ ^ 3 < lam₂ ^ 3 := pow_lt_pow_left₀ hlt hl1.le (by norm_num)
    have hmul : lam₁ * E2 < lam₂ * E2 := by nlinarith
    have hpot : lam₁ ^ 3 * E0 ≤ lam₂ ^ 3 * E0 := mul_le_mul_of_nonneg_right hpow.le hE0
    linarith
  · intro lam hlam
    unfold E_skyrme
    have hsq2 : Real.sqrt E2 ^ 2 = E2 := Real.sq_sqrt hE2.le
    have hsq4 : Real.sqrt E4 ^ 2 = E4 := Real.sq_sqrt hE4.le
    have hmul_sq : Real.sqrt (E2 * E4) = Real.sqrt E2 * Real.sqrt E4 :=
      Real.sqrt_mul hE2.le E4
    have hid_num :
        lam ^ 2 * E2 + E4 - 2 * lam * Real.sqrt (E2 * E4) =
          (lam * Real.sqrt E2 - Real.sqrt E4) ^ 2 := by
      have hsub :
          (lam * Real.sqrt E2 - Real.sqrt E4) ^ 2 =
            lam ^ 2 * Real.sqrt E2 ^ 2 + Real.sqrt E4 ^ 2 -
              2 * lam * (Real.sqrt E2 * Real.sqrt E4) := by ring
      rw [hsq2, hsq4, ← hmul_sq] at hsub
      exact hsub.symm
    have hid :
        lam * E2 + E4 / lam - 2 * Real.sqrt (E2 * E4) =
          (lam * Real.sqrt E2 - Real.sqrt E4) ^ 2 / lam := by
      have hlam_ne : lam ≠ 0 := hlam.ne'
      field_simp [hlam_ne]
      linarith [hid_num]
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ (lam * Real.sqrt E2 - Real.sqrt E4) ^ 2 / lam := by positivity
      linarith [hid]
    · constructor
      · intro heq
        have hzero : (lam * Real.sqrt E2 - Real.sqrt E4) ^ 2 / lam = 0 := by linarith [hid]
        have hsq0 : (lam * Real.sqrt E2 - Real.sqrt E4) ^ 2 = 0 :=
          (div_eq_zero_iff.mp hzero).resolve_right hlam.ne'
        have hlin : lam * Real.sqrt E2 - Real.sqrt E4 = 0 := sq_eq_zero_iff.mp hsq0
        have hs2_pos : 0 < Real.sqrt E2 := Real.sqrt_pos.mpr hE2
        have hdiv : lam = Real.sqrt E4 / Real.sqrt E2 := by
          field_simp [hs2_pos.ne']
          linarith
        rw [hdiv, ← Real.sqrt_div hE4.le]
      · intro hlam_eq
        have hs2_pos : 0 < Real.sqrt E2 := Real.sqrt_pos.mpr hE2
        have hlin : lam * Real.sqrt E2 - Real.sqrt E4 = 0 := by
          rw [hlam_eq, Real.sqrt_div hE4.le]
          field_simp [hs2_pos.ne']
          ring
        rw [hlin] at hid
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hid
        linarith

/-! ## 6. Kąt Koidego i kosmologiczny redshift z pola `Φ(t)` -/

/-- Tożsamość symetrii trzech dołków (Koide 1981 / Foot 1994): odchylenie wektora
pierwiastków mas `(u₁, u₂, u₃)` od osi symetrii `(1, 1, 1)` o `⅛` obrotu zachodzi
wtedy i tylko wtedy, gdy iloraz Koidego wynosi dokładnie `⅔`. -/
theorem koide_kat_osmej_obrotu_iff_dwie_trzecie (u₁ u₂ u₃ : ℝ)
    (hsum : u₁ + u₂ + u₃ ≠ 0) :
    (u₁ + u₂ + u₃) ^ 2 / (3 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2)) = 1 / 2 ↔
    (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) / (u₁ + u₂ + u₃) ^ 2 = 2 / 3 := by
  have hS_pos : 0 < (u₁ + u₂ + u₃) ^ 2 := sq_pos_of_ne_zero hsum
  have hCS : (u₁ + u₂ + u₃) ^ 2 ≤ 3 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) := by
    have hdiff : (u₁ - u₂) ^ 2 + (u₂ - u₃) ^ 2 + (u₃ - u₁) ^ 2 =
        3 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) - (u₁ + u₂ + u₃) ^ 2 := by ring
    have hnn : 0 ≤ (u₁ - u₂) ^ 2 + (u₂ - u₃) ^ 2 + (u₃ - u₁) ^ 2 := by positivity
    linarith
  have hN_pos : 0 < u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 := by linarith
  have h3N : 3 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) ≠ 0 := by positivity
  have hS2 : (u₁ + u₂ + u₃) ^ 2 ≠ 0 := hS_pos.ne'
  constructor <;> intro h
  · field_simp [h3N] at h
    field_simp [hS2]
    linarith
  · field_simp [hS2] at h
    field_simp [h3N]
    linarith

/-- Kosmologiczny czynnik przesunięcia ku czerwieni `1 + z` w metryce wykładniczej
przy jednorodnym dryfie głębokości zegara tła `Φ(t)`. -/
noncomputable def jedynkaPlusZ (Φ_em Φ_odb : ℝ) : ℝ :=
  Real.exp (Φ_odb - Φ_em)

/-- Przesunięcie ku czerwieni składa się multiplikatywnie przez kolejne epoki
kosmologiczne, podczas gdy dyskretny kształt obwarzanka `y*` pozostaje niezmienny. -/
theorem kosmologiczny_redshift_skladanie (Φ₁ Φ₂ Φ₃ : ℝ) :
    jedynkaPlusZ Φ₁ Φ₂ * jedynkaPlusZ Φ₂ Φ₃ = jedynkaPlusZ Φ₁ Φ₃ := by
  unfold jedynkaPlusZ
  rw [← Real.exp_add]
  congr 1
  ring

/-! ## 7. Kształt wymuszony `j(1/5)`, przekładnia zegarów `Φ`, cień i rzeka PG -/

/-- Niezmiennik modularny `j(λ)` jako funkcja wymierna modułu Legendre'a `λ`. -/
def jModularny (lam : ℚ) : ℚ :=
  256 * (1 - lam + lam ^ 2) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2)

/-- Z holonomii `⅙` i `½` obrotu wynika moduł `λ = 1/5` oraz skok niezmiennika `j`
z kwadratowego `1728` (`λ = 1/2`) na `148176 / 25` (`λ = 1/5`). -/
theorem lancuch_wymuszony_jedna_piata_j :
    (Real.sin (Real.pi / 6)) ^ 2 /
      ((Real.sin (Real.pi / 6)) ^ 2 + (Real.sin (Real.pi / 2)) ^ 2) = 1 / 5 ∧
    jModularny (1 / 2) = 1728 ∧
    jModularny (1 / 5) = 148176 / 25 := by
  refine ⟨?_, by unfold jModularny; norm_num, by unfold jModularny; norm_num⟩
  rw [Real.sin_pi_div_six, Real.sin_pi_div_two]
  norm_num

/-- Lokalny współczynnik tempa zegara w metryce wykładniczej `dτ/dt = exp(−Φ)`. -/
noncomputable def tempoZegara (Φ : ℝ) : ℝ :=
  Real.exp (-Φ)

/-- Składanie głębokości potencjału mnoży tempa zegarów, a przybliżenie liniowe `1 − Φ`
jest dokładną styczną od dołu (granica Newtona ze współczynnikiem `1`). -/
theorem przekladnia_zegarow_wykladnicza (Φ₁ Φ₂ : ℝ) :
    tempoZegara (Φ₁ + Φ₂) = tempoZegara Φ₁ * tempoZegara Φ₂ ∧
    1 - Φ₁ ≤ tempoZegara Φ₁ := by
  unfold tempoZegara
  refine ⟨?_, ?_⟩
  · rw [neg_add, Real.exp_add]
  · linarith [Real.add_one_le_exp (-Φ₁)]

/-- Parametr zderzenia fotonu w konforemnej metryce wykładniczej `Φ = rs / (2r)`. -/
noncomputable def parametrZderzeniaYilmaza (rs r : ℝ) : ℝ :=
  r * Real.exp (rs / r)

/-- W metryce wykładniczej minimalny parametr zderzenia fotonu wynosi `e · rs` (osiągany
w `r = rs`), a bezwymiarowy promień cienia `2e` jest ściśle większy od `3√3` Einsteina. -/
theorem cien_yilmaza_wiekszy_od_einsteina (rs r : ℝ) (hrs : 0 < rs) (hr : 0 < r) :
    Real.exp 1 * rs ≤ parametrZderzeniaYilmaza rs r ∧
    3 * Real.sqrt 3 < 2 * Real.exp 1 := by
  refine ⟨?_, ?_⟩
  · unfold parametrZderzeniaYilmaza
    have h1 : rs / r ≤ Real.exp (rs / r - 1) := by
      linarith [Real.add_one_le_exp (rs / r - 1)]
    have hexp : Real.exp (rs / r) = Real.exp 1 * Real.exp (rs / r - 1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hprod : Real.exp 1 * (rs / r) ≤ Real.exp 1 * Real.exp (rs / r - 1) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
    calc Real.exp 1 * rs
        = r * (Real.exp 1 * (rs / r)) := by field_simp [hr.ne']
      _ ≤ r * (Real.exp 1 * Real.exp (rs / r - 1)) :=
          mul_le_mul_of_nonneg_left hprod hr.le
      _ = r * Real.exp (rs / r) := by rw [← hexp]
  · have hstep : (13 / 12 : ℝ) ≤ Real.exp (1 / 12 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 12 : ℝ)]
    have hpow : (13 / 12 : ℝ) ^ 12 ≤ (Real.exp (1 / 12 : ℝ)) ^ 12 :=
      pow_le_pow_left₀ (by norm_num) hstep 12
    have he1 : (Real.exp (1 / 12 : ℝ)) ^ 12 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have hlow : (13 / 12 : ℝ) ^ 12 ≤ Real.exp 1 := hpow.trans_eq he1
    have hpow_pos : (0 : ℝ) < (13 / 12 : ℝ) ^ 12 := by positivity
    have hsq_lt : (3 * Real.sqrt 3) ^ 2 < (2 * (13 / 12 : ℝ) ^ 12) ^ 2 := by
      have hsq3 : (3 * Real.sqrt 3) ^ 2 = 27 := by
        calc (3 * Real.sqrt 3) ^ 2
            = 9 * (Real.sqrt 3) ^ 2 := by ring
          _ = 9 * 3 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 27 := by norm_num
      rw [hsq3]
      norm_num
    have hlt_pow : 3 * Real.sqrt 3 < 2 * (13 / 12 : ℝ) ^ 12 := by
      nlinarith [Real.sqrt_nonneg 3]
    linarith

/-- Prędkość nurtu rzeki Painlevégo–Gullstranda `v(r) = √(rs / r)`. -/
noncomputable def predkoscRzeki (rs r : ℝ) : ℝ :=
  Real.sqrt (rs / r)

/-- Stożki świetlne rzeki PG: daleko `v < 1` (ucieczka możliwa), na horyzoncie `v = 1`,
a wewnątrz `r < rs` prędkość nurtu przekracza `1`. -/
theorem stozki_rzeki_pg (rs r : ℝ) (hrs : 0 < rs) (hr : 0 < r) :
    (rs < r → predkoscRzeki rs r < 1) ∧
    (r = rs → predkoscRzeki rs r = 1) ∧
    (r < rs → 1 < predkoscRzeki rs r) := by
  unfold predkoscRzeki
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one hr]
    exact hlt
  · intro heq
    subst heq
    rw [div_self hrs.ne', Real.sqrt_one]
  · intro hlt
    rw [Real.lt_sqrt (by norm_num), one_pow, one_lt_div hr]
    exact hlt

/-! ## 8. Zasada 0: kąt mieszania, odbicie i tabela holonomii (`Dodatek F.0`) -/

/-- Zasada 0 dla pary faz na `S³`: zachowanie normy `R₁² + R₂² = R²` oraz
zamiana promieni przy odbiciu kąta mieszania `χ ↦ ¼ - χ`. -/
theorem zasada0_holonomia_i_zamiana (R χ : ℝ) :
    (R * Real.cos (2 * Real.pi * χ)) ^ 2 +
        (R * Real.sin (2 * Real.pi * χ)) ^ 2 = R ^ 2 ∧
    R * Real.cos (2 * Real.pi * (1 / 4 - χ)) =
        R * Real.sin (2 * Real.pi * χ) ∧
    R * Real.sin (2 * Real.pi * (1 / 4 - χ)) =
        R * Real.cos (2 * Real.pi * χ) := by
  have htrig :
      2 * Real.pi * (1 / 4 - χ) = Real.pi / 2 - 2 * Real.pi * χ := by
    ring
  refine ⟨?_, ?_, ?_⟩
  · calc (R * Real.cos (2 * Real.pi * χ)) ^ 2 +
          (R * Real.sin (2 * Real.pi * χ)) ^ 2
        = R ^ 2 * (Real.cos (2 * Real.pi * χ) ^ 2 +
            Real.sin (2 * Real.pi * χ) ^ 2) := by ring
      _ = R ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = R ^ 2 := mul_one _
  · rw [htrig, Real.cos_pi_div_two_sub]
  · rw [htrig, Real.sin_pi_div_two_sub]

/-- Dokładna tabela holonomii `sin²(2πχ)` dla kątów kanonicznych `0, 1/12, 1/8, 1/6, 1/4`. -/
theorem zasada0_tabela_holonomii :
    Real.sin (2 * Real.pi * 0) ^ 2 = 0 ∧
    Real.sin (2 * Real.pi * (1 / 12)) ^ 2 = 1 / 4 ∧
    Real.sin (2 * Real.pi * (1 / 8)) ^ 2 = 1 / 2 ∧
    Real.sin (2 * Real.pi * (1 / 6)) ^ 2 = 3 / 4 ∧
    Real.sin (2 * Real.pi * (1 / 4)) ^ 2 = 1 := by
  have h0 : 2 * Real.pi * (0 : ℝ) = 0 := by ring
  have h12 : 2 * Real.pi * (1 / 12 : ℝ) = Real.pi / 6 := by ring
  have h8 : 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 := by ring
  have h6 : 2 * Real.pi * (1 / 6 : ℝ) = Real.pi / 3 := by ring
  have h4 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, Real.sin_zero]; norm_num
  · rw [h12, Real.sin_pi_div_six]; norm_num
  · rw [h8, Real.sin_pi_div_four]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 ^ 2 / 4 := by ring
    rw [hsq, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [h6, Real.sin_pi_div_three]
    have hsq : (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
    rw [hsq, Real.sq_sqrt (by norm_num)]
  · rw [h4, Real.sin_pi_div_two]; norm_num

end LekcjaModulo.SilnikFizyczny

open LekcjaModulo.SilnikFizyczny in
section
#print axioms kowRoznica_cechowanie
#print axioms energiaLinkow_niezmiennicza
#print axioms su2_zachowuje_norme_dubletu
#print axioms manakov_energia_niezalezna_od_chi
#print axioms zachowanie_prawa_gaussa_3d
#print axioms krokVerleta_odwracalnosc
#print axioms relatywistyczny_ladunek_dwa_znaki
#print axioms derrick_zakaz_3d_i_stabilizacja_skyrme
#print axioms koide_kat_osmej_obrotu_iff_dwie_trzecie
#print axioms kosmologiczny_redshift_skladanie
#print axioms lancuch_wymuszony_jedna_piata_j
#print axioms przekladnia_zegarow_wykladnicza
#print axioms cien_yilmaza_wiekszy_od_einsteina
#print axioms stozki_rzeki_pg
#print axioms zasada0_holonomia_i_zamiana
#print axioms zasada0_tabela_holonomii
end
