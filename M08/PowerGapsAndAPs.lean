import Mathlib
import Theorems.Abc
import M08.Statement

/-!
# Unconditional Proofs of Uniform Power-Gap Lower Bounds, Uniform `(k₁, k₂)`-Full Gaps, and Sharp Powerful 3-Term Arithmetic Progression Bounds (`M08`)

Uses `Theorems.abc` (`lsernau/abc-lean`) via a signed-integer wrapper `abc_int_of_abc`.
-/

open scoped BigOperators Classical
open Real UniqueFactorizationMonoid

noncomputable section

namespace M08

/-! ### 1. Signed-integer ABC wrapper & radical helpers -/

private lemma abc_int_of_abc {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b = c →
      ((max a.natAbs (max b.natAbs c.natAbs) : ℕ) : ℝ) ≤
        K * ((radical (a.natAbs * b.natAbs * c.natAbs) : ℕ) : ℝ) ^ (1 + ε) := by
  obtain ⟨K0, hK0⟩ := Theorems.abc hε
  let K : ℝ := max K0 1
  refine ⟨K, le_max_right K0 1, fun a b c ha0 hb0 hc0 hcop hadd => ?_⟩
  have hcopN : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
  have hb_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
  have hc_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
  have hK0_le : K0 ≤ K := le_max_left K0 1
  have hstep : ∀ x y z : ℕ, 0 < x → 0 < y → x.Coprime y → x + y = z →
      x * y * z = a.natAbs * b.natAbs * c.natAbs →
      max a.natAbs (max b.natAbs c.natAbs) = z →
      ((max a.natAbs (max b.natAbs c.natAbs) : ℕ) : ℝ) ≤
        K * ((radical (a.natAbs * b.natAbs * c.natAbs) : ℕ) : ℝ) ^ (1 + ε) := by
    intro x y z hx hy hxy hxyz hprod hmax
    have habc := hK0 x y z hx hy hxy hxyz
    rw [hprod] at habc
    rw [hmax]
    let radN : ℕ := radical (a.natAbs * b.natAbs * c.natAbs)
    have hrad_nn : (0 : ℝ) ≤ (radN : ℝ) := Nat.cast_nonneg radN
    exact habc.trans (mul_le_mul_of_nonneg_right hK0_le (Real.rpow_nonneg hrad_nn _))
  have hcop_ac : a.natAbs.Coprime c.natAbs := by
    have hcop_int : IsCoprime a c := by
      obtain ⟨u, v, huv⟩ := hcop
      refine ⟨u - v, v, ?_⟩
      rw [← hadd]; linear_combination huv
    exact Int.isCoprime_iff_nat_coprime.mp hcop_int
  have hcop_bc : b.natAbs.Coprime c.natAbs := by
    have hcop_int : IsCoprime b c := by
      obtain ⟨u, v, huv⟩ := hcop
      refine ⟨v - u, u, ?_⟩
      rw [← hadd]; linear_combination huv
    exact Int.isCoprime_iff_nat_coprime.mp hcop_int
  by_cases hsign : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)
  · have hsum : a.natAbs + b.natAbs = c.natAbs := by
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    exact hstep a.natAbs b.natAbs c.natAbs ha_pos hb_pos hcopN hsum rfl (by omega)
  · by_cases hab : a.natAbs < b.natAbs
    · have hsum : a.natAbs + c.natAbs = b.natAbs := by omega
      exact hstep a.natAbs c.natAbs b.natAbs ha_pos hc_pos hcop_ac hsum (by ring) (by omega)
    · have hsum : b.natAbs + c.natAbs = a.natAbs := by omega
      exact hstep b.natAbs c.natAbs a.natAbs hb_pos hc_pos hcop_bc hsum (by ring) (by omega)

private lemma rpow_le_of_pow_le {x H : ℕ} {p : ℕ} (hp : 1 ≤ p)
    (hle : x ^ p ≤ H) : (x : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by
  have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h1 : ((x : ℝ) ^ p) ^ ((1 : ℝ) / (p : ℝ)) ≤ (H : ℝ) ^ ((1 : ℝ) / (p : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity)
  have hEq : ((x : ℝ) ^ p) ^ ((1 : ℝ) / (p : ℝ)) = (x : ℝ) := by
    rw [← Real.rpow_natCast (x : ℝ) p, ← Real.rpow_mul hx_nn,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rwa [hEq] at h1

private def intRad (z : ℤ) : ℕ := ∏ p ∈ z.natAbs.primeFactors, p

private lemma intRad_pos (z : ℤ) : 0 < intRad z :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma natAbs_dvd_intRad_pow {z : ℤ} (hz : z ≠ 0) : z.natAbs ∣ (intRad z) ^ z.natAbs := by
  have hne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hlist : ∀ l : List ℕ, (∀ p ∈ l, p ∈ z.natAbs.primeFactors) →
      l.prod ∣ (intRad z) ^ l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.prod_cons, List.length_cons, pow_succ']
      exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (hl a List.mem_cons_self))
        (ih fun p hp => hl p (List.mem_cons_of_mem a hp))
  have hlen : z.natAbs.primeFactorsList.length ≤ z.natAbs := by
    have hpow : 2 ^ z.natAbs.primeFactorsList.length ≤ z.natAbs := by
      have h1 : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.length_cons, pow_succ', List.prod_cons]
          exact Nat.mul_le_mul (hl a List.mem_cons_self)
            (ih fun p hp => hl p (List.mem_cons_of_mem a hp))
      calc 2 ^ z.natAbs.primeFactorsList.length
          ≤ z.natAbs.primeFactorsList.prod :=
            h1 _ fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
        _ = z.natAbs := Nat.prod_primeFactorsList hne
    exact le_trans Nat.lt_two_pow_self.le hpow
  have hstep1 : z.natAbs.primeFactorsList.prod ∣ (intRad z) ^ z.natAbs.primeFactorsList.length :=
    hlist z.natAbs.primeFactorsList fun p hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,
        Nat.dvd_of_mem_primeFactorsList hp, hne⟩
  rw [Nat.prod_primeFactorsList hne] at hstep1
  exact hstep1.trans (pow_dvd_pow (intRad z) hlen)

private lemma intRad_pow_le_of_kFull {k : ℕ} {z : ℤ} (hz : IsKFull k z) :
    (intRad z) ^ k ≤ z.natAbs := by
  have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ^ k ∣ z.natAbs) →
      (∏ p ∈ s, p ^ k) ∣ z.natAbs := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hp_not ih =>
      intro hall
      rw [Finset.prod_insert hp_not]
      have hp := hall p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime ∧ q ^ k ∣ z.natAbs := fun q hq => hall q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime (p ^ k) (∏ q ∈ s, q ^ k) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_prime := (hs q hq).1
        have hpq : p ≠ q := fun h => hp_not (h ▸ hq)
        exact ((hp.1.coprime_iff_not_dvd.mpr fun h =>
          hpq (hq_prime.eq_one_or_self_of_dvd p h |>.resolve_left hp.1.ne_one)).pow k k)
      exact hcop.mul_dvd_of_dvd_of_dvd hp.2 (ih hs)
  have hpow_dvd : (intRad z) ^ k ∣ z.natAbs := by
    unfold intRad
    rw [← Finset.prod_pow]
    refine hprod_dvd _ fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : (p : ℤ) ∣ z :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)).trans (Int.natAbs_dvd.mpr dvd_rfl)
    have hpk := hz.2 p hp_prime hp_dvd
    have := Int.natAbs_dvd_natAbs.mpr hpk
    simpa [Int.natAbs_pow] using this
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz.1) hpow_dvd

private lemma radical_mul_le_of_intRad {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    radical (a.natAbs * b.natAbs * c.natAbs) ≤ intRad a * intRad b * c.natAbs := by
  let M : ℕ := intRad a * intRad b * c.natAbs
  have hM_pos : 0 < M := mul_pos (mul_pos (intRad_pos a) (intRad_pos b)) (Int.natAbs_pos.mpr hc)
  let e : ℕ := a.natAbs + b.natAbs + 1
  have he_ne : e ≠ 0 := by omega
  have h1 : a.natAbs ∣ (intRad a) ^ e :=
    (natAbs_dvd_intRad_pow ha).trans (pow_dvd_pow _ (by omega))
  have h2 : b.natAbs ∣ (intRad b) ^ e :=
    (natAbs_dvd_intRad_pow hb).trans (pow_dvd_pow _ (by omega))
  have h3 : c.natAbs ∣ c.natAbs ^ e := dvd_pow_self _ he_ne
  have hmul := mul_dvd_mul (mul_dvd_mul h1 h2) h3
  rw [← mul_pow, ← mul_pow] at hmul
  have hr := radical_dvd_radical hmul (pow_ne_zero e hM_pos.ne')
  rw [radical_pow _ he_ne] at hr
  exact Nat.le_of_dvd hM_pos (hr.trans radical_dvd_self)

private lemma gap_from_abc_bound {H D : ℕ} {K C₀ θ δ ε : ℝ}
    (hH1 : 1 ≤ H) (hD1 : 1 ≤ D) (hK1 : 1 ≤ K) (hC₀ : 1 ≤ C₀) (hδ : 0 < δ) (_hε : 0 < ε)
    (hδ_eps : 1 - ε ≤ 1 / (1 + δ))
    (hineq : (H : ℝ) ≤ K * (C₀ * (H : ℝ) ^ θ * (D : ℝ)) ^ (1 + δ)) :
    (K * C₀ ^ (1 + δ))⁻¹ * (H : ℝ) ^ (1 - θ - ε) ≤ (D : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hC₀_pos : 0 < C₀ := by linarith
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hlog := Real.log_le_log hH_pos hineq
  have hRHS_pos : 0 < C₀ * (H : ℝ) ^ θ * (D : ℝ) := by positivity
  rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hRHS_pos _).ne',
    Real.log_rpow hRHS_pos,
    Real.log_mul (mul_pos hC₀_pos (Real.rpow_pos_of_pos hH_pos _)).ne' hD_pos.ne',
    Real.log_mul hC₀_pos.ne' (Real.rpow_pos_of_pos hH_pos _).ne',
    Real.log_rpow hH_pos] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog h1δ_pos.le
  have hEqR : (Real.log K + (1 + δ) * (Real.log C₀ + θ * Real.log (H : ℝ) + Real.log (D : ℝ))) / (1 + δ) =
      Real.log K / (1 + δ) + Real.log C₀ + θ * Real.log (H : ℝ) + Real.log (D : ℝ) := by
    field_simp [h1δ_pos.ne']; ring
  rw [hEqR] at hdiv
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg hH_ge1
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlogC_nn : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have hK_div : Real.log K / (1 + δ) ≤ Real.log K :=
    div_le_self hlogK_nn (by linarith)
  have hC_mul : Real.log C₀ ≤ (1 + δ) * Real.log C₀ := by nlinarith
  have h1eps_H : (1 - ε) * Real.log (H : ℝ) ≤ Real.log (H : ℝ) / (1 + δ) := by
    have hmul := mul_le_mul_of_nonneg_right hδ_eps hlogH_nn
    have hEq : 1 / (1 + δ) * Real.log (H : ℝ) = Real.log (H : ℝ) / (1 + δ) := by ring
    linarith
  have hlog_goal : -Real.log (K * C₀ ^ (1 + δ)) + (1 - θ - ε) * Real.log (H : ℝ) ≤ Real.log (D : ℝ) := by
    have hKC : Real.log (K * C₀ ^ (1 + δ)) = Real.log K + (1 + δ) * Real.log C₀ := by
      rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hC₀_pos _).ne', Real.log_rpow hC₀_pos]
    rw [hKC]
    linarith
  have hKC_pos : 0 < K * C₀ ^ (1 + δ) := mul_pos (by linarith) (Real.rpow_pos_of_pos hC₀_pos _)
  have hLHS_eq : Real.log ((K * C₀ ^ (1 + δ))⁻¹ * (H : ℝ) ^ (1 - θ - ε)) =
      -Real.log (K * C₀ ^ (1 + δ)) + (1 - θ - ε) * Real.log (H : ℝ) := by
    rw [Real.log_mul (inv_pos.mpr hKC_pos).ne' (Real.rpow_pos_of_pos hH_pos _).ne',
      Real.log_inv, Real.log_rpow hH_pos]
  rw [← Real.exp_log (mul_pos (inv_pos.mpr hKC_pos) (Real.rpow_pos_of_pos hH_pos _)),
    ← Real.exp_log hD_pos, hLHS_eq]
  exact Real.exp_le_exp.mpr hlog_goal

/-! ### 2. Main Theorems 1–3: Uniform Power-Gap, Pillai Gap, and `(k₁, k₂)`-Full Gap Lower Bounds -/

/-- **Unconditional Proof of Uniform Generalized Hall–Lang–Waldschmidt Power-Gap Lower Bound**. -/
theorem unconditional_uniform_power_gap : UniformPowerGapStatement := by
  intro A B hA0 hB0 ε hε
  let δ : ℝ := ε
  have hδ_pos : 0 < δ := hε
  have hδ_eps : 1 - ε ≤ 1 / (1 + δ) := by
    dsimp only [δ]
    have hden : 0 < 1 + ε := by linarith
    rw [le_div_iff₀ hden]
    nlinarith
  obtain ⟨K, hK1, hK⟩ := abc_int_of_abc hδ_pos
  let C₀ : ℝ := ((A.natAbs * B.natAbs : ℕ) : ℝ)
  have hC₀_ge1 : 1 ≤ C₀ := by
    dsimp only [C₀]
    exact_mod_cast Nat.mul_pos (Int.natAbs_pos.mpr hA0) (Int.natAbs_pos.mpr hB0)
  let C : ℝ := (K * C₀ ^ (1 + δ))⁻¹
  have hC_pos : 0 < C := inv_pos.mpr (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _))
  refine ⟨C, hC_pos, fun x y m n hx0 hy0 hm2 hn2 hcop hne => ?_⟩
  let a : ℤ := A * x ^ m
  let b : ℤ := -(B * y ^ n)
  let c : ℤ := A * x ^ m - B * y ^ n
  have ha0 : a ≠ 0 := mul_ne_zero hA0 (pow_ne_zero m hx0)
  have hb0 : b ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hB0 (pow_ne_zero n hy0))
  have hc0 : c ≠ 0 := sub_ne_zero.mpr hne
  have hcop_ab : IsCoprime a b := hcop.neg_right
  have hadd : a + b = c := by dsimp only [a, b, c]; ring
  let H : ℕ := max (A * x ^ m).natAbs (B * y ^ n).natAbs
  have hH1 : 1 ≤ H := le_trans (Int.natAbs_pos.mpr ha0) (le_max_left _ _)
  have hD1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
  have hH_le_max : H ≤ max a.natAbs (max b.natAbs c.natAbs) := by
    have hb_abs : b.natAbs = (B * y ^ n).natAbs := Int.natAbs_neg _
    dsimp only [H, a]
    rw [hb_abs]
    exact max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hxm_le : x.natAbs ^ m ≤ H := by
    have h1 : x.natAbs ^ m ≤ (A * x ^ m).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hA0)
    exact h1.trans (le_max_left _ _)
  have hyn_le : y.natAbs ^ n ≤ H := by
    have h1 : y.natAbs ^ n ≤ (B * y ^ n).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hB0)
    exact h1.trans (le_max_right _ _)
  have hrad_le : radical (a.natAbs * b.natAbs * c.natAbs) ≤ (A.natAbs * B.natAbs) * x.natAbs * y.natAbs * c.natAbs := by
    let M : ℕ := (A.natAbs * B.natAbs) * x.natAbs * y.natAbs * c.natAbs
    have hM_pos : 0 < M :=
      mul_pos (mul_pos (mul_pos (mul_pos (Int.natAbs_pos.mpr hA0) (Int.natAbs_pos.mpr hB0))
        (Int.natAbs_pos.mpr hx0)) (Int.natAbs_pos.mpr hy0)) hD1
    let e : ℕ := m + n + 1
    have he_ne : e ≠ 0 := by omega
    have ha_abs : a.natAbs = A.natAbs * x.natAbs ^ m := by dsimp only [a]; rw [Int.natAbs_mul, Int.natAbs_pow]
    have hb_abs : b.natAbs = B.natAbs * y.natAbs ^ n := by
      dsimp only [b]; rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow]
    have hpow : a.natAbs * b.natAbs * c.natAbs ∣ M ^ e := by
      rw [ha_abs, hb_abs]
      have h1 : A.natAbs * B.natAbs ∣ (A.natAbs * B.natAbs) ^ e := dvd_pow_self _ he_ne
      have h2 : x.natAbs ^ m ∣ x.natAbs ^ e := pow_dvd_pow _ (by omega)
      have h3 : y.natAbs ^ n ∣ y.natAbs ^ e := pow_dvd_pow _ (by omega)
      have h4 : c.natAbs ∣ c.natAbs ^ e := dvd_pow_self _ he_ne
      have hmul := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h1 h2) h3) h4
      rw [← mul_pow, ← mul_pow, ← mul_pow] at hmul
      rwa [show A.natAbs * B.natAbs * x.natAbs ^ m * y.natAbs ^ n * c.natAbs =
        A.natAbs * x.natAbs ^ m * (B.natAbs * y.natAbs ^ n) * c.natAbs by ring] at hmul
    have hr := radical_dvd_radical hpow (pow_ne_zero e hM_pos.ne')
    rw [radical_pow _ he_ne] at hr
    exact Nat.le_of_dvd hM_pos (hr.trans radical_dvd_self)
  have hx_rpow : (x.natAbs : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := rpow_le_of_pow_le (by omega) hxm_le
  have hy_rpow : (y.natAbs : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := rpow_le_of_pow_le (by omega) hyn_le
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let θ : ℝ := (1 : ℝ) / (m : ℝ) + (1 : ℝ) / (n : ℝ)
  have hrad_R : ((radical (a.natAbs * b.natAbs * c.natAbs) : ℕ) : ℝ) ≤
      C₀ * (H : ℝ) ^ θ * (c.natAbs : ℝ) := by
    have h1 : ((radical (a.natAbs * b.natAbs * c.natAbs) : ℕ) : ℝ) ≤
        C₀ * ((x.natAbs : ℝ) * (y.natAbs : ℝ)) * (c.natAbs : ℝ) := by
      have hcast : ((radical (a.natAbs * b.natAbs * c.natAbs) : ℕ) : ℝ) ≤
          ((A.natAbs * B.natAbs : ℕ) : ℝ) * (x.natAbs : ℝ) * (y.natAbs : ℝ) * (c.natAbs : ℝ) := by
        exact_mod_cast hrad_le
      dsimp only [C₀]; linarith
    have hxy : (x.natAbs : ℝ) * (y.natAbs : ℝ) ≤ (H : ℝ) ^ θ := by
      have hm := mul_le_mul hx_rpow hy_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hH_pos.le _)
      rwa [← Real.rpow_add hH_pos] at hm
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by linarith : 0 ≤ C₀))
      (Nat.cast_nonneg c.natAbs)
    exact h1.trans hmul
  have habc := hK a b c ha0 hb0 hc0 hcop_ab hadd
  have hineq : (H : ℝ) ≤ K * (C₀ * (H : ℝ) ^ θ * (c.natAbs : ℝ)) ^ (1 + δ) := by
    let radN : ℕ := radical (a.natAbs * b.natAbs * c.natAbs)
    have hH_leR : (H : ℝ) ≤ ((max a.natAbs (max b.natAbs c.natAbs) : ℕ) : ℝ) := by exact_mod_cast hH_le_max
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg radN) hrad_R (by linarith : 0 ≤ 1 + δ)
    exact hH_leR.trans (habc.trans (mul_le_mul_of_nonneg_left hpow (by linarith)))
  have hgap := gap_from_abc_bound hH1 hD1 hK1 hC₀_ge1 hδ_pos hε hδ_eps hineq
  have hθ_eq : 1 - θ - ε = 1 - (1 : ℝ) / (m : ℝ) - (1 : ℝ) / (n : ℝ) - ε := by dsimp only [θ]; ring
  rw [hθ_eq] at hgap
  exact hgap

/-- **Unconditional Proof of Uniform Pillai Perfect-Power Gap Lower Bound** (`1/6 - ε` uniformly). -/
theorem unconditional_uniform_pillai_gap : UniformPillaiGapStatement := by
  intro ε hε
  obtain ⟨C, hC_pos, hC⟩ := unconditional_uniform_power_gap 1 1 one_ne_zero one_ne_zero hε
  refine ⟨C, hC_pos, fun x y m n hx0 hy0 hm2 hn2 hmn hcop hne => ?_⟩
  have h1 := hC x y m n hx0 hy0 hm2 hn2 (by simpa using hcop) (by simpa using hne)
  simp only [one_mul] at h1
  let H : ℕ := max (x ^ m).natAbs (y ^ n).natAbs
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    have : 1 ≤ (x ^ m).natAbs := Int.natAbs_pos.mpr (pow_ne_zero m hx0)
    exact_mod_cast this.trans (le_max_left _ _)
  have hexp_le : (1 : ℝ) / 6 - ε ≤ 1 - (1 : ℝ) / (m : ℝ) - (1 : ℝ) / (n : ℝ) - ε := by
    have hcase : (3 ≤ m ∧ 2 ≤ n) ∨ (2 ≤ m ∧ 3 ≤ n) := by
      by_cases hm3 : 3 ≤ m
      · exact Or.inl ⟨hm3, hn2⟩
      · have hm_eq : m = 2 := by omega
        subst hm_eq; exact Or.inr ⟨le_rfl, by omega⟩
    rcases hcase with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · have hinv1 : (1 : ℝ) / (m : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h1')
      have hinv2 : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h2')
      linarith
    · have hinv1 : (1 : ℝ) / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h1')
      have hinv2 : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h2')
      linarith
  have hmon := Real.rpow_le_rpow_of_exponent_le hH1 hexp_le
  exact (mul_le_mul_of_nonneg_left hmon hC_pos.le).trans h1

/-- **Unconditional Proof of Uniform `(k₁, k₂)`-Full Coprime Gap Lower Bound**. -/
theorem unconditional_uniform_kFull_gap : UniformKFullGapStatement := by
  intro ε hε
  let δ : ℝ := ε
  have hδ_pos : 0 < δ := hε
  have hδ_eps : 1 - ε ≤ 1 / (1 + δ) := by
    dsimp only [δ]
    have hden : 0 < 1 + ε := by linarith
    rw [le_div_iff₀ hden]; nlinarith
  obtain ⟨K, hK1, hK⟩ := abc_int_of_abc hδ_pos
  let C : ℝ := (K * (1 : ℝ) ^ (1 + δ))⁻¹
  have hC_pos : 0 < C := inv_pos.mpr (by rw [Real.one_rpow, mul_one]; linarith)
  refine ⟨C, hC_pos, fun a b k₁ k₂ hk1 hk2 ha_kf hb_kf hcop hne => ?_⟩
  let c : ℤ := a - b
  have hc0 : c ≠ 0 := sub_ne_zero.mpr hne
  have hcop_neg : IsCoprime a (-b) := hcop.neg_right
  have hadd : a + (-b) = c := by dsimp only [c]; ring
  let H : ℕ := max a.natAbs b.natAbs
  have hH1 : 1 ≤ H := le_trans (Int.natAbs_pos.mpr ha_kf.1) (le_max_left _ _)
  have hD1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
  have hH_le_max : H ≤ max a.natAbs (max (-b).natAbs c.natAbs) := by
    rw [Int.natAbs_neg]; exact max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have ha_rad : (intRad a : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / (k₁ : ℝ)) :=
    rpow_le_of_pow_le hk1 ((intRad_pow_le_of_kFull ha_kf).trans (le_max_left _ _))
  have hb_rad : (intRad b : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / (k₂ : ℝ)) :=
    rpow_le_of_pow_le hk2 ((intRad_pow_le_of_kFull hb_kf).trans (le_max_right _ _))
  have hrad_le : radical (a.natAbs * (-b).natAbs * c.natAbs) ≤ intRad a * intRad b * c.natAbs := by
    rw [Int.natAbs_neg]
    exact radical_mul_le_of_intRad ha_kf.1 hb_kf.1 hc0
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let θ : ℝ := (1 : ℝ) / (k₁ : ℝ) + (1 : ℝ) / (k₂ : ℝ)
  have hrad_R : ((radical (a.natAbs * (-b).natAbs * c.natAbs) : ℕ) : ℝ) ≤
      1 * (H : ℝ) ^ θ * (c.natAbs : ℝ) := by
    have h1 : ((radical (a.natAbs * (-b).natAbs * c.natAbs) : ℕ) : ℝ) ≤
        ((intRad a : ℝ) * (intRad b : ℝ)) * (c.natAbs : ℝ) := by
      have hcast : ((radical (a.natAbs * (-b).natAbs * c.natAbs) : ℕ) : ℝ) ≤
          (intRad a : ℝ) * (intRad b : ℝ) * (c.natAbs : ℝ) := by exact_mod_cast hrad_le
      linarith
    have hab_r : (intRad a : ℝ) * (intRad b : ℝ) ≤ (H : ℝ) ^ θ := by
      have hm := mul_le_mul ha_rad hb_rad (Nat.cast_nonneg _) (Real.rpow_nonneg hH_pos.le _)
      rwa [← Real.rpow_add hH_pos] at hm
    rw [one_mul]
    exact h1.trans (mul_le_mul_of_nonneg_right hab_r (Nat.cast_nonneg _))
  have habc := hK a (-b) c ha_kf.1 (neg_ne_zero.mpr hb_kf.1) hc0 hcop_neg hadd
  have hineq : (H : ℝ) ≤ K * (1 * (H : ℝ) ^ θ * (c.natAbs : ℝ)) ^ (1 + δ) := by
    let radN : ℕ := radical (a.natAbs * (-b).natAbs * c.natAbs)
    have hH_leR : (H : ℝ) ≤ ((max a.natAbs (max (-b).natAbs c.natAbs) : ℕ) : ℝ) := by exact_mod_cast hH_le_max
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg radN) hrad_R (by linarith : 0 ≤ 1 + δ)
    exact hH_leR.trans (habc.trans (mul_le_mul_of_nonneg_left hpow (by linarith)))
  have hgap := gap_from_abc_bound hH1 hD1 hK1 le_rfl hδ_pos hε hδ_eps hineq
  have hθ_eq : 1 - θ - ε = 1 - (1 : ℝ) / (k₁ : ℝ) - (1 : ℝ) / (k₂ : ℝ) - ε := by dsimp only [θ]; ring
  rw [hθ_eq] at hgap
  exact hgap

/-! ### 3. Main Theorems 4–5: Sharp `n^{1/2 - ε}` Step Lower Bound & Fixed-Step Finiteness for Powerful 3-APs -/

private lemma radical_3ap_le {a b c n d : ℕ}
    (hn : 0 < n) (hd : 0 < d)
    (hdvd : a * b * c ∣ (n * (n + 2 * d)) * d ^ 2 * (n + d) ^ 2) :
    radical (a * b * c) ≤ d * intRad (n : ℤ) * intRad ((n + d : ℕ) : ℤ) * intRad ((n + 2 * d : ℕ) : ℤ) := by
  let r0 : ℕ := intRad (n : ℤ)
  let r1 : ℕ := intRad ((n + d : ℕ) : ℤ)
  let r2 : ℕ := intRad ((n + 2 * d : ℕ) : ℤ)
  let M : ℕ := d * r0 * r1 * r2
  have hM_pos : 0 < M :=
    mul_pos (mul_pos (mul_pos hd (intRad_pos _)) (intRad_pos _)) (intRad_pos _)
  let e : ℕ := n + (n + d) + (n + 2 * d) + 2
  have he_ne : e ≠ 0 := by omega
  have h0 : n ∣ r0 ^ e := by
    have := natAbs_dvd_intRad_pow (Int.natCast_ne_zero.mpr hn.ne')
    simp only [Int.natAbs_natCast] at this
    exact this.trans (pow_dvd_pow r0 (by omega))
  have h1 : (n + d) ^ 2 ∣ r1 ^ e := by
    have := natAbs_dvd_intRad_pow (Int.natCast_ne_zero.mpr (by omega : n + d ≠ 0))
    simp only [Int.natAbs_natCast] at this
    exact (pow_dvd_pow_of_dvd this 2).trans (by rw [← pow_mul]; exact pow_dvd_pow r1 (by omega))
  have h2 : n + 2 * d ∣ r2 ^ e := by
    have := natAbs_dvd_intRad_pow (Int.natCast_ne_zero.mpr (by omega : n + 2 * d ≠ 0))
    simp only [Int.natAbs_natCast] at this
    exact this.trans (pow_dvd_pow r2 (by omega))
  have hd2 : d ^ 2 ∣ d ^ e := pow_dvd_pow d (by omega)
  have hpow : (n * (n + 2 * d)) * d ^ 2 * (n + d) ^ 2 ∣ M ^ e := by
    have hmul := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hd2 h0) h1) h2
    rw [← mul_pow, ← mul_pow, ← mul_pow] at hmul
    rwa [show d ^ 2 * n * (n + d) ^ 2 * (n + 2 * d) = (n * (n + 2 * d)) * d ^ 2 * (n + d) ^ 2 by ring] at hmul
  have hr := radical_dvd_radical (hdvd.trans hpow) (pow_ne_zero e hM_pos.ne')
  rw [radical_pow _ he_ne] at hr
  exact Nat.le_of_dvd hM_pos (hr.trans radical_dvd_self)

/-- **Unconditional Proof of Sharp `n^{1/2 - ε}` Common-Difference Lower Bound for Primitive
Powerful 3-Term Arithmetic Progressions**. -/
theorem unconditional_primitive_powerful_3ap_step : PrimitivePowerful3APStepStatement := by
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨K0, hK0⟩ := Theorems.abc hδ_pos
  let K : ℝ := max K0 1
  have hK1 : 1 ≤ K := le_max_right K0 1
  have hK0_le : K0 ≤ K := le_max_left K0 1
  let C_raw : ℝ := (K * ((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ (1 + δ))⁻¹
  let C : ℝ := min 1 C_raw
  have hC_pos : 0 < C := lt_min one_pos (inv_pos.mpr (mul_pos (by linarith) (by positivity)))
  refine ⟨C, hC_pos, fun n d hn1 hd1 hcop h0 h1 h2 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  by_cases hdn : n ≤ d
  · have h1' : (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (n : ℝ) := by
      have : (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      rwa [Real.rpow_one] at this
    have hC1 : C ≤ 1 := min_le_left _ _
    have hdnR : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdn
    calc C * (n : ℝ) ^ ((1 : ℝ) / 2 - ε)
        ≤ 1 * (n : ℝ) := mul_le_mul hC1 h1' (Real.rpow_nonneg hn_pos.le _) zero_le_one
      _ ≤ (d : ℝ) := by linarith
  · push Not at hdn
    let a : ℕ := n * (n + 2 * d)
    let b : ℕ := d ^ 2
    let c : ℕ := (n + d) ^ 2
    have ha_pos : 0 < a := mul_pos (by omega) (by omega)
    have hb_pos : 0 < b := pow_pos (by omega) 2
    have hadd : a + b = c := by dsimp only [a, b, c]; ring
    have hcop_ab : a.Coprime b := by
      have hcop2 : (n + 2 * d).Coprime d := by
        rw [Nat.coprime_add_mul_right_left]; exact hcop
      exact (hcop.mul_left hcop2).pow_right 2
    have habc := hK0 a b c ha_pos hb_pos hcop_ab hadd
    have hrad_le := radical_3ap_le (by omega : 0 < n) (by omega : 0 < d) (dvd_refl _)
    have hr0_le : (intRad (n : ℤ) : ℝ) ≤ (3 * (n : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hsq : (intRad (n : ℤ)) ^ 2 ≤ 3 * n := by
        have := intRad_pow_le_of_kFull h0
        simp only [Int.natAbs_natCast] at this
        omega
      have := rpow_le_of_pow_le (p := 2) (by omega) hsq
      push_cast at this; simpa using this
    have hr1_le : (intRad ((n + d : ℕ) : ℤ) : ℝ) ≤ (3 * (n : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hsq : (intRad ((n + d : ℕ) : ℤ)) ^ 2 ≤ 3 * n := by
        have := intRad_pow_le_of_kFull h1
        simp only [Int.natAbs_natCast] at this
        omega
      have := rpow_le_of_pow_le (p := 2) (by omega) hsq
      push_cast at this; simpa using this
    have hr2_le : (intRad ((n + 2 * d : ℕ) : ℤ) : ℝ) ≤ (3 * (n : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hsq : (intRad ((n + 2 * d : ℕ) : ℤ)) ^ 2 ≤ 3 * n := by
        have := intRad_pow_le_of_kFull h2
        simp only [Int.natAbs_natCast] at this
        omega
      have := rpow_le_of_pow_le (p := 2) (by omega) hsq
      push_cast at this; simpa using this
    have hrad_R : ((radical (a * b * c) : ℕ) : ℝ) ≤ (d : ℝ) * (3 * (n : ℝ)) ^ ((3 : ℝ) / 2) := by
      have h1' : ((radical (a * b * c) : ℕ) : ℝ) ≤
          (d : ℝ) * (intRad (n : ℤ) : ℝ) * (intRad ((n + d : ℕ) : ℤ) : ℝ) *
            (intRad ((n + 2 * d : ℕ) : ℤ) : ℝ) := by exact_mod_cast hrad_le
      have hprod3 : (intRad (n : ℤ) : ℝ) * (intRad ((n + d : ℕ) : ℤ) : ℝ) *
          (intRad ((n + 2 * d : ℕ) : ℤ) : ℝ) ≤ (3 * (n : ℝ)) ^ ((3 : ℝ) / 2) := by
        have hm1 := mul_le_mul hr0_le hr1_le (Nat.cast_nonneg _) (by positivity)
        have hm2 := mul_le_mul hm1 hr2_le (Nat.cast_nonneg _) (by positivity)
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)] at hm2
        norm_num at hm2; exact hm2
      have hmul := mul_le_mul_of_nonneg_left hprod3 hd_pos.le
      linarith
    have hn2_le : (n : ℝ) ^ (2 : ℕ) ≤ K * ((d : ℝ) * (3 * (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ (1 + δ) := by
      have hn2_c : (n : ℝ) ^ (2 : ℕ) ≤ (c : ℝ) := by
        have : n ^ 2 ≤ (n + d) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        exact_mod_cast this
      let radN : ℕ := radical (a * b * c)
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg radN) hrad_R (by linarith : 0 ≤ 1 + δ)
      have hK_step : K0 * (radN : ℝ) ^ (1 + δ) ≤
          K * ((d : ℝ) * (3 * (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ (1 + δ) := by
        have h1' := mul_le_mul_of_nonneg_right hK0_le (Real.rpow_nonneg (Nat.cast_nonneg radN) (1 + δ))
        have h2' := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ K by linarith)
        exact h1'.trans h2'
      exact hn2_c.trans (habc.trans hK_step)
    have hlog := Real.log_le_log (pow_pos hn_pos 2) hn2_le
    rw [Real.log_pow, Real.log_mul (by linarith) (by positivity),
      Real.log_rpow (by positivity), Real.log_mul hd_pos.ne' (by positivity),
      Real.log_rpow (by positivity), Real.log_mul (by norm_num) hn_pos.ne'] at hlog
    push_cast at hlog
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hdiv := div_le_div_of_nonneg_right hlog h1δ_pos.le
    have hEqR : (Real.log K + (1 + δ) * (Real.log (d : ℝ) + (3 / 2 : ℝ) * (Real.log 3 + Real.log (n : ℝ)))) / (1 + δ) =
        Real.log K / (1 + δ) + Real.log (d : ℝ) + (3 / 2 : ℝ) * Real.log 3 + (3 / 2 : ℝ) * Real.log (n : ℝ) := by
      field_simp [h1δ_pos.ne']; ring
    rw [hEqR] at hdiv
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK1
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h2_div : (2 - ε) * Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) / (1 + δ) := by
      have hcoef : 2 - ε ≤ 2 / (1 + δ) := by
        rw [le_div_iff₀ h1δ_pos]
        dsimp only [δ]
        nlinarith [sq_nonneg ε]
      have hm := mul_le_mul_of_nonneg_right hcoef hlogn_nn
      have hEq : 2 / (1 + δ) * Real.log (n : ℝ) = 2 * Real.log (n : ℝ) / (1 + δ) := by ring
      linarith
    have hK_div : Real.log K / (1 + δ) ≤ Real.log K := div_le_self hlogK_nn (by linarith)
    have h3_mul : (3 / 2 : ℝ) * Real.log 3 ≤ (1 + δ) * ((3 / 2 : ℝ) * Real.log 3) := by nlinarith
    have hlog_Craw : Real.log C_raw = -(Real.log K + (1 + δ) * ((3 / 2 : ℝ) * Real.log 3)) := by
      dsimp only [C_raw]
      rw [Real.log_inv, Real.log_mul (by linarith) (by positivity),
        Real.log_rpow (by positivity), Real.log_rpow (by norm_num)]
    have hlog_goal : Real.log C_raw + ((1 : ℝ) / 2 - ε) * Real.log (n : ℝ) ≤ Real.log (d : ℝ) := by
      rw [hlog_Craw]; linarith
    have hCraw_pos : 0 < C_raw := inv_pos.mpr (mul_pos (by linarith) (by positivity))
    have hbound : C_raw * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (d : ℝ) := by
      rw [← Real.exp_log (mul_pos hCraw_pos (Real.rpow_pos_of_pos hn_pos _)), ← Real.exp_log hd_pos,
        Real.log_mul hCraw_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos]
      exact Real.exp_le_exp.mpr hlog_goal
    exact (mul_le_mul_of_nonneg_right (min_le_right 1 C_raw) (Real.rpow_nonneg hn_pos.le _)).trans hbound

/-- **Unconditional Proof of Erdős–Mollin–Walsh Fixed-Step Finiteness of Powerful 3-Term
Arithmetic Progressions** (all `n`, no coprimality condition). -/
theorem unconditional_fixed_step_powerful_3ap_finite : FixedStepPowerful3APFiniteStatement := by
  intro d hd1
  obtain ⟨K0, hK0⟩ := Theorems.abc (ε := (1 / 6 : ℝ)) (by norm_num)
  let K : ℝ := max K0 1
  have hK1 : 1 ≤ K := le_max_right K0 1
  have hK0_le : K0 ≤ K := le_max_left K0 1
  let C_const : ℝ := (d : ℝ) ^ (2 : ℕ) * K * ((d : ℝ) * (3 : ℝ) ^ ((3 : ℝ) / 2)) ^ ((7 : ℝ) / 6)
  have hC_ge1 : 1 ≤ C_const := by
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) := by nlinarith
    have h1K : (1 : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) * K := by nlinarith
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ ((d : ℝ) * (3 : ℝ) ^ ((3 : ℝ) / 2)) ^ ((7 : ℝ) / 6) :=
      Real.one_le_rpow (by nlinarith) (by norm_num)
    dsimp only [C_const]; nlinarith
  let N₀ : ℕ := max d (⌈C_const ^ (4 : ℕ)⌉₊ + 1)
  refine Set.Finite.subset (Finset.finite_toSet (Finset.Iic N₀)) ?_
  intro n ⟨h0, h1, h2⟩
  rw [Finset.mem_coe, Finset.mem_Iic]
  by_cases hnd : n ≤ d
  · omega
  push Not at hnd
  have hn1 : 1 ≤ n := by omega
  have hnat_eq : n * (n + 2 * d) + d ^ 2 = (n + d) ^ 2 := by ring
  let g : ℕ := Nat.gcd (n * (n + 2 * d)) (d ^ 2)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (pow_pos (by omega) 2)
  have hg_le : g ≤ d ^ 2 := Nat.le_of_dvd (pow_pos (by omega) 2) (Nat.gcd_dvd_right _ _)
  have hg_c : g ∣ (n + d) ^ 2 := by rw [← hnat_eq]; exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  let a : ℕ := n * (n + 2 * d) / g
  let b : ℕ := d ^ 2 / g
  let c : ℕ := (n + d) ^ 2 / g
  have ha_mul : g * a = n * (n + 2 * d) := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb_mul : g * b = d ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc_mul : g * c = (n + d) ^ 2 := Nat.mul_div_cancel' hg_c
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | hpos
    · rw [h, mul_zero] at ha_mul; have : 0 < n * (n + 2 * d) := by positivity
      omega
    · exact hpos
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | hpos
    · rw [h, mul_zero] at hb_mul; have : 0 < d ^ 2 := by positivity
      omega
    · exact hpos
  have hadd : a + b = c :=
    Nat.eq_of_mul_eq_mul_left hg_pos (by rw [mul_add, ha_mul, hb_mul, hc_mul, hnat_eq])
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
  have habc := hK0 a b c ha_pos hb_pos hcop hadd
  have habc_dvd : a * b * c ∣ (n * (n + 2 * d)) * d ^ 2 * (n + d) ^ 2 :=
    mul_dvd_mul (mul_dvd_mul ⟨g, by linarith⟩ ⟨g, by linarith⟩) ⟨g, by linarith⟩
  have hrad_le := radical_3ap_le (by omega : 0 < n) (by omega : 0 < d) habc_dvd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr0_le : (intRad (n : ℤ) : ℝ) ≤ (3 * (n : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hsq : (intRad (n : ℤ)) ^ 2 ≤ 3 * n := by
      have := intRad_pow_le_of_kFull h0; simp only [Int.natAbs_natCast] at this; omega
    have := rpow_le_of_pow_le (p := 2) (by omega) hsq; push_cast at this; simpa using this
  have hr1_le : (intRad ((n + d : ℕ) : ℤ) : ℝ) ≤ (3 * (n : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hsq : (intRad ((n + d : ℕ) : ℤ)) ^ 2 ≤ 3 * n := by
      have := intRad_pow_le_of_kFull h1; simp only [Int.natAbs_natCast] at this; omega
    have := rpow_le_of_pow_le (p := 2) (by omega) hsq; push_cast at this; simpa using this
  have hr2_le : (intRad ((n + 2 * d : ℕ) : ℤ) : ℝ) ≤ (3 * (n : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hsq : (intRad ((n + 2 * d : ℕ) : ℤ)) ^ 2 ≤ 3 * n := by
      have := intRad_pow_le_of_kFull h2; simp only [Int.natAbs_natCast] at this; omega
    have := rpow_le_of_pow_le (p := 2) (by omega) hsq; push_cast at this; simpa using this
  have hrad_R : ((radical (a * b * c) : ℕ) : ℝ) ≤ (d : ℝ) * (3 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1' : ((radical (a * b * c) : ℕ) : ℝ) ≤
        (d : ℝ) * (intRad (n : ℤ) : ℝ) * (intRad ((n + d : ℕ) : ℤ) : ℝ) *
          (intRad ((n + 2 * d : ℕ) : ℤ) : ℝ) := by exact_mod_cast hrad_le
    have hprod3 : (intRad (n : ℤ) : ℝ) * (intRad ((n + d : ℕ) : ℤ) : ℝ) *
        (intRad ((n + 2 * d : ℕ) : ℤ) : ℝ) ≤ (3 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have hm1 := mul_le_mul hr0_le hr1_le (Nat.cast_nonneg _) (by positivity)
      have hm2 := mul_le_mul hm1 hr2_le (Nat.cast_nonneg _) (by positivity)
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)] at hm2
      rw [show (1 : ℝ) / 2 + 1 / 2 + 1 / 2 = 3 / 2 by norm_num] at hm2
      rwa [Real.mul_rpow (by norm_num) hn_pos.le] at hm2
    have hmul := mul_le_mul_of_nonneg_left hprod3 hd_pos.le
    linarith
  have hn2_le : (n : ℝ) ^ (2 : ℝ) ≤ C_const * (n : ℝ) ^ ((7 : ℝ) / 4) := by
    have hn2_gc : (n : ℝ) ^ (2 : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) * (c : ℝ) := by
      have h1' : n ^ 2 ≤ d ^ 2 * c := by
        calc n ^ 2 ≤ (n + d) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = g * c := hc_mul.symm
          _ ≤ d ^ 2 * c := Nat.mul_le_mul_right c hg_le
      have h1R : (n : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) ^ (2 : ℕ) * (c : ℝ) := by exact_mod_cast h1'
      rwa [← Real.rpow_natCast (n : ℝ) 2] at h1R
    let radN : ℕ := radical (a * b * c)
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg radN) hrad_R (by norm_num : (0 : ℝ) ≤ 1 + 1 / 6)
    have hEq : ((d : ℝ) * (3 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) + 1 / 6) =
        ((d : ℝ) * (3 : ℝ) ^ ((3 : ℝ) / 2)) ^ ((7 : ℝ) / 6) * (n : ℝ) ^ ((7 : ℝ) / 4) := by
      rw [show (1 : ℝ) + 1 / 6 = 7 / 6 by norm_num,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le]
      norm_num
    rw [hEq] at hpow
    have hK_step : (c : ℝ) ≤ K * (((d : ℝ) * (3 : ℝ) ^ ((3 : ℝ) / 2)) ^ ((7 : ℝ) / 6) *
        (n : ℝ) ^ ((7 : ℝ) / 4)) := by
      have h1' := mul_le_mul_of_nonneg_right hK0_le (Real.rpow_nonneg (Nat.cast_nonneg radN) ((1 : ℝ) + 1 / 6))
      have h2' := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ K by linarith)
      exact habc.trans (h1'.trans h2')
    have hmul := mul_le_mul_of_nonneg_left hK_step (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ (2 : ℕ))
    calc (n : ℝ) ^ (2 : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) * (c : ℝ) := hn2_gc
      _ ≤ (d : ℝ) ^ (2 : ℕ) * (K * (((d : ℝ) * (3 : ℝ) ^ ((3 : ℝ) / 2)) ^ ((7 : ℝ) / 6) *
            (n : ℝ) ^ ((7 : ℝ) / 4))) := hmul
      _ = C_const * (n : ℝ) ^ ((7 : ℝ) / 4) := by dsimp only [C_const]; ring
  have hn_rpow : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ C_const := by
    have hsplit : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((7 : ℝ) / 4) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hsplit] at hn2_le
    exact le_of_mul_le_mul_right hn2_le (Real.rpow_pos_of_pos hn_pos _)
  have hn_le_C4 : (n : ℝ) ≤ C_const ^ (4 : ℕ) := by
    have h4 := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hn_rpow 4
    have hEq : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hn_pos.le]
      norm_num
    rwa [hEq] at h4
  have hn_ceil : n ≤ ⌈C_const ^ (4 : ℕ)⌉₊ := by exact_mod_cast hn_le_C4.trans (Nat.le_ceil _)
  omega

end M08
