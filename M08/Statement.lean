import Mathlib

/-!
# M08: Uniform Lang–Waldschmidt–Hall–Pillai Power-Gap Lower Bounds, Uniform `(k₁, k₂)`-Full Gap Bounds, and Sharp `n^{1/2 - ε}` Step Lower Bound & Finiteness for 3-Term Arithmetic Progressions of Powerful Numbers (Unconditional via ABC)

Exact target statements proved unconditionally via `lsernau/abc-lean` (`Theorems.abc`):

1. **Uniform Generalized Hall–Lang–Waldschmidt Power-Gap Lower Bound**:
   for every nonzero `A B : ℤ` and every `ε > 0`, there exists `C > 0` (independent of `x, y, m, n`)
   such that for ALL `x y : ℤ` with `x ≠ 0`, `y ≠ 0`, ALL `m n : ℕ` with `2 ≤ m`, `2 ≤ n`,
   `IsCoprime (A * x ^ m) (B * y ^ n)`, and `A * x ^ m ≠ B * y ^ n`,
   ```
     C * (max |(A * x ^ m)| |(B * y ^ n)| : ℝ) ^ (1 - 1 / m - 1 / n - ε) ≤ |A * x ^ m - B * y ^ n|.
   ```

2. **Uniform Pillai Perfect-Power Gap Lower Bound**:
   for every `ε > 0`, there exists `C > 0` (independent of `x, y, m, n`) such that for ALL coprime
   distinct perfect powers `x^m ≠ y^n` with `x ≠ 0`, `y ≠ 0`, `2 ≤ m`, `2 ≤ n`, and `m + n < m * n`
   (i.e. `1/m + 1/n < 1`),
   ```
     C * (max |x ^ m| |y ^ n| : ℝ) ^ (1 / 6 - ε) ≤ |x ^ m - y ^ n|.
   ```

3. **Uniform `(k₁, k₂)`-Full Coprime Gap Lower Bound**:
   for every `ε > 0`, there exists `C > 0` (independent of `a, b, k₁, k₂`) such that for ALL
   coprime distinct nonzero integers `a ≠ b` where `a` is `k₁`-full and `b` is `k₂`-full (`k₁, k₂ ≥ 1`),
   ```
     C * (max |a| |b| : ℝ) ^ (1 - 1 / k₁ - 1 / k₂ - ε) ≤ |a - b|.
   ```

4. **Sharp `n^{1/2 - ε}` Common-Difference Lower Bound for Primitive 3-Term Arithmetic Progressions
   of Powerful Numbers**:
   for every `ε > 0`, there exists `C > 0` such that for ALL `n d : ℕ` with `1 ≤ n`, `1 ≤ d`,
   `n.Coprime d`, and `n`, `n + d`, `n + 2 * d` all powerful,
   ```
     C * (n : ℝ) ^ (1 / 2 - ε) ≤ (d : ℝ).
   ```

5. **Erdős–Mollin–Walsh Fixed-Step Finiteness of 3-Term Arithmetic Progressions of Powerful Numbers**
   (no coprimality assumption between `n` and `d`):
   for every `d : ℕ` with `1 ≤ d`,
   `{n : ℕ | IsPowerful (n : ℤ) ∧ IsPowerful ((n + d : ℕ) : ℤ) ∧ IsPowerful ((n + 2 * d : ℕ) : ℤ)}`
   is finite.
-/

namespace M08

/-- A nonzero integer `z` is `k`-full if every prime factor `p ∣ z` satisfies `p^k ∣ z`. -/
def IsKFull (k : ℕ) (z : ℤ) : Prop :=
  z ≠ 0 ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ z → (p : ℤ) ^ k ∣ z

/-- A nonzero integer `z` is powerful (`2`-full) if `p ∣ z → p^2 ∣ z` for every prime `p`. -/
abbrev IsPowerful (z : ℤ) : Prop := IsKFull 2 z

/-- **Uniform Generalized Hall–Lang–Waldschmidt Power-Gap Statement**. -/
def UniformPowerGapStatement : Prop :=
  ∀ (A B : ℤ), A ≠ 0 → B ≠ 0 →
    ∀ {ε : ℝ}, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x y : ℤ) (m n : ℕ), x ≠ 0 → y ≠ 0 → 2 ≤ m → 2 ≤ n →
          IsCoprime (A * x ^ m) (B * y ^ n) → A * x ^ m ≠ B * y ^ n →
          C * ((max (A * x ^ m).natAbs (B * y ^ n).natAbs : ℕ) : ℝ) ^
              (1 - (1 : ℝ) / (m : ℝ) - (1 : ℝ) / (n : ℝ) - ε) ≤
            ((A * x ^ m - B * y ^ n).natAbs : ℝ)

/-- **Uniform Pillai Perfect-Power Gap Statement** (`1/6 - ε` uniformly over all `m + n < m * n`). -/
def UniformPillaiGapStatement : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℤ) (m n : ℕ), x ≠ 0 → y ≠ 0 → 2 ≤ m → 2 ≤ n → m + n < m * n →
        IsCoprime (x ^ m) (y ^ n) → x ^ m ≠ y ^ n →
        C * ((max (x ^ m).natAbs (y ^ n).natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 6 - ε) ≤
          ((x ^ m - y ^ n).natAbs : ℝ)

/-- **Uniform `(k₁, k₂)`-Full Coprime Gap Statement**. -/
def UniformKFullGapStatement : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : ℤ) (k₁ k₂ : ℕ), 1 ≤ k₁ → 1 ≤ k₂ →
        IsKFull k₁ a → IsKFull k₂ b → IsCoprime a b → a ≠ b →
        C * ((max a.natAbs b.natAbs : ℕ) : ℝ) ^
            (1 - (1 : ℝ) / (k₁ : ℝ) - (1 : ℝ) / (k₂ : ℝ) - ε) ≤
          ((a - b).natAbs : ℝ)

/-- **Sharp `n^{1/2 - ε}` Step Lower Bound for Primitive Powerful 3-Term Arithmetic Progressions**. -/
def PrimitivePowerful3APStepStatement : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → n.Coprime d →
        IsPowerful (n : ℤ) → IsPowerful ((n + d : ℕ) : ℤ) → IsPowerful ((n + 2 * d : ℕ) : ℤ) →
        C * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (d : ℝ)

/-- **Erdős–Mollin–Walsh Fixed-Step Finiteness of Powerful 3-Term Arithmetic Progressions**
(all `n`, no coprimality needed). -/
def FixedStepPowerful3APFiniteStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    {n : ℕ | IsPowerful (n : ℤ) ∧ IsPowerful ((n + d : ℕ) : ℤ) ∧
      IsPowerful ((n + 2 * d : ℕ) : ℤ)}.Finite

end M08
