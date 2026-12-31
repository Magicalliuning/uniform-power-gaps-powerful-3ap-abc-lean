# Uniform Lang–Waldschmidt–Hall–Pillai Power-Gap Lower Bounds, Uniform `(k₁, k₂)`-Full Gap Bounds, and Sharp `n^{1/2 - ε}` Step Lower Bound & Finiteness for Powerful 3-Term Arithmetic Progressions (Unconditional via ABC)

Unconditional Lean 4 (`v4.36.0`) formalization proving uniform exponential-gap lower bounds over **all** exponents simultaneously — covering the **Uniform Generalized Hall–Lang–Waldschmidt Power-Gap Conjecture**, the **Uniform Pillai $1/6 - \varepsilon$ Perfect-Power Gap Bound**, and the **Uniform $(k_1, k_2)$-Full Gap Bound** — together with the sharp $d \gg_\varepsilon n^{1/2 - \varepsilon}$ common-difference lower bound for primitive 3-term arithmetic progressions of powerful numbers and **Erdős–Mollin–Walsh** fixed-step finiteness for all $d \ge 1$ — discharging the $abc$ hypothesis unconditionally via [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (`Theorems.abc`, MIT-verified at `https://math.mit.edu/~drew/abc-lean/`).

## Main Unconditional Results (`M08/Statement.lean`, proved in `M08/PowerGapsAndAPs.lean`)

1. **`M08.unconditional_uniform_power_gap`** (**Uniform Generalized Hall–Lang–Waldschmidt Power-Gap Lower Bound**):
   For every nonzero $A, B \in \mathbb{Z}$ and every $\varepsilon > 0$, there exists $C > 0$ (**independent of $x, y, m, n$**) such that for all $x, y \ne 0$, all $m, n \ge 2$ with $\gcd(A x^m, B y^n) = 1$ and $A x^m \ne B y^n$,
   $$C \cdot \bigl(\max(|A x^m|, |B y^n|)\bigr)^{1 - \frac{1}{m} - \frac{1}{n} - \varepsilon} \le |A x^m - B y^n|.$$

2. **`M08.unconditional_uniform_pillai_gap`** (**Uniform Pillai Perfect-Power Gap Lower Bound**):
   For every $\varepsilon > 0$, there exists $C > 0$ (independent of $x, y, m, n$) such that for all coprime distinct perfect powers $x^m \ne y^n$ with $m, n \ge 2$ and $\frac{1}{m} + \frac{1}{n} < 1$ ($m + n < m n$),
   $$C \cdot \bigl(\max(|x|^m, |y|^n)\bigr)^{\frac{1}{6} - \varepsilon} \le |x^m - y^n|.$$

3. **`M08.unconditional_uniform_kFull_gap`** (**Uniform $(k_1, k_2)$-Full Coprime Gap Lower Bound**):
   For every $\varepsilon > 0$, there exists $C > 0$ (independent of $a, b, k_1, k_2$) such that for all coprime distinct nonzero integers $a \ne b$ where $a$ is $k_1$-full and $b$ is $k_2$-full ($k_1, k_2 \ge 1$),
   $$C \cdot \bigl(\max(|a|, |b|)\bigr)^{1 - \frac{1}{k_1} - \frac{1}{k_2} - \varepsilon} \le |a - b|.$$

4. **`M08.unconditional_primitive_powerful_3ap_step`** (**Sharp $n^{1/2 - \varepsilon}$ Common-Difference Lower Bound for Primitive Powerful 3-Term APs**):
   For every $\varepsilon > 0$, there exists $C > 0$ such that for all $n, d \ge 1$ with $\gcd(n, d) = 1$ and $n, n + d, n + 2 d$ all powerful,
   $$C \cdot n^{\frac{1}{2} - \varepsilon} \le d.$$

5. **`M08.unconditional_fixed_step_powerful_3ap_finite`** (**Erdős–Mollin–Walsh Fixed-Step Finiteness of Powerful 3-Term APs**, no coprimality assumption):
   For every $d \ge 1$, $\{n \in \mathbb{N} : \mathrm{IsPowerful}(n) \wedge \mathrm{IsPowerful}(n + d) \wedge \mathrm{IsPowerful}(n + 2 d)\}$ is finite.

## Verification & Honest Status

- **Author verification**: Complete — 3/3 local modules (811 lines, 201.01s, peak RSS ≤ 7.06 GiB, 0 errors, 0 warnings, default `maxHeartbeats = 200000`, 0 forbidden tokens in code), all five `#guard_msgs in #print axioms` strictly `[propext, Classical.choice, Quot.sound]`, 100% local/remote SHA-256 parity. See `VERIFICATION.md` and `replay.sh`.
- **GitHub publication**: Standalone public repository `Magicalliuning/uniform-power-gaps-powerful-3ap-abc-lean`.
- **Palomar / registry status**: Palomar manifests (`formalization.yaml`, `palomar-metadata.json`, `comparator.json`) are included; not yet submitted to or accepted by the Palomar registry.
