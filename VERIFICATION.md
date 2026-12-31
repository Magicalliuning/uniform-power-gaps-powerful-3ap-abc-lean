# Verification Report — `M08` (Uniform Power-Gap Lower Bounds & Powerful 3-Term Arithmetic Progressions)

- **Date**: 2026-12-31 CST
- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Pinned Mathlib rev**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Upstream dependency**: [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) @ commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (MIT-verified at `https://math.mit.edu/~drew/abc-lean/`)
  - Verified upstream theorem used: `Theorems.abc` (`Theorems.Abc`)
- **Compiler flags**: `lean -j2 -M8704 -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3` (default `maxHeartbeats = 200000` everywhere — zero heartbeat overrides)

---

## Per-Module Build Results (3/3 Passed, 0 Errors, 0 Warnings)

| # | Module | Lines | Wall Time (s) | Peak RSS (GiB) | Warnings | Source SHA-256 |
|---|---|---:|---:|---:|---:|---|
| 1 | `M08.Statement` | 100 | 32.39 | 6.57 | 0 | `6990e1369d30cfbf9d1926ba5db206a0485dc54cfb8558752f4da7b075e68cd4` |
| 2 | `M08.PowerGapsAndAPs` | 666 | 141.52 | 7.06 | 0 | `ad99cb020fd2359ca6c0ca3dec07ec489bc0c53d076559c6fd74e4a0ecc46da8` |
| 3 | `M08.Audit` | 45 | 27.10 | 6.91 | 0 | `59c8cb02cee6704f52a08d47b6918385e675379b6bcfdac370cc59b1ced6f0db` |
| **Total** | **3 modules** | **811** | **201.01** | **≤ 7.06** | **0** | **100% local/remote parity** |

---

## Axiom Audit (`M08/Audit.lean`)

`M08/Audit.lean` compiles with exit code `0` and verifies all five `#guard_msgs` assertions and `#check` type signatures:

```text
'M08.unconditional_uniform_power_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'M08.unconditional_uniform_pillai_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'M08.unconditional_uniform_kFull_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'M08.unconditional_primitive_powerful_3ap_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'M08.unconditional_fixed_step_powerful_3ap_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
M08.unconditional_uniform_power_gap : M08.UniformPowerGapStatement
M08.unconditional_uniform_pillai_gap : M08.UniformPillaiGapStatement
M08.unconditional_uniform_kFull_gap : M08.UniformKFullGapStatement
M08.unconditional_primitive_powerful_3ap_step : M08.PrimitivePowerful3APStepStatement
M08.unconditional_fixed_step_powerful_3ap_finite : M08.FixedStepPowerful3APFiniteStatement
```

---

## Forbidden-Token Scan

Regex scan over `M08/*.lean` for `\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxHeartbeats)\b`:
- **0 code occurrences** (only 2 docstring lines in `M08/Audit.lean:7-8`).

---

## Honest Status Distinction

- **Author verification**: Complete (3/3 local modules + upstream `abc-lean` `Theorems.abc` + `#guard_msgs` axiom check on all five main theorems + 100% local/remote SHA-256 parity).
- **GitHub publication**: Standalone repository `Magicalliuning/uniform-power-gaps-powerful-3ap-abc-lean`.
- **Palomar / registry status**: Not yet submitted to or accepted by Palomar.
