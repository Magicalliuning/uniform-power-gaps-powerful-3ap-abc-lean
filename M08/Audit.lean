import M08.PowerGapsAndAPs

/-!
# Kernel Axiom Audit for `M08` (Uniform Power-Gap Lower Bounds & Powerful 3-Term Arithmetic Progressions)

Verifies that all five main unconditional theorems depend strictly on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, zero
`native_decide`, and zero custom axioms.
-/

/--
info: 'M08.unconditional_uniform_power_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms M08.unconditional_uniform_power_gap

/--
info: 'M08.unconditional_uniform_pillai_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms M08.unconditional_uniform_pillai_gap

/--
info: 'M08.unconditional_uniform_kFull_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms M08.unconditional_uniform_kFull_gap

/--
info: 'M08.unconditional_primitive_powerful_3ap_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms M08.unconditional_primitive_powerful_3ap_step

/--
info: 'M08.unconditional_fixed_step_powerful_3ap_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms M08.unconditional_fixed_step_powerful_3ap_finite

#check (M08.unconditional_uniform_power_gap : M08.UniformPowerGapStatement)
#check (M08.unconditional_uniform_pillai_gap : M08.UniformPillaiGapStatement)
#check (M08.unconditional_uniform_kFull_gap : M08.UniformKFullGapStatement)
#check (M08.unconditional_primitive_powerful_3ap_step : M08.PrimitivePowerful3APStepStatement)
#check (M08.unconditional_fixed_step_powerful_3ap_finite : M08.FixedStepPowerful3APFiniteStatement)
