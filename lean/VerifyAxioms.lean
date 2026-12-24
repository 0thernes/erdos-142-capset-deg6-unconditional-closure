/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

VerifyAxioms.lean — Machine-checked axiom audit for every headline theorem, Palomar solution,
non-vacuity witness, and adversarial test. Every theorem MUST depend ONLY on standard Lean 4
axioms within `[propext, Classical.choice, Quot.sound]`.
-/

import Lasserre3CapSetClosure
import PalomarSolution
import NonVacuity
import AdversarialTests
import EGPrecision

#print axioms Lasserre3CapSetClosure.link1_muCap3_shearFourier_feasible_all_n_ge_4
#print axioms Lasserre3CapSetClosure.degree6_capset_single_predicate_sandwich_all_n_ge_4
#print axioms Lasserre3CapSetClosure.capset_indicator_feasible_L3PlusF3
#print axioms Lasserre3CapSetClosure.capset_nat_ellenberg_gijswijt_exact
#print axioms Lasserre3CapSetClosure.capset_nat_ellenberg_gijswijt_exp
#print axioms Lasserre3CapSetClosure.capBoundM_eq_trinomLe
#print axioms Lasserre3CapSetClosure.lasserre3_capset_unconditional_exp_gap_all_n
#print axioms Lasserre3CapSetClosure.lasserre3_capset_unconditional_separation_exact
#print axioms Lasserre3CapSetClosure.capset_f3_3_le_nine
#print axioms Lasserre3CapSetClosure.pellegrino_alpha3_f3_3_eq_nine
#print axioms Lasserre3CapSetClosure.capSetF33Witness_valid

#print axioms PalomarSolution.solve_Target_E35_B1_ShearFourier_AllN
#print axioms PalomarSolution.solve_Target_E35_SinglePredicate_Sandwich
#print axioms PalomarSolution.solve_Target_E35_B2_Relaxation_Soundness
#print axioms PalomarSolution.solve_Target_E35_B3_Unconditional_Exp_Gap
#print axioms PalomarSolution.solve_Target_E35_B3_Unconditional_Crossover_16_17_19
#print axioms PalomarSolution.solve_Target_E35_B4_Pellegrino_F33_Eq_9

#print axioms NonVacuity.nonvac_shearFourier_n4
#print axioms NonVacuity.nonvac_shearFourier_n5
#print axioms NonVacuity.nonvac_shearFourier_n10
#print axioms NonVacuity.nonvac_shearFourier_n100
#print axioms NonVacuity.nonvac_capSetF32
#print axioms NonVacuity.nonvac_capSetF33_relaxation
#print axioms NonVacuity.nonvac_trinom_values
#print axioms AdversarialTests.adv_line_rejected
#print axioms AdversarialTests.adv_dup_rejected
#print axioms AdversarialTests.adv_oob_rejected
#print axioms AdversarialTests.adv_no_10cap_in_f3_3
#print axioms AdversarialTests.adv_eg_n18_boundary_sharp
#print axioms AdversarialTests.adv_density_one_third_impossible

#print axioms EGPrecision.eg_rational_upper
#print axioms EGPrecision.eg_decimal_cert
#print axioms EGPrecision.eg_decimal_reject_previous
#print axioms EGPrecision.capset_upper_2755104613024
