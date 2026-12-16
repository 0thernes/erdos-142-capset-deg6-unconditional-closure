/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

PalomarSolution.lean — Machine-checked proofs of all 6 PalomarChallenge targets.
-/

import PalomarChallenge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarSolution

open PalomarChallenge
open Lasserre3CapSetClosure

theorem solve_Target_E35_B1_ShearFourier_AllN : Target_E35_B1_ShearFourier_AllN :=
  fun n hn => link1_muCap3_shearFourier_feasible_all_n_ge_4 n hn

theorem solve_Target_E35_SinglePredicate_Sandwich : Target_E35_SinglePredicate_Sandwich :=
  fun n hn =>
    let h := degree6_capset_single_predicate_sandwich_all_n_ge_4 n hn
    ⟨h.1, h.2.1⟩

theorem solve_Target_E35_B2_Relaxation_Soundness : Target_E35_B2_Relaxation_Soundness :=
  fun n A hA => capset_indicator_feasible_L3PlusF3 n A hA

theorem solve_Target_E35_B3_Unconditional_Exp_Gap : Target_E35_B3_Unconditional_Exp_Gap :=
  fun n A hA => lasserre3_capset_unconditional_exp_gap_all_n n A hA

theorem solve_Target_E35_B3_Unconditional_Crossover_16_17_19 : Target_E35_B3_Unconditional_Crossover_16_17_19 :=
  fun n hn A hA => lasserre3_capset_unconditional_separation_exact n hn A hA

theorem solve_Target_E35_B4_Pellegrino_F33_Eq_9 : Target_E35_B4_Pellegrino_F33_Eq_9 :=
  pellegrino_alpha3_f3_3_eq_nine

end PalomarSolution
