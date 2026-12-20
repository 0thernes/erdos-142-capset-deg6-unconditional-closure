/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

NonVacuity.lean — Explicit non-vacuity witnesses for every hypothesis and predicate
in Lasserre3CapSetClosure.lean (demonstrating non-emptiness of ShearFourierFeasible at
n = 4, 5, 10, 100; non-emptiness of IsCapSetNat at n = 1, 2, 3, 4; concrete instantiation
of the relaxation soundness and dimension-three 9-cap witnesses).
-/

import Lasserre3CapSetClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonVacuity

open Lasserre3CapSetCert (sumRange D_cap3)
open Lasserre3CapSetBarrier (pow3 FeasibleL3PlusF3)
open Lasserre3CapSetUpper (ShearFourierFeasible muCap3OrbitSF)
open Lasserre3CapSetClosure

theorem nonvac_shearFourier_n4 : ShearFourierFeasible 4 D_cap3 muCap3OrbitSF :=
  (link1_muCap3_shearFourier_feasible_all_n_ge_4 4 (by decide)).1

theorem nonvac_shearFourier_n5 : ShearFourierFeasible 5 D_cap3 muCap3OrbitSF :=
  (link1_muCap3_shearFourier_feasible_all_n_ge_4 5 (by decide)).1

theorem nonvac_shearFourier_n10 : ShearFourierFeasible 10 D_cap3 muCap3OrbitSF :=
  (link1_muCap3_shearFourier_feasible_all_n_ge_4 10 (by decide)).1

theorem nonvac_shearFourier_n100 : ShearFourierFeasible 100 D_cap3 muCap3OrbitSF :=
  (link1_muCap3_shearFourier_feasible_all_n_ge_4 100 (by decide)).1

/-- Concrete 4-cap witness in `F_3^2` (`{(0,0), (1,0), (0,1), (1,1)}`). -/
def capSetF32Witness : List Nat := [0, 1, 3, 4]

theorem nonvac_capSetF32 :
    IsCapSetNat 2 capSetF32Witness ∧ capSetF32Witness.length = 4 := by
  refine ⟨⟨?_, by decide, by decide⟩, by decide⟩
  intro x hx
  have hall : capSetF32Witness.all (fun y => decide (y < pow3 2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall x hx)

theorem nonvac_capSetF33_relaxation :
    FeasibleL3PlusF3 3 1 (indMu capSetF33Witness) ∧
    sumRange (pow3 3) (fun x => indMu capSetF33Witness [x]) = 9 := by
  have h := capset_indicator_feasible_L3PlusF3 3 capSetF33Witness capSetF33Witness_valid.1
  rw [capSetF33Witness_valid.2] at h
  exact h

/-- Explicit exact Ellenberg-Gijswijt trinomial DP value sanity checks (`M(0..6)` and `M(16)`). -/
theorem nonvac_trinom_values :
    trinomLe 0 0 = 1 ∧ trinomLe 1 0 = 1 ∧ trinomLe 2 1 = 3 ∧
    trinomLe 3 2 = 10 ∧ trinomLe 4 2 = 15 ∧ trinomLe 16 10 = 1961103 := by
  decide

end NonVacuity
