/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

AdversarialTests.lean — Machine-checked adversarial counterexamples & boundary-sharpness
tests ensuring zero definition loopholes or vacuous predicates in Lasserre3CapSetClosure.
-/

import Lasserre3CapSetClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AdversarialTests

open Lasserre3CapSetBarrier (pow3 HasAffineLine)
open Lasserre3CapSetUpper (ShearFourierFeasible)
open Lasserre3CapSetClosure

/-- Adversarial 1: An affine line `{0, 1, 2}` in `F_3^1` is REJECTED by `IsCapSetNat`. -/
theorem adv_line_rejected : ¬ IsCapSetNat 1 [0, 1, 2] := by
  intro h
  have htrue : HasAffineLine 1 [0, 1, 2] = true := by decide
  have hfalse := h.2.2
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- Adversarial 2: A list with duplicate elements `[0, 0]` is REJECTED by `IsCapSetNat`. -/
theorem adv_dup_rejected : ¬ IsCapSetNat 2 [0, 0] := by
  intro h
  have hnd : ¬ ([0, 0] : List Nat).Nodup := by decide
  exact hnd h.2.1

/-- Adversarial 3: Out-of-range element `27` in `F_3^3` is REJECTED by `IsCapSetNat 3`. -/
theorem adv_oob_rejected : ¬ IsCapSetNat 3 [0, 27] := by
  intro h
  have h27 := h.1 27 (by simp)
  have hpow : pow3 3 = 27 := by decide
  omega

/-- Adversarial 4: No 10-element cap set exists in `F_3^3` (sharpness of the upper bound of nine). -/
theorem adv_no_10cap_in_f3_3 : ¬ ∃ A : List Nat, IsCapSetNat 3 A ∧ A.length = 10 := by
  rintro ⟨A, hA, hlen⟩
  have hle := capset_f3_3_le_nine A hA
  omega

/-- Adversarial 5: The exact Ellenberg-Gijswijt bound `3 * M(n)` DOES exceed `3^n / 6` at `n = 18`,
    confirming why `n = 18` is genuinely excluded from the `3 * M(n) < 3^n / 6` crossover! -/
theorem adv_eg_n18_boundary_sharp :
    6 * (3 * trinomLe 18 ((2 * 18) / 3)) ≥ pow3 18 ∧
    6 * (3 * trinomLe 16 ((2 * 16) / 3)) < pow3 16 ∧
    6 * (3 * trinomLe 17 ((2 * 17) / 3)) < pow3 17 ∧
    6 * (3 * trinomLe 19 ((2 * 19) / 3)) < pow3 19 := by
  decide

/-- Adversarial 6: A Shear-Fourier density `1/3` (`3 * y 1 = D`) is IMPOSSIBLE for every `n ≥ 4`. -/
theorem adv_density_one_third_impossible (n D : Nat) (y : Nat → Int)
    (h : ShearFourierFeasible n D y) :
    3 * y 1 ≠ (D : Int) := by
  have hsep := (degree6_capset_single_predicate_sandwich_all_n_ge_4 n h.dim_ge_4).2.1 D y h
  have hD : 0 < D := h.pos_D
  omega

end AdversarialTests
