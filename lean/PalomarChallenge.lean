/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

PalomarChallenge.lean — Challenge-target interface for the Unconditional Closure of
Erratum E35 (B1, B2, B3, and the equality alpha_3(F_3^3) = 9 in B4) and Point 27.
-/

import Lasserre3CapSetClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarChallenge

open Lasserre3CapSetCert (sumRange D_cap3)
open Lasserre3CapSetBarrier (pow3 FeasibleL3PlusF3 muCap3)
open Lasserre3CapSetUpper (ShearFourierFeasible muCap3OrbitSF)
open Lasserre3CapSetClosure (IsCapSetNat indMu)

/-- Target 1 (Erratum E35(B1) / Point 27): `muCap3OrbitSF` is `ShearFourierFeasible` for ALL `n ≥ 4`. -/
def Target_E35_B1_ShearFourier_AllN : Prop :=
  ∀ n : Nat, 4 ≤ n →
    ShearFourierFeasible n D_cap3 muCap3OrbitSF ∧
    6 * muCap3OrbitSF 1 = (D_cap3 : Int)

/-- Target 2 (True Single-Predicate Two-Sided Sandwich on `ShearFourierFeasible n`, ALL `n ≥ 4`). -/
def Target_E35_SinglePredicate_Sandwich : Prop :=
  ∀ n : Nat, 4 ≤ n →
    (ShearFourierFeasible n D_cap3 muCap3OrbitSF ∧ 6 * muCap3OrbitSF 1 = (D_cap3 : Int)) ∧
    (∀ (D : Nat) (y : Nat → Int), ShearFourierFeasible n D y →
      200 * (pow3 (n - 2) : Int) * y 1 ≤ (47 * (pow3 (n - 2) : Int) + 99) * (D : Int) ∧
      100 * y 1 ≤ 29 * (D : Int) ∧
      300 * y 1 + 13 * (D : Int) ≤ 100 * (D : Int))

/-- Target 3 (Erratum E35(B2) Relaxation Soundness): every cap set induces a `FeasibleL3PlusF3` point. -/
def Target_E35_B2_Relaxation_Soundness : Prop :=
  ∀ (n : Nat) (A : List Nat), IsCapSetNat n A →
    FeasibleL3PlusF3 n 1 (indMu A) ∧
    sumRange (pow3 n) (fun x => indMu A [x]) = (A.length : Int)

/-- Target 4 (Erratum E35(B3) Unconditional All-`n` Exponential Integrality Gap). -/
def Target_E35_B3_Unconditional_Exp_Gap : Prop :=
  ∀ (n : Nat) (A : List Nat), IsCapSetNat n A →
    1000000 ^ (3 * n) * (6 * A.length) ^ 3 ≤ 5832 * 2755105 ^ (3 * n) ∧
    FeasibleL3PlusF3 n D_cap3 (muCap3 n) ∧
    6 * sumRange (pow3 n) (fun x => muCap3 n [x]) = (pow3 n : Int) * (D_cap3 : Int)

/-- Target 5 (Erratum E35(B3) Sharpened Exact Crossover at `n = 16, 17` and ALL `n ≥ 19`). -/
def Target_E35_B3_Unconditional_Crossover_16_17_19 : Prop :=
  ∀ n : Nat, (n = 16 ∨ n = 17 ∨ 19 ≤ n) →
    ∀ A : List Nat, IsCapSetNat n A → 6 * A.length < pow3 n

/-- Target 6 (Erratum E35(B4) Unconditional Zero-Mathlib dimension-three cap bound `alpha_3(F_3^3) = 9`). -/
def Target_E35_B4_Pellegrino_F33_Eq_9 : Prop :=
  (∀ A : List Nat, IsCapSetNat 3 A → A.length ≤ 9) ∧
  (∃ A : List Nat, IsCapSetNat 3 A ∧ A.length = 9)

end PalomarChallenge
