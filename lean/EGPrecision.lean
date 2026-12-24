/- SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
ORCID: 0009-0006-8168-9648
-/
import SliceRankTorusDecay

set_option autoImplicit false
set_option warningAsError true

namespace EGPrecision
open SliceRankTorusDecay

/-- General exact parameter form of the already-known Ellenberg–Gijswijt bound.
The certificate is the single scalar integer inequality; the cap-set theorem
and weighted monomial count are imported from the pinned source. -/
theorem eg_rational_upper (p q a b d : Nat) (A : List (Vec d))
    (hpq : p ≤ q) (hp : 0 < p) (hq : 0 < q)
    (hcert : b ^ 3 * (q ^ 2 + p * q + p ^ 2) ^ 3 ≤ a ^ 3 * (p ^ 2 * q ^ 4))
    (hnd : A.Nodup) (hCap : CapSet (fun v => v ∈ A)) :
    b ^ (3 * d) * A.length ^ 3 ≤ 27 * a ^ (3 * d) := by
  let S := q ^ 2 + p * q + p ^ 2
  let W := p ^ 2 * q ^ 4
  have hWpos : 0 < W ^ d := Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hq))
  have hA := ellenberg_gijswijt_exact d A hnd hCap
  have hA3 : A.length ^ 3 ≤ 27 * (capBoundM d) ^ 3 := by
    have h1 := Nat.pow_le_pow_left hA 3
    rw [Nat.mul_pow] at h1
    exact h1
  have hM := capBoundM_cube_le p q d hpq
  have hbase : (b ^ 3 * S ^ 3) ^ d ≤ (a ^ 3 * W) ^ d :=
    Nat.pow_le_pow_left hcert d
  have hmul : (b ^ (3 * d) * A.length ^ 3) * W ^ d ≤
      (27 * a ^ (3 * d)) * W ^ d := by
    calc (b ^ (3 * d) * A.length ^ 3) * W ^ d
      _ ≤ (b ^ (3 * d) * (27 * (capBoundM d) ^ 3)) * W ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA3)
      _ = 27 * (b ^ (3 * d) * ((capBoundM d) ^ 3 * W ^ d)) := by grind
      _ ≤ 27 * (b ^ (3 * d) * S ^ (3 * d)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)
      _ = 27 * (b ^ 3 * S ^ 3) ^ d := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      _ ≤ 27 * (a ^ 3 * W) ^ d := Nat.mul_le_mul_left _ hbase
      _ = (27 * a ^ (3 * d)) * W ^ d := by rw [Nat.mul_pow, ← Nat.pow_mul]; grind
  exact Nat.le_of_mul_le_mul_right hmul hWpos

theorem eg_decimal_cert :
    (10^12 : Nat)^3 * (100000000^2 + 59307033*100000000 + 59307033^2)^3 ≤
    2755104613024^3 * (59307033^2 * 100000000^4) := by decide

theorem eg_decimal_reject_previous :
    ¬ ((10^12 : Nat)^3 * (100000000^2 + 59307033*100000000 + 59307033^2)^3 ≤
    2755104613023^3 * (59307033^2 * 100000000^4)) := by decide

/-- Formal precision upgrade to the known EG bound; not a new asymptotic method. -/
theorem capset_upper_2755104613024 (d : Nat) (A : List (Vec d))
    (hnd : A.Nodup) (hCap : CapSet (fun v => v ∈ A)) :
    (10^12 : Nat)^(3*d) * A.length^3 ≤ 27 * 2755104613024^(3*d) :=
  eg_rational_upper 59307033 100000000 2755104613024 (10^12) d A
    (by decide) (by decide) (by decide) eg_decimal_cert hnd hCap

end EGPrecision
