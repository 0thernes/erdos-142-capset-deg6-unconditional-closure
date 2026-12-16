import Lasserre3CapSetCert
import Lasserre3CapSetPairs

/-!
# All-`n` Degree-6 Sum-of-Squares Linear Barrier of the Lasserre Relaxation on the Cap-Set Hypergraph (`L_3^+(H_3(F_3^n)) >= 3^n / 6`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
Lean 4.35.0 proof of, to our knowledge, the first all-dimension Degree-6 (`r = k = 3`)
Sum-of-Squares / Lasserre linear barrier on the cap-set 3-uniform hypergraph `H_3(F_3^n)`
(priority: unverified). Terminology: "Degree-6" means Lasserre level 3 (moments up to
degree 2 * 3 = 6), written `L_3^+`.

  `∀ n : Nat, FeasibleL3PlusF3 n D_cap3 (muCap3 n) ∧`
  `  6 * sumRange (pow3 n) (fun x => muCap3 n [x]) = pow3 n * D_cap3`.

What Lean proves here is that `muCap3` exhibits a feasible point of `FeasibleL3PlusF3`
with singleton mass `3^n / 6` (relaxation validity -- that `FeasibleL3PlusF3` is an upper
relaxation of cap sets -- is standard but not formalized).

The exponential gap between this relaxation value and the cap number
`r_3(F_3^n)` is CONDITIONAL, not unconditional. It relies on:
(a) Ellenberg–Gijswijt (Annals of Mathematics 185 (2017), 339-343, doi:10.4007/annals.2017.185.1.8)
    Theorem 4, `|A| <= 3 * m_{floor(2n/3)}`, which is not formalized in Lean (their Corollary 5
    gives the asymptotic form `o(2.756^n)`); and
(b) the numeric check `3 * m_{floor(2n/3)} <= 2.756^n` for `n = 10..499`, which is not in Lean
    and fails at `n = 1, 2, 3, 6, 9`.
Lean itself proves only the arithmetic crossover `6 * 2756^n < 3000^n` for `n >= 22`
(`lasserre3_capset_exponential_gap`). Under (a) and (b), the gap exceeds
`(1/6) * (3000 / 2756)^n > (1/6) * 1.0885^n` for `22 <= n <= 499`.

Architecture (100% constructive, valid for every `n : Nat`):
1. Exact base-3 `F_3^n` vector space & affine embedding algebra (`f3Add`, `f3Neg`, `f3Sub`,
   `f3Third`, `f3Smul`, `affMap`, linear independence => injectivity).
2. Explicit `AGL(n, F_3)`-invariant pseudo-expectation `muCap3 n` vanishing on every subset
   containing an affine line (`HasAffineLine n S = true`), with `muCap3 n [] = D_cap3` and
   `muCap3 n [x] = D_cap3 / 6` for every `x < 3^n`.
3. Seven-family positive semidefinite quadratic decomposition `Q_total` (`432 * M_3(muCap3 n)`):
   global (`4x4`), point (`6x6`), direction (`3x3`), ordered-pair (`18x18`), affine 2-plane
   flag-Grassmannian (`2x2`), affine-line residual (`3x3`), and affine 2-plane residual (`72x72`,
   Fourier-Parseval certified in `Lasserre3CapSetCert`).
4. Support collapse from `sumRange (3^n)` to `O(1)` local affine supports (`<= 9` points, `<= 8`
   directions, `432` frames via `GL(2, 3)` + translation invariance of `M_RP`), followed by
   constructive layered affine embedding into `F_3^5` covering every valid pair `(I, J)` across
   all `n : Nat` via a complete recursive kernel verification over all 540 layered canonical pairs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace Lasserre3CapSetBarrier

open Lasserre3CapSetCert Lasserre3CapSetPairs

/-! ## Section 1. Constructive Base-3 `F_3^n` Vector Space & Affine Maps -/

def pow3 : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * pow3 n

theorem pow3_pos (n : Nat) : 0 < pow3 n := by
  induction n with
  | zero => decide
  | succ k ih => unfold pow3; omega

def f3Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 3 + y % 3) % 3 + 3 * f3Add n (x / 3) (y / 3)

def f3Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (3 - x % 3) % 3 + 3 * f3Neg n (x / 3)

def f3Sub (n x y : Nat) : Nat := f3Add n x (f3Neg n y)

def f3Third (n x y : Nat) : Nat := f3Neg n (f3Add n x y)

def f3Smul (n c x : Nat) : Nat :=
  match c % 3 with
  | 0 => 0
  | 1 => x % pow3 n
  | _ => f3Neg n x

theorem f3Add_lt (n x y : Nat) : f3Add n x y < pow3 n := by
  induction n generalizing x y with
  | zero => simp [f3Add, pow3]
  | succ k ih =>
    simp only [f3Add, pow3]
    have h1 : (x % 3 + y % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
    have h2 := ih (x / 3) (y / 3)
    omega

theorem f3Neg_lt (n x : Nat) : f3Neg n x < pow3 n := by
  induction n generalizing x with
  | zero => simp [f3Neg, pow3]
  | succ k ih =>
    simp only [f3Neg, pow3]
    have h1 : (3 - x % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
    have h2 := ih (x / 3)
    omega

theorem f3Sub_lt (n x y : Nat) : f3Sub n x y < pow3 n := f3Add_lt n x (f3Neg n y)
theorem f3Third_lt (n x y : Nat) : f3Third n x y < pow3 n := f3Neg_lt n (f3Add n x y)

theorem f3Smul_lt (n c x : Nat) : f3Smul n c x < pow3 n := by
  unfold f3Smul
  match c % 3 with
  | 0 => exact pow3_pos n
  | 1 => exact Nat.mod_lt x (pow3_pos n)
  | _ + 2 => exact f3Neg_lt n x

theorem f3Add_mod (n x y : Nat) : f3Add n (x % pow3 n) (y % pow3 n) = f3Add n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [f3Add, pow3]
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod,
        Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, ih]

theorem f3Neg_mod (n x : Nat) : f3Neg n (x % pow3 n) = f3Neg n x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [f3Neg, pow3]
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

theorem f3Add_comm (n x y : Nat) : f3Add n x y = f3Add n y x := by
  induction n generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [f3Add]
    rw [Nat.add_comm (x % 3) (y % 3), ih]

theorem f3Add_zero_right (n x : Nat) (hx : x < pow3 n) : f3Add n x 0 = x := by
  induction n generalizing x with
  | zero => simp [pow3] at hx; simp [f3Add]; omega
  | succ k ih =>
    simp only [f3Add, pow3] at *
    have hdiv : x / 3 < pow3 k := by omega
    rw [Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod, ih (x / 3) hdiv]
    omega

theorem f3Add_zero_left (n x : Nat) (hx : x < pow3 n) : f3Add n 0 x = x := by
  rw [f3Add_comm, f3Add_zero_right n x hx]

theorem f3Add_assoc (n x y z : Nat) :
    f3Add n (f3Add n x y) z = f3Add n x (f3Add n y z) := by
  induction n generalizing x y z with
  | zero => rfl
  | succ k ih =>
    simp only [f3Add]
    have ha : ((x % 3 + y % 3) % 3 + 3 * f3Add k (x / 3) (y / 3)) % 3 = (x % 3 + y % 3) % 3 := by omega
    have hb : ((x % 3 + y % 3) % 3 + 3 * f3Add k (x / 3) (y / 3)) / 3 = f3Add k (x / 3) (y / 3) := by omega
    have hc : ((y % 3 + z % 3) % 3 + 3 * f3Add k (y / 3) (z / 3)) % 3 = (y % 3 + z % 3) % 3 := by omega
    have hd : ((y % 3 + z % 3) % 3 + 3 * f3Add k (y / 3) (z / 3)) / 3 = f3Add k (y / 3) (z / 3) := by omega
    rw [ha, hb, hc, hd, ih]
    have hdig : ((x % 3 + y % 3) % 3 + z % 3) % 3 = (x % 3 + (y % 3 + z % 3) % 3) % 3 := by omega
    rw [hdig]

theorem f3Neg_zero (n : Nat) : f3Neg n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [f3Neg, ih]

theorem f3Neg_neg (n x : Nat) (hx : x < pow3 n) : f3Neg n (f3Neg n x) = x := by
  induction n generalizing x with
  | zero => simp [pow3] at hx; simp [f3Neg]; omega
  | succ k ih =>
    simp only [f3Neg, pow3] at *
    have ha : ((3 - x % 3) % 3 + 3 * f3Neg k (x / 3)) % 3 = (3 - x % 3) % 3 := by omega
    have hb : ((3 - x % 3) % 3 + 3 * f3Neg k (x / 3)) / 3 = f3Neg k (x / 3) := by omega
    rw [ha, hb, ih (x / 3) (by omega)]
    omega

theorem f3Add_neg_self (n x : Nat) : f3Add n x (f3Neg n x) = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [f3Add, f3Neg]
    have ha : ((3 - x % 3) % 3 + 3 * f3Neg k (x / 3)) % 3 = (3 - x % 3) % 3 := by omega
    have hb : ((3 - x % 3) % 3 + 3 * f3Neg k (x / 3)) / 3 = f3Neg k (x / 3) := by omega
    rw [ha, hb, ih]
    omega

theorem f3Sub_self (n x : Nat) : f3Sub n x x = 0 := f3Add_neg_self n x

theorem f3Add_triple (n x : Nat) : f3Add n x (f3Add n x x) = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [f3Add]
    have ha : ((x % 3 + x % 3) % 3 + 3 * f3Add k (x / 3) (x / 3)) % 3 = (x % 3 + x % 3) % 3 := by omega
    have hb : ((x % 3 + x % 3) % 3 + 3 * f3Add k (x / 3) (x / 3)) / 3 = f3Add k (x / 3) (x / 3) := by omega
    rw [ha, hb, ih]
    omega

theorem f3Neg_eq_add_self (n x : Nat) : f3Neg n x = f3Add n x x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [f3Neg, f3Add]
    rw [ih]
    omega

theorem f3Neg_add (n x y : Nat) : f3Neg n (f3Add n x y) = f3Add n (f3Neg n x) (f3Neg n y) := by
  rw [f3Neg_eq_add_self, f3Neg_eq_add_self, f3Neg_eq_add_self]
  rw [f3Add_assoc, ← f3Add_assoc n y x y, f3Add_comm n y x, f3Add_assoc n x y y, ← f3Add_assoc]

theorem f3Add_sub_cancel (n x y : Nat) (hx : x < pow3 n) :
    f3Add n (f3Sub n x y) y = x := by
  unfold f3Sub
  rw [f3Add_assoc, f3Add_comm n (f3Neg n y) y, f3Add_neg_self, f3Add_zero_right n x hx]

theorem f3Sub_add_cancel (n x y : Nat) (hx : x < pow3 n) :
    f3Sub n (f3Add n x y) y = x := by
  unfold f3Sub
  rw [f3Add_assoc, f3Add_neg_self, f3Add_zero_right n x hx]

theorem f3Add_cancel_left {n x y z : Nat} (hy : y < pow3 n) (hz : z < pow3 n)
    (h : f3Add n x y = f3Add n x z) : y = z := by
  have h1 : f3Sub n (f3Add n x y) x = f3Sub n (f3Add n x z) x := congrArg (fun t => f3Sub n t x) h
  rw [f3Add_comm n x y, f3Add_comm n x z, f3Sub_add_cancel n y x hy, f3Sub_add_cancel n z x hz] at h1
  exact h1

theorem f3Sub_eq_zero_iff {n x y : Nat} (hx : x < pow3 n) (hy : y < pow3 n) :
    f3Sub n x y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun t => f3Add n t y) h
    rw [f3Add_sub_cancel n x y hx, f3Add_zero_left n y hy] at h1
    exact h1
  · intro h; subst h; exact f3Sub_self n x

theorem f3Neg_eq_zero_iff {n x : Nat} (hx : x < pow3 n) : f3Neg n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := congrArg (f3Neg n) h
    rw [f3Neg_neg n x hx, f3Neg_zero] at h1
    exact h1
  · intro h; subst h; exact f3Neg_zero n

theorem f3Neg_ne_self {n x : Nat} (hx : x < pow3 n) (hne : x ≠ 0) : f3Neg n x ≠ x := by
  intro h
  have h1 : f3Add n x x = 0 := by
    rw [← f3Neg_eq_add_self, h]
    -- Wait: f3Add n x (f3Neg n x) = 0, so f3Add n x x = 0 => f3Neg n x = 0 => x = 0!
    rw [← h]; exact (f3Add_neg_self n x).symm |> fun _ => by
      have h2 := f3Add_neg_self n x
      rw [h] at h2
      rw [← f3Neg_eq_add_self] at h2
      exact h2
  rw [← f3Neg_eq_add_self] at h1
  exact hne ((f3Neg_eq_zero_iff hx).mp h1)

theorem f3Third_comm (n x y : Nat) : f3Third n x y = f3Third n y x := by
  unfold f3Third; rw [f3Add_comm]

theorem f3Third_eq_iff {n x y z : Nat} (hz : z < pow3 n) :
    f3Add n (f3Add n x y) z = 0 ↔ z = f3Third n x y := by
  constructor
  · intro h
    have h1 := f3Add_cancel_left hz (f3Third_lt n x y)
      (by rw [h]; unfold f3Third; exact (f3Add_neg_self n (f3Add n x y)).symm)
    exact h1
  · intro h; subst h; unfold f3Third; exact f3Add_neg_self n (f3Add n x y)

theorem f3Third_ne_left {n x y : Nat} (hx : x < pow3 n) (hy : y < pow3 n) (hne : x ≠ y) :
    f3Third n x y ≠ x := by
  intro h
  have h0 : f3Add n (f3Add n x y) x = 0 := (f3Third_eq_iff hx).mpr h.symm
  have h1 : f3Add n (f3Add n x x) y = 0 := by
    rw [f3Add_assoc, f3Add_comm n y x, ← f3Add_assoc] at h0; exact h0
  rw [← f3Neg_eq_add_self] at h1
  have h2 : f3Sub n y x = 0 := by unfold f3Sub; rw [f3Add_comm]; exact h1
  exact hne ((f3Sub_eq_zero_iff hy hx).mp h2).symm

theorem f3Third_ne_right {n x y : Nat} (hx : x < pow3 n) (hy : y < pow3 n) (hne : x ≠ y) :
    f3Third n x y ≠ y := by
  rw [f3Third_comm]; exact f3Third_ne_left hy hx (fun h => hne h.symm)

theorem f3Smul_add (n c x y : Nat) :
    f3Smul n c (f3Add n x y) = f3Add n (f3Smul n c x) (f3Smul n c y) := by
  unfold f3Smul
  match c % 3 with
  | 0 => exact (f3Add_zero_left n 0 (pow3_pos n)).symm
  | 1 => simp only; rw [Nat.mod_eq_of_lt (f3Add_lt n x y), f3Add_mod]
  | _ + 2 => exact f3Neg_add n x y

theorem f3Smul_add_coeff (n a b x : Nat) (hx : x < pow3 n) :
    f3Smul n (a + b) x = f3Add n (f3Smul n a x) (f3Smul n b x) := by
  have hmod : (a + b) % 3 = (a % 3 + b % 3) % 3 := Nat.add_mod a b 3
  unfold f3Smul
  rw [hmod]
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  have hxm : x % pow3 n = x := Nat.mod_eq_of_lt hx
  generalize a % 3 = ra at ha
  generalize b % 3 = rb at hb
  match ra, rb with
  | 0, 0 => simp [f3Add_zero_left n 0 (pow3_pos n)]
  | 0, 1 => simp [hxm, f3Add_zero_left n x hx]
  | 0, 2 => simp [f3Add_zero_left n (f3Neg n x) (f3Neg_lt n x)]
  | 1, 0 => simp [hxm, f3Add_zero_right n x hx]
  | 1, 1 => simp [hxm, f3Neg_eq_add_self]
  | 1, 2 => simp [hxm, f3Add_neg_self]
  | 2, 0 => simp [f3Add_zero_right n (f3Neg n x) (f3Neg_lt n x)]
  | 2, 1 => simp [hxm, f3Add_comm, f3Add_neg_self]
  | 2, 2 =>
    simp only [hxm]
    rw [← f3Neg_eq_add_self, f3Neg_neg n x hx]

theorem f3Smul_neg_coeff (n a x : Nat) (hx : x < pow3 n) :
    f3Smul n (3 - a % 3) x = f3Neg n (f3Smul n a x) := by
  unfold f3Smul
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hxm : x % pow3 n = x := Nat.mod_eq_of_lt hx
  generalize a % 3 = ra at ha
  match ra with
  | 0 => simp [f3Neg_zero]
  | 1 => simp [hxm]
  | 2 => simp [hxm, f3Neg_neg n x hx]

theorem f3Smul_mul_coeff (n a b x : Nat) (hx : x < pow3 n) :
    f3Smul n (a * b) x = f3Smul n a (f3Smul n b x) := by
  have hmod : (a * b) % 3 = (a % 3 * (b % 3)) % 3 := Nat.mul_mod a b 3
  unfold f3Smul
  rw [hmod]
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  have hxm : x % pow3 n = x := Nat.mod_eq_of_lt hx
  generalize a % 3 = ra at ha
  generalize b % 3 = rb at hb
  match ra, rb with
  | 0, 0 | 0, 1 | 0, 2 => simp
  | 1, 0 => simp [Nat.mod_eq_of_lt (pow3_pos n)]
  | 1, 1 => simp [hxm]
  | 1, 2 => simp [Nat.mod_eq_of_lt (f3Neg_lt n x)]
  | 2, 0 => simp [f3Neg_zero]
  | 2, 1 => simp [hxm]
  | 2, 2 => simp [hxm, f3Neg_neg n x hx]

/-- Linear combination `∑_{k < B.length} digit_k(c) * B[k]` in `F_3^n`. -/
def linComb (n : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, c => f3Add n (f3Smul n (c % 3) b) (linComb n bs (c / 3))

theorem linComb_lt (n : Nat) (B : List Nat) (c : Nat) : linComb n B c < pow3 n := by
  induction B generalizing c with
  | nil => exact pow3_pos n
  | cons b bs _ => exact f3Add_lt n _ _

theorem linComb_zero (n : Nat) (B : List Nat) : linComb n B 0 = 0 := by
  induction B with
  | nil => rfl
  | cons b bs ih => simp [linComb, f3Smul, ih, f3Add_zero_left n 0 (pow3_pos n)]

theorem linComb_add (n : Nat) (B : List Nat) (hB : ∀ b ∈ B, b < pow3 n) (c1 c2 : Nat) :
    linComb n B (f3Add B.length c1 c2) = f3Add n (linComb n B c1) (linComb n B c2) := by
  induction B generalizing c1 c2 with
  | nil => simp [linComb, f3Add_zero_left n 0 (pow3_pos n)]
  | cons b bs ih =>
    have hb : b < pow3 n := hB b (by simp)
    have hbs : ∀ x ∈ bs, x < pow3 n := fun x hx => hB x (by simp [hx])
    simp only [List.length_cons, f3Add, linComb]
    have hmod : ((c1 % 3 + c2 % 3) % 3 + 3 * f3Add bs.length (c1 / 3) (c2 / 3)) % 3 =
        (c1 % 3 + c2 % 3) % 3 := by omega
    have hdiv : ((c1 % 3 + c2 % 3) % 3 + 3 * f3Add bs.length (c1 / 3) (c2 / 3)) / 3 =
        f3Add bs.length (c1 / 3) (c2 / 3) := by omega
    rw [hmod, hdiv, ih hbs]
    have hsm : f3Smul n ((c1 % 3 + c2 % 3) % 3) b = f3Add n (f3Smul n (c1 % 3) b) (f3Smul n (c2 % 3) b) := by
      have hm : ((c1 % 3 + c2 % 3) % 3) % 3 = (c1 % 3 + c2 % 3) % 3 := Nat.mod_mod _ 3
      have h := f3Smul_add_coeff n (c1 % 3) (c2 % 3) b hb
      simpa [f3Smul, hm] using h
    rw [hsm]
    -- Rearrange `(x1 + x2) + (y1 + y2) = (x1 + y1) + (x2 + y2)`
    rw [f3Add_assoc, ← f3Add_assoc n (f3Smul n (c2 % 3) b), f3Add_comm n (f3Smul n (c2 % 3) b),
        f3Add_assoc n (linComb n bs (c1 / 3)), ← f3Add_assoc]

theorem linComb_neg (n : Nat) (B : List Nat) (hB : ∀ b ∈ B, b < pow3 n) (c : Nat) :
    linComb n B (f3Neg B.length c) = f3Neg n (linComb n B c) := by
  induction B generalizing c with
  | nil => simp [linComb, f3Neg_zero]
  | cons b bs ih =>
    have hb : b < pow3 n := hB b (by simp)
    have hbs : ∀ x ∈ bs, x < pow3 n := fun x hx => hB x (by simp [hx])
    simp only [List.length_cons, f3Neg, linComb]
    have hmod : ((3 - c % 3) % 3 + 3 * f3Neg bs.length (c / 3)) % 3 = (3 - c % 3) % 3 := by omega
    have hdiv : ((3 - c % 3) % 3 + 3 * f3Neg bs.length (c / 3)) / 3 = f3Neg bs.length (c / 3) := by omega
    rw [hmod, hdiv, ih hbs, f3Neg_add]
    congr 1
    have hm := f3Smul_neg_coeff n (c % 3) b hb
    simpa [f3Smul, Nat.mod_mod] using hm

theorem linComb_sub (n : Nat) (B : List Nat) (hB : ∀ b ∈ B, b < pow3 n) (c1 c2 : Nat) :
    linComb n B (f3Sub B.length c1 c2) = f3Sub n (linComb n B c1) (linComb n B c2) := by
  unfold f3Sub; rw [linComb_add n B hB, linComb_neg n B hB]

theorem linComb_mod (n : Nat) (B : List Nat) (c : Nat) :
    linComb n B (c % pow3 B.length) = linComb n B c := by
  induction B generalizing c with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, pow3, linComb]
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

theorem linComb_smul (n : Nat) (B : List Nat) (hB : ∀ b ∈ B, b < pow3 n) (s c : Nat) :
    linComb n B (f3Smul B.length s c) = f3Smul n s (linComb n B c) := by
  unfold f3Smul
  match s % 3 with
  | 0 => exact linComb_zero n B
  | 1 => simp only; rw [Nat.mod_eq_of_lt (linComb_lt n B c), linComb_mod]
  | _ + 2 => exact linComb_neg n B hB c

/-- Basis vectors `B` are linearly independent over `F_3` iff `linComb` has trivial kernel. -/
def LinIndep (n : Nat) (B : List Nat) : Prop :=
  (∀ b ∈ B, b < pow3 n) ∧ ∀ c, c < pow3 B.length → linComb n B c = 0 → c = 0

theorem linComb_inj {n : Nat} {B : List Nat} (hli : LinIndep n B) {c1 c2 : Nat}
    (hc1 : c1 < pow3 B.length) (hc2 : c2 < pow3 B.length)
    (heq : linComb n B c1 = linComb n B c2) : c1 = c2 := by
  have hsub : linComb n B (f3Sub B.length c1 c2) = 0 := by
    rw [linComb_sub n B hli.1, heq, f3Sub_self]
  have hz : f3Sub B.length c1 c2 = 0 := hli.2 _ (f3Sub_lt B.length c1 c2) hsub
  exact (f3Sub_eq_zero_iff hc1 hc2).mp hz

theorem linComb_append_of_lt (n : Nat) (B : List Nat) (v : Nat) (c : Nat) (hc : c < pow3 B.length) :
    linComb n (B ++ [v]) c = linComb n B c := by
  induction B generalizing c with
  | nil =>
    simp [pow3] at hc; subst hc
    simp [linComb, f3Smul, f3Add_zero_left n 0 (pow3_pos n)]
  | cons b bs ih =>
    simp only [List.cons_append, linComb, List.length_cons, pow3] at *
    rw [ih (c / 3) (by omega)]

theorem linComb_append_basis (n : Nat) (B : List Nat) (v : Nat) (hv : v < pow3 n) :
    linComb n (B ++ [v]) (pow3 B.length) = v := by
  induction B with
  | nil =>
    simp [pow3, linComb, f3Smul, Nat.mod_eq_of_lt hv, f3Add_zero_right n v hv]
  | cons b bs ih =>
    simp only [List.cons_append, List.length_cons, pow3, linComb]
    have h0 : (3 * pow3 bs.length) % 3 = 0 := by omega
    have h1 : (3 * pow3 bs.length) / 3 = pow3 bs.length := by omega
    rw [h0, h1, ih]
    simp [f3Smul, f3Add_zero_left n v hv]

theorem linComb_append_split (n : Nat) (B : List Nat) (v c : Nat) :
    linComb n (B ++ [v]) c =
    f3Add n (linComb n B (c % pow3 B.length)) (f3Smul n ((c / pow3 B.length) % 3) v) := by
  induction B generalizing c with
  | nil =>
    simp [pow3, linComb, f3Add_zero_left n _ (f3Smul_lt n _ _), f3Add_zero_right n _ (f3Smul_lt n _ _)]
  | cons b bs ih =>
    simp only [List.cons_append, List.length_cons, pow3, linComb]
    rw [ih (c / 3), Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self,
        ← Nat.div_div_eq_div_mul, f3Add_assoc]

theorem linIndep_append {n : Nat} {B : List Nat} {v : Nat}
    (hli : LinIndep n B) (hv : v < pow3 n)
    (hnot : ∀ c, c < pow3 B.length → linComb n B c ≠ v) :
    LinIndep n (B ++ [v]) := by
  refine ⟨fun x hx => ?_, fun c hc h0 => ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hli.1 x hx
    · exact hv
  · rw [List.length_append, List.length_singleton] at hc
    have hpow : pow3 (B.length + 1) = 3 * pow3 B.length := rfl
    rw [hpow] at hc
    rw [linComb_append_split] at h0
    have hc0 : c % pow3 B.length < pow3 B.length := Nat.mod_lt c (pow3_pos B.length)
    have hd_lt : c / pow3 B.length < 3 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc)
    have hsplit : c = pow3 B.length * (c / pow3 B.length) + c % pow3 B.length :=
      (Nat.div_add_mod c (pow3 B.length)).symm
    have hmod : (c / pow3 B.length) % 3 = c / pow3 B.length := Nat.mod_eq_of_lt hd_lt
    rw [hmod] at h0
    generalize hd_def : c / pow3 B.length = d at hd_lt hsplit h0
    match d with
    | 0 =>
      simp only [f3Smul] at h0
      rw [f3Add_zero_right n _ (linComb_lt n B _)] at h0
      have hc0z : c % pow3 B.length = 0 := hli.2 _ hc0 h0
      omega
    | 1 =>
      simp only [f3Smul, Nat.mod_eq_of_lt hv] at h0
      have hneg := congrArg (f3Neg n) h0
      rw [f3Neg_zero, f3Neg_add] at hneg
      have hv_eq : linComb n B (f3Neg B.length (c % pow3 B.length)) = v := by
        rw [linComb_neg n B hli.1]
        exact (f3Sub_eq_zero_iff (f3Neg_lt n (linComb n B (c % pow3 B.length))) hv).mp hneg
      exact absurd hv_eq (hnot _ (f3Neg_lt B.length _))
    | 2 =>
      simp only [f3Smul] at h0
      have hv_eq : linComb n B (c % pow3 B.length) = v :=
        (f3Sub_eq_zero_iff (linComb_lt n B (c % pow3 B.length)) hv).mp h0
      exact absurd hv_eq (hnot _ hc0)
    | _ + 3 => omega

/-- Affine map `ψ(c) = p0 + linComb n B c`. -/
def affMap (n p0 : Nat) (B : List Nat) (c : Nat) : Nat :=
  f3Add n p0 (linComb n B c)

theorem affMap_lt (n p0 : Nat) (B : List Nat) (c : Nat) : affMap n p0 B c < pow3 n :=
  f3Add_lt n p0 _

theorem affMap_zero (n p0 : Nat) (B : List Nat) (hp0 : p0 < pow3 n) :
    affMap n p0 B 0 = p0 := by
  unfold affMap; rw [linComb_zero, f3Add_zero_right n p0 hp0]

theorem affMap_inj {n p0 : Nat} {B : List Nat} (hli : LinIndep n B) {c1 c2 : Nat}
    (hc1 : c1 < pow3 B.length) (hc2 : c2 < pow3 B.length)
    (heq : affMap n p0 B c1 = affMap n p0 B c2) : c1 = c2 := by
  unfold affMap at heq
  exact linComb_inj hli hc1 hc2 (f3Add_cancel_left (linComb_lt n B c1) (linComb_lt n B c2) heq)

theorem affMap_sub {n p0 : Nat} {B : List Nat} (hB : ∀ b ∈ B, b < pow3 n) (c1 c2 : Nat) :
    f3Sub n (affMap n p0 B c1) (affMap n p0 B c2) = linComb n B (f3Sub B.length c1 c2) := by
  unfold affMap
  rw [linComb_sub n B hB]
  unfold f3Sub
  rw [f3Neg_add, f3Add_assoc, ← f3Add_assoc n (linComb n B c1),
      f3Add_comm n (linComb n B c1) (f3Neg n p0), ← f3Add_assoc n p0, ← f3Add_assoc n p0,
      f3Add_neg_self, f3Add_zero_left n _ (linComb_lt n B c1)]

theorem affMap_third {n p0 : Nat} {B : List Nat} (hB : ∀ b ∈ B, b < pow3 n) (c1 c2 : Nat) :
    f3Third n (affMap n p0 B c1) (affMap n p0 B c2) = affMap n p0 B (f3Third B.length c1 c2) := by
  unfold affMap f3Third
  rw [linComb_neg n B hB, linComb_add n B hB]
  have h1 : f3Add n (f3Add n p0 (linComb n B c1)) (f3Add n p0 (linComb n B c2)) =
      f3Add n (f3Add n p0 p0) (f3Add n (linComb n B c1) (linComb n B c2)) := by
    rw [f3Add_assoc, ← f3Add_assoc n (linComb n B c1), f3Add_comm n (linComb n B c1) p0,
        f3Add_assoc n p0 (linComb n B c1), ← f3Add_assoc]
  rw [h1, ← f3Neg_eq_add_self, f3Neg_add]
  have hp0mod : f3Neg n (f3Neg n p0) = p0 % pow3 n := by
    rw [← f3Neg_mod n p0, f3Neg_neg n _ (Nat.mod_lt p0 (pow3_pos n))]
  rw [hp0mod, ← f3Add_mod n p0 (f3Neg n (f3Add n (linComb n B c1) (linComb n B c2))),
      Nat.mod_eq_of_lt (f3Neg_lt n _)]

theorem affMap_add_lin {n p0 : Nat} {B : List Nat} (hB : ∀ b ∈ B, b < pow3 n) (c d : Nat) :
    f3Add n (affMap n p0 B c) (linComb n B d) = affMap n p0 B (f3Add B.length c d) := by
  unfold affMap
  rw [linComb_add n B hB, f3Add_assoc]

/-- Embed a coordinate `c < 3^r` (`r <= 5`) into `F_3^5` without changing its integer value! -/
theorem pow3_mono {a b : Nat} (h : a ≤ b) : pow3 a ≤ pow3 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => change pow3 a ≤ 3 * pow3 m; omega

theorem f3Add_embed {r m x y : Nat} (hrm : r ≤ m) (hx : x < pow3 r) (hy : y < pow3 r) :
    f3Add m x y = f3Add r x y := by
  induction r generalizing m x y with
  | zero =>
    simp [pow3] at hx hy; subst hx; subst hy
    simp [f3Add, f3Add_zero_left m 0 (pow3_pos m)]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m' =>
      simp only [f3Add, pow3] at *
      rw [ih (by omega) (by omega) (by omega)]

theorem f3Neg_embed {r m x : Nat} (hrm : r ≤ m) (hx : x < pow3 r) :
    f3Neg m x = f3Neg r x := by
  induction r generalizing m x with
  | zero =>
    simp [pow3] at hx; subst hx
    simp [f3Neg, f3Neg_zero]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m' =>
      simp only [f3Neg, pow3] at *
      rw [ih (by omega) (by omega)]

theorem f3Sub_embed {r m x y : Nat} (hrm : r ≤ m) (hx : x < pow3 r) (hy : y < pow3 r) :
    f3Sub m x y = f3Sub r x y := by
  unfold f3Sub
  rw [f3Neg_embed hrm hy, f3Add_embed hrm hx (f3Neg_lt r y)]

theorem f3Third_embed {r m x y : Nat} (hrm : r ≤ m) (hx : x < pow3 r) (hy : y < pow3 r) :
    f3Third m x y = f3Third r x y := by
  unfold f3Third
  rw [f3Add_embed hrm hx hy, f3Neg_embed hrm (f3Add_lt r x y)]

theorem f3Smul_embed {r m s x : Nat} (hrm : r ≤ m) (hx : x < pow3 r) :
    f3Smul m s x = f3Smul r s x := by
  unfold f3Smul
  have hxm : x < pow3 m := Nat.lt_of_lt_of_le hx (pow3_mono hrm)
  match s % 3 with
  | 0 => rfl
  | 1 => simp only; rw [Nat.mod_eq_of_lt hxm, Nat.mod_eq_of_lt hx]
  | _ + 2 => exact f3Neg_embed hrm hx

/-! ## Section 2. Cap-Set Hypergraph `H_3(F_3^n)`, Exact `muCap3`, & Feasibility Predicate -/

/-- `HasAffineLine n S` is true iff `S` contains three pairwise distinct points `a, b, c`
    with `c = f3Third n a b` (equivalently `a + b + c = 0` in `F_3^n`). -/
def HasAffineLine (n : Nat) (S : List Nat) : Bool :=
  S.any (fun a => S.any (fun b => a != b && S.contains (f3Third n a b)))

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

def unionDedup (I J : List Nat) : List Nat :=
  (I ++ J).foldr insertSorted []

/-- Zero-sum affine-dependence kernel statistics `(total, wt4, wt5)` over `F_3^|U|`:
    counts all `w : U → {0, 1, 2}` with `∑ w_u ≡ 0 (mod 3)` and `∑ w_u * u = 0` in `F_3^n`.
    Manifestly permutation-invariant and invariant under every injective affine map! -/
def kerCountAux (n : Nat) : List Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | [], sMod, accVec, wt =>
    if sMod % 3 == 0 && accVec == 0 then
      (1, if wt == 4 then 1 else 0, if wt == 5 then 1 else 0)
    else (0, 0, 0)
  | u :: us, sMod, accVec, wt =>
    let (t0, a0, b0) := kerCountAux n us sMod accVec wt
    let (t1, a1, b1) := kerCountAux n us ((sMod + 1) % 3) (f3Add n accVec u) (wt + 1)
    let (t2, a2, b2) := kerCountAux n us ((sMod + 2) % 3) (f3Add n accVec (f3Neg n u)) (wt + 1)
    (t0 + t1 + t2, a0 + a1 + a2, b0 + b1 + b2)

/-- Affine-invariant orbit classifier for subsets `S ⊆ F_3^n` of size `<= 6`:
    returns `0..16` for line-free orbits (matching `Lasserre3CapSetCert.muByOrbit`) and `17`
    for subsets containing an affine line (where `muByOrbit 17 = 0`). -/
def classifyCapOrbitFromDedup (n : Nat) (U : List Nat) : Nat :=
  let k := U.length
  if HasAffineLine n U then 17
  else if k ≤ 2 then k
  else if k == 3 then 3
  else if k ≤ 6 then
    let (tot, w4, w5) := kerCountAux n U 0 0 0
    if k == 4 then (if w4 > 0 then 4 else 5)
    else if k == 5 then (if w4 > 0 then 7 else if tot > 1 then 6 else 8)
    else
      if tot ≥ 9 then (if w4 == 4 then 9 else 10)
      else if tot == 1 then 16
      else if w4 > 0 then 12
      else if w5 > 0 then 13
      else 14
  else 17

def classifyCapOrbit (n : Nat) (S : List Nat) : Nat :=
  classifyCapOrbitFromDedup n (S.foldr insertSorted [])

/-- The exact all-`n` Degree-6 Lasserre pseudo-expectation `muCap3 n` (scaled by `D_cap3 = 1,399,680,000`). -/
def muCap3 (n : Nat) (S : List Nat) : Int :=
  muByOrbit (classifyCapOrbit n S)

theorem muCap3_nonneg (n : Nat) (S : List Nat) : 0 ≤ muCap3 n S :=
  muByOrbit_nonneg _

theorem muCap3_empty (n : Nat) : muCap3 n [] = (D_cap3 : Int) := rfl

theorem muCap3_singleton (n x : Nat) : muCap3 n [x] = 233280000 := by
  simp [muCap3, classifyCapOrbit, classifyCapOrbitFromDedup, insertSorted, HasAffineLine, muByOrbit]

/-- Valid Degree-`<= 3` row of the Lasserre moment matrix `M_3(H_3(F_3^n))`. -/
def ValidRow3 (n : Nat) (I : List Nat) : Prop :=
  I.length ≤ 3 ∧ (∀ x ∈ I, x < pow3 n) ∧ I.Nodup ∧ HasAffineLine n I = false

def sumList {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumList xs f

def quadRows (mu : List Nat → Int) (rows : List (List Nat)) (v : List Nat → Int) : Int :=
  sumList rows (fun I => sumList rows (fun J => mu (unionDedup I J) * v I * v J))

/-- Degree-6 nonnegative Lasserre (`L_3^+`) feasibility on the cap-set hypergraph `H_3(F_3^n)`. -/
structure FeasibleL3PlusF3 (n : Nat) (D : Nat) (mu : List Nat → Int) : Prop where
  pos_D : 0 < D
  norm_empty : mu [] = (D : Int)
  nonneg_all : ∀ S, 0 ≤ mu S
  vanish_line : ∀ S, HasAffineLine n S = true → mu S = 0
  symm_union : ∀ I J, mu (unionDedup I J) = mu (unionDedup J I)
  psd_M3 : ∀ (rows : List (List Nat)), (∀ I ∈ rows, ValidRow3 n I) →
    ∀ v : List Nat → Int, 0 ≤ quadRows mu rows v

/-! ## Section 3. `sumList` Algebra & Single-Index Seven-Family SoS Form `Q_total` -/

theorem sumList_congr {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : sumList L f = sumList L g := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [sumList]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sumList_add {α : Type} (L : List α) (f g : α → Int) :
    sumList L (fun x => f x + g x) = sumList L f + sumList L g := by
  induction L with
  | nil => simp [sumList]
  | cons a as ih => simp only [sumList, ih]; omega

theorem sumList_mul_left {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumList L (fun x => c * f x) = c * sumList L f := by
  induction L with
  | nil => simp [sumList]
  | cons a as ih => simp only [sumList, ih, Int.mul_add]

theorem sumList_mul_right {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumList L (fun x => f x * c) = sumList L f * c := by
  induction L with
  | nil => simp [sumList]
  | cons a as ih => simp only [sumList, ih, Int.add_mul]

theorem sumList_swap {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Int) :
    sumList L1 (fun a => sumList L2 (fun b => f a b)) =
    sumList L2 (fun b => sumList L1 (fun a => f a b)) := by
  induction L1 with
  | nil =>
    simp only [sumList]
    induction L2 with
    | nil => rfl
    | cons b bs ih => simp [sumList, ← ih]
  | cons a as ih =>
    simp only [sumList, ih, ← sumList_add]

theorem sumRange_sumList_swap {α : Type} (m : Nat) (L : List α) (f : Nat → α → Int) :
    sumRange m (fun i => sumList L (fun a => f i a)) =
    sumList L (fun a => sumRange m (fun i => f i a)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    induction L with
    | nil => rfl
    | cons a as ih => simp [sumList, ← ih]
  | succ k ih =>
    simp only [sumRange, ih, ← sumList_add]

theorem sumList_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    sumList (L.map g) f = sumList L (fun a => f (g a)) := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [sumList, ih]

theorem sumRange_eq_sumList_of_support {m : Nat} {f : Nat → Int} {L : List Nat}
    (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < m)
    (hsupp : ∀ x, x < m → f x ≠ 0 → x ∈ L) :
    sumRange m f = sumList L f := by
  induction L generalizing f with
  | nil =>
    simp only [sumList]
    exact sumRange_eq_zero (fun x hx => by
      by_cases h0 : f x = 0
      · exact h0
      · exact absurd (hsupp x hx h0) (by simp))
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha_lt : a < m := hlt a (by simp)
    let f' : Nat → Int := fun x => if x = a then 0 else f x
    have hsplit : sumRange m f = f a + sumRange m f' := by
      have h1 : sumRange m (fun x => if x = a then f a else 0) = f a := sumRange_single ha_lt (f a)
      rw [← h1, ← sumRange_add]
      exact sumRange_congr (fun x _ => by
        simp only [f']
        by_cases hxa : x = a
        · subst hxa; simp
        · simp [hxa])
    have hih : sumRange m f' = sumList as f' := ih hnd.2 (fun x hx => hlt x (by simp [hx])) (fun x hx hne => by
      simp only [f'] at hne
      by_cases hxa : x = a
      · simp [hxa] at hne
      · have hmem := hsupp x hx (by simpa [hxa] using hne)
        simp only [List.mem_cons] at hmem
        exact hmem.resolve_left hxa)
    have hcon : sumList as f' = sumList as f := sumList_congr (fun x hx => by
      simp only [f']
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      simp [hne])
    rw [hsplit, hih, hcon]; rfl

/-! ### Single-Index Feature Functions for the Seven PSD Families -/

def planePt (n a b c idx : Nat) : Nat :=
  f3Add n a (f3Add n (f3Smul n (idx % 3) (f3Sub n b a)) (f3Smul n (idx / 3) (f3Sub n c a)))

def dirPt (n u v idx : Nat) : Nat :=
  f3Add n (f3Smul n (idx % 3) u) (f3Smul n (idx / 3) v)

def findPlaneIdxAux (n a b c z : Nat) : Nat → Nat
  | 0 => 9
  | k + 1 => if planePt n a b c (8 - k) == z then 8 - k else findPlaneIdxAux n a b c z k

def findPlaneIdx (n a b c z : Nat) : Nat := findPlaneIdxAux n a b c z 9

def findDirIdxAux (n u v d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if dirPt n u v (8 - k) == d then 8 - k else findDirIdxAux n u v d k

def findDirIdx (n u v d : Nat) : Nat := findDirIdxAux n u v d 8

def ptOrbF32 : Nat → Nat
  | 0 | 1 | 3 => 3
  | 2 | 6 | 8 => 4
  | 4 | 5 | 7 => 5
  | _ => 6

def dirOrbF32 : Nat → Nat
  | 1 | 2 | 3 | 5 | 6 | 7 => 1
  | 4 | 8 => 2
  | _ => 3

def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  if c ≤ x then (c, x, y)
  else if c ≤ y then (x, c, y)
  else (x, y, c)

def idxGlob (I : List Nat) : Nat :=
  if I.length ≤ 3 then I.length else 4

def idxPt (n : Nat) (I : List Nat) (z : Nat) : Nat :=
  match I with
  | [a] => if a == z then 0 else 6
  | [a, b] => if a == z || b == z then 1 else if f3Third n a b == z then 2 else 6
  | [a, b, c] => ptOrbF32 (findPlaneIdx n a b c z)
  | _ => 6

def idxDir (n : Nat) (I : List Nat) (d : Nat) : Nat :=
  match I with
  | [a, b] =>
    let u := f3Sub n b a
    if d == u || d == f3Neg n u then 0 else 3
  | [a, b, c] => dirOrbF32 (findDirIdx n (f3Sub n b a) (f3Sub n c a) d)
  | _ => 3

def idxOp (n : Nat) (I : List Nat) (u w : Nat) : Nat :=
  match I with
  | [a, b] =>
    let t := f3Third n a b
    if (u == a && w == b) || (u == b && w == a) then 0
    else if (u == a && w == t) || (u == b && w == t) then 1
    else if (u == t && w == a) || (u == t && w == b) then 2
    else 18
  | [a, b, c] =>
    let iu := findPlaneIdx n a b c u
    let iw := findPlaneIdx n a b c w
    if iu < 9 && iw < 9 && iu != iw then 3 + opOrbit iu iw else 18
  | _ => 18

def idxFl (n : Nat) (I : List Nat) (u w : Nat) : Nat :=
  match I with
  | [a, b, c] =>
    let du := f3Sub n b a; let dv := f3Sub n c a
    let iu := findDirIdx n du dv u
    let iw := findDirIdx n du dv w
    if iu > 0 && iw > 0 && iw != iu && iw != f3Neg 2 iu then
      if iu == 4 || iu == 8 then 1 else 0
    else 2
  | _ => 2

def idxRL (n : Nat) (I : List Nat) (a b : Nat) : Nat :=
  match I with
  | [x, y] =>
    let t := f3Third n a b
    if (x == a && y == b) || (x == b && y == a) then 0
    else if (x == a && y == t) || (x == t && y == a) then 1
    else if (x == b && y == t) || (x == t && y == b) then 2
    else 3
  | _ => 3

def idxRP (n : Nat) (I : List Nat) (a b c : Nat) : Nat :=
  match I with
  | [x, y, z] =>
    let i0 := findPlaneIdx n a b c x
    let i1 := findPlaneIdx n a b c y
    let i2 := findPlaneIdx n a b c z
    if i0 < 9 && i1 < 9 && i2 < 9 then
      let (s0, s1, s2) := sort3 i0 i1 i2
      triF32Idx s0 s1 s2
    else 72
  | _ => 72

/-- Explicit seven-family Sum-of-Squares quadratic form on `F_3^n` (`>= 0` unconditionally!). -/
def Q_total (n : Nat) (rows : List (List Nat)) (v : List Nat → Int) : Int :=
  432 * quadFn 4 M_Glob (fun k => sumList rows (fun I => if idxGlob I = k then v I else 0)) +
  432 * sumRange (pow3 n) (fun z =>
    quadFn 6 M_Pt (fun k => sumList rows (fun I => if idxPt n I z = k then v I else 0))) +
  216 * sumRange (pow3 n) (fun d =>
    if d = 0 then 0 else
    quadFn 3 M_Dir (fun k => sumList rows (fun I => if idxDir n I d = k then v I else 0))) +
  432 * sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
    if u = w then 0 else
    quadFn 18 M_Op (fun k => sumList rows (fun I => if idxOp n I u w = k then v I else 0)))) +
  36 * sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
    if u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u then 0 else
    quadFn 2 M_Fl (fun k => sumList rows (fun I => if idxFl n I u w = k then v I else 0)))) +
  72 * sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b =>
    if a = b then 0 else
    quadFn 3 M_RL (fun k => sumList rows (fun I => if idxRL n I a b = k then v I else 0)))) +
  sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b => sumRange (pow3 n) (fun c =>
    if a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b then 0 else
    quadFn 72 M_RP (fun k => sumList rows (fun I => if idxRP n I a b c = k then v I else 0)))))

theorem Q_total_nonneg (n : Nat) (rows : List (List Nat)) (v : List Nat → Int) :
    0 ≤ Q_total n rows v := by
  unfold Q_total
  refine Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact Int.mul_nonneg (by decide) (psd_Glob _)
  · exact Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => psd_Pt _))
  · exact Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => by split; exact Int.le_refl 0; exact psd_Dir _))
  · exact Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by split; exact Int.le_refl 0; exact psd_Op _)))
  · exact Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by split; exact Int.le_refl 0; exact psd_Fl _)))
  · exact Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by split; exact Int.le_refl 0; exact psd_RL _)))
  · exact sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by split; exact Int.le_refl 0; exact psd_RP _)))

def M_pad (d : Nat) (M : Nat → Nat → Int) (i j : Nat) : Int :=
  if i < d ∧ j < d then M i j else 0

theorem quadFn_ind_expand_pad (d : Nat) (M : Nat → Nat → Int)
    (rows : List (List Nat)) (idx : List Nat → Nat) (v : List Nat → Int) :
    quadFn d M (fun k => sumList rows (fun I => if idx I = k then v I else 0)) =
    sumList rows (fun I => sumList rows (fun J => M_pad d M (idx I) (idx J) * v I * v J)) := by
  have heq : quadFn d M (fun k => sumList rows (fun I => if idx I = k then v I else 0)) =
      quadFn d (M_pad d M) (fun k => sumList rows (fun I => if idx I = k then v I else 0)) := by
    unfold quadFn M_pad
    exact sumRange_congr (fun a ha => sumRange_congr (fun b hb => by simp [ha, hb]))
  rw [heq]
  have h1 : quadFn d (M_pad d M) (fun k => sumList rows (fun I => if idx I = k then v I else 0)) =
      sumList rows (fun I => sumList rows (fun J =>
        sumRange d (fun a => sumRange d (fun b =>
          if idx I = a then (if idx J = b then M_pad d M a b * v I * v J else 0) else 0)))) := by
    unfold quadFn
    have ha : sumRange d (fun a => sumRange d (fun b =>
        M_pad d M a b * sumList rows (fun I => if idx I = a then v I else 0) *
                        sumList rows (fun J => if idx J = b then v J else 0))) =
      sumRange d (fun a => sumRange d (fun b => sumList rows (fun I => sumList rows (fun J =>
        if idx I = a then (if idx J = b then M_pad d M a b * v I * v J else 0) else 0)))) :=
      sumRange_congr (fun a _ => sumRange_congr (fun b _ => by
        rw [← sumList_mul_left (M_pad d M a b), ← sumList_mul_right]
        exact sumList_congr (fun I _ => by
          rw [← sumList_mul_left]
          exact sumList_congr (fun J _ => by
            by_cases hI : idx I = a <;> by_cases hJ : idx J = b <;> simp [hI, hJ, Int.mul_assoc]))))
    rw [ha]
    have s1 := sumRange_congr (n := d) (fun a _ => sumRange_sumList_swap d rows (fun b I =>
      sumList rows (fun J => if idx I = a then (if idx J = b then M_pad d M a b * v I * v J else 0) else 0)))
    rw [s1, sumRange_sumList_swap]
    exact sumList_congr (fun I _ => by
      have s2 := sumRange_congr (n := d) (fun a _ => sumRange_sumList_swap d rows (fun b J =>
        if idx I = a then (if idx J = b then M_pad d M a b * v I * v J else 0) else 0))
      rw [s2, sumRange_sumList_swap])
  rw [h1]
  exact sumList_congr (fun I _ => sumList_congr (fun J _ => by
    by_cases hIlt : idx I < d
    · by_cases hJlt : idx J < d
      · have hinner : ∀ a, sumRange d (fun b =>
            if idx I = a then (if idx J = b then M_pad d M a b * v I * v J else 0) else 0) =
          if a = idx I then M_pad d M (idx I) (idx J) * v I * v J else 0 := by
          intro a
          by_cases ha : a = idx I
          · subst ha; rw [ite_eq_left rfl]
            have hc : sumRange d (fun b => if idx I = idx I then (if idx J = b then M_pad d M (idx I) b * v I * v J else 0) else 0) =
                sumRange d (fun b => if b = idx J then M_pad d M (idx I) (idx J) * v I * v J else 0) :=
              sumRange_congr (fun b _ => by
                rw [ite_eq_left rfl]
                by_cases hb : b = idx J
                · subst hb; simp
                · rw [ite_eq_right (fun h => hb h.symm), ite_eq_right hb])
            rw [hc, sumRange_single hJlt]
          · rw [ite_eq_right ha]
            exact sumRange_eq_zero (fun b _ => ite_eq_right (fun h => ha h.symm))
        rw [sumRange_congr (fun a _ => hinner a), sumRange_single hIlt]
      · simp only [M_pad, hJlt, and_false, ite_false, Int.zero_mul]
        exact sumRange_eq_zero (fun a _ => sumRange_eq_zero (fun b hb => by
          have : idx J ≠ b := by omega
          simp [this]))
    · simp only [M_pad, hIlt, false_and, ite_false, Int.zero_mul]
      exact sumRange_eq_zero (fun a ha => sumRange_eq_zero (fun _ _ => by
        have : idx I ≠ a := by omega
        simp [this]))))

/-- Expanded `(I, J)` kernel of `Q_total` on `F_3^n`. -/
def K_total (n : Nat) (I J : List Nat) : Int :=
  432 * M_pad 4 M_Glob (idxGlob I) (idxGlob J) +
  432 * sumRange (pow3 n) (fun z => M_pad 6 M_Pt (idxPt n I z) (idxPt n J z)) +
  216 * sumRange (pow3 n) (fun d => if d = 0 then 0 else M_pad 3 M_Dir (idxDir n I d) (idxDir n J d)) +
  432 * sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
    if u = w then 0 else M_pad 18 M_Op (idxOp n I u w) (idxOp n J u w))) +
  36 * sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
    if u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u then 0 else M_pad 2 M_Fl (idxFl n I u w) (idxFl n J u w))) +
  72 * sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b =>
    if a = b then 0 else M_pad 3 M_RL (idxRL n I a b) (idxRL n J a b))) +
  sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b => sumRange (pow3 n) (fun c =>
    if a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b then 0 else M_pad 72 M_RP (idxRP n I a b c) (idxRP n J a b c))))

private theorem sumRange_ite_expand {m : Nat} (p : Nat → Prop) [DecidablePred p]
    (rows : List (List Nat)) (f : Nat → List Nat → List Nat → Int) (v : List Nat → Int) :
    sumRange m (fun x => if p x then sumList rows (fun I => sumList rows (fun J => f x I J * v I * v J)) else 0) =
    sumList rows (fun I => sumList rows (fun J => sumRange m (fun x => if p x then f x I J else 0) * v I * v J)) := by
  have h1 : sumRange m (fun x => if p x then sumList rows (fun I => sumList rows (fun J => f x I J * v I * v J)) else 0) =
      sumRange m (fun x => sumList rows (fun I => sumList rows (fun J => (if p x then f x I J else 0) * v I * v J))) :=
    sumRange_congr (fun x _ => by
      by_cases hx : p x
      · simp [hx]
      · simp only [hx, ite_false, Int.zero_mul]
        have hz : ∀ {α : Type} (L : List α), sumList L (fun _ => (0 : Int)) = 0 := by
          intro α L; induction L with | nil => rfl | cons _ _ ihL => simp [sumList, ihL]
        have h1 : sumList rows (fun _ => sumList rows (fun _ => (0 : Int))) = sumList rows (fun _ => (0 : Int)) :=
          sumList_congr (fun _ _ => hz rows)
        rw [h1, hz rows])
  rw [h1, sumRange_sumList_swap]
  exact sumList_congr (fun I _ => by
    rw [sumRange_sumList_swap]
    exact sumList_congr (fun J _ => by rw [sumRange_mul_right, sumRange_mul_right]))

theorem Q_total_eq_kernel (n : Nat) (rows : List (List Nat)) (v : List Nat → Int) :
    Q_total n rows v = sumList rows (fun I => sumList rows (fun J => K_total n I J * v I * v J)) := by
  unfold Q_total K_total
  -- Expand each of the 7 terms into `sumList rows (fun I => sumList rows (fun J => T_r I J * v I * v J))`
  have t1 : 432 * quadFn 4 M_Glob (fun k => sumList rows (fun I => if idxGlob I = k then v I else 0)) =
      sumList rows (fun I => sumList rows (fun J => (432 * M_pad 4 M_Glob (idxGlob I) (idxGlob J)) * v I * v J)) := by
    rw [quadFn_ind_expand_pad, ← sumList_mul_left]
    exact sumList_congr (fun I _ => by rw [← sumList_mul_left]; exact sumList_congr (fun J _ => by rw [← Int.mul_assoc, ← Int.mul_assoc]))
  have t2 : 432 * sumRange (pow3 n) (fun z => quadFn 6 M_Pt (fun k => sumList rows (fun I => if idxPt n I z = k then v I else 0))) =
      sumList rows (fun I => sumList rows (fun J => (432 * sumRange (pow3 n) (fun z => M_pad 6 M_Pt (idxPt n I z) (idxPt n J z))) * v I * v J)) := by
    have h := sumRange_congr (n := pow3 n) (fun z _ => quadFn_ind_expand_pad 6 M_Pt rows (fun I => idxPt n I z) v)
    rw [h, sumRange_sumList_swap, ← sumList_mul_left]
    exact sumList_congr (fun I _ => by
      rw [sumRange_sumList_swap, ← sumList_mul_left]
      exact sumList_congr (fun J _ => by rw [sumRange_mul_right, sumRange_mul_right, ← Int.mul_assoc, ← Int.mul_assoc]))
  have t3 : 216 * sumRange (pow3 n) (fun d => if d = 0 then 0 else
        quadFn 3 M_Dir (fun k => sumList rows (fun I => if idxDir n I d = k then v I else 0))) =
      sumList rows (fun I => sumList rows (fun J =>
        (216 * sumRange (pow3 n) (fun d => if d = 0 then 0 else M_pad 3 M_Dir (idxDir n I d) (idxDir n J d))) * v I * v J)) := by
    have h0 : sumRange (pow3 n) (fun d => if d = 0 then 0 else
          quadFn 3 M_Dir (fun k => sumList rows (fun I => if idxDir n I d = k then v I else 0))) =
        sumRange (pow3 n) (fun d => if d ≠ 0 then
          sumList rows (fun I => sumList rows (fun J => M_pad 3 M_Dir (idxDir n I d) (idxDir n J d) * v I * v J)) else 0) :=
      sumRange_congr (fun d _ => by
        by_cases hd : d = 0
        · simp [hd]
        · simp [hd, quadFn_ind_expand_pad])
    rw [h0, sumRange_ite_expand, ← sumList_mul_left]
    exact sumList_congr (fun I _ => by
      rw [← sumList_mul_left]
      exact sumList_congr (fun J _ => by
        rw [← Int.mul_assoc, ← Int.mul_assoc]
        congr 3; exact sumRange_congr (fun d _ => by by_cases hd : d = 0 <;> simp [hd])))
  have t4 : 432 * sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w => if u = w then 0 else
        quadFn 18 M_Op (fun k => sumList rows (fun I => if idxOp n I u w = k then v I else 0)))) =
      sumList rows (fun I => sumList rows (fun J =>
        (432 * sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
          if u = w then 0 else M_pad 18 M_Op (idxOp n I u w) (idxOp n J u w)))) * v I * v J)) := by
    have hu : sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w => if u = w then 0 else
          quadFn 18 M_Op (fun k => sumList rows (fun I => if idxOp n I u w = k then v I else 0)))) =
        sumRange (pow3 n) (fun u => sumList rows (fun I => sumList rows (fun J =>
          sumRange (pow3 n) (fun w => if u ≠ w then M_pad 18 M_Op (idxOp n I u w) (idxOp n J u w) else 0) * v I * v J))) :=
      sumRange_congr (fun u _ => by
        have hw : sumRange (pow3 n) (fun w => if u = w then 0 else
              quadFn 18 M_Op (fun k => sumList rows (fun I => if idxOp n I u w = k then v I else 0))) =
            sumRange (pow3 n) (fun w => if u ≠ w then
              sumList rows (fun I => sumList rows (fun J => M_pad 18 M_Op (idxOp n I u w) (idxOp n J u w) * v I * v J)) else 0) :=
          sumRange_congr (fun w _ => by by_cases h : u = w <;> simp [h, quadFn_ind_expand_pad])
        rw [hw, sumRange_ite_expand])
    rw [hu, sumRange_sumList_swap, ← sumList_mul_left]
    exact sumList_congr (fun I _ => by
      rw [sumRange_sumList_swap, ← sumList_mul_left]
      exact sumList_congr (fun J _ => by
        rw [sumRange_mul_right, sumRange_mul_right, ← Int.mul_assoc, ← Int.mul_assoc]
        congr 3; exact sumRange_congr (fun u _ => sumRange_congr (fun w _ => by by_cases h : u = w <;> simp [h]))))
  have t5 : 36 * sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
        if u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u then 0 else
        quadFn 2 M_Fl (fun k => sumList rows (fun I => if idxFl n I u w = k then v I else 0)))) =
      sumList rows (fun I => sumList rows (fun J =>
        (36 * sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
          if u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u then 0 else M_pad 2 M_Fl (idxFl n I u w) (idxFl n J u w)))) * v I * v J)) := by
    have hu : sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
          if u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u then 0 else
          quadFn 2 M_Fl (fun k => sumList rows (fun I => if idxFl n I u w = k then v I else 0)))) =
        sumRange (pow3 n) (fun u => sumList rows (fun I => sumList rows (fun J =>
          sumRange (pow3 n) (fun w => if ¬ (u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u) then M_pad 2 M_Fl (idxFl n I u w) (idxFl n J u w) else 0) * v I * v J))) :=
      sumRange_congr (fun u _ => by
        have hw : sumRange (pow3 n) (fun w => if u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u then 0 else
              quadFn 2 M_Fl (fun k => sumList rows (fun I => if idxFl n I u w = k then v I else 0))) =
            sumRange (pow3 n) (fun w => if ¬ (u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u) then
              sumList rows (fun I => sumList rows (fun J => M_pad 2 M_Fl (idxFl n I u w) (idxFl n J u w) * v I * v J)) else 0) :=
          sumRange_congr (fun w _ => by by_cases h : u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u <;> simp [h, quadFn_ind_expand_pad])
        rw [hw, sumRange_ite_expand])
    rw [hu, sumRange_sumList_swap, ← sumList_mul_left]
    exact sumList_congr (fun I _ => by
      rw [sumRange_sumList_swap, ← sumList_mul_left]
      exact sumList_congr (fun J _ => by
        rw [sumRange_mul_right, sumRange_mul_right, ← Int.mul_assoc, ← Int.mul_assoc]
        congr 3; exact sumRange_congr (fun u _ => sumRange_congr (fun w _ => by
          by_cases h : u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u <;> simp [h]))))
  have t6 : 72 * sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b => if a = b then 0 else
        quadFn 3 M_RL (fun k => sumList rows (fun I => if idxRL n I a b = k then v I else 0)))) =
      sumList rows (fun I => sumList rows (fun J =>
        (72 * sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b =>
          if a = b then 0 else M_pad 3 M_RL (idxRL n I a b) (idxRL n J a b)))) * v I * v J)) := by
    have ha : sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b => if a = b then 0 else
          quadFn 3 M_RL (fun k => sumList rows (fun I => if idxRL n I a b = k then v I else 0)))) =
        sumRange (pow3 n) (fun a => sumList rows (fun I => sumList rows (fun J =>
          sumRange (pow3 n) (fun b => if a ≠ b then M_pad 3 M_RL (idxRL n I a b) (idxRL n J a b) else 0) * v I * v J))) :=
      sumRange_congr (fun a _ => by
        have hb : sumRange (pow3 n) (fun b => if a = b then 0 else
              quadFn 3 M_RL (fun k => sumList rows (fun I => if idxRL n I a b = k then v I else 0))) =
            sumRange (pow3 n) (fun b => if a ≠ b then
              sumList rows (fun I => sumList rows (fun J => M_pad 3 M_RL (idxRL n I a b) (idxRL n J a b) * v I * v J)) else 0) :=
          sumRange_congr (fun b _ => by by_cases h : a = b <;> simp [h, quadFn_ind_expand_pad])
        rw [hb, sumRange_ite_expand])
    rw [ha, sumRange_sumList_swap, ← sumList_mul_left]
    exact sumList_congr (fun I _ => by
      rw [sumRange_sumList_swap, ← sumList_mul_left]
      exact sumList_congr (fun J _ => by
        rw [sumRange_mul_right, sumRange_mul_right, ← Int.mul_assoc, ← Int.mul_assoc]
        congr 3; exact sumRange_congr (fun a _ => sumRange_congr (fun b _ => by by_cases h : a = b <;> simp [h]))))
  have t7 : sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b => sumRange (pow3 n) (fun c =>
        if a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b then 0 else
        quadFn 72 M_RP (fun k => sumList rows (fun I => if idxRP n I a b c = k then v I else 0))))) =
      sumList rows (fun I => sumList rows (fun J =>
        (sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b => sumRange (pow3 n) (fun c =>
          if a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b then 0 else M_pad 72 M_RP (idxRP n I a b c) (idxRP n J a b c))))) * v I * v J)) := by
    have hab : sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b => sumRange (pow3 n) (fun c =>
          if a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b then 0 else
          quadFn 72 M_RP (fun k => sumList rows (fun I => if idxRP n I a b c = k then v I else 0))))) =
        sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b => sumList rows (fun I => sumList rows (fun J =>
          sumRange (pow3 n) (fun c => if ¬ (a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b) then
            M_pad 72 M_RP (idxRP n I a b c) (idxRP n J a b c) else 0) * v I * v J)))) :=
      sumRange_congr (fun a _ => sumRange_congr (fun b _ => by
        have hc : sumRange (pow3 n) (fun c => if a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b then 0 else
              quadFn 72 M_RP (fun k => sumList rows (fun I => if idxRP n I a b c = k then v I else 0))) =
            sumRange (pow3 n) (fun c => if ¬ (a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b) then
              sumList rows (fun I => sumList rows (fun J => M_pad 72 M_RP (idxRP n I a b c) (idxRP n J a b c) * v I * v J)) else 0) :=
          sumRange_congr (fun c _ => by by_cases h : a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b <;> simp [h, quadFn_ind_expand_pad])
        rw [hc, sumRange_ite_expand]))
    rw [hab]
    have ha2 : sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b => sumList rows (fun I => sumList rows (fun J =>
          sumRange (pow3 n) (fun c => if ¬ (a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b) then
            M_pad 72 M_RP (idxRP n I a b c) (idxRP n J a b c) else 0) * v I * v J)))) =
        sumRange (pow3 n) (fun a => sumList rows (fun I => sumList rows (fun J =>
          sumRange (pow3 n) (fun b => sumRange (pow3 n) (fun c =>
            if a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b then 0 else M_pad 72 M_RP (idxRP n I a b c) (idxRP n J a b c))) * v I * v J))) :=
      sumRange_congr (fun a _ => by
        rw [sumRange_sumList_swap]
        exact sumList_congr (fun I _ => by
          rw [sumRange_sumList_swap]
          exact sumList_congr (fun J _ => by
            rw [sumRange_mul_right, sumRange_mul_right]
            congr 2; exact sumRange_congr (fun b _ => sumRange_congr (fun c _ => by
              by_cases h : a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b <;> simp [h])))))
    rw [ha2, sumRange_sumList_swap]
    exact sumList_congr (fun I _ => by
      rw [sumRange_sumList_swap]
      exact sumList_congr (fun J _ => by rw [sumRange_mul_right, sumRange_mul_right]))
  rw [t1, t2, t3, t4, t5, t6, t7]
  repeat rw [← sumList_add]
  exact sumList_congr (fun I _ => by
    repeat rw [← sumList_add]
    exact sumList_congr (fun J _ => by repeat rw [Int.add_mul]))

/-! ## Section 4. `insertSorted` Set Canonicality, `kerCountAux` Affine Invariance & `M_RP` 432-Frame Invariance -/

def isSortedStrict : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ isSortedStrict (y :: rest)

private theorem isSortedStrict_tail {x : Nat} {xs : List Nat} (h : isSortedStrict (x :: xs)) :
    isSortedStrict xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

private theorem isSortedStrict_head_lt {x : Nat} {xs : List Nat} (h : isSortedStrict (x :: xs)) :
    ∀ z ∈ xs, x < z := by
  induction xs generalizing x with
  | nil => intro z hz; cases hz
  | cons y ys ih =>
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 z hz)

private theorem isSortedStrict_nodup {L : List Nat} (h : isSortedStrict L) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons]
    refine ⟨fun hmem => Nat.lt_irrefl x (isSortedStrict_head_lt h x hmem), ih (isSortedStrict_tail h)⟩

private theorem isSortedStrict_eq_of_same_mem {L1 L2 : List Nat}
    (h1 : isSortedStrict L1) (h2 : isSortedStrict L2)
    (heq : ∀ x, x ∈ L1 ↔ x ∈ L2) : L1 = L2 := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons y ys => exact absurd ((heq y).mpr (by simp)) (by simp)
  | cons x xs ih =>
    cases L2 with
    | nil => exact absurd ((heq x).mp (by simp)) (by simp)
    | cons y ys =>
      have hxy : x = y := by
        have hx2 : x ∈ y :: ys := (heq x).mp (by simp)
        have hy1 : y ∈ x :: xs := (heq y).mpr (by simp)
        simp only [List.mem_cons] at hx2 hy1
        rcases hx2 with rfl | hx2
        · rfl
        · rcases hy1 with rfl | hy1
          · rfl
          · have := isSortedStrict_head_lt h2 x hx2
            have := isSortedStrict_head_lt h1 y hy1
            omega
      subst hxy
      congr 1
      apply ih (isSortedStrict_tail h1) (isSortedStrict_tail h2)
      intro z
      constructor
      · intro hz
        have hlt := isSortedStrict_head_lt h1 z hz
        have hmem := (heq z).mp (List.mem_cons_of_mem x hz)
        simp only [List.mem_cons] at hmem
        exact hmem.resolve_left (by omega)
      · intro hz
        have hlt := isSortedStrict_head_lt h2 z hz
        have hmem := (heq z).mpr (List.mem_cons_of_mem x hz)
        simp only [List.mem_cons] at hmem
        exact hmem.resolve_left (by omega)

private theorem insertSorted_mem (x : Nat) (L : List Nat) (z : Nat) :
    z ∈ insertSorted x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    split
    · simp [List.mem_cons]
    · split
      · rename_i hxy
        have : x = y := beq_iff_eq.mp hxy
        subst this; simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h0); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h0)
        · rintro (rfl | rfl | h0); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h0)

private theorem insertSorted_sorted (x : Nat) {L : List Nat} (h : isSortedStrict L) :
    isSortedStrict (insertSorted x L) := by
  induction L with
  | nil => trivial
  | cons y ys ih =>
    unfold insertSorted
    split
    · exact ⟨by assumption, h⟩
    · split
      · exact h
      · rename_i hlt heq
        have hyx : y < x := by
          have hne : x ≠ y := fun h0 => heq (beq_iff_eq.mpr h0)
          omega
        cases ys with
        | nil => exact ⟨hyx, trivial⟩
        | cons w ws =>
          have hih := ih h.2
          unfold insertSorted at hih ⊢
          by_cases hxw : x < w
          · simp only [hxw, ite_true] at hih ⊢; exact ⟨hyx, hih⟩
          · simp only [hxw, ite_false] at hih ⊢
            by_cases hxe : (x == w) = true
            · simp only [hxe, ite_true] at hih ⊢; exact ⟨h.1, hih⟩
            · simp only [hxe] at hih ⊢; exact ⟨h.1, hih⟩

private theorem foldr_insertSorted_mem (S : List Nat) (z : Nat) :
    z ∈ S.foldr insertSorted [] ↔ z ∈ S := by
  induction S with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, insertSorted_mem, ih, List.mem_cons]

private theorem foldr_insertSorted_sorted (S : List Nat) :
    isSortedStrict (S.foldr insertSorted []) := by
  induction S with
  | nil => trivial
  | cons x xs ih => exact insertSorted_sorted x ih

theorem foldr_insertSorted_eq_of_same_mem {S1 S2 : List Nat}
    (h : ∀ x, x ∈ S1 ↔ x ∈ S2) :
    S1.foldr insertSorted [] = S2.foldr insertSorted [] :=
  isSortedStrict_eq_of_same_mem (foldr_insertSorted_sorted S1) (foldr_insertSorted_sorted S2)
    (fun z => by rw [foldr_insertSorted_mem, foldr_insertSorted_mem, h])

theorem unionDedup_comm (I J : List Nat) : unionDedup I J = unionDedup J I :=
  foldr_insertSorted_eq_of_same_mem (fun x => by simp [List.mem_append, or_comm])

theorem HasAffineLine_congr {n : Nat} {S1 S2 : List Nat} (h : ∀ x, x ∈ S1 ↔ x ∈ S2) :
    HasAffineLine n S1 = HasAffineLine n S2 := by
  unfold HasAffineLine
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, hb, hne, ht⟩
    exact ⟨a, (h a).mp ha, b, (h b).mp hb, hne, (h _).mp ht⟩
  · rintro ⟨a, ha, b, hb, hne, ht⟩
    exact ⟨a, (h a).mpr ha, b, (h b).mpr hb, hne, (h _).mpr ht⟩

theorem muCap3_vanish_line (n : Nat) (S : List Nat) (h : HasAffineLine n S = true) :
    muCap3 n S = 0 := by
  unfold muCap3 classifyCapOrbit classifyCapOrbitFromDedup
  have h1 : HasAffineLine n (S.foldr insertSorted []) = true := by
    rw [HasAffineLine_congr (foldr_insertSorted_mem S)]; exact h
  rw [h1]; rfl

theorem muCap3_symm_union (n : Nat) (I J : List Nat) :
    muCap3 n (unionDedup I J) = muCap3 n (unionDedup J I) := by
  rw [unionDedup_comm]

theorem kerCountAux_swap (n a b : Nat) (us : List Nat) (sMod accVec wt : Nat) :
    kerCountAux n (a :: b :: us) sMod accVec wt =
    kerCountAux n (b :: a :: us) sMod accVec wt := by
  simp only [kerCountAux]
  have hs11 : ((sMod + 1) % 3 + 1) % 3 = ((sMod + 1) % 3 + 1) % 3 := rfl
  have hs12 : ((sMod + 1) % 3 + 2) % 3 = ((sMod + 2) % 3 + 1) % 3 := by omega
  have hs21 : ((sMod + 2) % 3 + 1) % 3 = ((sMod + 1) % 3 + 2) % 3 := by omega
  have ha11 : f3Add n (f3Add n accVec a) b = f3Add n (f3Add n accVec b) a := by
    rw [f3Add_assoc, f3Add_comm n a b, ← f3Add_assoc]
  have ha12 : f3Add n (f3Add n accVec a) (f3Neg n b) = f3Add n (f3Add n accVec (f3Neg n b)) a := by
    rw [f3Add_assoc, f3Add_comm n a (f3Neg n b), ← f3Add_assoc]
  have ha21 : f3Add n (f3Add n accVec (f3Neg n a)) b = f3Add n (f3Add n accVec b) (f3Neg n a) := by
    rw [f3Add_assoc, f3Add_comm n (f3Neg n a) b, ← f3Add_assoc]
  have ha22 : f3Add n (f3Add n accVec (f3Neg n a)) (f3Neg n b) =
      f3Add n (f3Add n accVec (f3Neg n b)) (f3Neg n a) := by
    rw [f3Add_assoc, f3Add_comm n (f3Neg n a) (f3Neg n b), ← f3Add_assoc]
  rw [hs12, ha11, ha12, ha21, ha22]
  -- All 9 sub-tuples now match pairwise; additions commute!
  generalize kerCountAux n us sMod accVec wt = p00
  generalize kerCountAux n us ((sMod + 1) % 3) (f3Add n accVec b) (wt + 1) = p01
  generalize kerCountAux n us ((sMod + 2) % 3) (f3Add n accVec (f3Neg n b)) (wt + 1) = p02
  generalize kerCountAux n us ((sMod + 1) % 3) (f3Add n accVec a) (wt + 1) = p10
  generalize kerCountAux n us (((sMod + 1) % 3 + 1) % 3) (f3Add n (f3Add n accVec b) a) (wt + 1 + 1) = p11
  generalize kerCountAux n us (((sMod + 2) % 3 + 1) % 3) (f3Add n (f3Add n accVec (f3Neg n b)) a) (wt + 1 + 1) = p12
  generalize kerCountAux n us ((sMod + 2) % 3) (f3Add n accVec (f3Neg n a)) (wt + 1) = p20
  generalize kerCountAux n us (((sMod + 2) % 3 + 1) % 3) (f3Add n (f3Add n accVec b) (f3Neg n a)) (wt + 1 + 1) = p21
  generalize kerCountAux n us (((sMod + 2) % 3 + 2) % 3) (f3Add n (f3Add n accVec (f3Neg n b)) (f3Neg n a)) (wt + 1 + 1) = p22
  rcases p00 with ⟨t00, a00, b00⟩; rcases p01 with ⟨t01, a01, b01⟩; rcases p02 with ⟨t02, a02, b02⟩
  rcases p10 with ⟨t10, a10, b10⟩; rcases p11 with ⟨t11, a11, b11⟩; rcases p12 with ⟨t12, a12, b12⟩
  rcases p20 with ⟨t20, a20, b20⟩; rcases p21 with ⟨t21, a21, b21⟩; rcases p22 with ⟨t22, a22, b22⟩
  simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega⟩

theorem kerCountAux_perm {n : Nat} {U1 U2 : List Nat} (hp : List.Perm U1 U2) :
    ∀ sMod accVec wt, kerCountAux n U1 sMod accVec wt = kerCountAux n U2 sMod accVec wt := by
  induction hp with
  | nil => intro _ _ _; rfl
  | cons x _ ih =>
    intro sMod accVec wt
    simp only [kerCountAux, ih]
  | swap x y l => intro sMod accVec wt; exact kerCountAux_swap n y x l sMod accVec wt
  | trans _ _ ih1 ih2 => intro sMod accVec wt; rw [ih1, ih2]

private theorem perm_of_nodup_same_mem {L1 L2 : List Nat}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (heq : ∀ x, x ∈ L1 ↔ x ∈ L2) : List.Perm L1 L2 := by
  exact (List.perm_ext_iff_of_nodup h1 h2).mpr heq

theorem kerCountAux_affMap {n p0 : Nat} {B : List Nat} (hli : LinIndep n B) (hp0 : p0 < pow3 n)
    (U' : List Nat) (hU' : ∀ x ∈ U', x < pow3 B.length) :
    ∀ sMod accR wt, accR < pow3 B.length →
    kerCountAux n (U'.map (affMap n p0 B)) sMod (f3Add n (f3Smul n sMod p0) (linComb n B accR)) wt =
    kerCountAux B.length U' sMod accR wt := by
  induction U' with
  | nil =>
    intro sMod accR wt hacc
    simp only [List.map_nil, kerCountAux]
    by_cases hs : sMod % 3 == 0
    · simp only [hs, Bool.true_and]
      have hsm0 : f3Smul n sMod p0 = 0 := by unfold f3Smul; rw [beq_iff_eq.mp hs] ; rfl
      rw [hsm0, f3Add_zero_left n _ (linComb_lt n B accR)]
      have hiff : (linComb n B accR == 0) = (accR == 0) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact ⟨fun h0 => hli.2 accR hacc h0, fun h0 => by subst h0; exact linComb_zero n B⟩
      rw [hiff]
    · simp [hs]
  | cons u us ih =>
    intro sMod accR wt hacc
    have hu : u < pow3 B.length := hU' u (by simp)
    have hus : ∀ x ∈ us, x < pow3 B.length := fun x hx => hU' x (by simp [hx])
    simp only [List.map_cons, kerCountAux]
    have h0 := ih hus sMod accR wt hacc
    have hadd1 : f3Add n (f3Add n (f3Smul n sMod p0) (linComb n B accR)) (affMap n p0 B u) =
        f3Add n (f3Smul n ((sMod + 1) % 3) p0) (linComb n B (f3Add B.length accR u)) := by
      unfold affMap
      rw [linComb_add n B hli.1]
      have hsm1 : f3Smul n ((sMod + 1) % 3) p0 = f3Add n (f3Smul n sMod p0) p0 := by
        have h := f3Smul_add_coeff n sMod 1 p0 hp0
        have hm1 : f3Smul n 1 p0 = p0 := by unfold f3Smul; simp [Nat.mod_eq_of_lt hp0]
        rw [hm1] at h
        have hmod : f3Smul n ((sMod + 1) % 3) p0 = f3Smul n (sMod + 1) p0 := by unfold f3Smul; rw [Nat.mod_mod]
        rw [hmod, h]
      rw [hsm1, f3Add_assoc, ← f3Add_assoc n (linComb n B accR), f3Add_comm n (linComb n B accR) p0,
          f3Add_assoc n p0, ← f3Add_assoc]
    have hadd2 : f3Add n (f3Add n (f3Smul n sMod p0) (linComb n B accR)) (f3Neg n (affMap n p0 B u)) =
        f3Add n (f3Smul n ((sMod + 2) % 3) p0) (linComb n B (f3Add B.length accR (f3Neg B.length u))) := by
      unfold affMap
      rw [f3Neg_add, linComb_add n B hli.1, linComb_neg n B hli.1]
      have hsm2 : f3Smul n ((sMod + 2) % 3) p0 = f3Add n (f3Smul n sMod p0) (f3Neg n p0) := by
        have h := f3Smul_add_coeff n sMod 2 p0 hp0
        have hm2 : f3Smul n 2 p0 = f3Neg n p0 := rfl
        rw [hm2] at h
        have hmod : f3Smul n ((sMod + 2) % 3) p0 = f3Smul n (sMod + 2) p0 := by unfold f3Smul; rw [Nat.mod_mod]
        rw [hmod, h]
      rw [hsm2, f3Add_assoc, ← f3Add_assoc n (linComb n B accR), f3Add_comm n (linComb n B accR) (f3Neg n p0),
          f3Add_assoc n (f3Neg n p0), ← f3Add_assoc]
    have h1 := ih hus ((sMod + 1) % 3) (f3Add B.length accR u) (wt + 1) (f3Add_lt B.length accR u)
    have h2 := ih hus ((sMod + 2) % 3) (f3Add B.length accR (f3Neg B.length u)) (wt + 1)
      (f3Add_lt B.length accR (f3Neg B.length u))
    rw [h0, hadd1, h1, hadd2, h2]

theorem kerCountAux_embed {r m : Nat} (hrm : r ≤ m) (U : List Nat) (hU : ∀ x ∈ U, x < pow3 r) :
    ∀ sMod acc wt, acc < pow3 r →
    kerCountAux m U sMod acc wt = kerCountAux r U sMod acc wt := by
  induction U with
  | nil => intro _ _ _ _; rfl
  | cons u us ih =>
    intro sMod acc wt hacc
    have hu : u < pow3 r := hU u (by simp)
    have hus : ∀ x ∈ us, x < pow3 r := fun x hx => hU x (by simp [hx])
    simp only [kerCountAux]
    rw [f3Add_embed hrm hacc hu, f3Neg_embed hrm hu, f3Add_embed hrm hacc (f3Neg_lt r u),
        ih hus sMod acc wt hacc,
        ih hus ((sMod + 1) % 3) (f3Add r acc u) (wt + 1) (f3Add_lt r acc u),
        ih hus ((sMod + 2) % 3) (f3Add r acc (f3Neg r u)) (wt + 1) (f3Add_lt r acc (f3Neg r u))]

private theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy => hinj x (by simp [hx]) y (by simp [hy]) hxy)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hba⟩
    exact hnd.1 (hinj b (by simp [hb]) a (by simp) hba ▸ hb)

theorem classifyCapOrbit_affMap {n p0 : Nat} {B : List Nat} (hli : LinIndep n B)
    (hp0 : p0 < pow3 n) (hr5 : B.length ≤ 5) (S' : List Nat) (hS' : ∀ x ∈ S', x < pow3 B.length) :
    classifyCapOrbit n (S'.map (affMap n p0 B)) = classifyCapOrbit 5 S' := by
  let U' := S'.foldr insertSorted []
  have hU'_sorted : isSortedStrict U' := foldr_insertSorted_sorted S'
  have hU'_nd : U'.Nodup := isSortedStrict_nodup hU'_sorted
  have hU'_lt : ∀ x ∈ U', x < pow3 B.length := fun x hx => hS' x ((foldr_insertSorted_mem S' x).mp hx)
  let U := (S'.map (affMap n p0 B)).foldr insertSorted []
  have hU_sorted : isSortedStrict U := foldr_insertSorted_sorted _
  have hU_nd : U.Nodup := isSortedStrict_nodup hU_sorted
  have hmap_nd : (U'.map (affMap n p0 B)).Nodup :=
    nodup_map_of_inj_on hU'_nd (fun x hx y hy hxy => affMap_inj hli (hU'_lt x hx) (hU'_lt y hy) hxy)
  have hmem : ∀ z, z ∈ U ↔ z ∈ U'.map (affMap n p0 B) := by
    intro z
    rw [foldr_insertSorted_mem, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, (foldr_insertSorted_mem S' x).mpr hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, (foldr_insertSorted_mem S' x).mp hx, rfl⟩
  have hperm : List.Perm U (U'.map (affMap n p0 B)) := perm_of_nodup_same_mem hU_nd hmap_nd hmem
  have hlen : U.length = U'.length := by rw [hperm.length_eq, List.length_map]
  have hline : HasAffineLine n U = HasAffineLine 5 U' := by
    rw [HasAffineLine_congr hmem]
    unfold HasAffineLine
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hne, ⟨c, hc, hce⟩⟩
      refine ⟨a, ha, b, hb, fun hab => hne (by rw [hab]), ?_⟩
      rw [affMap_third hli.1] at hce
      have hce' : c = f3Third B.length a b := affMap_inj hli (hU'_lt c hc) (f3Third_lt B.length a b) hce
      rw [f3Third_embed hr5 (hU'_lt a ha) (hU'_lt b hb), ← hce']; exact hc
    · rintro ⟨a, ha, b, hb, hne, ht⟩
      refine ⟨affMap n p0 B a, ⟨a, ha, rfl⟩, affMap n p0 B b, ⟨b, hb, rfl⟩,
              fun hab => hne (affMap_inj hli (hU'_lt a ha) (hU'_lt b hb) hab), ?_⟩
      rw [f3Third_embed hr5 (hU'_lt a ha) (hU'_lt b hb)] at ht
      exact ⟨f3Third B.length a b, ht, (affMap_third hli.1 a b).symm⟩
  have hker : kerCountAux n U 0 0 0 = kerCountAux 5 U' 0 0 0 := by
    rw [kerCountAux_perm hperm]
    have hz0 : f3Add n (f3Smul n 0 p0) (linComb n B 0) = 0 := by
      simp [f3Smul, linComb_zero, f3Add_zero_left n 0 (pow3_pos n)]
    have haff := kerCountAux_affMap hli hp0 U' hU'_lt 0 0 0 (pow3_pos B.length)
    rw [hz0] at haff
    rw [haff, ← kerCountAux_embed hr5 U' hU'_lt 0 0 0 (pow3_pos B.length)]
  change classifyCapOrbitFromDedup n U = classifyCapOrbitFromDedup 5 U'
  unfold classifyCapOrbitFromDedup
  rw [hline, hlen, hker]

/-! ## Section 4B. Matrix Symmetry, Fast `M_RP` 432-Frame Invariance, & `Lasserre3CapSetPairs` Bridge -/

private theorem M_Glob_sym : checkAll2 4 (fun i j => decide (M_Glob i j = M_Glob j i)) = true := by decide
private theorem M_Pt_sym : checkAll2 6 (fun i j => decide (M_Pt i j = M_Pt j i)) = true := by decide
private theorem M_Dir_sym : checkAll2 3 (fun i j => decide (M_Dir i j = M_Dir j i)) = true := by decide
private theorem M_Op_sym : checkAll2 18 (fun i j => decide (M_Op i j = M_Op j i)) = true := by decide
private theorem M_Fl_sym : checkAll2 2 (fun i j => decide (M_Fl i j = M_Fl j i)) = true := by decide
private theorem M_RL_sym : checkAll2 3 (fun i j => decide (M_RL i j = M_RL j i)) = true := by decide

private theorem K_tab_RP_sym :
    checkAll2 8 (fun a b => checkAll1 9 (fun d =>
      decide (K_tab_RP a b d = K_tab_RP b a (subF32 0 d)))) = true := by decide

private theorem subF32_flip :
    checkAll2 9 (fun si sj => decide (subF32 0 (subF32 sj si) = subF32 si sj)) = true := by decide

private theorem triOrb_lt_8_b : ∀ i, i < 72 → triOrb i < 8 := by
  have h : checkAll1 72 (fun i => decide (triOrb i < 8)) = true := by decide
  exact fun i hi => of_decide_eq_true (checkAll1_spec h i hi)

private theorem triShift_lt_9_b : ∀ i, i < 72 → triShift i < 9 := by
  have h : checkAll1 72 (fun i => decide (triShift i < 9)) = true := by decide
  exact fun i hi => of_decide_eq_true (checkAll1_spec h i hi)

private theorem M_RP_sym_entry (i j : Nat) (hi : i < 72) (hj : j < 72) : M_RP i j = M_RP j i := by
  unfold M_RP M_RP_div
  congr 1
  have hai := triOrb_lt_8_b i hi; have haj := triOrb_lt_8_b j hj
  have hsi := triShift_lt_9_b i hi; have hsj := triShift_lt_9_b j hj
  have hdlt : subF32 (triShift j) (triShift i) < 9 := by unfold subF32; omega
  have h1 := of_decide_eq_true (checkAll1_spec (checkAll2_spec K_tab_RP_sym (triOrb i) (triOrb j) hai haj) _ hdlt)
  have h2 := of_decide_eq_true (checkAll2_spec subF32_flip (triShift i) (triShift j) hsi hsj)
  rw [h1, h2]

private theorem M_pad_sym_fn {d : Nat} {M : Nat → Nat → Int}
    (hsym : ∀ i j, i < d → j < d → M i j = M j i) (i j : Nat) :
    M_pad d M i j = M_pad d M j i := by
  unfold M_pad
  by_cases hi : i < d
  · by_cases hj : j < d
    · simp only [hi, hj, and_self, ite_true]; exact hsym i j hi hj
    · simp [hi, hj]
  · simp [hi]

private theorem M_pad_sym {d : Nat} {M : Nat → Nat → Int}
    (hsym : checkAll2 d (fun i j => decide (M i j = M j i)) = true) (i j : Nat) :
    M_pad d M i j = M_pad d M j i :=
  M_pad_sym_fn (fun i j hi hj => of_decide_eq_true (checkAll2_spec hsym i j hi hj)) i j

theorem K_total_symm (n : Nat) (I J : List Nat) : K_total n I J = K_total n J I := by
  unfold K_total
  rw [M_pad_sym M_Glob_sym]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  · congr 1; exact sumRange_congr (fun z _ => M_pad_sym M_Pt_sym _ _)
  · congr 1; exact sumRange_congr (fun d _ => by split; rfl; exact M_pad_sym M_Dir_sym _ _)
  · congr 1; exact sumRange_congr (fun u _ => sumRange_congr (fun w _ => by split; rfl; exact M_pad_sym M_Op_sym _ _))
  · congr 1; exact sumRange_congr (fun u _ => sumRange_congr (fun w _ => by split; rfl; exact M_pad_sym M_Fl_sym _ _))
  · congr 1; exact sumRange_congr (fun a _ => sumRange_congr (fun b _ => by split; rfl; exact M_pad_sym M_RL_sym _ _))
  · exact sumRange_congr (fun a _ => sumRange_congr (fun b _ => sumRange_congr (fun c _ => by
      split; rfl; exact M_pad_sym_fn M_RP_sym_entry _ _)))

/-! ### `M_RP` 432-Frame Invariance on `F_3^2` (`9`-Shift × `3`-Generator `GL(2, 3)`) -/

def isFrame2 (a b c : Nat) : Bool :=
  a < 9 && b < 9 && c < 9 && a != b && a != c && b != c && c != f3Third 2 a b

def genPt2 : Nat → Nat → Nat
  | 0, p => (p / 3) + 3 * (p % 3)
  | 1, p => ((2 * (p % 3)) % 3) + 3 * (p / 3)
  | _, p => (((p % 3) + (p / 3)) % 3) + 3 * (p / 3)

def applyWord2 : List Nat → Nat → Nat
  | [], p => p
  | g :: gs, p => applyWord2 gs (genPt2 g p)

def glWord2 (u v : Nat) : List Nat :=
  match u with
  | 1 => match v with | 3 => [] | 4 => [2, 2] | 5 => [2] | 6 => [0, 1, 0] | 7 => [2, 0, 1, 0] | 8 => [0, 1, 0, 2] | _ => []
  | 2 => match v with | 3 => [1] | 4 => [1, 2] | 5 => [2, 1] | 6 => [0, 1, 0, 1] | 7 => [0, 1, 0, 1, 2] | 8 => [0, 1, 0, 2, 1] | _ => []
  | 3 => match v with | 1 => [0] | 2 => [1, 0] | 4 => [0, 2, 2] | 5 => [1, 0, 2, 2] | 7 => [0, 2] | 8 => [1, 0, 2] | _ => []
  | 4 => match v with | 1 => [2, 2, 0] | 2 => [1, 2, 0] | 3 => [0, 2, 2, 0] | 5 => [0, 1, 2, 0, 2] | 6 => [0, 1, 2, 0] | 7 => [1, 2, 0, 2] | _ => []
  | 5 => match v with | 1 => [2, 0] | 2 => [2, 1, 0] | 3 => [0, 2, 0, 1] | 4 => [2, 1, 0, 2, 2] | 6 => [2, 1, 0, 2] | 8 => [2, 0, 2] | _ => []
  | 6 => match v with | 1 => [0, 1] | 2 => [1, 0, 1] | 4 => [0, 1, 2] | 5 => [1, 0, 1, 2] | 7 => [0, 2, 1] | 8 => [1, 0, 2, 1] | _ => []
  | 7 => match v with | 1 => [2, 0, 1] | 2 => [2, 1, 0, 1] | 3 => [0, 2, 0] | 4 => [1, 2, 0, 2, 0] | 6 => [0, 2, 1, 0] | 8 => [0, 2, 0, 2] | _ => []
  | 8 => match v with | 1 => [2, 2, 0, 1] | 2 => [1, 2, 0, 1] | 3 => [1, 0, 2, 0] | 5 => [2, 0, 2, 0] | 6 => [0, 1, 2, 0, 1] | 7 => [0, 2, 0, 2, 0] | _ => []
  | _ => []

def shiftTri2 (s t : Nat) : Nat :=
  let (p0, p1, p2) := triF32 t
  let (s0, s1, s2) := sort3 (f3Add 2 p0 s) (f3Add 2 p1 s) (f3Add 2 p2 s)
  triF32Idx s0 s1 s2

def actGenTri2 (g t : Nat) : Nat :=
  let (p0, p1, p2) := triF32 t
  let (s0, s1, s2) := sort3 (genPt2 g p0) (genPt2 g p1) (genPt2 g p2)
  triF32Idx s0 s1 s2

def actWordTri2 : List Nat → Nat → Nat
  | [], t => t
  | g :: gs, t => actWordTri2 gs (actGenTri2 g t)

def orbRepIdx2 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 14 | 7 => 15 | _ => 0

private theorem shiftTri2_orb_shift :
    checkAll1 9 (fun s => checkAll1 72 (fun t =>
      decide (triOrb (shiftTri2 s t) = triOrb t ∧
              triShift (shiftTri2 s t) = f3Add 2 (triShift t) s ∧
              shiftTri2 s t < 72))) = true := by decide

private theorem subF32_add_cancel :
    checkAll1 9 (fun s => checkAll2 9 (fun si sj =>
      decide (subF32 (f3Add 2 sj s) (f3Add 2 si s) = subF32 sj si))) = true := by decide

private theorem M_RP_div_shift_inv (s i j : Nat) (hs : s < 9) (hi : i < 72) (hj : j < 72) :
    M_RP_div (shiftTri2 s i) (shiftTri2 s j) = M_RP_div i j := by
  have h1 := of_decide_eq_true (checkAll1_spec (checkAll1_spec shiftTri2_orb_shift s hs) i hi)
  have h2 := of_decide_eq_true (checkAll1_spec (checkAll1_spec shiftTri2_orb_shift s hs) j hj)
  unfold M_RP_div
  rw [h1.1, h1.2.1, h2.1, h2.2.1]
  have hsub := of_decide_eq_true (checkAll2_spec (checkAll1_spec subF32_add_cancel s hs)
    (triShift i) (triShift j) (triShift_lt_9_b i hi) (triShift_lt_9_b j hj))
  rw [hsub]

private theorem orbRepIdx2_spec :
    checkAll1 72 (fun i =>
      decide (shiftTri2 (f3Neg 2 (triShift i)) i = orbRepIdx2 (triOrb i) ∧
              orbRepIdx2 (triOrb i) < 72)) = true := by decide

private theorem gen_tri_lt_and_shift :
    checkAll1 3 (fun g => checkAll1 72 (fun i =>
      decide (actGenTri2 g i < 72 ∧
              checkAll1 9 (fun s =>
                decide (actGenTri2 g (shiftTri2 s i) = shiftTri2 (genPt2 g s) (actGenTri2 g i))) = true))) = true := by decide

private theorem gen_M_RP_div_on_reps :
    checkAll1 3 (fun g => checkAll1 8 (fun a => checkAll1 72 (fun j =>
      decide (M_RP_div (actGenTri2 g (orbRepIdx2 a)) (actGenTri2 g j) = M_RP_div (orbRepIdx2 a) j)))) = true := by decide

private theorem genPt2_lt (g p : Nat) (hp : p < 9) : genPt2 g p < 9 := by
  match g with
  | 0 => simp only [genPt2]; omega
  | 1 => simp only [genPt2]; omega
  | _ + 2 => simp only [genPt2]; omega

private theorem M_RP_div_gen_inv (g i j : Nat) (hg : g < 3) (hi : i < 72) (hj : j < 72) :
    M_RP_div (actGenTri2 g i) (actGenTri2 g j) = M_RP_div i j := by
  let s := f3Neg 2 (triShift i)
  have hs : s < 9 := f3Neg_lt 2 _
  have hgs : genPt2 g s < 9 := genPt2_lt g s hs
  have hgi : actGenTri2 g i < 72 := (of_decide_eq_true (checkAll1_spec (checkAll1_spec gen_tri_lt_and_shift g hg) i hi)).1
  have hgj : actGenTri2 g j < 72 := (of_decide_eq_true (checkAll1_spec (checkAll1_spec gen_tri_lt_and_shift g hg) j hj)).1
  have hsh_i := of_decide_eq_true (checkAll1_spec
    (of_decide_eq_true (checkAll1_spec (checkAll1_spec gen_tri_lt_and_shift g hg) i hi)).2 s hs)
  have hsh_j := of_decide_eq_true (checkAll1_spec
    (of_decide_eq_true (checkAll1_spec (checkAll1_spec gen_tri_lt_and_shift g hg) j hj)).2 s hs)
  have hrep := of_decide_eq_true (checkAll1_spec orbRepIdx2_spec i hi)
  have hsj_lt : shiftTri2 s j < 72 := (of_decide_eq_true (checkAll1_spec (checkAll1_spec shiftTri2_orb_shift s hs) j hj)).2.2
  calc M_RP_div (actGenTri2 g i) (actGenTri2 g j)
      = M_RP_div (shiftTri2 (genPt2 g s) (actGenTri2 g i)) (shiftTri2 (genPt2 g s) (actGenTri2 g j)) :=
        (M_RP_div_shift_inv (genPt2 g s) _ _ hgs hgi hgj).symm
    _ = M_RP_div (actGenTri2 g (shiftTri2 s i)) (actGenTri2 g (shiftTri2 s j)) := by rw [← hsh_i, ← hsh_j]
    _ = M_RP_div (actGenTri2 g (orbRepIdx2 (triOrb i))) (actGenTri2 g (shiftTri2 s j)) := by rw [hrep.1]
    _ = M_RP_div (orbRepIdx2 (triOrb i)) (shiftTri2 s j) :=
        of_decide_eq_true (checkAll1_spec (checkAll1_spec (checkAll1_spec gen_M_RP_div_on_reps g hg) (triOrb i) (triOrb_lt_8_b i hi)) _ hsj_lt)
    _ = M_RP_div (shiftTri2 s i) (shiftTri2 s j) := by rw [← hrep.1]
    _ = M_RP_div i j := M_RP_div_shift_inv s i j hs hi hj

private theorem M_RP_div_word_inv (w : List Nat) (hw : ∀ g ∈ w, g < 3) :
    ∀ i j, i < 72 → j < 72 →
      M_RP_div (actWordTri2 w i) (actWordTri2 w j) = M_RP_div i j ∧
      actWordTri2 w i < 72 ∧ actWordTri2 w j < 72 := by
  induction w with
  | nil => intro i j hi hj; exact ⟨rfl, hi, hj⟩
  | cons g gs ih =>
    intro i j hi hj
    have hg : g < 3 := hw g (by simp)
    have hgs : ∀ x ∈ gs, x < 3 := fun x hx => hw x (by simp [hx])
    have hgi : actGenTri2 g i < 72 := (of_decide_eq_true (checkAll1_spec (checkAll1_spec gen_tri_lt_and_shift g hg) i hi)).1
    have hgj : actGenTri2 g j < 72 := (of_decide_eq_true (checkAll1_spec (checkAll1_spec gen_tri_lt_and_shift g hg) j hj)).1
    have hrec := ih hgs (actGenTri2 g i) (actGenTri2 g j) hgi hgj
    refine ⟨?_, hrec.2.1, hrec.2.2⟩
    simp only [actWordTri2]
    rw [hrec.1, M_RP_div_gen_inv g i j hg hi hj]

private theorem sort3_comm12 (a b c : Nat) : sort3 a b c = sort3 b a c := by
  unfold sort3
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp only [h1, h2, ite_true, ite_false]
  · have : a = b := by omega
    subst this; rfl
  · omega

private theorem sort3_comm23 (a b c : Nat) : sort3 a b c = sort3 a c b := by
  unfold sort3
  by_cases hab : a ≤ b
  · by_cases hac : a ≤ c
    · simp only [hab, hac, ite_true]
      by_cases hca : c ≤ a
      · have h1 : a = c := by omega
        subst h1
        have hba : b ≤ a ↔ a = b := by omega
        by_cases h2 : b ≤ a
        · have : a = b := by omega
          subst this; simp
        · simp [h2]
      · by_cases hba : b ≤ a
        · have h1 : a = b := by omega
          subst h1
          simp [hca]
        · simp only [hca, hba, ite_false]
          by_cases hcb : c ≤ b
          · by_cases hbc : b ≤ c
            · have : b = c := by omega
              subst this; simp
            · simp [hcb, hbc]
          · have hbc : b ≤ c := by omega
            simp [hcb, hbc]
    · have hca : c ≤ a := by omega
      have hba : ¬ (b ≤ c) := by omega
      have hba2 : ¬ (b ≤ a) ∨ a = b := by omega
      simp only [hab, hac, hca, hba, ite_true, ite_false]
      by_cases hba' : b ≤ a
      · have : a = b := by omega
        subst this; simp
      · simp [hba']
  · by_cases hac : a ≤ c
    · have hba : b ≤ a := by omega
      have hca : ¬ (c ≤ b) := by omega
      have hca2 : ¬ (c ≤ a) ∨ a = c := by omega
      simp only [hab, hac, hba, hca, ite_true, ite_false]
      by_cases hca' : c ≤ a
      · have : a = c := by omega
        subst this; simp
      · simp [hca']
    · have hca : c ≤ a := by omega
      have hba : b ≤ a := by omega
      simp only [hab, hac, ite_false]
      by_cases hcb : c ≤ b
      · by_cases hbc : b ≤ c
        · have : b = c := by omega
          subst this; simp
        · simp [hcb, hbc, hba]
      · have hbc : b ≤ c := by omega
        simp [hcb, hbc, hca]

private theorem sort3_map_sort3 (f : Nat → Nat) (a b c : Nat) :
    sort3 (f (sort3 a b c).1) (f (sort3 a b c).2.1) (f (sort3 a b c).2.2) =
    sort3 (f a) (f b) (f c) := by
  by_cases h1 : a ≤ b
  · by_cases h2 : c ≤ a
    · have hs : sort3 a b c = (c, a, b) := by unfold sort3; simp [h1, h2]
      rw [hs]; dsimp only
      rw [sort3_comm12 (f c), sort3_comm23 (f a)]
    · by_cases h3 : c ≤ b
      · have hs : sort3 a b c = (a, c, b) := by unfold sort3; simp [h1, h2, h3]
        rw [hs]; dsimp only
        exact sort3_comm23 (f a) (f c) (f b)
      · have hs : sort3 a b c = (a, b, c) := by unfold sort3; simp [h1, h2, h3]
        rw [hs]
  · by_cases h2 : c ≤ b
    · have hs : sort3 a b c = (c, b, a) := by unfold sort3; simp [h1, h2]
      rw [hs]; dsimp only
      rw [sort3_comm23 (f c), sort3_comm12 (f c), sort3_comm23 (f a)]
    · by_cases h3 : c ≤ a
      · have hs : sort3 a b c = (b, c, a) := by unfold sort3; simp [h1, h2, h3]
        rw [hs]; dsimp only
        rw [sort3_comm23 (f b), sort3_comm12 (f b)]
      · have hs : sort3 a b c = (b, a, c) := by unfold sort3; simp [h1, h2, h3]
        rw [hs]; dsimp only
        exact sort3_comm12 (f b) (f a) (f c)

private theorem triF32_actGenTri2_spec :
    checkAll1 3 (fun g => checkAll1 72 (fun t =>
      let (a, b, c) := triF32 t
      decide (triF32 (actGenTri2 g t) = sort3 (genPt2 g a) (genPt2 g b) (genPt2 g c)))) = true := by decide

private theorem triF32_roundtrip_72 :
    checkAll1 72 (fun t =>
      let (a, b, c) := triF32 t
      decide (a < 9 ∧ b < 9 ∧ c < 9 ∧ a < b ∧ b < c ∧ triF32Idx a b c = t)) = true := by decide

private theorem actWordTri2_triF32 (w : List Nat) (hw : ∀ g ∈ w, g < 3) :
    ∀ t, t < 72 →
      triF32 (actWordTri2 w t) =
      sort3 (applyWord2 w (triF32 t).1) (applyWord2 w (triF32 t).2.1) (applyWord2 w (triF32 t).2.2) := by
  induction w with
  | nil =>
    intro t ht
    simp only [actWordTri2, applyWord2]
    have hrt : (triF32 t).1 < 9 ∧ (triF32 t).2.1 < 9 ∧ (triF32 t).2.2 < 9 ∧
        (triF32 t).1 < (triF32 t).2.1 ∧ (triF32 t).2.1 < (triF32 t).2.2 ∧
        triF32Idx (triF32 t).1 (triF32 t).2.1 (triF32 t).2.2 = t :=
      of_decide_eq_true (checkAll1_spec triF32_roundtrip_72 t ht)
    rcases htri : triF32 t with ⟨a, b, c⟩
    rw [htri] at hrt
    dsimp only at hrt
    rcases hrt with ⟨_, _, _, hab, hbc, _⟩
    unfold sort3
    have h1 : a ≤ b := by omega
    have h2 : ¬ (c ≤ a) := by omega
    have h3 : ¬ (c ≤ b) := by omega
    simp [h1, h2, h3]
  | cons g gs ih =>
    intro t ht
    have hg : g < 3 := hw g (by simp)
    have hgs : ∀ x ∈ gs, x < 3 := fun x hx => hw x (by simp [hx])
    have hgt : actGenTri2 g t < 72 := (of_decide_eq_true (checkAll1_spec (checkAll1_spec gen_tri_lt_and_shift g hg) t ht)).1
    simp only [actWordTri2, applyWord2]
    rw [ih hgs (actGenTri2 g t) hgt]
    have hstep := of_decide_eq_true (checkAll1_spec (checkAll1_spec triF32_actGenTri2_spec g hg) t ht)
    rw [hstep]
    exact sort3_map_sort3 (applyWord2 gs) _ _ _

private theorem glWord2_valid :
    checkAll1 9 (fun u => checkAll1 9 (fun v =>
      decide ((glWord2 u v).all (fun g => decide (g < 3)) = true))) = true := by decide

private theorem glWord2_on_basis :
    checkAll1 9 (fun u => checkAll1 9 (fun v =>
      if u == 0 || v == 0 || v == u || v == f3Neg 2 u then true
      else decide (applyWord2 (glWord2 u v) 0 = 0 ∧
                   applyWord2 (glWord2 u v) u = 1 ∧
                   applyWord2 (glWord2 u v) v = 3 ∧
                   dirPt 2 u v (applyWord2 (glWord2 u v) 1) = 1 ∧
                   dirPt 2 u v (applyWord2 (glWord2 u v) 3) = 3))) = true := by decide

private theorem genPt2_add :
    checkAll1 3 (fun g => checkAll2 9 (fun x y =>
      decide (genPt2 g (f3Add 2 x y) = f3Add 2 (genPt2 g x) (genPt2 g y)))) = true := by decide

private theorem applyWord2_add (w : List Nat) (hw : ∀ g ∈ w, g < 3) :
    ∀ x y, x < 9 → y < 9 →
      applyWord2 w (f3Add 2 x y) = f3Add 2 (applyWord2 w x) (applyWord2 w y) ∧ applyWord2 w x < 9 := by
  induction w with
  | nil => intro x y hx _; exact ⟨rfl, hx⟩
  | cons g gs ih =>
    intro x y hx hy
    have hg : g < 3 := hw g (by simp)
    have hgs : ∀ z ∈ gs, z < 3 := fun z hz => hw z (by simp [hz])
    have hgx : genPt2 g x < 9 := genPt2_lt g x hx
    have hgy : genPt2 g y < 9 := genPt2_lt g y hy
    have hstep := of_decide_eq_true (checkAll2_spec (checkAll1_spec genPt2_add g hg) x y hx hy)
    simp only [applyWord2, hstep]
    exact ih hgs (genPt2 g x) (genPt2 g y) hgx hgy

private theorem f32_add_linear_eq {f : Nat → Nat}
    (hadd : ∀ x y, x < 9 → y < 9 → f (f3Add 2 x y) = f3Add 2 (f x) (f y))
    (h0 : f 0 = 0) (h1 : f 1 = 1) (h3 : f 3 = 3) :
    ∀ x, x < 9 → f x = x := by
  have h2 : f 2 = 2 := by
    have : f (f3Add 2 1 1) = f3Add 2 (f 1) (f 1) := hadd 1 1 (by decide) (by decide)
    rw [h1] at this; exact this
  have h6 : f 6 = 6 := by
    have : f (f3Add 2 3 3) = f3Add 2 (f 3) (f 3) := hadd 3 3 (by decide) (by decide)
    rw [h3] at this; exact this
  have h4 : f 4 = 4 := by
    have : f (f3Add 2 1 3) = f3Add 2 (f 1) (f 3) := hadd 1 3 (by decide) (by decide)
    rw [h1, h3] at this; exact this
  have h5 : f 5 = 5 := by
    have : f (f3Add 2 2 3) = f3Add 2 (f 2) (f 3) := hadd 2 3 (by decide) (by decide)
    rw [h2, h3] at this; exact this
  have h7 : f 7 = 7 := by
    have : f (f3Add 2 1 6) = f3Add 2 (f 1) (f 6) := hadd 1 6 (by decide) (by decide)
    rw [h1, h6] at this; exact this
  have h8 : f 8 = 8 := by
    have : f (f3Add 2 2 6) = f3Add 2 (f 2) (f 6) := hadd 2 6 (by decide) (by decide)
    rw [h2, h6] at this; exact this
  intro x hx
  match x with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | _ + 9 => omega

private theorem dirPt2_add (u v x y : Nat) (hu : u < 9) (hv : v < 9) (hx : x < 9) (hy : y < 9) :
    dirPt 2 u v (f3Add 2 x y) = f3Add 2 (dirPt 2 u v x) (dirPt 2 u v y) := by
  have hlin : ∀ k, k < 9 → dirPt 2 u v k = linComb 2 [u, v] k := by
    intro k hk
    simp only [dirPt, linComb]
    have hdiv : k / 3 < 3 := by omega
    have hmod : (k / 3) % 3 = k / 3 := Nat.mod_eq_of_lt hdiv
    rw [hmod, f3Add_zero_right 2 _ (f3Smul_lt 2 _ _)]
  rw [hlin (f3Add 2 x y) (f3Add_lt 2 x y), hlin x hx, hlin y hy]
  exact linComb_add 2 [u, v] (fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption) x y

private theorem findPlaneIdx_f32_eq_shift_word (a b c : Nat) (hfr : isFrame2 a b c = true) :
    ∀ p, p < 9 →
      findPlaneIdx 2 a b c p =
      f3Add 2 (applyWord2 (glWord2 (f3Sub 2 b a) (f3Sub 2 c a)) p)
              (f3Neg 2 (applyWord2 (glWord2 (f3Sub 2 b a) (f3Sub 2 c a)) a)) := by
  have hfr' := hfr
  unfold isFrame2 at hfr'
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hfr'
  rcases hfr' with ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hac⟩, hbc⟩, hth⟩
  let u := f3Sub 2 b a; let v := f3Sub 2 c a; let w := glWord2 u v
  have hu : u < 9 := f3Sub_lt 2 b a
  have hv : v < 9 := f3Sub_lt 2 c a
  have hw_all : ∀ g ∈ w, g < 3 := by
    have h1 := of_decide_eq_true (checkAll1_spec (checkAll1_spec glWord2_valid u hu) v hv)
    rw [List.all_eq_true] at h1
    intro g hg; exact of_decide_eq_true (h1 g hg)
  have huv_ok : ¬ ((u == 0 || v == 0 || v == u || v == f3Neg 2 u) = true) := by
    intro hm
    simp only [Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with ((h0 | h0) | h0) | h0
    · exact hab ((f3Sub_eq_zero_iff hb ha).mp h0).symm
    · exact hac ((f3Sub_eq_zero_iff hc ha).mp h0).symm
    · have := congrArg (fun t => f3Add 2 t a) h0
      rw [f3Add_sub_cancel 2 c a hc, f3Add_sub_cancel 2 b a hb] at this
      exact hbc this.symm
    · have h1 : f3Add 2 (f3Sub 2 c a) (f3Sub 2 b a) = 0 := by
        change f3Add 2 v u = 0; rw [h0, f3Add_comm, f3Add_neg_self]
      have h2 : f3Add 2 (f3Add 2 a b) c = 0 := by
        have hstep : f3Add 2 (f3Sub 2 c a) (f3Sub 2 b a) = f3Add 2 (f3Add 2 a b) c := by
          unfold f3Sub
          have hna : f3Add 2 (f3Neg 2 a) (f3Neg 2 a) = a := by
            rw [← f3Neg_eq_add_self, f3Neg_neg 2 a ha]
          calc f3Add 2 (f3Add 2 c (f3Neg 2 a)) (f3Add 2 b (f3Neg 2 a))
              = f3Add 2 (f3Add 2 (f3Neg 2 a) (f3Neg 2 a)) (f3Add 2 b c) := by
                rw [f3Add_assoc, ← f3Add_assoc 2 (f3Neg 2 a) b, f3Add_comm 2 (f3Neg 2 a) b,
                    f3Add_assoc 2 b (f3Neg 2 a), ← f3Add_assoc 2 c b, f3Add_comm 2 c b,
                    f3Add_comm 2 (f3Add 2 b c)]
            _ = f3Add 2 a (f3Add 2 b c) := by rw [hna]
            _ = f3Add 2 (f3Add 2 a b) c := (f3Add_assoc 2 a b c).symm
        rw [← hstep]; exact h1
      exact hth ((f3Third_eq_iff hc).mp h2)
  have hbas : applyWord2 w 0 = 0 ∧ applyWord2 w u = 1 ∧ applyWord2 w v = 3 ∧
      dirPt 2 u v (applyWord2 w 1) = 1 ∧ dirPt 2 u v (applyWord2 w 3) = 3 := by
    have h1 := checkAll1_spec (checkAll1_spec glWord2_on_basis u hu) v hv
    simp only [huv_ok] at h1
    exact of_decide_eq_true h1
  have hinv : ∀ k, k < 9 → applyWord2 w (dirPt 2 u v k) = k :=
    f32_add_linear_eq
      (fun x y hx hy => by
        rw [dirPt2_add u v x y hu hv hx hy]
        exact (applyWord2_add w hw_all _ _ (f3Add_lt 2 _ _) (f3Add_lt 2 _ _)).1)
      (by have hd0 : dirPt 2 u v 0 = 0 := by simp [dirPt, f3Smul, f3Add_zero_left 2 0 (pow3_pos 2)]
          rw [hd0]; exact hbas.1)
      (by have hd1 : dirPt 2 u v 1 = u := by
            have hu' : u < pow3 2 := hu
            simp only [dirPt, f3Smul, Nat.mod_eq_of_lt hu', f3Add_zero_right 2 u hu']
          rw [hd1]; exact hbas.2.1)
      (by have hd3 : dirPt 2 u v 3 = v := by
            have hv' : v < pow3 2 := hv
            simp only [dirPt, f3Smul, Nat.mod_eq_of_lt hv', f3Add_zero_left 2 v hv']
          rw [hd3]; exact hbas.2.2.1)
  have hsurj : ∀ x, x < 9 → dirPt 2 u v (applyWord2 w x) = x :=
    f32_add_linear_eq
      (fun x y hx hy => by
        have hwa := applyWord2_add w hw_all x y hx hy
        have hwy := (applyWord2_add w hw_all y x hy hx).2
        rw [hwa.1, dirPt2_add u v _ _ hu hv hwa.2 hwy])
      (by rw [hbas.1]; simp [dirPt, f3Smul, f3Add_zero_left 2 0 (pow3_pos 2)])
      hbas.2.2.2.1
      hbas.2.2.2.2
  have hpinj : ∀ k1 k2, k1 < 9 → k2 < 9 → planePt 2 a b c k1 = planePt 2 a b c k2 → k1 = k2 := by
    intro k1 k2 hk1 hk2 heq
    have hdir : dirPt 2 u v k1 = dirPt 2 u v k2 :=
      f3Add_cancel_left (f3Add_lt 2 _ _) (f3Add_lt 2 _ _) heq
    have := congrArg (applyWord2 w) hdir
    rw [hinv k1 hk1, hinv k2 hk2] at this
    exact this
  intro p hp
  let k0 := f3Add 2 (applyWord2 w p) (f3Neg 2 (applyWord2 w a))
  have hk0 : k0 < 9 := f3Add_lt 2 _ _
  have hhit : planePt 2 a b c k0 = p := by
    have hna_lt : f3Neg 2 a < 9 := f3Neg_lt 2 a
    have hneg_w : applyWord2 w (f3Neg 2 a) = f3Neg 2 (applyWord2 w a) := by
      have h0 : f3Add 2 (applyWord2 w a) (applyWord2 w (f3Neg 2 a)) = 0 := by
        rw [← (applyWord2_add w hw_all a (f3Neg 2 a) ha hna_lt).1, f3Add_neg_self]
        exact hbas.1
      exact f3Add_cancel_left (n := 2) (applyWord2_add w hw_all (f3Neg 2 a) a hna_lt ha).2 (f3Neg_lt 2 _)
        (by rw [h0, f3Add_neg_self])
    have hw_sub : applyWord2 w (f3Sub 2 p a) = k0 := by
      unfold f3Sub
      rw [(applyWord2_add w hw_all p (f3Neg 2 a) hp hna_lt).1, hneg_w]
    have hspa_lt : f3Sub 2 p a < 9 := f3Sub_lt 2 p a
    change f3Add 2 a (dirPt 2 u v k0) = p
    rw [← hw_sub, hsurj (f3Sub 2 p a) hspa_lt, f3Add_comm, f3Add_sub_cancel 2 p a hp]
  have hfind : ∀ m, m ≤ 9 → 9 - m ≤ k0 → findPlaneIdxAux 2 a b c p m = k0 := by
    intro m hm hlo
    induction m with
    | zero => omega
    | succ t ih =>
      unfold findPlaneIdxAux
      by_cases heq : 8 - t = k0
      · rw [heq, hhit]; simp only [beq_self_eq_true, ite_true]
      · have hne : (planePt 2 a b c (8 - t) == p) = false := by
          rw [beq_eq_false_iff_ne]
          intro hcol
          exact heq (hpinj (8 - t) k0 (by omega) hk0 (hcol.trans hhit.symm))
        rw [hne]; simp only [Bool.false_eq_true, ite_false]
        exact ih (by omega) (by omega)
  exact hfind 9 (Nat.le_refl 9) (by omega)

theorem M_RP_frame_inv_f32 (a b c j : Nat) (hfr : isFrame2 a b c = true) (hj : j < 72) :
    M_pad 72 M_RP (idxRP 2 [0, 1, 3] a b c) (idxRP 2 [(triF32 j).1, (triF32 j).2.1, (triF32 j).2.2] a b c) =
    M_RP 0 j := by
  have hfr' := hfr
  unfold isFrame2 at hfr'
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hfr'
  rcases hfr' with ⟨⟨⟨⟨⟨⟨ha, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  let u := f3Sub 2 b a; let v := f3Sub 2 c a; let w := glWord2 u v
  let sh := f3Neg 2 (applyWord2 w a)
  have hu : u < 9 := f3Sub_lt 2 b a; have hv : v < 9 := f3Sub_lt 2 c a
  have hsh : sh < 9 := f3Neg_lt 2 _
  have hw_all : ∀ g ∈ w, g < 3 := by
    have h1 := of_decide_eq_true (checkAll1_spec (checkAll1_spec glWord2_valid u hu) v hv)
    rw [List.all_eq_true] at h1
    intro g hg; exact of_decide_eq_true (h1 g hg)
  have hfp : ∀ p, p < 9 → findPlaneIdx 2 a b c p = f3Add 2 (applyWord2 w p) sh :=
    findPlaneIdx_f32_eq_shift_word a b c hfr
  have hidx_eq : ∀ t, t < 72 →
      idxRP 2 [(triF32 t).1, (triF32 t).2.1, (triF32 t).2.2] a b c = shiftTri2 sh (actWordTri2 w t) := by
    intro t ht
    have hrt : (triF32 t).1 < 9 ∧ (triF32 t).2.1 < 9 ∧ (triF32 t).2.2 < 9 ∧
        (triF32 t).1 < (triF32 t).2.1 ∧ (triF32 t).2.1 < (triF32 t).2.2 ∧
        triF32Idx (triF32 t).1 (triF32 t).2.1 (triF32 t).2.2 = t :=
      of_decide_eq_true (checkAll1_spec triF32_roundtrip_72 t ht)
    rcases htri : triF32 t with ⟨p0, p1, p2⟩
    rw [htri] at hrt
    dsimp only at hrt
    rcases hrt with ⟨hp0, hp1, hp2, _, _, _⟩
    dsimp only [idxRP]
    rw [hfp p0 hp0, hfp p1 hp1, hfp p2 hp2]
    have hlt0 : f3Add 2 (applyWord2 w p0) sh < 9 := f3Add_lt 2 _ _
    have hlt1 : f3Add 2 (applyWord2 w p1) sh < 9 := f3Add_lt 2 _ _
    have hlt2 : f3Add 2 (applyWord2 w p2) sh < 9 := f3Add_lt 2 _ _
    simp only [hlt0, hlt1, hlt2, decide_true, Bool.and_self, ite_true]
    unfold shiftTri2
    have hact := actWordTri2_triF32 w hw_all t ht
    rw [htri] at hact
    dsimp only at hact
    rw [hact]
    dsimp only
    rw [sort3_map_sort3 (fun x => f3Add 2 x sh) (applyWord2 w p0) (applyWord2 w p1) (applyWord2 w p2)]
  have h0 : idxRP 2 [0, 1, 3] a b c = shiftTri2 sh (actWordTri2 w 0) := hidx_eq 0 (by decide)
  have hj_eq : idxRP 2 [(triF32 j).1, (triF32 j).2.1, (triF32 j).2.2] a b c = shiftTri2 sh (actWordTri2 w j) :=
    hidx_eq j hj
  rw [h0, hj_eq]
  have hwinv := M_RP_div_word_inv w hw_all 0 j (by decide) hj
  have hlt_a : shiftTri2 sh (actWordTri2 w 0) < 72 :=
    (of_decide_eq_true (checkAll1_spec (checkAll1_spec shiftTri2_orb_shift sh hsh) _ hwinv.2.1)).2.2
  have hlt_b : shiftTri2 sh (actWordTri2 w j) < 72 :=
    (of_decide_eq_true (checkAll1_spec (checkAll1_spec shiftTri2_orb_shift sh hsh) _ hwinv.2.2)).2.2
  unfold M_pad M_RP
  simp only [hlt_a, hlt_b, and_self, ite_true]
  congr 1
  rw [M_RP_div_shift_inv sh _ _ hsh hwinv.2.1 hwinv.2.2, hwinv.1]

theorem sumRange_frames_432 (c : Int) :
    sumRange 9 (fun a => sumRange 9 (fun b => sumRange 9 (fun x =>
      if a = b ∨ a = x ∨ b = x ∨ x = f3Third 2 a b then 0 else c))) = 432 * c := by
  have hcnt : sumRange 9 (fun a => sumRange 9 (fun b => sumRange 9 (fun x =>
      if a = b ∨ a = x ∨ b = x ∨ x = f3Third 2 a b then (0 : Int) else 1))) = 432 := by decide
  rw [← hcnt, ← sumRange_mul_right]
  exact sumRange_congr (fun a _ => by
    rw [← sumRange_mul_right]
    exact sumRange_congr (fun b _ => by
      rw [← sumRange_mul_right]
      exact sumRange_congr (fun x _ => by split <;> simp)))

/-! ### Exact Bridge to `Lasserre3CapSetPairs` -/

theorem pow3P_eq_pow3 (r : Nat) : pow3P r = pow3 r := by
  induction r with
  | zero => rfl
  | succ k ih => simp [pow3P, pow3, ih]

theorem f3Add5_eq (x y : Nat) : f3Add5 x y = f3Add 5 x y := by
  dsimp only [f3Add5, f3Add]
  simp only [Nat.mul_zero, Nat.add_zero]

theorem f3Neg5_eq (x : Nat) : f3Neg5 x = f3Neg 5 x := by
  dsimp only [f3Neg5, f3Neg]
  simp only [Nat.mul_zero, Nat.add_zero]

theorem f3Sub5_eq (x y : Nat) : f3Sub5 x y = f3Sub 5 x y := by
  unfold f3Sub5 f3Sub; rw [f3Add5_eq, f3Neg5_eq]

theorem f3Third5_eq (x y : Nat) : f3Third5 x y = f3Third 5 x y := by
  unfold f3Third5 f3Third; rw [f3Add5_eq, f3Neg5_eq]

theorem insertSortedP_eq (x : Nat) (L : List Nat) : insertSortedP x L = insertSorted x L := by
  induction L with
  | nil => rfl
  | cons y ys ih => simp [insertSortedP, insertSorted, ih]

theorem unionDedupP_eq (I J : List Nat) : unionDedupP I J = unionDedup I J := by
  unfold unionDedupP unionDedup
  induction (I ++ J) with
  | nil => rfl
  | cons x xs ih => simp [insertSortedP_eq, ih]

theorem sumListP_eq {α : Type} (L : List α) (f : α → Int) : sumListP L f = sumList L f := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sumListP, sumList, ih]

theorem hasLine5_eq_HasAffineLine {U : List Nat} (hs : isSortedStrict U) (hlt : ∀ x ∈ U, x < 243) :
    hasLine5 U = HasAffineLine 5 U := by
  have haux : ∀ L : List Nat, isSortedStrict L → (∀ x ∈ L, x < 243) →
      (hasLine5Aux L = true ↔ ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L, a < b ∧ b < c ∧ f3Third 5 a b = c) := by
    intro L
    induction L with
    | nil =>
      intro _ _; simp [hasLine5Aux]
    | cons a rest ih =>
      intro hsr hltL
      simp only [hasLine5Aux, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, f3Third5_eq]
      rw [ih (isSortedStrict_tail hsr) (fun x hx => hltL x (by simp [hx]))]
      constructor
      · rintro (⟨b, hb, c, hc, hbc, ht⟩ | ⟨x, hx, y, hy, z, hz, hxy, hyz, ht⟩)
        · exact ⟨a, by simp, b, by simp [hb], c, by simp [hc], isSortedStrict_head_lt hsr b hb, hbc, ht⟩
        · exact ⟨x, by simp [hx], y, by simp [hy], z, by simp [hz], hxy, hyz, ht⟩
      · rintro ⟨x, hx, y, hy, z, hz, hxy, hyz, ht⟩
        simp only [List.mem_cons] at hx hy hz
        rcases hx with rfl | hx
        · rcases hy with rfl | hy
          · omega
          · rcases hz with rfl | hz
            · omega
            · exact Or.inl ⟨y, hy, z, hz, hyz, ht⟩
        · rcases hy with rfl | hy
          · have := isSortedStrict_head_lt hsr x hx; omega
          · rcases hz with rfl | hz
            · have := isSortedStrict_head_lt hsr x hx; omega
            · exact Or.inr ⟨x, hx, y, hy, z, hz, hxy, hyz, ht⟩
  apply Bool.eq_iff_iff.mpr
  rw [hasLine5, haux U hs hlt]
  unfold HasAffineLine
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hab, _, ht⟩
    exact ⟨a, ha, b, hb, by omega, ht.symm ▸ hc⟩
  · rintro ⟨a, ha, b, hb, hab, hc⟩
    let c := f3Third 5 a b
    have ha_lt : a < pow3 5 := hlt a ha
    have hb_lt : b < pow3 5 := hlt b hb
    have hc_lt : c < pow3 5 := f3Third_lt 5 a b
    have hca : c ≠ a := f3Third_ne_left ha_lt hb_lt hab
    have hcb : c ≠ b := f3Third_ne_right ha_lt hb_lt hab
    have hsum : f3Add 5 (f3Add 5 a b) c = 0 := (f3Third_eq_iff hc_lt).mpr rfl
    have perm3 : ∀ p q r, p ∈ U → q ∈ U → r ∈ U → p < pow3 5 → q < pow3 5 → r < pow3 5 →
        f3Add 5 (f3Add 5 p q) r = 0 → p ≠ q → p ≠ r → q ≠ r →
        ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x < y ∧ y < z ∧ f3Third 5 x y = z := by
      intro p q r hp hq hr hpl hql hrl hs0 hpq hpr hqr
      have ht_all : ∀ u v w, f3Add 5 (f3Add 5 u v) w = 0 → w < pow3 5 → f3Third 5 u v = w :=
        fun u v w h0 hw => ((f3Third_eq_iff hw).mp h0).symm
      have s1 : f3Add 5 (f3Add 5 p r) q = 0 := by rw [f3Add_assoc, f3Add_comm 5 r q, ← f3Add_assoc]; exact hs0
      have s2 : f3Add 5 (f3Add 5 q p) r = 0 := by rw [f3Add_comm 5 q p]; exact hs0
      have s3 : f3Add 5 (f3Add 5 q r) p = 0 := by rw [f3Add_assoc, f3Add_comm 5 r p, ← f3Add_assoc, f3Add_comm 5 q p]; exact hs0
      have s4 : f3Add 5 (f3Add 5 r p) q = 0 := by rw [f3Add_comm 5 r p]; exact s1
      have s5 : f3Add 5 (f3Add 5 r q) p = 0 := by rw [f3Add_comm 5 r q]; exact s3
      by_cases h1 : p < q
      · by_cases h2 : q < r
        · exact ⟨p, hp, q, hq, r, hr, h1, h2, ht_all p q r hs0 hrl⟩
        · by_cases h3 : p < r
          · exact ⟨p, hp, r, hr, q, hq, h3, by omega, ht_all p r q s1 hql⟩
          · exact ⟨r, hr, p, hp, q, hq, by omega, h1, ht_all r p q s4 hql⟩
      · by_cases h2 : p < r
        · exact ⟨q, hq, p, hp, r, hr, by omega, h2, ht_all q p r s2 hrl⟩
        · by_cases h3 : q < r
          · exact ⟨q, hq, r, hr, p, hp, h3, by omega, ht_all q r p s3 hpl⟩
          · exact ⟨r, hr, q, hq, p, hp, by omega, by omega, ht_all r q p s5 hpl⟩
    exact perm3 a b c ha hb hc ha_lt hb_lt hc_lt hsum hab hca.symm hcb.symm

def pack3 (t : Nat × Nat × Nat) : Nat := t.1 + 1000 * t.2.1 + 1000000 * t.2.2

theorem kerCountAux_mod (n : Nat) (U : List Nat) :
    ∀ sMod accVec wt, kerCountAux n U (sMod % 3) accVec wt = kerCountAux n U sMod accVec wt := by
  induction U with
  | nil => intro sMod accVec wt; simp [kerCountAux]
  | cons u us ih =>
    intro sMod accVec wt
    simp only [kerCountAux]
    have h1 : (sMod % 3 + 1) % 3 = (sMod + 1) % 3 := by omega
    have h2 : (sMod % 3 + 2) % 3 = (sMod + 2) % 3 := by omega
    rw [ih, h1, h2]

theorem kerCountAux_neg_symm (n : Nat) (U : List Nat) (hU : ∀ x ∈ U, x < pow3 n) :
    ∀ sMod accVec wt, accVec < pow3 n →
      kerCountAux n U ((3 - sMod % 3) % 3) (f3Neg n accVec) wt =
      kerCountAux n U sMod accVec wt := by
  induction U with
  | nil =>
    intro sMod accVec wt hacc
    simp only [kerCountAux]
    have hs : (((3 - sMod % 3) % 3) % 3 == 0) = (sMod % 3 == 0) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
    have ha : (f3Neg n accVec == 0) = (accVec == 0) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact f3Neg_eq_zero_iff hacc
    rw [hs, ha]
  | cons u us ih =>
    intro sMod accVec wt hacc
    have hu : u < pow3 n := hU u (by simp)
    have hus : ∀ x ∈ us, x < pow3 n := fun x hx => hU x (by simp [hx])
    simp only [kerCountAux]
    have h0 := ih hus sMod accVec wt hacc
    have hs1 : ((3 - sMod % 3) % 3 + 1) % 3 = (3 - ((sMod + 2) % 3) % 3) % 3 := by omega
    have hs2 : ((3 - sMod % 3) % 3 + 2) % 3 = (3 - ((sMod + 1) % 3) % 3) % 3 := by omega
    have ha1 : f3Add n (f3Neg n accVec) u = f3Neg n (f3Add n accVec (f3Neg n u)) := by
      rw [f3Neg_add, f3Neg_neg n u hu]
    have ha2 : f3Add n (f3Neg n accVec) (f3Neg n u) = f3Neg n (f3Add n accVec u) :=
      (f3Neg_add n accVec u).symm
    rw [h0, hs1, hs2, ha1, ha2,
        ih hus ((sMod + 2) % 3) (f3Add n accVec (f3Neg n u)) (wt + 1) (f3Add_lt n _ _),
        ih hus ((sMod + 1) % 3) (f3Add n accVec u) (wt + 1) (f3Add_lt n _ _)]
    generalize kerCountAux n us sMod accVec wt = p0
    generalize kerCountAux n us ((sMod + 1) % 3) (f3Add n accVec u) (wt + 1) = p1
    generalize kerCountAux n us ((sMod + 2) % 3) (f3Add n accVec (f3Neg n u)) (wt + 1) = p2
    rcases p0 with ⟨t0, a0, b0⟩; rcases p1 with ⟨t1, a1, b1⟩; rcases p2 with ⟨t2, a2, b2⟩
    simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩

theorem kerFastTail_eq_pack (U : List Nat) (hU : ∀ x ∈ U, x < 243) :
    ∀ sMod accVec wt, sMod < 3 → accVec < 243 →
      kerFastTail U sMod accVec wt = pack3 (kerCountAux 5 U sMod accVec wt) := by
  induction U with
  | nil =>
    intro sMod accVec wt hs _
    have hm : sMod % 3 = sMod := Nat.mod_eq_of_lt hs
    simp only [kerFastTail, kerCountAux, hm, pack3, packWt]
    by_cases hcond : (sMod == 0 && accVec == 0) = true
    · simp only [hcond, ite_true]
      by_cases h4 : (wt == 4) = true <;> by_cases h5 : (wt == 5) = true <;> simp [h4, h5]
    · simp [hcond]
  | cons u us ih =>
    intro sMod accVec wt hs hacc
    have hu : u < 243 := hU u (by simp)
    have hus : ∀ x ∈ us, x < 243 := fun x hx => hU x (by simp [hx])
    cases us with
    | nil =>
      simp only [kerFastTail, kerCountAux, pack3, packWt, f3Add5_eq]
      have hsub : (f3Add 5 accVec (f3Neg 5 u) == 0) = (accVec == u) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        exact f3Sub_eq_zero_iff (n := 5) hacc hu
      match sMod with
      | 0 =>
        have h10 : ((0 + 1) % 3 % 3 == 0) = false := rfl
        have h20 : ((0 + 2) % 3 % 3 == 0) = false := rfl
        simp only [beq_self_eq_true, ite_true, Nat.zero_mod, Bool.true_and, h10, h20, Bool.false_and, Bool.false_eq_true, ite_false]
        by_cases ha : (accVec == 0) = true
        · simp only [ha, ite_true]
          by_cases h4 : (wt == 4) = true <;> by_cases h5 : (wt == 5) = true <;> simp [h4, h5]
        · simp [ha]
      | 1 =>
        have h0 : (1 == 0) = false := rfl
        have h11 : ((1 + 1) % 3 % 3 == 0) = false := rfl
        simp only [h0, beq_self_eq_true, ite_true, h11, Bool.true_and, Bool.false_and, hsub]
        by_cases ha : (accVec == u) = true
        · simp only [ha, ite_true]
          by_cases h4 : (wt + 1 == 4) = true <;> by_cases h5 : (wt + 1 == 5) = true <;> simp [h4, h5]
        · simp [ha]
      | 2 =>
        have h0 : (2 == 0) = false := rfl
        have h1 : (2 == 1) = false := rfl
        have h21 : ((2 + 1) % 3 % 3 == 0) = true := rfl
        have h22 : ((2 + 2) % 3 % 3 == 0) = false := rfl
        simp only [h0, h1, h21, h22, Bool.true_and, Bool.false_and]
        by_cases ha : (f3Add 5 accVec u == 0) = true
        · simp only [ha, ite_true]
          by_cases h4 : (wt + 1 == 4) = true <;> by_cases h5 : (wt + 1 == 5) = true <;> simp [h4, h5]
        · simp [ha]
      | _ + 3 => omega
    | cons v vs =>
      have hkft : kerFastTail (u :: v :: vs) sMod accVec wt =
          kerFastTail (v :: vs) sMod accVec wt +
          kerFastTail (v :: vs) ((sMod + 1) % 3) (f3Add5 accVec u) (wt + 1) +
          kerFastTail (v :: vs) ((sMod + 2) % 3) (f3Add5 accVec (f3Neg5 u)) (wt + 1) := rfl
      rw [hkft, kerCountAux]
      simp only [f3Add5_eq, f3Neg5_eq]
      rw [ih hus sMod accVec wt hs hacc,
          ih hus ((sMod + 1) % 3) (f3Add 5 accVec u) (wt + 1) (Nat.mod_lt _ (by decide)) (f3Add_lt 5 _ _),
          ih hus ((sMod + 2) % 3) (f3Add 5 accVec (f3Neg 5 u)) (wt + 1) (Nat.mod_lt _ (by decide)) (f3Add_lt 5 _ _)]
      unfold pack3
      generalize kerCountAux 5 (v :: vs) sMod accVec wt = p0
      generalize kerCountAux 5 (v :: vs) ((sMod + 1) % 3) (f3Add 5 accVec u) (wt + 1) = p1
      generalize kerCountAux 5 (v :: vs) ((sMod + 2) % 3) (f3Add 5 accVec (f3Neg 5 u)) (wt + 1) = p2
      rcases p0 with ⟨t0, a0, b0⟩; rcases p1 with ⟨t1, a1, b1⟩; rcases p2 with ⟨t2, a2, b2⟩
      dsimp only; omega

theorem kerFast_eq_pack (U : List Nat) (hU : ∀ x ∈ U, x < 243) :
    kerFast U = pack3 (kerCountAux 5 U 0 0 0) := by
  induction U with
  | nil => rfl
  | cons u us ih =>
    have hu : u < 243 := hU u (by simp)
    have hus : ∀ x ∈ us, x < 243 := fun x hx => hU x (by simp [hx])
    simp only [kerFast, kerCountAux]
    rw [ih hus, kerFastTail_eq_pack us hus 1 u 1 (by decide) hu]
    have ha1 : f3Add 5 0 u = u := f3Add_zero_left 5 u hu
    have ha2 : f3Add 5 0 (f3Neg 5 u) = f3Neg 5 u := f3Add_zero_left 5 _ (f3Neg_lt 5 u)
    rw [ha1, ha2]
    have hsym := kerCountAux_neg_symm 5 us hus 1 u 1 hu
    have hmod2 : (3 - 1 % 3) % 3 = 2 := rfl
    rw [hmod2] at hsym
    have h01 : (0 + 1) % 3 = 1 := rfl
    have h02 : (0 + 2) % 3 = 2 := rfl
    rw [h01, h02, hsym]
    unfold pack3
    generalize kerCountAux 5 us 0 0 0 = p0
    generalize kerCountAux 5 us 1 u 1 = p1
    rcases p0 with ⟨t0, a0, b0⟩; rcases p1 with ⟨t1, a1, b1⟩
    dsimp only; omega

theorem kerCountAux_le (n : Nat) (U : List Nat) :
    ∀ sMod accVec wt,
      (kerCountAux n U sMod accVec wt).1 ≤ pow3 U.length ∧
      (kerCountAux n U sMod accVec wt).2.1 ≤ (kerCountAux n U sMod accVec wt).1 ∧
      (kerCountAux n U sMod accVec wt).2.2 ≤ (kerCountAux n U sMod accVec wt).1 := by
  induction U with
  | nil =>
    intro sMod accVec wt
    simp only [kerCountAux, List.length_nil, pow3]
    by_cases hcond : (sMod % 3 == 0 && accVec == 0) = true
    · simp only [hcond, ite_true]
      by_cases h4 : (wt == 4) = true <;> by_cases h5 : (wt == 5) = true <;> simp [h4, h5]
    · simp [hcond]
  | cons u us ih =>
    intro sMod accVec wt
    rw [kerCountAux]
    simp only [List.length_cons, pow3]
    have h0 := ih sMod accVec wt
    have h1 := ih ((sMod + 1) % 3) (f3Add n accVec u) (wt + 1)
    have h2 := ih ((sMod + 2) % 3) (f3Add n accVec (f3Neg n u)) (wt + 1)
    generalize kerCountAux n us sMod accVec wt = p0 at h0 ⊢
    generalize kerCountAux n us ((sMod + 1) % 3) (f3Add n accVec u) (wt + 1) = p1 at h1 ⊢
    generalize kerCountAux n us ((sMod + 2) % 3) (f3Add n accVec (f3Neg n u)) (wt + 1) = p2 at h2 ⊢
    rcases p0 with ⟨t0, a0, b0⟩; rcases p1 with ⟨t1, a1, b1⟩; rcases p2 with ⟨t2, a2, b2⟩
    dsimp only at h0 h1 h2 ⊢
    omega

theorem classifyFast5_eq {U : List Nat} (hs : isSortedStrict U) (hlt : ∀ x ∈ U, x < 243) :
    classifyFast5 U = classifyCapOrbitFromDedup 5 U := by
  unfold classifyFast5 classifyCapOrbitFromDedup
  rw [hasLine5_eq_HasAffineLine hs hlt]
  by_cases hl : HasAffineLine 5 U = true
  · simp [hl]
  · simp only [hl, Bool.false_eq_true, ite_false]
    by_cases h2 : U.length ≤ 2
    · simp [h2]
    · simp only [h2, ite_false]
      by_cases h3 : (U.length == 3) = true
      · simp [h3]
      · simp only [h3]
        by_cases h6 : U.length ≤ 6
        · simp only [h6, ite_true]
          rw [kerFast_eq_pack U hlt]
          have hle := kerCountAux_le 5 U 0 0 0
          have hp6 : pow3 U.length ≤ 729 := pow3_mono h6
          unfold pack3
          generalize kerCountAux 5 U 0 0 0 = p at hle ⊢
          rcases p with ⟨tot, w4, w5⟩
          dsimp only at hle ⊢
          have ht : tot < 1000 := by omega
          have ha : w4 < 1000 := by omega
          have hb : w5 < 1000 := by omega
          have e1 : (tot + 1000 * w4 + 1000000 * w5) % 1000 = tot := by omega
          have e2 : ((tot + 1000 * w4 + 1000000 * w5) / 1000) % 1000 = w4 := by omega
          have e3 : (tot + 1000 * w4 + 1000000 * w5) / 1000000 = w5 := by omega
          rw [e1, e2, e3]
        · simp [h6]

/-! ## Section 5A. `planePt`/`dirPt` Algebra, `find*Idx` Specifications, & Permutation Invariance of `K_total` -/

theorem dirPt_eq_linComb2 (n u v k : Nat) (hk : k < 9) :
    dirPt n u v k = linComb n [u, v] k := by
  simp only [dirPt, linComb]
  have hdiv : k / 3 < 3 := by omega
  rw [Nat.mod_eq_of_lt hdiv, f3Add_zero_right n _ (f3Smul_lt n _ _)]

theorem planePt_eq_affMap2 (n a b c k : Nat) (hk : k < 9) :
    planePt n a b c k = affMap n a [f3Sub n b a, f3Sub n c a] k := by
  unfold planePt affMap
  rw [← dirPt_eq_linComb2 n _ _ k hk]; rfl

theorem f3Sub_neg_swap (n a b : Nat) (ha : a < pow3 n) :
    f3Sub n a b = f3Neg n (f3Sub n b a) := by
  unfold f3Sub
  rw [f3Neg_add, f3Neg_neg n a ha, f3Add_comm]

theorem f3Sub_sub_cancel_right (n a b c : Nat) (ha : a < pow3 n) :
    f3Sub n (f3Sub n c a) (f3Sub n b a) = f3Sub n c b := by
  unfold f3Sub
  rw [f3Neg_add, f3Neg_neg n a ha, f3Add_assoc,
      ← f3Add_assoc n (f3Neg n a) (f3Neg n b), f3Add_comm n (f3Neg n a) (f3Neg n b),
      f3Add_assoc n (f3Neg n b) (f3Neg n a), f3Add_comm n (f3Neg n a) a, f3Add_neg_self,
      f3Add_zero_right n _ (f3Neg_lt n b)]

theorem linIndep_nil (n : Nat) : LinIndep n [] :=
  ⟨(fun _ h => by cases h), (fun c hc _ => by simp [List.length, pow3] at hc; omega)⟩

theorem linIndep_pair_of_ne {n a b : Nat} (ha : a < pow3 n) (hb : b < pow3 n) (hab : a ≠ b) :
    LinIndep n [f3Sub n b a] := by
  have h0 := linIndep_append (linIndep_nil n) (f3Sub_lt n b a) (fun c hc => by
    simp [List.length, pow3] at hc; subst hc; simp only [linComb]
    intro h; exact hab ((f3Sub_eq_zero_iff hb ha).mp h.symm).symm)
  simpa using h0

theorem linIndep_triple_of_valid {n a b c : Nat}
    (ha : a < pow3 n) (hb : b < pow3 n) (hc : c < pow3 n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hth : c ≠ f3Third n a b) :
    LinIndep n [f3Sub n b a, f3Sub n c a] := by
  have h1 := linIndep_pair_of_ne ha hb hab
  have h2 := linIndep_append h1 (f3Sub_lt n c a) (fun k hk h => by
    simp only [List.length_cons, List.length_nil, pow3] at hk
    match k with
    | 0 =>
      simp only [linComb, f3Smul, f3Add_zero_left n 0 (pow3_pos n)] at h
      exact hac ((f3Sub_eq_zero_iff hc ha).mp h.symm).symm
    | 1 =>
      simp only [linComb, f3Smul, Nat.mod_eq_of_lt (f3Sub_lt n b a),
        f3Add_zero_right n _ (f3Sub_lt n b a)] at h
      have h3 := congrArg (fun t => f3Add n t a) h
      rw [f3Add_sub_cancel n b a hb, f3Add_sub_cancel n c a hc] at h3
      exact hbc h3
    | 2 =>
      simp only [linComb, f3Smul, f3Add_zero_right n _ (f3Neg_lt n _)] at h
      have hsum0 : f3Add n (f3Sub n c a) (f3Sub n b a) = 0 := by
        rw [← h, f3Add_comm, f3Add_neg_self]
      have hstep : f3Add n (f3Sub n c a) (f3Sub n b a) = f3Add n (f3Add n a b) c := by
        unfold f3Sub
        have hna : f3Add n (f3Neg n a) (f3Neg n a) = a := by
          rw [← f3Neg_eq_add_self, f3Neg_neg n a ha]
        calc f3Add n (f3Add n c (f3Neg n a)) (f3Add n b (f3Neg n a))
            = f3Add n (f3Add n (f3Neg n a) (f3Neg n a)) (f3Add n b c) := by
              rw [f3Add_assoc, ← f3Add_assoc n (f3Neg n a) b, f3Add_comm n (f3Neg n a) b,
                  f3Add_assoc n b (f3Neg n a), ← f3Add_assoc n c b, f3Add_comm n c b,
                  f3Add_comm n (f3Add n b c)]
          _ = f3Add n a (f3Add n b c) := by rw [hna]
          _ = f3Add n (f3Add n a b) c := (f3Add_assoc n a b c).symm
      rw [hstep] at hsum0
      exact hth ((f3Third_eq_iff hc).mp hsum0)
    | _ + 3 => omega)
  simpa using h2

theorem validRow3_pair_elim {n a b : Nat} (h : ValidRow3 n [a, b]) :
    a < pow3 n ∧ b < pow3 n ∧ a ≠ b := by
  rcases h with ⟨_, hlt, hnd, _⟩
  refine ⟨hlt a (by simp), hlt b (by simp), ?_⟩
  rw [List.nodup_cons] at hnd
  intro hab; subst hab; exact hnd.1 (by simp)

theorem validRow3_triple_elim {n a b c : Nat} (h : ValidRow3 n [a, b, c]) :
    a < pow3 n ∧ b < pow3 n ∧ c < pow3 n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ≠ f3Third n a b := by
  rcases h with ⟨_, hlt, hnd, hline⟩
  have ha : a < pow3 n := hlt a (by simp)
  have hb : b < pow3 n := hlt b (by simp)
  have hc : c < pow3 n := hlt c (by simp)
  rw [List.nodup_cons, List.nodup_cons] at hnd
  have hab : a ≠ b := fun e => hnd.1 (by simp [e])
  have hac : a ≠ c := fun e => hnd.1 (by simp [e])
  have hbc : b ≠ c := fun e => hnd.2.1 (by simp [e])
  have hth : c ≠ f3Third n a b := by
    intro e
    have ht : HasAffineLine n [a, b, c] = true := by
      unfold HasAffineLine
      rw [List.any_eq_true]
      refine ⟨a, by simp, ?_⟩
      rw [List.any_eq_true]
      refine ⟨b, by simp, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq]
      exact ⟨hab, by simp [← e]⟩
    rw [ht] at hline; cases hline
  exact ⟨ha, hb, hc, hab, hac, hbc, hth⟩

theorem planePt_inj_of_valid {n a b c : Nat} (h : ValidRow3 n [a, b, c]) :
    ∀ i j, i < 9 → j < 9 → planePt n a b c i = planePt n a b c j → i = j := by
  rcases validRow3_triple_elim h with ⟨ha, hb, hc, hab, hac, hbc, hth⟩
  have hli := linIndep_triple_of_valid ha hb hc hab hac hbc hth
  intro i j hi hj heq
  rw [planePt_eq_affMap2 n a b c i hi, planePt_eq_affMap2 n a b c j hj] at heq
  exact affMap_inj hli hi hj heq

theorem dirPt_inj_of_valid {n a b c : Nat} (h : ValidRow3 n [a, b, c]) :
    ∀ i j, i < 9 → j < 9 →
      dirPt n (f3Sub n b a) (f3Sub n c a) i = dirPt n (f3Sub n b a) (f3Sub n c a) j → i = j := by
  rcases validRow3_triple_elim h with ⟨ha, hb, hc, hab, hac, hbc, hth⟩
  have hli := linIndep_triple_of_valid ha hb hc hab hac hbc hth
  intro i j hi hj heq
  rw [dirPt_eq_linComb2 n _ _ i hi, dirPt_eq_linComb2 n _ _ j hj] at heq
  exact linComb_inj hli hi hj heq

/-! ### `findPlaneIdx` & `findDirIdx` Exact Hit/Miss Laws -/

theorem findPlaneIdx_hit {n a b c k : Nat}
    (hinj : ∀ i j, i < 9 → j < 9 → planePt n a b c i = planePt n a b c j → i = j)
    (hk : k < 9) : findPlaneIdx n a b c (planePt n a b c k) = k := by
  have aux : ∀ m, m ≤ 9 → 9 - m ≤ k → findPlaneIdxAux n a b c (planePt n a b c k) m = k := by
    intro m hm hlo
    induction m with
    | zero => omega
    | succ t ih =>
      unfold findPlaneIdxAux
      by_cases heq : 8 - t = k
      · rw [heq]; simp only [beq_self_eq_true, ite_true]
      · have hne : (planePt n a b c (8 - t) == planePt n a b c k) = false := by
          rw [beq_eq_false_iff_ne]
          intro hc; exact heq (hinj (8 - t) k (by omega) hk hc)
        rw [hne]; simp only [Bool.false_eq_true, ite_false]
        exact ih (by omega) (by omega)
  exact aux 9 (Nat.le_refl 9) (by omega)

theorem findPlaneIdx_miss {n a b c z : Nat}
    (hmiss : ∀ k, k < 9 → planePt n a b c k ≠ z) : findPlaneIdx n a b c z = 9 := by
  have aux : ∀ m, m ≤ 9 → findPlaneIdxAux n a b c z m = 9 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ t ih =>
      unfold findPlaneIdxAux
      have hne : (planePt n a b c (8 - t) == z) = false :=
        beq_eq_false_iff_ne.mpr (hmiss (8 - t) (by omega))
      rw [hne]; simp only [Bool.false_eq_true, ite_false]
      exact ih (by omega)
  exact aux 9 (Nat.le_refl 9)

theorem findPlaneIdx_le_9 (n a b c z : Nat) : findPlaneIdx n a b c z ≤ 9 := by
  have aux : ∀ m, m ≤ 9 → findPlaneIdxAux n a b c z m ≤ 9 := by
    intro m hm
    induction m with
    | zero => simp [findPlaneIdxAux]
    | succ t ih =>
      unfold findPlaneIdxAux
      split
      · omega
      · exact ih (by omega)
  exact aux 9 (Nat.le_refl 9)

theorem findPlaneIdx_of_lt {n a b c z : Nat} (hlt : findPlaneIdx n a b c z < 9) :
    planePt n a b c (findPlaneIdx n a b c z) = z := by
  have aux : ∀ m, m ≤ 9 → findPlaneIdxAux n a b c z m < 9 →
      planePt n a b c (findPlaneIdxAux n a b c z m) = z := by
    intro m hm h
    induction m with
    | zero => simp [findPlaneIdxAux] at h
    | succ t ih =>
      unfold findPlaneIdxAux at h ⊢
      by_cases he : (planePt n a b c (8 - t) == z) = true
      · simp only [he, ite_true]; exact beq_iff_eq.mp he
      · simp only [he] at h ⊢; exact ih (by omega) h
  exact aux 9 (Nat.le_refl 9) hlt

theorem findDirIdx_hit {n u v k : Nat}
    (hinj : ∀ i j, i < 9 → j < 9 → dirPt n u v i = dirPt n u v j → i = j)
    (hk1 : 1 ≤ k) (hk9 : k < 9) : findDirIdx n u v (dirPt n u v k) = k := by
  have aux : ∀ m, m ≤ 8 → 9 - m ≤ k → findDirIdxAux n u v (dirPt n u v k) m = k := by
    intro m hm hlo
    induction m with
    | zero => omega
    | succ t ih =>
      unfold findDirIdxAux
      by_cases heq : 8 - t = k
      · rw [heq]; simp only [beq_self_eq_true, ite_true]
      · have hne : (dirPt n u v (8 - t) == dirPt n u v k) = false := by
          rw [beq_eq_false_iff_ne]
          intro hc; exact heq (hinj (8 - t) k (by omega) hk9 hc)
        rw [hne]; simp only [Bool.false_eq_true, ite_false]
        exact ih (by omega) (by omega)
  exact aux 8 (Nat.le_refl 8) (by omega)

theorem findDirIdx_miss {n u v d : Nat}
    (hmiss : ∀ k, 1 ≤ k → k < 9 → dirPt n u v k ≠ d) : findDirIdx n u v d = 0 := by
  have aux : ∀ m, m ≤ 8 → findDirIdxAux n u v d m = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ t ih =>
      unfold findDirIdxAux
      have hne : (dirPt n u v (8 - t) == d) = false :=
        beq_eq_false_iff_ne.mpr (hmiss (8 - t) (by omega) (by omega))
      rw [hne]; simp only [Bool.false_eq_true, ite_false]
      exact ih (by omega)
  exact aux 8 (Nat.le_refl 8)

theorem findDirIdx_of_pos {n u v d : Nat} (hpos : 0 < findDirIdx n u v d) :
    findDirIdx n u v d < 9 ∧ dirPt n u v (findDirIdx n u v d) = d := by
  have aux : ∀ m, m ≤ 8 → 0 < findDirIdxAux n u v d m →
      findDirIdxAux n u v d m < 9 ∧ dirPt n u v (findDirIdxAux n u v d m) = d := by
    intro m hm h
    induction m with
    | zero => simp [findDirIdxAux] at h
    | succ t ih =>
      unfold findDirIdxAux at h ⊢
      by_cases he : (dirPt n u v (8 - t) == d) = true
      · simp only [he, ite_true]; exact ⟨by omega, beq_iff_eq.mp he⟩
      · simp only [he] at h ⊢; exact ih (by omega) h
  exact aux 8 (Nat.le_refl 8) hpos

/-! ### `F_3^2` Triangle-Stabilizer Involutions (`swap2`, `flip01`, `dflip01`) -/

def swap2 (k : Nat) : Nat := (k / 3) + 3 * (k % 3)
def flip01 (k : Nat) : Nat := ((4 - k % 3 - k / 3) % 3) + 3 * (k / 3)
def dflip01 (k : Nat) : Nat := ((6 - k % 3 - k / 3) % 3) + 3 * (k / 3)

private theorem swap2_props :
    checkAll1 9 (fun k => decide (
      swap2 k < 9 ∧ swap2 (swap2 k) = k ∧
      ptOrbF32 (swap2 k) = ptOrbF32 k ∧
      dirOrbF32 (swap2 k) = dirOrbF32 k ∧
      (swap2 k = 0 ↔ k = 0) ∧
      (swap2 k == 4 || swap2 k == 8) = (k == 4 || k == 8) ∧
      swap2 (f3Neg 2 k) = f3Neg 2 (swap2 k))) &&
    checkAll2 9 (fun i j => decide (opOrbit (swap2 i) (swap2 j) = opOrbit i j)) = true := by decide

private theorem flip01_props :
    checkAll1 9 (fun k => decide (
      flip01 k < 9 ∧ flip01 (flip01 k) = k ∧
      ptOrbF32 (flip01 k) = ptOrbF32 k)) &&
    checkAll2 9 (fun i j => decide (opOrbit (flip01 i) (flip01 j) = opOrbit i j)) = true := by decide

private theorem dflip01_props :
    checkAll1 9 (fun k => decide (
      dflip01 k < 9 ∧ dflip01 (dflip01 k) = k ∧
      dirOrbF32 (dflip01 k) = dirOrbF32 k ∧
      (dflip01 k = 0 ↔ k = 0) ∧
      (dflip01 k == 4 || dflip01 k == 8) = (k == 4 || k == 8) ∧
      dflip01 (f3Neg 2 k) = f3Neg 2 (dflip01 k))) = true := by decide

private theorem planePt_swap12 (n a b c k : Nat) (hk : k < 9) :
    planePt n a c b k = planePt n a b c (swap2 k) := by
  unfold planePt swap2
  have h1 : (k / 3 + 3 * (k % 3)) % 3 = k / 3 := by omega
  have h2 : (k / 3 + 3 * (k % 3)) / 3 = k % 3 := by omega
  rw [h1, h2, f3Add_comm n (f3Smul n (k % 3) (f3Sub n c a))]

private theorem dirPt_swap12 (n u v k : Nat) (hk : k < 9) :
    dirPt n v u k = dirPt n u v (swap2 k) := by
  unfold dirPt swap2
  have h1 : (k / 3 + 3 * (k % 3)) % 3 = k / 3 := by omega
  have h2 : (k / 3 + 3 * (k % 3)) / 3 = k % 3 := by omega
  rw [h1, h2, f3Add_comm]

private theorem planePt_swap01 (n a b c k : Nat) (ha : a < pow3 n) (hb : b < pow3 n) (hk : k < 9) :
    planePt n b a c k = planePt n a b c (flip01 k) := by
  unfold planePt flip01
  have hu : f3Sub n b a < pow3 n := f3Sub_lt n b a
  have hba : f3Sub n a b = f3Neg n (f3Sub n b a) := f3Sub_neg_swap n a b ha
  have hcb : f3Sub n c b = f3Sub n (f3Sub n c a) (f3Sub n b a) := (f3Sub_sub_cancel_right n a b c ha).symm
  have hb_eq : b = f3Add n a (f3Sub n b a) := by rw [f3Add_comm, f3Add_sub_cancel n b a hb]
  have h1 : ((4 - k % 3 - k / 3) % 3 + 3 * (k / 3)) % 3 = (4 - k % 3 - k / 3) % 3 := by omega
  have h2 : ((4 - k % 3 - k / 3) % 3 + 3 * (k / 3)) / 3 = k / 3 := by omega
  rw [h1, h2, hba, hcb]
  let u := f3Sub n b a; let v := f3Sub n c a
  change f3Add n b (f3Add n (f3Smul n (k % 3) (f3Neg n u)) (f3Smul n (k / 3) (f3Sub n v u))) =
         f3Add n a (f3Add n (f3Smul n ((4 - k % 3 - k / 3) % 3) u) (f3Smul n (k / 3) v))
  have hs1 : f3Smul n (k % 3) (f3Neg n u) = f3Smul n (3 - k % 3) u := by
    have h0 : f3Smul n (k % 3) (f3Smul n 2 u) = f3Smul n (k % 3 * 2) u := (f3Smul_mul_coeff n (k % 3) 2 u hu).symm
    have hmod : (k % 3 * 2) % 3 = (3 - k % 3) % 3 := by omega
    calc f3Smul n (k % 3) (f3Neg n u) = f3Smul n (k % 3) (f3Smul n 2 u) := rfl
      _ = f3Smul n (k % 3 * 2) u := h0
      _ = f3Smul n (3 - k % 3) u := by unfold f3Smul; rw [hmod]
  have hs2 : f3Smul n (k / 3) (f3Sub n v u) = f3Add n (f3Smul n (k / 3) v) (f3Smul n (3 - k / 3) u) := by
    unfold f3Sub
    rw [f3Smul_add]
    congr 1
    have h0 : f3Smul n (k / 3) (f3Smul n 2 u) = f3Smul n (k / 3 * 2) u := (f3Smul_mul_coeff n (k / 3) 2 u hu).symm
    have hmod : (k / 3 * 2) % 3 = (3 - k / 3) % 3 := by omega
    calc f3Smul n (k / 3) (f3Neg n u) = f3Smul n (k / 3) (f3Smul n 2 u) := rfl
      _ = f3Smul n (k / 3 * 2) u := h0
      _ = f3Smul n (3 - k / 3) u := by unfold f3Smul; rw [hmod]
  rw [hb_eq, hs1, hs2, f3Add_assoc]
  congr 1
  have hu1 : f3Smul n 1 u = u := by unfold f3Smul; simp only [Nat.one_mod]; exact Nat.mod_eq_of_lt hu
  have hsum : f3Add n u (f3Add n (f3Smul n (3 - k % 3) u) (f3Add n (f3Smul n (k / 3) v) (f3Smul n (3 - k / 3) u))) =
      f3Add n (f3Add n (f3Add n (f3Smul n 1 u) (f3Smul n (3 - k % 3) u)) (f3Smul n (3 - k / 3) u)) (f3Smul n (k / 3) v) := by
    rw [hu1, f3Add_comm n (f3Smul n (k / 3) v) (f3Smul n (3 - k / 3) u),
        ← f3Add_assoc n (f3Smul n (3 - k % 3) u), ← f3Add_assoc n u, ← f3Add_assoc n u]
  change f3Add n u (f3Add n (f3Smul n (3 - k % 3) u) (f3Add n (f3Smul n (k / 3) v) (f3Smul n (3 - k / 3) u))) =
         f3Add n (f3Smul n ((4 - k % 3 - k / 3) % 3) u) (f3Smul n (k / 3) v)
  rw [hsum, ← f3Smul_add_coeff n 1 (3 - k % 3) u hu, ← f3Smul_add_coeff n (1 + (3 - k % 3)) (3 - k / 3) u hu]
  congr 1
  unfold f3Smul
  have hm : (1 + (3 - k % 3) + (3 - k / 3)) % 3 = ((4 - k % 3 - k / 3) % 3) % 3 := by omega
  rw [hm]

private theorem dirPt_swap01 (n a b c k : Nat) (ha : a < pow3 n) (hk : k < 9) :
    dirPt n (f3Sub n a b) (f3Sub n c b) k = dirPt n (f3Sub n b a) (f3Sub n c a) (dflip01 k) := by
  unfold dirPt dflip01
  have hu : f3Sub n b a < pow3 n := f3Sub_lt n b a
  have hba : f3Sub n a b = f3Neg n (f3Sub n b a) := f3Sub_neg_swap n a b ha
  have hcb : f3Sub n c b = f3Sub n (f3Sub n c a) (f3Sub n b a) := (f3Sub_sub_cancel_right n a b c ha).symm
  have h1 : ((6 - k % 3 - k / 3) % 3 + 3 * (k / 3)) % 3 = (6 - k % 3 - k / 3) % 3 := by omega
  have h2 : ((6 - k % 3 - k / 3) % 3 + 3 * (k / 3)) / 3 = k / 3 := by omega
  rw [h1, h2, hba, hcb]
  let u := f3Sub n b a; let v := f3Sub n c a
  have hs1 : f3Smul n (k % 3) (f3Neg n u) = f3Smul n (3 - k % 3) u := by
    have h0 : f3Smul n (k % 3) (f3Smul n 2 u) = f3Smul n (k % 3 * 2) u := (f3Smul_mul_coeff n (k % 3) 2 u hu).symm
    have hmod : (k % 3 * 2) % 3 = (3 - k % 3) % 3 := by omega
    calc f3Smul n (k % 3) (f3Neg n u) = f3Smul n (k % 3) (f3Smul n 2 u) := rfl
      _ = f3Smul n (k % 3 * 2) u := h0
      _ = f3Smul n (3 - k % 3) u := by unfold f3Smul; rw [hmod]
  have hs2 : f3Smul n (k / 3) (f3Sub n v u) = f3Add n (f3Smul n (3 - k / 3) u) (f3Smul n (k / 3) v) := by
    unfold f3Sub
    rw [f3Smul_add, f3Add_comm]
    congr 1
    have h0 : f3Smul n (k / 3) (f3Smul n 2 u) = f3Smul n (k / 3 * 2) u := (f3Smul_mul_coeff n (k / 3) 2 u hu).symm
    have hmod : (k / 3 * 2) % 3 = (3 - k / 3) % 3 := by omega
    calc f3Smul n (k / 3) (f3Neg n u) = f3Smul n (k / 3) (f3Smul n 2 u) := rfl
      _ = f3Smul n (k / 3 * 2) u := h0
      _ = f3Smul n (3 - k / 3) u := by unfold f3Smul; rw [hmod]
  rw [hs1, hs2, ← f3Add_assoc, ← f3Smul_add_coeff n (3 - k % 3) (3 - k / 3) u hu]
  congr 1
  unfold f3Smul
  have hm : (3 - k % 3 + (3 - k / 3)) % 3 = ((6 - k % 3 - k / 3) % 3) % 3 := by omega
  rw [hm]

private theorem findPlaneIdx_swap12 {n a b c : Nat} (h : ValidRow3 n [a, b, c]) (z : Nat) :
    findPlaneIdx n a c b z = if findPlaneIdx n a b c z < 9 then swap2 (findPlaneIdx n a b c z) else 9 := by
  have h1 : ValidRow3 n [a, c, b] := by
    rcases validRow3_triple_elim h with ⟨ha, hb, hc, hab, hac, hbc, hth⟩
    refine ⟨by simp, fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption,
            by simp [hac, hab, hbc.symm], ?_⟩
    rw [HasAffineLine_congr (S2 := [a, b, c]) (fun x => by simp [or_comm])]
    exact h.2.2.2
  have hinj1 := planePt_inj_of_valid h1
  have hsw := (Bool.and_eq_true _ _).mp swap2_props
  by_cases hlt : findPlaneIdx n a b c z < 9
  · rw [ite_eq_left hlt]
    have hp := findPlaneIdx_of_lt hlt
    have hk := of_decide_eq_true (checkAll1_spec hsw.1 _ hlt)
    have heq : planePt n a c b (swap2 (findPlaneIdx n a b c z)) = z := by
      rw [planePt_swap12 n a b c _ hk.1, hk.2.1, hp]
    have hhit := findPlaneIdx_hit hinj1 hk.1
    rw [heq] at hhit; exact hhit
  · rw [ite_eq_right hlt]
    apply findPlaneIdx_miss
    intro k hk heq
    have hswk := of_decide_eq_true (checkAll1_spec hsw.1 k hk)
    rw [planePt_swap12 n a b c k hk] at heq
    have hhit := findPlaneIdx_hit (planePt_inj_of_valid h) hswk.1
    rw [heq] at hhit
    omega

private theorem findPlaneIdx_swap01 {n a b c : Nat} (h : ValidRow3 n [a, b, c]) (z : Nat) :
    findPlaneIdx n b a c z = if findPlaneIdx n a b c z < 9 then flip01 (findPlaneIdx n a b c z) else 9 := by
  rcases validRow3_triple_elim h with ⟨ha, hb, hc, hab, hac, hbc, _⟩
  have h1 : ValidRow3 n [b, a, c] := by
    refine ⟨by simp, fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption,
            by simp [hab.symm, hbc, hac], ?_⟩
    rw [HasAffineLine_congr (S2 := [a, b, c]) (fun x => by simp [or_comm, or_left_comm])]
    exact h.2.2.2
  have hinj1 := planePt_inj_of_valid h1
  have hfl := (Bool.and_eq_true _ _).mp flip01_props
  by_cases hlt : findPlaneIdx n a b c z < 9
  · rw [ite_eq_left hlt]
    have hp := findPlaneIdx_of_lt hlt
    have hk := of_decide_eq_true (checkAll1_spec hfl.1 _ hlt)
    have heq : planePt n b a c (flip01 (findPlaneIdx n a b c z)) = z := by
      rw [planePt_swap01 n a b c _ ha hb hk.1, hk.2.1, hp]
    have hhit := findPlaneIdx_hit hinj1 hk.1
    rw [heq] at hhit; exact hhit
  · rw [ite_eq_right hlt]
    apply findPlaneIdx_miss
    intro k hk heq
    have hflk := of_decide_eq_true (checkAll1_spec hfl.1 k hk)
    rw [planePt_swap01 n a b c k ha hb hk] at heq
    have hhit := findPlaneIdx_hit (planePt_inj_of_valid h) hflk.1
    rw [heq] at hhit
    omega

private theorem findDirIdx_swap12 {n a b c : Nat} (h : ValidRow3 n [a, b, c]) (d : Nat) :
    findDirIdx n (f3Sub n c a) (f3Sub n b a) d =
    if 0 < findDirIdx n (f3Sub n b a) (f3Sub n c a) d then swap2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) d) else 0 := by
  have h1 : ValidRow3 n [a, c, b] := by
    rcases validRow3_triple_elim h with ⟨ha, hb, hc, hab, hac, hbc, _⟩
    refine ⟨by simp, fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption,
            by simp [hac, hab, hbc.symm], ?_⟩
    rw [HasAffineLine_congr (S2 := [a, b, c]) (fun x => by simp [or_comm])]
    exact h.2.2.2
  have hinj1 := dirPt_inj_of_valid h1
  have hsw := (Bool.and_eq_true _ _).mp swap2_props
  by_cases hpos : 0 < findDirIdx n (f3Sub n b a) (f3Sub n c a) d
  · rw [ite_eq_left hpos]
    rcases findDirIdx_of_pos hpos with ⟨hlt, hp⟩
    have hk := of_decide_eq_true (checkAll1_spec hsw.1 _ hlt)
    have hpos' : 1 ≤ swap2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) d) := by
      have hne0 : swap2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) d) ≠ 0 := fun e => by
        have := hk.2.2.2.2.1.mp e; omega
      omega
    have heq : dirPt n (f3Sub n c a) (f3Sub n b a) (swap2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) d)) = d := by
      rw [dirPt_swap12 n _ _ _ hk.1, hk.2.1, hp]
    have hhit := findDirIdx_hit hinj1 hpos' hk.1
    rw [heq] at hhit; exact hhit
  · rw [ite_eq_right hpos]
    apply findDirIdx_miss
    intro k hk1 hk9 heq
    have hswk := of_decide_eq_true (checkAll1_spec hsw.1 k hk9)
    have hpos' : 1 ≤ swap2 k := by
      have hne0 : swap2 k ≠ 0 := fun e => by have := hswk.2.2.2.2.1.mp e; omega
      omega
    rw [dirPt_swap12 n _ _ k hk9] at heq
    have hhit := findDirIdx_hit (dirPt_inj_of_valid h) hpos' hswk.1
    rw [heq] at hhit
    omega

private theorem findDirIdx_swap01 {n a b c : Nat} (h : ValidRow3 n [a, b, c]) (d : Nat) :
    findDirIdx n (f3Sub n a b) (f3Sub n c b) d =
    if 0 < findDirIdx n (f3Sub n b a) (f3Sub n c a) d then dflip01 (findDirIdx n (f3Sub n b a) (f3Sub n c a) d) else 0 := by
  rcases validRow3_triple_elim h with ⟨ha, hb, hc, hab, hac, hbc, _⟩
  have h1 : ValidRow3 n [b, a, c] := by
    refine ⟨by simp, fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption,
            by simp [hab.symm, hbc, hac], ?_⟩
    rw [HasAffineLine_congr (S2 := [a, b, c]) (fun x => by simp [or_comm, or_left_comm])]
    exact h.2.2.2
  have hinj1 := dirPt_inj_of_valid h1
  by_cases hpos : 0 < findDirIdx n (f3Sub n b a) (f3Sub n c a) d
  · rw [ite_eq_left hpos]
    rcases findDirIdx_of_pos hpos with ⟨hlt, hp⟩
    have hk := of_decide_eq_true (checkAll1_spec dflip01_props _ hlt)
    have hpos' : 1 ≤ dflip01 (findDirIdx n (f3Sub n b a) (f3Sub n c a) d) := by
      have hne0 : dflip01 (findDirIdx n (f3Sub n b a) (f3Sub n c a) d) ≠ 0 := fun e => by
        have := hk.2.2.2.1.mp e; omega
      omega
    have heq : dirPt n (f3Sub n a b) (f3Sub n c b) (dflip01 (findDirIdx n (f3Sub n b a) (f3Sub n c a) d)) = d := by
      rw [dirPt_swap01 n a b c _ ha hk.1, hk.2.1, hp]
    have hhit := findDirIdx_hit hinj1 hpos' hk.1
    rw [heq] at hhit; exact hhit
  · rw [ite_eq_right hpos]
    apply findDirIdx_miss
    intro k hk1 hk9 heq
    have hfk := of_decide_eq_true (checkAll1_spec dflip01_props k hk9)
    have hpos' : 1 ≤ dflip01 k := by
      have hne0 : dflip01 k ≠ 0 := fun e => by have := hfk.2.2.2.1.mp e; omega
      omega
    rw [dirPt_swap01 n a b c k ha hk9] at heq
    have hhit := findDirIdx_hit (dirPt_inj_of_valid h) hpos' hfk.1
    rw [heq] at hhit
    omega

theorem K_total_swap_pair {n a b : Nat} (h : ValidRow3 n [a, b]) (J : List Nat) :
    K_total n [a, b] J = K_total n [b, a] J := by
  rcases validRow3_pair_elim h with ⟨ha, hb, _⟩
  have h1 : idxGlob [a, b] = idxGlob [b, a] := rfl
  have h2 : ∀ z, idxPt n [a, b] z = idxPt n [b, a] z := by
    intro z; simp only [idxPt, Bool.or_comm (a == z) (b == z), f3Third_comm]
  have h3 : ∀ d, idxDir n [a, b] d = idxDir n [b, a] d := by
    intro d
    simp only [idxDir]
    have hsw : f3Sub n a b = f3Neg n (f3Sub n b a) := f3Sub_neg_swap n a b ha
    have hsw2 : f3Neg n (f3Sub n a b) = f3Sub n b a := by rw [hsw, f3Neg_neg n _ (f3Sub_lt n b a)]
    rw [hsw2, hsw, Bool.or_comm]
  have h4 : ∀ u w, idxOp n [a, b] u w = idxOp n [b, a] u w := by
    intro u w
    simp only [idxOp, f3Third_comm n a b, Bool.or_comm]
  have h5 : ∀ u w, idxFl n [a, b] u w = idxFl n [b, a] u w := fun _ _ => rfl
  have h6 : ∀ x y, idxRL n [a, b] x y = idxRL n [b, a] x y := by
    intro x y
    have hsym : ∀ p q r s : Bool, ((p && q) || (r && s)) = ((s && r) || (q && p)) := by decide
    simp only [idxRL]
    rw [hsym (a == x) (b == y) (a == y) (b == x),
        hsym (a == x) (b == f3Third n x y) (a == f3Third n x y) (b == x),
        hsym (a == y) (b == f3Third n x y) (a == f3Third n x y) (b == y)]
  have h7 : ∀ x y z, idxRP n [a, b] x y z = idxRP n [b, a] x y z := fun _ _ _ => rfl
  unfold K_total
  simp only [h1, h2, h3, h4, h5, h6, h7]

theorem K_total_swap12_triple {n a b c : Nat} (h : ValidRow3 n [a, b, c]) (J : List Nat) :
    K_total n [a, b, c] J = K_total n [a, c, b] J := by
  have hsw := (Bool.and_eq_true _ _).mp swap2_props
  have h1 : idxGlob [a, b, c] = idxGlob [a, c, b] := rfl
  have h2 : ∀ z, idxPt n [a, b, c] z = idxPt n [a, c, b] z := by
    intro z; simp only [idxPt, findPlaneIdx_swap12 h z]
    by_cases hlt : findPlaneIdx n a b c z < 9
    · rw [ite_eq_left hlt]; exact (of_decide_eq_true (checkAll1_spec hsw.1 _ hlt)).2.2.1.symm
    · rw [ite_eq_right hlt]
      have h9 : findPlaneIdx n a b c z = 9 := by have := findPlaneIdx_le_9 n a b c z; omega
      rw [h9]
  have h3 : ∀ d, idxDir n [a, b, c] d = idxDir n [a, c, b] d := by
    intro d; simp only [idxDir, findDirIdx_swap12 h d]
    by_cases hpos : 0 < findDirIdx n (f3Sub n b a) (f3Sub n c a) d
    · rw [ite_eq_left hpos]
      have hlt := (findDirIdx_of_pos hpos).1
      exact (of_decide_eq_true (checkAll1_spec hsw.1 _ hlt)).2.2.2.1.symm
    · rw [ite_eq_right hpos]
      have h0 : findDirIdx n (f3Sub n b a) (f3Sub n c a) d = 0 := by omega
      rw [h0]
  have h4 : ∀ u w, idxOp n [a, b, c] u w = idxOp n [a, c, b] u w := by
    intro u w; simp only [idxOp, findPlaneIdx_swap12 h u, findPlaneIdx_swap12 h w]
    by_cases hu : findPlaneIdx n a b c u < 9
    · by_cases hw : findPlaneIdx n a b c w < 9
      · rw [ite_eq_left hu, ite_eq_left hw]
        have pu := of_decide_eq_true (checkAll1_spec hsw.1 _ hu)
        have pw := of_decide_eq_true (checkAll1_spec hsw.1 _ hw)
        have hop := of_decide_eq_true (checkAll2_spec hsw.2 _ _ hu hw)
        have hne_iff : (swap2 (findPlaneIdx n a b c u) != swap2 (findPlaneIdx n a b c w)) =
            (findPlaneIdx n a b c u != findPlaneIdx n a b c w) := by
          apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]
          constructor
          · intro hne he; exact hne (by rw [he])
          · intro hne he; exact hne (by rw [← pu.2.1, ← pw.2.1, he])
        simp only [hu, hw, pu.1, pw.1, decide_true, Bool.true_and, hne_iff, hop]
      · simp [hu, hw]
    · simp [hu]
  have h5 : ∀ u w, idxFl n [a, b, c] u w = idxFl n [a, c, b] u w := by
    intro u w; simp only [idxFl, findDirIdx_swap12 h u, findDirIdx_swap12 h w]
    by_cases hu : 0 < findDirIdx n (f3Sub n b a) (f3Sub n c a) u
    · by_cases hw : 0 < findDirIdx n (f3Sub n b a) (f3Sub n c a) w
      · rw [ite_eq_left hu, ite_eq_left hw]
        have hult := (findDirIdx_of_pos hu).1; have hwlt := (findDirIdx_of_pos hw).1
        have pu := of_decide_eq_true (checkAll1_spec hsw.1 _ hult)
        have pw := of_decide_eq_true (checkAll1_spec hsw.1 _ hwlt)
        have hsup : 0 < swap2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u) := by
          have : swap2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u) ≠ 0 := fun e => by
            have := pu.2.2.2.2.1.mp e; omega
          omega
        have hswp : 0 < swap2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) w) := by
          have : swap2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) w) ≠ 0 := fun e => by
            have := pw.2.2.2.2.1.mp e; omega
          omega
        have hne1 : (swap2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) w) != swap2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u)) =
            (findDirIdx n (f3Sub n b a) (f3Sub n c a) w != findDirIdx n (f3Sub n b a) (f3Sub n c a) u) := by
          apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]
          exact ⟨fun hne he => hne (by rw [he]), fun hne he => hne (by rw [← pw.2.1, ← pu.2.1, he])⟩
        have hne2 : (swap2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) w) != f3Neg 2 (swap2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u))) =
            (findDirIdx n (f3Sub n b a) (f3Sub n c a) w != f3Neg 2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u)) := by
          rw [← pu.2.2.2.2.2.2]
          have pnu := of_decide_eq_true (checkAll1_spec hsw.1 _ (f3Neg_lt 2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u)))
          apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]
          exact ⟨fun hne he => hne (by rw [he]), fun hne he => hne (by rw [← pw.2.1, ← pnu.2.1, he])⟩
        simp only [hu, hw, hsup, hswp, decide_true, Bool.true_and, hne1, hne2, pu.2.2.2.2.2.1]
      · simp [hu, hw]
    · simp [hu]
  have h6 : ∀ x y, idxRL n [a, b, c] x y = idxRL n [a, c, b] x y := fun _ _ => rfl
  have h7 : ∀ x y z, idxRP n [a, b, c] x y z = idxRP n [a, c, b] x y z := by
    intro x y z; simp only [idxRP, sort3_comm23]
    by_cases h0 : findPlaneIdx n x y z a < 9 <;> by_cases h1 : findPlaneIdx n x y z b < 9 <;>
      by_cases h2 : findPlaneIdx n x y z c < 9 <;> simp [h0, h1, h2]
  unfold K_total
  simp only [h1, h2, h3, h4, h5, h6, h7]

theorem K_total_swap01_triple {n a b c : Nat} (h : ValidRow3 n [a, b, c]) (J : List Nat) :
    K_total n [a, b, c] J = K_total n [b, a, c] J := by
  have hfl := (Bool.and_eq_true _ _).mp flip01_props
  have h1 : idxGlob [a, b, c] = idxGlob [b, a, c] := rfl
  have h2 : ∀ z, idxPt n [a, b, c] z = idxPt n [b, a, c] z := by
    intro z; simp only [idxPt, findPlaneIdx_swap01 h z]
    by_cases hlt : findPlaneIdx n a b c z < 9
    · rw [ite_eq_left hlt]; exact (of_decide_eq_true (checkAll1_spec hfl.1 _ hlt)).2.2.symm
    · rw [ite_eq_right hlt]
      have h9 : findPlaneIdx n a b c z = 9 := by have := findPlaneIdx_le_9 n a b c z; omega
      rw [h9]
  have h3 : ∀ d, idxDir n [a, b, c] d = idxDir n [b, a, c] d := by
    intro d; simp only [idxDir, findDirIdx_swap01 h d]
    by_cases hpos : 0 < findDirIdx n (f3Sub n b a) (f3Sub n c a) d
    · rw [ite_eq_left hpos]
      have hlt := (findDirIdx_of_pos hpos).1
      exact (of_decide_eq_true (checkAll1_spec dflip01_props _ hlt)).2.2.1.symm
    · rw [ite_eq_right hpos]
      have h0 : findDirIdx n (f3Sub n b a) (f3Sub n c a) d = 0 := by omega
      rw [h0]
  have h4 : ∀ u w, idxOp n [a, b, c] u w = idxOp n [b, a, c] u w := by
    intro u w; simp only [idxOp, findPlaneIdx_swap01 h u, findPlaneIdx_swap01 h w]
    by_cases hu : findPlaneIdx n a b c u < 9
    · by_cases hw : findPlaneIdx n a b c w < 9
      · rw [ite_eq_left hu, ite_eq_left hw]
        have pu := of_decide_eq_true (checkAll1_spec hfl.1 _ hu)
        have pw := of_decide_eq_true (checkAll1_spec hfl.1 _ hw)
        have hop := of_decide_eq_true (checkAll2_spec hfl.2 _ _ hu hw)
        have hne_iff : (flip01 (findPlaneIdx n a b c u) != flip01 (findPlaneIdx n a b c w)) =
            (findPlaneIdx n a b c u != findPlaneIdx n a b c w) := by
          apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]
          exact ⟨fun hne he => hne (by rw [he]), fun hne he => hne (by rw [← pu.2.1, ← pw.2.1, he])⟩
        simp only [hu, hw, pu.1, pw.1, decide_true, Bool.true_and, hne_iff, hop]
      · simp [hu, hw]
    · simp [hu]
  have h5 : ∀ u w, idxFl n [a, b, c] u w = idxFl n [b, a, c] u w := by
    intro u w; simp only [idxFl, findDirIdx_swap01 h u, findDirIdx_swap01 h w]
    by_cases hu : 0 < findDirIdx n (f3Sub n b a) (f3Sub n c a) u
    · by_cases hw : 0 < findDirIdx n (f3Sub n b a) (f3Sub n c a) w
      · rw [ite_eq_left hu, ite_eq_left hw]
        have hult := (findDirIdx_of_pos hu).1; have hwlt := (findDirIdx_of_pos hw).1
        have pu := of_decide_eq_true (checkAll1_spec dflip01_props _ hult)
        have pw := of_decide_eq_true (checkAll1_spec dflip01_props _ hwlt)
        have hsup : 0 < dflip01 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u) := by
          have : dflip01 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u) ≠ 0 := fun e => by
            have := pu.2.2.2.1.mp e; omega
          omega
        have hswp : 0 < dflip01 (findDirIdx n (f3Sub n b a) (f3Sub n c a) w) := by
          have : dflip01 (findDirIdx n (f3Sub n b a) (f3Sub n c a) w) ≠ 0 := fun e => by
            have := pw.2.2.2.1.mp e; omega
          omega
        have hne1 : (dflip01 (findDirIdx n (f3Sub n b a) (f3Sub n c a) w) != dflip01 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u)) =
            (findDirIdx n (f3Sub n b a) (f3Sub n c a) w != findDirIdx n (f3Sub n b a) (f3Sub n c a) u) := by
          apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]
          exact ⟨fun hne he => hne (by rw [he]), fun hne he => hne (by rw [← pw.2.1, ← pu.2.1, he])⟩
        have hne2 : (dflip01 (findDirIdx n (f3Sub n b a) (f3Sub n c a) w) != f3Neg 2 (dflip01 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u))) =
            (findDirIdx n (f3Sub n b a) (f3Sub n c a) w != f3Neg 2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u)) := by
          rw [← pu.2.2.2.2.2]
          have pnu := of_decide_eq_true (checkAll1_spec dflip01_props _ (f3Neg_lt 2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u)))
          apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]
          exact ⟨fun hne he => hne (by rw [he]), fun hne he => hne (by rw [← pw.2.1, ← pnu.2.1, he])⟩
        simp only [hu, hw, hsup, hswp, decide_true, Bool.true_and, hne1, hne2, pu.2.2.2.2.1]
      · simp [hu, hw]
    · simp [hu]
  have h6 : ∀ x y, idxRL n [a, b, c] x y = idxRL n [b, a, c] x y := fun _ _ => rfl
  have h7 : ∀ x y z, idxRP n [a, b, c] x y z = idxRP n [b, a, c] x y z := by
    intro x y z; simp only [idxRP, sort3_comm12]
    by_cases h0 : findPlaneIdx n x y z a < 9 <;> by_cases h1 : findPlaneIdx n x y z b < 9 <;>
      by_cases h2 : findPlaneIdx n x y z c < 9 <;> simp [h0, h1, h2]
  unfold K_total
  simp only [h1, h2, h3, h4, h5, h6, h7]

theorem validRow3_of_perm {n : Nat} {I1 I2 : List Nat} (h1 : ValidRow3 n I1) (hp : List.Perm I1 I2) :
    ValidRow3 n I2 := by
  refine ⟨by rw [← hp.length_eq]; exact h1.1,
          fun x hx => h1.2.1 x (hp.mem_iff.mpr hx),
          (hp.nodup_iff).mp h1.2.2.1,
          by rw [HasAffineLine_congr (fun x => hp.mem_iff.symm)]; exact h1.2.2.2⟩

theorem K_total_perm_left {n : Nat} {I1 I2 : List Nat} (h1 : ValidRow3 n I1) (hp : List.Perm I1 I2) (J : List Nat) :
    K_total n I1 J = K_total n I2 J := by
  have hlen := hp.length_eq
  have h2 := validRow3_of_perm h1 hp
  match I1, I2 with
  | [], [] => rfl
  | [a], [x] =>
    have hx : x ∈ [a] := hp.mem_iff.mpr (by simp)
    simp only [List.mem_singleton] at hx; subst hx; rfl
  | [a, b], [x, y] =>
    have hx : x ∈ [a, b] := hp.mem_iff.mpr (by simp)
    have hy : y ∈ [a, b] := hp.mem_iff.mpr (by simp)
    have hxy : x ≠ y := (validRow3_pair_elim h2).2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact K_total_swap_pair h1 J
    · exact absurd rfl hxy
  | [a, b, c], [x, y, z] =>
    have hx : x ∈ [a, b, c] := hp.mem_iff.mpr (by simp)
    have hy : y ∈ [a, b, c] := hp.mem_iff.mpr (by simp)
    have hz : z ∈ [a, b, c] := hp.mem_iff.mpr (by simp)
    rcases validRow3_triple_elim h2 with ⟨_, _, _, hxy, hxz, hyz, _⟩
    have h_acb : ValidRow3 n [a, c, b] := validRow3_of_perm h1 (by exact List.Perm.cons a (List.Perm.swap c b []))
    have h_bac : ValidRow3 n [b, a, c] := validRow3_of_perm h1 (by exact List.Perm.swap b a [c])
    have h_bca : ValidRow3 n [b, c, a] := validRow3_of_perm h_bac (by exact List.Perm.cons b (List.Perm.swap c a []))
    have h_cab : ValidRow3 n [c, a, b] := validRow3_of_perm h_acb (by exact List.Perm.swap c a [b])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
    all_goals try exact absurd rfl hxy
    all_goals try exact absurd rfl hxz
    all_goals try exact absurd rfl hyz
    · rfl
    · exact K_total_swap12_triple h1 J
    · exact K_total_swap01_triple h1 J
    · exact (K_total_swap01_triple h1 J).trans (K_total_swap12_triple h_bac J)
    · exact (K_total_swap12_triple h1 J).trans (K_total_swap01_triple h_acb J)
    · exact ((K_total_swap01_triple h1 J).trans (K_total_swap12_triple h_bac J)).trans (K_total_swap01_triple h_bca J)
  | _ :: _ :: _ :: _ :: _, _ => have := h1.1; simp at this
  | [], _ :: _ | [_], [] | [_], _ :: _ :: _ | [_, _], [] | [_, _], [_] | [_, _], _ :: _ :: _ :: _
  | [_, _, _], [] | [_, _, _], [_] | [_, _, _], [_, _] | [_, _, _], _ :: _ :: _ :: _ :: _ =>
    simp at hlen

theorem K_total_perm {n : Nat} {I1 I2 J1 J2 : List Nat}
    (hI : ValidRow3 n I1) (hJ : ValidRow3 n J1)
    (hpI : List.Perm I1 I2) (hpJ : List.Perm J1 J2) :
    K_total n I1 J1 = K_total n I2 J2 := by
  rw [K_total_perm_left hI hpI J1, K_total_symm n I2 J1, K_total_perm_left hJ hpJ I2, K_total_symm n J2 I2]

/-! ## Section 5B. Affine Pullback & Local Support Collapse (`K_total n (I'.map ψ) (J'.map ψ) = K_fast5 I' J'`) -/

theorem affMap_planePt {n p0 : Nat} {B : List Nat} (hB : ∀ b ∈ B, b < pow3 n) (a b c k : Nat) :
    planePt n (affMap n p0 B a) (affMap n p0 B b) (affMap n p0 B c) k =
    affMap n p0 B (planePt B.length a b c k) := by
  unfold planePt
  rw [affMap_sub hB b a, affMap_sub hB c a, ← linComb_smul n B hB, ← linComb_smul n B hB,
      ← linComb_add n B hB, affMap_add_lin hB]

theorem linComb_dirPt {n : Nat} {B : List Nat} (hB : ∀ b ∈ B, b < pow3 n) (u v k : Nat) :
    dirPt n (linComb n B u) (linComb n B v) k = linComb n B (dirPt B.length u v k) := by
  unfold dirPt
  rw [← linComb_smul n B hB, ← linComb_smul n B hB, ← linComb_add n B hB]

theorem planePt_embed {r m a b c k : Nat} (hrm : r ≤ m) (ha : a < pow3 r) (hb : b < pow3 r) (hc : c < pow3 r) :
    planePt m a b c k = planePt r a b c k := by
  unfold planePt
  rw [f3Sub_embed hrm hb ha, f3Sub_embed hrm hc ha,
      f3Smul_embed hrm (f3Sub_lt r b a), f3Smul_embed hrm (f3Sub_lt r c a),
      f3Add_embed hrm (f3Smul_lt r _ _) (f3Smul_lt r _ _),
      f3Add_embed hrm ha (f3Add_lt r _ _)]

theorem dirPt_embed {r m u v k : Nat} (hrm : r ≤ m) (hu : u < pow3 r) (hv : v < pow3 r) :
    dirPt m u v k = dirPt r u v k := by
  unfold dirPt
  rw [f3Smul_embed hrm hu, f3Smul_embed hrm hv,
      f3Add_embed hrm (f3Smul_lt r _ _) (f3Smul_lt r _ _)]

theorem planePt_013 {r k : Nat} (hr : 2 ≤ r) (hk : k < 9) : planePt r 0 1 3 k = k := by
  have h0 : 0 < pow3 2 := by decide
  have h1 : 1 < pow3 2 := by decide
  have h3 : 3 < pow3 2 := by decide
  rw [planePt_embed hr h0 h1 h3]
  have hck : checkAll1 9 (fun t => decide (planePt 2 0 1 3 t = t)) = true := by decide
  exact of_decide_eq_true (checkAll1_spec hck k hk)

theorem dirPt_13 {r k : Nat} (hr : 2 ≤ r) (hk : k < 9) :
    dirPt r (f3Sub r 1 0) (f3Sub r 3 0) k = k := by
  have h0 : 0 < pow3 2 := by decide
  have h1 : 1 < pow3 2 := by decide
  have h3 : 3 < pow3 2 := by decide
  rw [f3Sub_embed hr h1 h0, f3Sub_embed hr h3 h0,
      dirPt_embed hr (f3Sub_lt 2 1 0) (f3Sub_lt 2 3 0)]
  have hck : checkAll1 9 (fun t => decide (dirPt 2 (f3Sub 2 1 0) (f3Sub 2 3 0) t = t)) = true := by decide
  exact of_decide_eq_true (checkAll1_spec hck k hk)

theorem planePt_comp_f32 (n a b c k0 k1 k2 r : Nat) (hk0 : k0 < 9) (hk1 : k1 < 9) (hk2 : k2 < 9) :
    planePt n a b c (planePt 2 k0 k1 k2 r) =
    planePt n (planePt n a b c k0) (planePt n a b c k1) (planePt n a b c k2) r := by
  have hB : ∀ x ∈ [f3Sub n b a, f3Sub n c a], x < pow3 n := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact f3Sub_lt n _ _
  have hp2 : planePt 2 k0 k1 k2 r < 9 := f3Add_lt 2 _ _
  rw [planePt_eq_affMap2 n a b c _ hp2, planePt_eq_affMap2 n a b c k0 hk0,
      planePt_eq_affMap2 n a b c k1 hk1, planePt_eq_affMap2 n a b c k2 hk2,
      affMap_planePt hB k0 k1 k2 r]; rfl

theorem dirPt_comp_f32 (n u v d1 d2 r : Nat) (hu : u < pow3 n) (hv : v < pow3 n)
    (hd1 : d1 < 9) (hd2 : d2 < 9) :
    dirPt n u v (dirPt 2 d1 d2 r) = dirPt n (dirPt n u v d1) (dirPt n u v d2) r := by
  have hB : ∀ x ∈ [u, v], x < pow3 n := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  have hd : dirPt 2 d1 d2 r < 9 := f3Add_lt 2 _ _
  rw [dirPt_eq_linComb2 n u v _ hd, dirPt_eq_linComb2 n u v d1 hd1,
      dirPt_eq_linComb2 n u v d2 hd2, linComb_dirPt hB d1 d2 r]; rfl

private theorem planePt_f32_surj {k0 k1 k2 : Nat} (hfr : isFrame2 k0 k1 k2 = true) (p : Nat) (hp : p < 9) :
    ∃ r, r < 9 ∧ planePt 2 k0 k1 k2 r = p := by
  have h1 := findPlaneIdx_f32_eq_shift_word k0 k1 k2 hfr p hp
  have hlt : findPlaneIdx 2 k0 k1 k2 p < 9 := by rw [h1]; exact f3Add_lt 2 _ _
  exact ⟨findPlaneIdx 2 k0 k1 k2 p, hlt, findPlaneIdx_of_lt hlt⟩

private theorem dirPt_f32_surj {d1 d2 : Nat}
    (hd1 : d1 < 9) (hd2 : d2 < 9) (h10 : d1 ≠ 0) (h20 : d2 ≠ 0) (h12 : d2 ≠ d1) (hn : d2 ≠ f3Neg 2 d1)
    (p : Nat) (hp : p < 9) : ∃ r, r < 9 ∧ dirPt 2 d1 d2 r = p := by
  have hfr : isFrame2 0 d1 d2 = true := by
    unfold isFrame2
    have hth : d2 ≠ f3Third 2 0 d1 := by
      unfold f3Third; rw [f3Add_zero_left 2 d1 hd1]; exact hn
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨by decide, hd1⟩, hd2⟩, h10.symm⟩, h20.symm⟩, h12.symm⟩, hth⟩
  rcases planePt_f32_surj hfr p hp with ⟨r, hr, hhit⟩
  refine ⟨r, hr, ?_⟩
  have heq : planePt 2 0 d1 d2 r = dirPt 2 d1 d2 r := by
    unfold planePt dirPt
    have hs1 : f3Sub 2 d1 0 = d1 := by unfold f3Sub; rw [f3Neg_zero, f3Add_zero_right 2 d1 hd1]
    have hs2 : f3Sub 2 d2 0 = d2 := by unfold f3Sub; rw [f3Neg_zero, f3Add_zero_right 2 d2 hd2]
    rw [hs1, hs2, f3Add_zero_left 2 _ (f3Add_lt 2 _ _)]
  rw [← heq]; exact hhit

/-! ### Exact Characterization of `ptsOfRow5` and `dirsOfRow5` -/

private theorem ptsOfRow5_triple_eq {r a b c : Nat} (hr5 : r ≤ 5)
    (ha : a < pow3 r) (hb : b < pow3 r) (hc : c < pow3 r) :
    ptsOfRow5 [a, b, c] = (List.range 9).map (fun k => (planePt r a b c k, k)) := by
  have hsub_ba : f3Sub5 b a = f3Sub r b a := by rw [f3Sub5_eq, f3Sub_embed hr5 hb ha]
  have hsub_ca : f3Sub5 c a = f3Sub r c a := by rw [f3Sub5_eq, f3Sub_embed hr5 hc ha]
  have hu : f3Sub r b a < pow3 r := f3Sub_lt r b a
  have hv : f3Sub r c a < pow3 r := f3Sub_lt r c a
  have hu2 : f3Neg r (f3Sub r b a) < pow3 r := f3Neg_lt r _
  have hv2 : f3Neg r (f3Sub r c a) < pow3 r := f3Neg_lt r _
  have ha_u2 : f3Add r a (f3Neg r (f3Sub r b a)) < pow3 r := f3Add_lt r _ _
  have ha_v2 : f3Add r a (f3Neg r (f3Sub r c a)) < pow3 r := f3Add_lt r _ _
  have hneg_u : f3Neg5 (f3Sub r b a) = f3Neg r (f3Sub r b a) := by rw [f3Neg5_eq, f3Neg_embed hr5 hu]
  have hneg_v : f3Neg5 (f3Sub r c a) = f3Neg r (f3Sub r c a) := by rw [f3Neg5_eq, f3Neg_embed hr5 hv]
  have hc_eq : f3Add r a (f3Sub r c a) = c := by rw [f3Add_comm, f3Add_sub_cancel r c a hc]
  have hb_eq : f3Add r a (f3Sub r b a) = b := by rw [f3Add_comm, f3Add_sub_cancel r b a hb]
  simp only [ptsOfRow5, hsub_ba, hsub_ca, hneg_u, hneg_v, f3Add5_eq,
    f3Add_embed hr5 ha hu2, f3Add_embed hr5 ha hv2,
    f3Add_embed hr5 hc hu, f3Add_embed hr5 hc hu2,
    f3Add_embed hr5 ha_v2 hu, f3Add_embed hr5 ha_v2 hu2]
  have hr9 : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := rfl
  rw [hr9]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
  have p0 : planePt r a b c 0 = a := by
    change f3Add r a (f3Add r 0 0) = a; rw [f3Add_zero_left r 0 (pow3_pos r), f3Add_zero_right r a ha]
  have p1 : planePt r a b c 1 = b := by
    change f3Add r a (f3Add r (f3Sub r b a % pow3 r) 0) = b; rw [Nat.mod_eq_of_lt hu, f3Add_zero_right r _ hu, hb_eq]
  have p2 : planePt r a b c 2 = f3Add r a (f3Neg r (f3Sub r b a)) := by
    change f3Add r a (f3Add r (f3Neg r (f3Sub r b a)) 0) = _; rw [f3Add_zero_right r _ hu2]
  have p3 : planePt r a b c 3 = c := by
    change f3Add r a (f3Add r 0 (f3Sub r c a % pow3 r)) = c; rw [Nat.mod_eq_of_lt hv, f3Add_zero_left r _ hv, hc_eq]
  have p4 : planePt r a b c 4 = f3Add r c (f3Sub r b a) := by
    change f3Add r a (f3Add r (f3Sub r b a % pow3 r) (f3Sub r c a % pow3 r)) = _
    rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv, f3Add_comm r (f3Sub r b a) (f3Sub r c a), ← f3Add_assoc, hc_eq]
  have p5 : planePt r a b c 5 = f3Add r c (f3Neg r (f3Sub r b a)) := by
    change f3Add r a (f3Add r (f3Neg r (f3Sub r b a)) (f3Sub r c a % pow3 r)) = _
    rw [Nat.mod_eq_of_lt hv, f3Add_comm r (f3Neg r (f3Sub r b a)) (f3Sub r c a), ← f3Add_assoc, hc_eq]
  have p6 : planePt r a b c 6 = f3Add r a (f3Neg r (f3Sub r c a)) := by
    change f3Add r a (f3Add r 0 (f3Neg r (f3Sub r c a))) = _; rw [f3Add_zero_left r _ hv2]
  have p7 : planePt r a b c 7 = f3Add r (f3Add r a (f3Neg r (f3Sub r c a))) (f3Sub r b a) := by
    change f3Add r a (f3Add r (f3Sub r b a % pow3 r) (f3Neg r (f3Sub r c a))) = _
    rw [Nat.mod_eq_of_lt hu, f3Add_comm r (f3Sub r b a) (f3Neg r (f3Sub r c a)), ← f3Add_assoc]
  have p8 : planePt r a b c 8 = f3Add r (f3Add r a (f3Neg r (f3Sub r c a))) (f3Neg r (f3Sub r b a)) := by
    change f3Add r a (f3Add r (f3Neg r (f3Sub r b a)) (f3Neg r (f3Sub r c a))) = _
    rw [f3Add_comm r (f3Neg r (f3Sub r b a)) (f3Neg r (f3Sub r c a)), ← f3Add_assoc]
  exact ⟨p0.symm, p1.symm, p2.symm, p3.symm, p4.symm, p5.symm, p6.symm, p7.symm, p8.symm⟩

private theorem dirsOfRow5_triple_eq {r a b c : Nat} (hr5 : r ≤ 5)
    (ha : a < pow3 r) (hb : b < pow3 r) (hc : c < pow3 r) :
    dirsOfRow5 [a, b, c] = ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat).map (fun k => (dirPt r (f3Sub r b a) (f3Sub r c a) k, k)) := by
  have hsub_ba : f3Sub5 b a = f3Sub r b a := by rw [f3Sub5_eq, f3Sub_embed hr5 hb ha]
  have hsub_ca : f3Sub5 c a = f3Sub r c a := by rw [f3Sub5_eq, f3Sub_embed hr5 hc ha]
  have hu : f3Sub r b a < pow3 r := f3Sub_lt r b a
  have hv : f3Sub r c a < pow3 r := f3Sub_lt r c a
  have hu2 : f3Neg r (f3Sub r b a) < pow3 r := f3Neg_lt r _
  have hv2 : f3Neg r (f3Sub r c a) < pow3 r := f3Neg_lt r _
  have hneg_u : f3Neg5 (f3Sub r b a) = f3Neg r (f3Sub r b a) := by rw [f3Neg5_eq, f3Neg_embed hr5 hu]
  have hneg_v : f3Neg5 (f3Sub r c a) = f3Neg r (f3Sub r c a) := by rw [f3Neg5_eq, f3Neg_embed hr5 hv]
  simp only [dirsOfRow5, hsub_ba, hsub_ca, hneg_u, hneg_v, f3Add5_eq,
    f3Add_embed hr5 hu hv, f3Add_embed hr5 hu2 hv,
    f3Add_embed hr5 hu hv2, f3Add_embed hr5 hu2 hv2,
    List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
  have d1 : dirPt r (f3Sub r b a) (f3Sub r c a) 1 = f3Sub r b a := by
    change f3Add r (f3Sub r b a % pow3 r) 0 = _; rw [Nat.mod_eq_of_lt hu, f3Add_zero_right r _ hu]
  have d2 : dirPt r (f3Sub r b a) (f3Sub r c a) 2 = f3Neg r (f3Sub r b a) := by
    change f3Add r (f3Neg r (f3Sub r b a)) 0 = _; rw [f3Add_zero_right r _ hu2]
  have d3 : dirPt r (f3Sub r b a) (f3Sub r c a) 3 = f3Sub r c a := by
    change f3Add r 0 (f3Sub r c a % pow3 r) = _; rw [Nat.mod_eq_of_lt hv, f3Add_zero_left r _ hv]
  have d4 : dirPt r (f3Sub r b a) (f3Sub r c a) 4 = f3Add r (f3Sub r b a) (f3Sub r c a) := by
    change f3Add r (f3Sub r b a % pow3 r) (f3Sub r c a % pow3 r) = _; rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  have d5 : dirPt r (f3Sub r b a) (f3Sub r c a) 5 = f3Add r (f3Neg r (f3Sub r b a)) (f3Sub r c a) := by
    change f3Add r (f3Neg r (f3Sub r b a)) (f3Sub r c a % pow3 r) = _; rw [Nat.mod_eq_of_lt hv]
  have d6 : dirPt r (f3Sub r b a) (f3Sub r c a) 6 = f3Neg r (f3Sub r c a) := by
    change f3Add r 0 (f3Neg r (f3Sub r c a)) = _; rw [f3Add_zero_left r _ hv2]
  have d7 : dirPt r (f3Sub r b a) (f3Sub r c a) 7 = f3Add r (f3Sub r b a) (f3Neg r (f3Sub r c a)) := by
    change f3Add r (f3Sub r b a % pow3 r) (f3Neg r (f3Sub r c a)) = _; rw [Nat.mod_eq_of_lt hu]
  have d8 : dirPt r (f3Sub r b a) (f3Sub r c a) 8 = f3Add r (f3Neg r (f3Sub r b a)) (f3Neg r (f3Sub r c a)) := rfl
  exact ⟨d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm, d7.symm, d8.symm⟩

theorem validRow3_map_affMap {n p0 : Nat} {B : List Nat} (hli : LinIndep n B) {J' : List Nat}
    (hJ : ValidRow3 B.length J') : ValidRow3 n (J'.map (affMap n p0 B)) := by
  refine ⟨by rw [List.length_map]; exact hJ.1,
          fun z hz => by
            rw [List.mem_map] at hz; rcases hz with ⟨x, _, rfl⟩; exact affMap_lt n p0 B x,
          nodup_map_of_inj_on hJ.2.2.1 (fun x hx y hy hxy => affMap_inj hli (hJ.2.1 x hx) (hJ.2.1 y hy) hxy),
          ?_⟩
  cases h : HasAffineLine n (J'.map (affMap n p0 B)) with
  | false => rfl
  | true =>
    exfalso
    unfold HasAffineLine at h
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at h
    rcases h with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hne, ⟨c, hc, hce⟩⟩
    rw [affMap_third hli.1] at hce
    have hce' : c = f3Third B.length a b := affMap_inj hli (hJ.2.1 c hc) (f3Third_lt B.length a b) hce
    have ht : HasAffineLine B.length J' = true := by
      unfold HasAffineLine
      simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq]
      exact ⟨a, ha, b, hb, fun e => hne (by rw [e]), hce' ▸ hc⟩
    have hfl := hJ.2.2.2; rw [ht] at hfl; exact Bool.noConfusion hfl

theorem isValidRow5_of_validRow3_sorted {r : Nat} (hr5 : r ≤ 5) {J' : List Nat}
    (hJ : ValidRow3 r J') (hs : isSortedStrict J') : isValidRow5 J' = true := by
  have hlt5 : ∀ x ∈ J', x < 243 := fun x hx => Nat.lt_of_lt_of_le (hJ.2.1 x hx) (pow3_mono hr5)
  have hhl5 : hasLine5 J' = false := by
    rw [hasLine5_eq_HasAffineLine hs hlt5]
    cases h : HasAffineLine 5 J' with
    | false => rfl
    | true =>
      exfalso
      unfold HasAffineLine at h
      simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq] at h
      rcases h with ⟨a, ha, b, hb, hab, hc⟩
      rw [f3Third_embed hr5 (hJ.2.1 a ha) (hJ.2.1 b hb)] at hc
      have ht : HasAffineLine r J' = true := by
        unfold HasAffineLine
        simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq]
        exact ⟨a, ha, b, hb, hab, hc⟩
      have hfl := hJ.2.2.2; rw [ht] at hfl; exact Bool.noConfusion hfl
  unfold isValidRow5
  simp only [hJ.1, hhl5, decide_true, Bool.not_false, Bool.true_and]
  match J', hJ.1, hJ.2.2.1 with
  | [], _, _ | [_], _, _ => rfl
  | [a, b], _, hnd =>
    rw [List.nodup_cons] at hnd
    have hab : a ≠ b := fun e => hnd.1 (by simp [e])
    simp [hab]
  | [a, b, c], _, hnd =>
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have hab : a ≠ b := fun e => hnd.1 (by simp [e])
    have hac : a ≠ c := fun e => hnd.1 (by simp [e])
    have hbc : b ≠ c := fun e => hnd.2.1 (by simp [e])
    simp [hab, hac, hbc]
  | _ :: _ :: _ :: _ :: _, hlen, _ => simp at hlen

private theorem foldr_filter_map_nodup {α β : Type} {L : List α} {p : α → Prop} [DecidablePred p]
    {f : α → β} {key : β → Nat}
    (hnd : (L.map (fun x => key (f x))).Nodup) :
    ((L.foldr (fun x acc => if p x then f x :: acc else acc) []).map key).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldr_cons]
    by_cases hpa : p a
    · simp only [hpa, ite_true, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b, hb, hkb⟩
      have hsub : ∀ {L' : List α} {y : β},
          y ∈ L'.foldr (fun x acc => if p x then f x :: acc else acc) [] → ∃ x ∈ L', f x = y := by
        intro L' y hy
        induction L' with
        | nil => cases hy
        | cons u us ih' =>
          simp only [List.foldr_cons] at hy
          by_cases hpu : p u
          · simp only [hpu, ite_true, List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact ⟨u, by simp, rfl⟩
            · rcases ih' hy with ⟨x, hx, rfl⟩; exact ⟨x, by simp [hx], rfl⟩
          · simp only [hpu, ite_false] at hy
            rcases ih' hy with ⟨x, hx, rfl⟩; exact ⟨x, by simp [hx], rfl⟩
      rcases hsub hb with ⟨x, hx, rfl⟩
      exact hnd.1 (List.mem_map.mpr ⟨x, hx, hkb⟩)
    · simp only [hpa, ite_false]; exact ih hnd.2

private theorem foldr_filter_map_mem {α β : Type} (L : List α) (p : α → Prop) [DecidablePred p] (f : α → β) (y : β) :
    y ∈ L.foldr (fun x acc => if p x then f x :: acc else acc) [] ↔ ∃ x ∈ L, p x ∧ f x = y := by
  induction L with
  | nil => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  | cons a as ih =>
    simp only [List.foldr_cons]
    by_cases hpa : p a
    · simp only [hpa, ite_true, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨x, hx, hpx, rfl⟩)
        · exact ⟨a, by simp, hpa, rfl⟩
        · exact ⟨x, by simp [hx], hpx, rfl⟩
      · rintro ⟨x, hx, hpx, rfl⟩
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr ⟨x, hx, hpx, rfl⟩
    · simp only [hpa, ite_false, ih]
      constructor
      · rintro ⟨x, hx, hpx, rfl⟩; exact ⟨x, by simp [hx], hpx, rfl⟩
      · rintro ⟨x, hx, hpx, rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hpx hpa
        · exact ⟨x, hx, hpx, rfl⟩

/-! ### Exact `ptsOfRow5` & `dirsOfRow5` Affine Pullback Lemmas -/

private theorem ptsOfRow5_nodup_lt {r : Nat} (hr5 : r ≤ 5) {J' : List Nat} (hJ : ValidRow3 r J') :
    ((ptsOfRow5 J').map Prod.fst).Nodup ∧ (∀ p ∈ ptsOfRow5 J', p.1 < pow3 r) := by
  match J', hJ.1 with
  | [], _ => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | [a], _ =>
    exact ⟨by simp [ptsOfRow5], fun p hp => by simp [ptsOfRow5] at hp; rcases hp with rfl; exact hJ.2.1 a (by simp)⟩
  | [a, b], _ =>
    rcases validRow3_pair_elim hJ with ⟨ha, hb, hab⟩
    have ht : f3Third5 a b = f3Third r a b := by rw [f3Third5_eq, f3Third_embed hr5 ha hb]
    have hta := f3Third_ne_left ha hb hab
    have htb := f3Third_ne_right ha hb hab
    simp only [ptsOfRow5, ht, List.map_cons, List.map_nil]
    refine ⟨by simp [hab, hta.symm, htb.symm], fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact f3Third_lt r a b
  | [a, b, c], _ =>
    rcases validRow3_triple_elim hJ with ⟨ha, hb, hc, hab, hac, hbc, hth⟩
    rw [ptsOfRow5_triple_eq hr5 ha hb hc]
    have hinj := planePt_inj_of_valid hJ
    refine ⟨?_, ?_⟩
    · rw [List.map_map]
      have hnd9 : (List.range 9).Nodup := by decide
      exact nodup_map_of_inj_on hnd9 (fun i hi j hj heq =>
        hinj i j (List.mem_range.mp hi) (List.mem_range.mp hj) heq)
    · intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨k, _, rfl⟩
      exact f3Add_lt r _ _
  | _ :: _ :: _ :: _ :: _, hlen => simp at hlen

private theorem ptsOfRow5_eval {n p0 : Nat} {B : List Nat} (hli : LinIndep n B) (hr5 : B.length ≤ 5)
    {J' : List Nat} (hJ : ValidRow3 B.length J') :
    (∀ y kj, (y, kj) ∈ ptsOfRow5 J' →
      idxPt n (J'.map (affMap n p0 B)) (affMap n p0 B y) = ptIdxOf kj J'.length ∧
      ptIdxOf kj J'.length < 6) ∧
    (∀ z, (∀ p ∈ ptsOfRow5 J', affMap n p0 B p.1 ≠ z) →
      idxPt n (J'.map (affMap n p0 B)) z = 6) := by
  let ψ := affMap n p0 B
  have hJ_lt := (ptsOfRow5_nodup_lt hr5 hJ).2
  match J', hJ.1 with
  | [], _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ => rfl)⟩
  | [a], _ =>
    have ha : a < pow3 B.length := hJ.2.1 a (by simp)
    constructor
    · intro y kj hmem
      simp only [ptsOfRow5, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      simp [idxPt, ptIdxOf]
    · intro z hmiss
      have hne : ψ a ≠ z := hmiss (a, 0) (by simp [ptsOfRow5])
      simp only [List.map_cons, List.map_nil, idxPt]
      have hb : (ψ a == z) = false := beq_eq_false_iff_ne.mpr hne
      simp [ψ, hb]
  | [a, b], _ =>
    rcases validRow3_pair_elim hJ with ⟨ha, hb, hab⟩
    have ht : f3Third5 a b = f3Third B.length a b := by rw [f3Third5_eq, f3Third_embed hr5 ha hb]
    have hta := f3Third_ne_left ha hb hab
    have htb := f3Third_ne_right ha hb hab
    have hth_eq : f3Third n (ψ a) (ψ b) = ψ (f3Third B.length a b) := affMap_third hli.1 a b
    constructor
    · intro y kj hmem
      simp only [ptsOfRow5, ht, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      simp only [List.map_cons, List.map_nil, idxPt, List.length_cons, List.length_nil, ptIdxOf]
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
      · rw [hth_eq]
        have h1 : (ψ a == ψ (f3Third B.length a b)) = false :=
          beq_eq_false_iff_ne.mpr (fun e => hta (affMap_inj hli ha (f3Third_lt B.length a b) e).symm)
        have h2 : (ψ b == ψ (f3Third B.length a b)) = false :=
          beq_eq_false_iff_ne.mpr (fun e => htb (affMap_inj hli hb (f3Third_lt B.length a b) e).symm)
        simp [ψ, h1, h2]
    · intro z hmiss
      have h1 : (ψ a == z) = false := beq_eq_false_iff_ne.mpr (hmiss (a, 1) (by simp [ptsOfRow5]))
      have h2 : (ψ b == z) = false := beq_eq_false_iff_ne.mpr (hmiss (b, 1) (by simp [ptsOfRow5]))
      have h3 : (f3Third n (ψ a) (ψ b) == z) = false := by
        rw [hth_eq]; exact beq_eq_false_iff_ne.mpr (hmiss (f3Third B.length a b, 2) (by simp [ptsOfRow5, ht]))
      simp [ψ, idxPt, h1, h2, h3]
  | [a, b, c], _ =>
    rcases validRow3_triple_elim hJ with ⟨ha, hb, hc, hab, hac, hbc, hth⟩
    have hmap_val : ValidRow3 n [ψ a, ψ b, ψ c] := validRow3_map_affMap hli hJ
    have hinj := planePt_inj_of_valid hmap_val
    have hpts := ptsOfRow5_triple_eq hr5 ha hb hc
    constructor
    · intro y kj hmem
      rw [hpts, List.mem_map] at hmem
      rcases hmem with ⟨k, hk, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have hk9 : k < 9 := List.mem_range.mp hk
      have hfp : findPlaneIdx n (ψ a) (ψ b) (ψ c) (ψ (planePt B.length a b c k)) = k := by
        simp only [ψ]; rw [← affMap_planePt hli.1 a b c k]
        exact findPlaneIdx_hit hinj hk9
      simp only [List.map_cons, List.map_nil, idxPt, List.length_cons, List.length_nil, ptIdxOf]
      change ptOrbF32 (findPlaneIdx n (ψ a) (ψ b) (ψ c) (ψ (planePt B.length a b c k))) = ptOrbF32P k ∧ ptOrbF32P k < 6
      rw [hfp]
      have hck : checkAll1 9 (fun t => decide (ptOrbF32 t = ptOrbF32P t ∧ ptOrbF32P t < 6)) = true := by decide
      exact of_decide_eq_true (checkAll1_spec hck k hk9)
    · intro z hmiss
      have h9 : findPlaneIdx n (ψ a) (ψ b) (ψ c) z = 9 := by
        apply findPlaneIdx_miss
        intro k hk9
        rw [affMap_planePt hli.1 a b c k]
        exact hmiss (planePt B.length a b c k, k) (by rw [hpts]; exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk9, rfl⟩)
      simp only [List.map_cons, List.map_nil, idxPt]
      change ptOrbF32 (findPlaneIdx n (ψ a) (ψ b) (ψ c) z) = 6
      rw [h9]; rfl
  | _ :: _ :: _ :: _ :: _, hlen => simp at hlen

private theorem dirsOfRow5_nodup_lt {r : Nat} (hr5 : r ≤ 5) {J' : List Nat} (hJ : ValidRow3 r J') :
    ((dirsOfRow5 J').map Prod.fst).Nodup ∧ (∀ p ∈ dirsOfRow5 J', 0 < p.1 ∧ p.1 < pow3 r) := by
  match J', hJ.1 with
  | [], _ | [_], _ => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | [a, b], _ =>
    rcases validRow3_pair_elim hJ with ⟨ha, hb, hab⟩
    have hsub : f3Sub5 b a = f3Sub r b a := by rw [f3Sub5_eq, f3Sub_embed hr5 hb ha]
    have hu : f3Sub r b a < pow3 r := f3Sub_lt r b a
    have hneg : f3Neg5 (f3Sub r b a) = f3Neg r (f3Sub r b a) := by rw [f3Neg5_eq, f3Neg_embed hr5 hu]
    have hne0 : f3Sub r b a ≠ 0 := fun e => hab ((f3Sub_eq_zero_iff hb ha).mp e).symm
    have hne_neg : f3Sub r b a ≠ f3Neg r (f3Sub r b a) := (f3Neg_ne_self hu hne0).symm
    have hneg_ne0 : f3Neg r (f3Sub r b a) ≠ 0 := fun e => hne0 ((f3Neg_eq_zero_iff hu).mp e)
    simp only [dirsOfRow5, hsub, hneg, List.map_cons, List.map_nil]
    refine ⟨by simp [hne_neg], fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by omega, hu⟩
    · exact ⟨by omega, f3Neg_lt r _⟩
  | [a, b, c], _ =>
    rcases validRow3_triple_elim hJ with ⟨ha, hb, hc, hab, hac, hbc, hth⟩
    rw [dirsOfRow5_triple_eq hr5 ha hb hc]
    have hinj := dirPt_inj_of_valid hJ
    have hd0 : dirPt r (f3Sub r b a) (f3Sub r c a) 0 = 0 := by
      simp [dirPt, f3Smul, f3Add_zero_left r 0 (pow3_pos r)]
    refine ⟨?_, ?_⟩
    · rw [List.map_map]
      have hnd8 : ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat).Nodup := by decide
      exact nodup_map_of_inj_on hnd8 (fun i hi j hj heq => by
        have hi9 : i < 9 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hj9 : j < 9 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact hinj i j hi9 hj9 heq)
    · intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨k, hk, rfl⟩
      have hk19 : 1 ≤ k ∧ k < 9 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
      have hne0 : dirPt r (f3Sub r b a) (f3Sub r c a) k ≠ 0 := by
        intro e; have := hinj k 0 hk19.2 (by decide) (e.trans hd0.symm); omega
      exact ⟨by omega, f3Add_lt r _ _⟩
  | _ :: _ :: _ :: _ :: _, hlen => simp at hlen

private theorem dirsOfRow5_eval {n p0 : Nat} {B : List Nat} (hli : LinIndep n B) (hr5 : B.length ≤ 5)
    {J' : List Nat} (hJ : ValidRow3 B.length J') :
    (∀ y kj, (y, kj) ∈ dirsOfRow5 J' →
      idxDir n (J'.map (affMap n p0 B)) (linComb n B y) = dirIdxOf kj J'.length ∧
      dirIdxOf kj J'.length < 3) ∧
    (∀ d, (∀ p ∈ dirsOfRow5 J', linComb n B p.1 ≠ d) →
      idxDir n (J'.map (affMap n p0 B)) d = 3) := by
  let ψ := affMap n p0 B
  match J', hJ.1 with
  | [], _ | [_], _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ => rfl)⟩
  | [a, b], _ =>
    rcases validRow3_pair_elim hJ with ⟨ha, hb, hab⟩
    have hsub : f3Sub5 b a = f3Sub B.length b a := by rw [f3Sub5_eq, f3Sub_embed hr5 hb ha]
    have hu : f3Sub B.length b a < pow3 B.length := f3Sub_lt B.length b a
    have hneg : f3Neg5 (f3Sub B.length b a) = f3Neg B.length (f3Sub B.length b a) := by
      rw [f3Neg5_eq, f3Neg_embed hr5 hu]
    have hsub_map : f3Sub n (ψ b) (ψ a) = linComb n B (f3Sub B.length b a) := affMap_sub hli.1 b a
    have hneg_map : f3Neg n (f3Sub n (ψ b) (ψ a)) = linComb n B (f3Neg B.length (f3Sub B.length b a)) := by
      rw [hsub_map, linComb_neg n B hli.1]
    constructor
    · intro y kj hmem
      simp only [dirsOfRow5, hsub, hneg, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      simp only [List.map_cons, List.map_nil, idxDir, List.length_cons, List.length_nil, dirIdxOf]
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [ψ, hsub_map]
      · simp [ψ, hneg_map]
    · intro d hmiss
      have h1 : (d == f3Sub n (ψ b) (ψ a)) = false := by
        rw [hsub_map]; exact beq_eq_false_iff_ne.mpr (fun e => hmiss (f3Sub B.length b a, 1) (by simp [dirsOfRow5, hsub]) e.symm)
      have h2 : (d == f3Neg n (f3Sub n (ψ b) (ψ a))) = false := by
        rw [hneg_map]; exact beq_eq_false_iff_ne.mpr (fun e => hmiss (f3Neg B.length (f3Sub B.length b a), 2) (by simp [dirsOfRow5, hsub, hneg]) e.symm)
      simp [ψ, idxDir, h1, h2]
  | [a, b, c], _ =>
    rcases validRow3_triple_elim hJ with ⟨ha, hb, hc, hab, hac, hbc, hth⟩
    have hmap_val : ValidRow3 n [ψ a, ψ b, ψ c] := validRow3_map_affMap hli hJ
    have hinj := dirPt_inj_of_valid hmap_val
    have hdirs := dirsOfRow5_triple_eq hr5 ha hb hc
    have hsu : f3Sub n (ψ b) (ψ a) = linComb n B (f3Sub B.length b a) := affMap_sub hli.1 b a
    have hsv : f3Sub n (ψ c) (ψ a) = linComb n B (f3Sub B.length c a) := affMap_sub hli.1 c a
    constructor
    · intro y kj hmem
      rw [hdirs, List.mem_map] at hmem
      rcases hmem with ⟨k, hk, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have hk19 : 1 ≤ k ∧ k < 9 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
      have hfd : findDirIdx n (f3Sub n (ψ b) (ψ a)) (f3Sub n (ψ c) (ψ a))
          (linComb n B (dirPt B.length (f3Sub B.length b a) (f3Sub B.length c a) k)) = k := by
        rw [← linComb_dirPt hli.1, ← hsu, ← hsv]
        exact findDirIdx_hit hinj hk19.1 hk19.2
      simp only [List.map_cons, List.map_nil, idxDir, List.length_cons, List.length_nil, dirIdxOf]
      change dirOrbF32 (findDirIdx n (f3Sub n (ψ b) (ψ a)) (f3Sub n (ψ c) (ψ a))
          (linComb n B (dirPt B.length (f3Sub B.length b a) (f3Sub B.length c a) k))) = dirOrbF32P k ∧ dirOrbF32P k < 3
      rw [hfd]
      have hck : checkAll1 9 (fun t => if t == 0 then true else decide (dirOrbF32 t = dirOrbF32P t ∧ dirOrbF32P t < 3)) = true := by decide
      have h1 := checkAll1_spec hck k hk19.2
      have hne0 : (k == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hne0] at h1
      exact of_decide_eq_true h1
    · intro d hmiss
      have h0 : findDirIdx n (f3Sub n (ψ b) (ψ a)) (f3Sub n (ψ c) (ψ a)) d = 0 := by
        apply findDirIdx_miss
        intro k hk1 hk9
        rw [hsu, hsv, linComb_dirPt hli.1]
        have hkm : k ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat) := by
          match k with
          | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp
          | 0 | _ + 9 => omega
        exact hmiss (dirPt B.length (f3Sub B.length b a) (f3Sub B.length c a) k, k)
          (by rw [hdirs]; exact List.mem_map.mpr ⟨k, hkm, rfl⟩)
      simp only [List.map_cons, List.map_nil, idxDir]
      change dirOrbF32 (findDirIdx n (f3Sub n (ψ b) (ψ a)) (f3Sub n (ψ c) (ψ a)) d) = 3
      rw [h0]; rfl
  | _ :: _ :: _ :: _ :: _, hlen => simp at hlen

private theorem validRow3_canonicalI {r : Nat} {I' : List Nat}
    (hI : I' = [] ∨ I' = [0] ∨ (1 ≤ r ∧ I' = [0, 1]) ∨ (2 ≤ r ∧ I' = [0, 1, 3])) :
    ValidRow3 r I' := by
  rcases hI with rfl | rfl | ⟨hr1, rfl⟩ | ⟨hr2, rfl⟩
  · exact ⟨by decide, (fun _ h => by cases h), List.nodup_nil, rfl⟩
  · exact ⟨by decide, fun x hx => by simp at hx; subst hx; exact pow3_pos r, by simp, rfl⟩
  · have h3 : 3 ≤ pow3 r := pow3_mono hr1
    refine ⟨by decide, fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega, by simp, ?_⟩
    have h0 : 0 < pow3 r := by omega
    have h1 : 1 < pow3 r := by omega
    have ht01 : f3Third r 0 1 = 2 := by rw [f3Third_embed hr1 (by decide) (by decide)]; rfl
    have ht10 : f3Third r 1 0 = 2 := by rw [f3Third_comm, ht01]
    simp [HasAffineLine, ht01, ht10]
  · have h9 : 9 ≤ pow3 r := pow3_mono hr2
    refine ⟨by decide, fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega, by simp, ?_⟩
    have ht01 : f3Third r 0 1 = 2 := by rw [f3Third_embed hr2 (by decide) (by decide)]; rfl
    have ht03 : f3Third r 0 3 = 6 := by rw [f3Third_embed hr2 (by decide) (by decide)]; rfl
    have ht13 : f3Third r 1 3 = 8 := by rw [f3Third_embed hr2 (by decide) (by decide)]; rfl
    simp [HasAffineLine, ht01, ht03, ht13, f3Third_comm r 1 0, f3Third_comm r 3 0, f3Third_comm r 3 1]

private theorem triF32_of_valid_f32 :
    checkAll1 9 (fun a => checkAll1 9 (fun b => checkAll1 9 (fun c =>
      if a == b || a == c || b == c || c == f3Third 2 a b then true
      else
        let (s0, s1, s2) := sort3 a b c
        let idx := triF32Idx s0 s1 s2
        decide (idx < 72 ∧ triF32 idx = (s0, s1, s2))))) = true := by decide

private theorem idxRP_sort3_f32 (a b c j0 j1 j2 : Nat) :
    idxRP 2 [j0, j1, j2] a b c =
    idxRP 2 [(sort3 j0 j1 j2).1, (sort3 j0 j1 j2).2.1, (sort3 j0 j1 j2).2.2] a b c := by
  by_cases h1 : j0 ≤ j1
  · by_cases h2 : j2 ≤ j0
    · have hs : sort3 j0 j1 j2 = (j2, j0, j1) := by unfold sort3; simp [h1, h2]
      rw [hs]; dsimp only [idxRP]
      by_cases p0 : findPlaneIdx 2 a b c j0 < 9 <;> by_cases p1 : findPlaneIdx 2 a b c j1 < 9 <;>
        by_cases p2 : findPlaneIdx 2 a b c j2 < 9 <;>
        simp only [p0, p1, p2, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
      rw [sort3_comm12 (findPlaneIdx 2 a b c j2), sort3_comm23 (findPlaneIdx 2 a b c j0)]
    · by_cases h3 : j2 ≤ j1
      · have hs : sort3 j0 j1 j2 = (j0, j2, j1) := by unfold sort3; simp [h1, h2, h3]
        rw [hs]; dsimp only [idxRP]
        by_cases p0 : findPlaneIdx 2 a b c j0 < 9 <;> by_cases p1 : findPlaneIdx 2 a b c j1 < 9 <;>
          by_cases p2 : findPlaneIdx 2 a b c j2 < 9 <;>
          simp only [p0, p1, p2, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
        rw [sort3_comm23]
      · have hs : sort3 j0 j1 j2 = (j0, j1, j2) := by unfold sort3; simp [h1, h2, h3]
        rw [hs]
  · by_cases h2 : j2 ≤ j1
    · have hs : sort3 j0 j1 j2 = (j2, j1, j0) := by unfold sort3; simp [h1, h2]
      rw [hs]; dsimp only [idxRP]
      by_cases p0 : findPlaneIdx 2 a b c j0 < 9 <;> by_cases p1 : findPlaneIdx 2 a b c j1 < 9 <;>
        by_cases p2 : findPlaneIdx 2 a b c j2 < 9 <;>
        simp only [p0, p1, p2, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
      rw [sort3_comm23 (findPlaneIdx 2 a b c j2), sort3_comm12 (findPlaneIdx 2 a b c j2), sort3_comm23 (findPlaneIdx 2 a b c j0)]
    · by_cases h3 : j2 ≤ j0
      · have hs : sort3 j0 j1 j2 = (j1, j2, j0) := by unfold sort3; simp [h1, h2, h3]
        rw [hs]; dsimp only [idxRP]
        by_cases p0 : findPlaneIdx 2 a b c j0 < 9 <;> by_cases p1 : findPlaneIdx 2 a b c j1 < 9 <;>
          by_cases p2 : findPlaneIdx 2 a b c j2 < 9 <;>
          simp only [p0, p1, p2, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
        rw [sort3_comm23 (findPlaneIdx 2 a b c j1), sort3_comm12 (findPlaneIdx 2 a b c j1)]
      · have hs : sort3 j0 j1 j2 = (j1, j0, j2) := by unfold sort3; simp [h1, h2, h3]
        rw [hs]; dsimp only [idxRP]
        by_cases p0 : findPlaneIdx 2 a b c j0 < 9 <;> by_cases p1 : findPlaneIdx 2 a b c j1 < 9 <;>
          by_cases p2 : findPlaneIdx 2 a b c j2 < 9 <;>
          simp only [p0, p1, p2, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
        rw [sort3_comm12]

private theorem sumList_eq_zero_of_forall {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, f x = 0) : sumList L f = 0 := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [sumList, h a (by simp), ih (fun x hx => h x (by simp [hx])), Int.zero_add]

private theorem sumList_const_mul {α : Type} (L : List α) (c : Int) :
    sumList L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumList]
  | cons a as ih =>
    simp only [sumList, List.length_cons, ih]
    have : ((as.length + 1 : Nat) : Int) = (as.length : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]; omega

/-- **MAIN SECTION 5B THEOREM (AFFINE PULLBACK & SUPPORT COLLAPSE)**:
    For ANY `n : Nat`, any linearly independent basis `B` of length `<= 5`, any canonical `I'`,
    and any valid `J'` in `F_3^{|B|}`, the full `3^n`-sum kernel `K_total n (I'.map ψ) (J'.map ψ)`
    collapses identically to the `O(1)` local kernel `K_fast5 I' J'`! -/
theorem K_total_affMap_eq_fast5 {n p0 : Nat} {B : List Nat} (hli : LinIndep n B) (hr5 : B.length ≤ 5)
    {I' J' : List Nat}
    (hI : I' = [] ∨ I' = [0] ∨ (1 ≤ B.length ∧ I' = [0, 1]) ∨ (2 ≤ B.length ∧ I' = [0, 1, 3]))
    (hJ : ValidRow3 B.length J') :
    K_total n (I'.map (affMap n p0 B)) (J'.map (affMap n p0 B)) = K_fast5 I' J' := by
  let ψ := affMap n p0 B
  let φ := linComb n B
  have hIval : ValidRow3 B.length I' := validRow3_canonicalI hI
  have hImap : ValidRow3 n (I'.map ψ) := validRow3_map_affMap hli hIval
  have hJmap : ValidRow3 n (J'.map ψ) := validRow3_map_affMap hli hJ
  have hpts_nd := (ptsOfRow5_nodup_lt hr5 hJ).1
  have hpts_lt := (ptsOfRow5_nodup_lt hr5 hJ).2
  have hpts_ev := ptsOfRow5_eval (p0 := p0) hli hr5 hJ
  have hdirs_nd := (dirsOfRow5_nodup_lt hr5 hJ).1
  have hdirs_lt := (dirsOfRow5_nodup_lt hr5 hJ).2
  have hdirs_ev := dirsOfRow5_eval (p0 := p0) hli hr5 hJ
  -- Common point & direction lists matching `K_fast5` verbatim
  let commonPts : List (Nat × Nat × Nat) :=
    match I' with
    | [0, 1, 3] => (ptsOfRow5 J').foldr (fun (y, kj) acc => if y < 9 then (y, y, kj) :: acc else acc) []
    | [0, 1] => (ptsOfRow5 J').foldr (fun (y, kj) acc => if y < 3 then (y, if y == 2 then 2 else 1, kj) :: acc else acc) []
    | [0] => (ptsOfRow5 J').foldr (fun (y, kj) acc => if y == 0 then (0, 0, kj) :: acc else acc) []
    | _ => []
  let commonDirs : List (Nat × Nat × Nat) :=
    match I' with
    | [0, 1, 3] => (dirsOfRow5 J').foldr (fun (y, kj) acc => if y < 9 then (y, y, kj) :: acc else acc) []
    | [0, 1] => (dirsOfRow5 J').foldr (fun (y, kj) acc => if y == 1 || y == 2 then (y, y, kj) :: acc else acc) []
    | _ => []
  -- Properties of `commonPts`
  have hcPts_mem : ∀ y ki kj, (y, ki, kj) ∈ commonPts →
      (y, kj) ∈ ptsOfRow5 J' ∧ y < pow3 B.length ∧
      idxPt n (I'.map ψ) (ψ y) = ptIdxOf ki I'.length ∧ ptIdxOf ki I'.length < 6 ∧
      idxPt n (J'.map ψ) (ψ y) = ptIdxOf kj J'.length ∧ ptIdxOf kj J'.length < 6 := by
    intro y ki kj hmem
    rcases hI with rfl | rfl | ⟨hr1, rfl⟩ | ⟨hr2, rfl⟩
    · simp only [commonPts] at hmem; cases hmem
    · simp only [commonPts] at hmem
      rw [foldr_filter_map_mem] at hmem
      rcases hmem with ⟨⟨y0, kj0⟩, h1, h2, h3⟩
      simp only [beq_iff_eq] at h2; subst h2
      simp only [Prod.mk.injEq] at h3
      rcases h3 with ⟨hy, hki, hkj⟩; subst hy; subst hki
      rw [hkj] at h1
      have heJ := hpts_ev.1 0 kj h1
      exact ⟨h1, pow3_pos _, by simp [idxPt, ptIdxOf], by decide, heJ.1, heJ.2⟩
    · simp only [commonPts] at hmem
      rw [foldr_filter_map_mem] at hmem
      rcases hmem with ⟨⟨y0, kj0⟩, h1, h2, h3⟩
      simp only [Prod.mk.injEq] at h3
      rcases h3 with ⟨hy, hki, hkj⟩; rw [hy, hkj] at h1; rw [hy] at h2; rw [← hki, hy]
      have heJ := hpts_ev.1 y kj h1
      have hltB : y < pow3 B.length := hpts_lt (y, kj) h1
      have h0B : 0 < pow3 B.length := pow3_pos _
      have h1B : 1 < pow3 B.length := Nat.lt_of_lt_of_le (by decide) (pow3_mono hr1)
      have h2B : 2 < pow3 B.length := Nat.lt_of_lt_of_le (by decide) (pow3_mono hr1)
      have hth01 : f3Third n (ψ 0) (ψ 1) = ψ 2 := by
        rw [affMap_third hli.1, f3Third_embed hr1 (by decide) (by decide)]; rfl
      refine ⟨h1, hltB, ?_, ?_, heJ.1, heJ.2⟩
      · simp only [List.map_cons, List.map_nil, idxPt, List.length_cons, List.length_nil, ptIdxOf]
        match y, h2 with
        | 0, _ => simp [ψ]
        | 1, _ => simp [ψ]
        | 2, _ =>
          have h02 : (ψ 0 == ψ 2) = false := beq_eq_false_iff_ne.mpr (fun e => by have := affMap_inj hli h0B h2B e; omega)
          have h12 : (ψ 1 == ψ 2) = false := beq_eq_false_iff_ne.mpr (fun e => by have := affMap_inj hli h1B h2B e; omega)
          rw [hth01]; simp [ψ, h02, h12]
      · simp only [List.length_cons, List.length_nil, ptIdxOf]; by_cases hy2 : (y == 2) = true <;> simp [hy2]
    · simp only [commonPts] at hmem
      rw [foldr_filter_map_mem] at hmem
      rcases hmem with ⟨⟨y0, kj0⟩, h1, h2, h3⟩
      simp only [Prod.mk.injEq] at h3
      rcases h3 with ⟨hy, hki, hkj⟩; rw [hy, hkj] at h1; rw [hy] at h2; rw [← hki, hy]
      have heJ := hpts_ev.1 y kj h1
      have hfp : findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ y) = y := by
        have hp : planePt n (ψ 0) (ψ 1) (ψ 3) y = ψ y := by
          simp only [ψ]; rw [affMap_planePt hli.1, planePt_013 hr2 h2]
        have hhit := findPlaneIdx_hit (planePt_inj_of_valid hImap) h2
        rw [hp] at hhit; exact hhit
      have hck : checkAll1 9 (fun t => decide (ptOrbF32 t = ptOrbF32P t ∧ ptOrbF32P t < 6)) = true := by decide
      have hp9 := of_decide_eq_true (checkAll1_spec hck y h2)
      refine ⟨h1, hpts_lt (y, kj) h1, ?_, hp9.2, heJ.1, heJ.2⟩
      simp only [List.map_cons, List.map_nil, idxPt, List.length_cons, List.length_nil, ptIdxOf]
      change ptOrbF32 (findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ y)) = ptOrbF32P y
      rw [hfp]; exact hp9.1
  have hcPts_nd : (commonPts.map (fun t => ψ t.1)).Nodup := by
    have hnd1 : (commonPts.map Prod.fst).Nodup := by
      rcases hI with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact List.nodup_nil
      · have heq0 : (ptsOfRow5 J').foldr (fun (p : Nat × Nat) acc => if p.1 == 0 then (0, 0, p.2) :: acc else acc) [] =
            (ptsOfRow5 J').foldr (fun (p : Nat × Nat) acc => if p.1 == 0 then (p.1, 0, p.2) :: acc else acc) [] := by
          induction ptsOfRow5 J' with
          | nil => rfl
          | cons q qs ih =>
            simp only [List.foldr_cons, ih]
            by_cases h0 : (q.1 == 0) = true
            · have hq0 : q.1 = 0 := beq_iff_eq.mp h0
              simp [hq0]
            · simp [h0]
        change (((ptsOfRow5 J').foldr (fun (p : Nat × Nat) acc => if p.1 == 0 then (0, 0, p.2) :: acc else acc) []).map Prod.fst).Nodup
        rw [heq0]
        exact foldr_filter_map_nodup (key := Prod.fst) (f := fun (p : Nat × Nat) => (p.1, 0, p.2)) hpts_nd
      · simp only [commonPts]
        exact foldr_filter_map_nodup (key := Prod.fst) (f := fun (p : Nat × Nat) => (p.1, if p.1 == 2 then 2 else 1, p.2)) hpts_nd
      · simp only [commonPts]
        exact foldr_filter_map_nodup (key := Prod.fst) (f := fun (p : Nat × Nat) => (p.1, p.1, p.2)) hpts_nd
    have hmap_eq : commonPts.map (fun t => ψ t.1) = (commonPts.map Prod.fst).map ψ := by rw [List.map_map]; rfl
    rw [hmap_eq]
    exact nodup_map_of_inj_on hnd1 (fun x hx y hy hxy => by
      rw [List.mem_map] at hx hy
      rcases hx with ⟨⟨x1, x2, x3⟩, hxm, rfl⟩
      rcases hy with ⟨⟨y1, y2, y3⟩, hym, rfl⟩
      exact affMap_inj hli (hcPts_mem x1 x2 x3 hxm).2.1 (hcPts_mem y1 y2 y3 hym).2.1 hxy)
  -- Helper: if BOTH `idxPt I z < 6` and `idxPt J z < 6`, then `z ∈ commonPts.map (fun t => ψ t.1)`!
  have hcPts_supp : ∀ z, idxPt n (I'.map ψ) z < 6 → idxPt n (J'.map ψ) z < 6 →
      z ∈ commonPts.map (fun t => ψ t.1) := by
    intro z hIz hJz
    have hmemJ : ∃ p ∈ ptsOfRow5 J', ψ p.1 = z := by
      by_cases hex : ∃ p ∈ ptsOfRow5 J', ψ p.1 = z
      · exact hex
      · exfalso
        have h6 : idxPt n (J'.map ψ) z = 6 := hpts_ev.2 z (fun p hp heq => hex ⟨p, hp, heq⟩)
        omega
    rcases hmemJ with ⟨⟨y, kj⟩, hpJ, rfl⟩
    have hyB : y < pow3 B.length := hpts_lt (y, kj) hpJ
    rcases hI with rfl | rfl | ⟨hr1, rfl⟩ | ⟨hr2, rfl⟩
    · simp [idxPt] at hIz
    · simp only [List.map_cons, List.map_nil, idxPt] at hIz
      have hy0 : y = 0 := by
        by_cases he : (ψ 0 == ψ y) = true
        · exact (affMap_inj hli (pow3_pos _) hyB (beq_iff_eq.mp he)).symm
        · simp [ψ, he] at hIz
      subst hy0
      exact List.mem_map.mpr ⟨(0, 0, kj), by simp only [commonPts]; exact (foldr_filter_map_mem _ _ _ _).mpr ⟨(0, kj), hpJ, rfl, rfl⟩, rfl⟩
    · simp only [List.map_cons, List.map_nil, idxPt] at hIz
      have h0B : 0 < pow3 B.length := pow3_pos _
      have h1B : 1 < pow3 B.length := Nat.lt_of_lt_of_le (by decide) (pow3_mono hr1)
      have h2B : 2 < pow3 B.length := Nat.lt_of_lt_of_le (by decide) (pow3_mono hr1)
      have hth01 : f3Third n (ψ 0) (ψ 1) = ψ 2 := by
        rw [affMap_third hli.1, f3Third_embed hr1 (by decide) (by decide)]; rfl
      have hy3 : y < 3 := by
        by_cases h01 : (ψ 0 == ψ y || ψ 1 == ψ y) = true
        · simp only [Bool.or_eq_true, beq_iff_eq] at h01
          rcases h01 with e | e
          · have := affMap_inj hli h0B hyB e; omega
          · have := affMap_inj hli h1B hyB e; omega
        · simp only [h01, Bool.false_eq_true, ite_false, hth01] at hIz
          by_cases h2 : (ψ 2 == ψ y) = true
          · have := affMap_inj hli h2B hyB (beq_iff_eq.mp h2); omega
          · simp [ψ, h2] at hIz
      exact List.mem_map.mpr ⟨(y, if y == 2 then 2 else 1, kj),
        by simp only [commonPts]; exact (foldr_filter_map_mem _ _ _ _).mpr ⟨(y, kj), hpJ, hy3, rfl⟩, rfl⟩
    · simp only [List.map_cons, List.map_nil, idxPt] at hIz
      have hfp9 : findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ y) < 9 := by
        by_cases hlt : findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ y) < 9
        · exact hlt
        · have h9 : findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ y) = 9 := by
            have := findPlaneIdx_le_9 n (ψ 0) (ψ 1) (ψ 3) (ψ y); omega
          rw [h9] at hIz; simp [ptOrbF32] at hIz
      have hhit := findPlaneIdx_of_lt hfp9
      simp only [ψ] at hhit
      rw [affMap_planePt hli.1, planePt_013 hr2 hfp9] at hhit
      have hy9 : y < 9 := by
        have heq := affMap_inj hli (Nat.lt_of_lt_of_le hfp9 (pow3_mono hr2)) hyB hhit
        omega
      exact List.mem_map.mpr ⟨(y, y, kj),
        by simp only [commonPts]; exact (foldr_filter_map_mem _ _ _ _).mpr ⟨(y, kj), hpJ, hy9, rfl⟩, rfl⟩
  -- Properties of `commonDirs`
  have hcDirs_mem : ∀ y ki kj, (y, ki, kj) ∈ commonDirs →
      (y, kj) ∈ dirsOfRow5 J' ∧ 0 < y ∧ y < pow3 B.length ∧ φ y ≠ 0 ∧
      idxDir n (I'.map ψ) (φ y) = dirIdxOf ki I'.length ∧ dirIdxOf ki I'.length < 3 ∧
      idxDir n (J'.map ψ) (φ y) = dirIdxOf kj J'.length ∧ dirIdxOf kj J'.length < 3 := by
    intro y ki kj hmem
    rcases hI with rfl | rfl | ⟨hr1, rfl⟩ | ⟨hr2, rfl⟩
    · simp only [commonDirs] at hmem; cases hmem
    · simp only [commonDirs] at hmem; cases hmem
    · simp only [commonDirs] at hmem
      rw [foldr_filter_map_mem] at hmem
      rcases hmem with ⟨⟨y0, kj0⟩, h1, h2, h3⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at h2
      simp only [Prod.mk.injEq] at h3
      rcases h3 with ⟨hy, hki, hkj⟩; rw [hy, hkj] at h1; rw [hy] at h2; rw [← hki, hy]
      have heJ := hdirs_ev.1 y kj h1
      have hltB := hdirs_lt (y, kj) h1
      have hne0 : φ y ≠ 0 := fun e => by have := hli.2 y hltB.2 e; omega
      have hsub10 : f3Sub n (ψ 1) (ψ 0) = φ 1 := by
        rw [affMap_sub hli.1, f3Sub_embed hr1 (by decide) (by decide)]; rfl
      have hneg1 : f3Neg n (f3Sub n (ψ 1) (ψ 0)) = φ 2 := by
        rw [hsub10, ← linComb_neg n B hli.1, f3Neg_embed hr1 (by decide)]; rfl
      have hneg1' : f3Neg n (φ 1) = φ 2 := by rw [← hsub10]; exact hneg1
      refine ⟨h1, hltB.1, hltB.2, hne0, ?_, by simp [dirIdxOf], heJ.1, heJ.2⟩
      simp only [List.map_cons, List.map_nil, idxDir, List.length_cons, List.length_nil, dirIdxOf, hsub10, hneg1']
      rcases h2 with rfl | rfl <;> simp [φ]
    · simp only [commonDirs] at hmem
      rw [foldr_filter_map_mem] at hmem
      rcases hmem with ⟨⟨y0, kj0⟩, h1, h2, h3⟩
      simp only [Prod.mk.injEq] at h3
      rcases h3 with ⟨hy, hki, hkj⟩; rw [hy, hkj] at h1; rw [hy] at h2; rw [← hki, hy]
      have heJ := hdirs_ev.1 y kj h1
      have hltB := hdirs_lt (y, kj) h1
      have hne0 : φ y ≠ 0 := fun e => by have := hli.2 y hltB.2 e; omega
      have hfd : findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ y) = y := by
        have hd : dirPt n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) y = φ y := by
          simp only [ψ, φ]; rw [affMap_sub hli.1, affMap_sub hli.1, linComb_dirPt hli.1, dirPt_13 hr2 h2]
        have hhit := findDirIdx_hit (dirPt_inj_of_valid hImap) hltB.1 h2
        rw [hd] at hhit; exact hhit
      have hck : checkAll1 9 (fun t => if t == 0 then true else decide (dirOrbF32 t = dirOrbF32P t ∧ dirOrbF32P t < 3)) = true := by decide
      have h1k := checkAll1_spec hck y h2
      have hne0b : (y == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hne0b] at h1k
      have hp9 := of_decide_eq_true h1k
      refine ⟨h1, hltB.1, hltB.2, hne0, ?_, hp9.2, heJ.1, heJ.2⟩
      simp only [List.map_cons, List.map_nil, idxDir, List.length_cons, List.length_nil, dirIdxOf]
      change dirOrbF32 (findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ y)) = dirOrbF32P y
      rw [hfd]; exact hp9.1
  have hcDirs_nd : (commonDirs.map (fun t => φ t.1)).Nodup := by
    have hnd1 : (commonDirs.map Prod.fst).Nodup := by
      rcases hI with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact List.nodup_nil
      · exact List.nodup_nil
      · simp only [commonDirs]
        exact foldr_filter_map_nodup (key := Prod.fst) (f := fun (p : Nat × Nat) => (p.1, p.1, p.2)) hdirs_nd
      · simp only [commonDirs]
        exact foldr_filter_map_nodup (key := Prod.fst) (f := fun (p : Nat × Nat) => (p.1, p.1, p.2)) hdirs_nd
    have hmap_eq : commonDirs.map (fun t => φ t.1) = (commonDirs.map Prod.fst).map φ := by rw [List.map_map]; rfl
    rw [hmap_eq]
    exact nodup_map_of_inj_on hnd1 (fun x hx y hy hxy => by
      rw [List.mem_map] at hx hy
      rcases hx with ⟨⟨x1, x2, x3⟩, hxm, rfl⟩
      rcases hy with ⟨⟨y1, y2, y3⟩, hym, rfl⟩
      exact linComb_inj hli (hcDirs_mem x1 x2 x3 hxm).2.2.1 (hcDirs_mem y1 y2 y3 hym).2.2.1 hxy)
  have hcDirs_supp : ∀ d, d ≠ 0 → idxDir n (I'.map ψ) d < 3 → idxDir n (J'.map ψ) d < 3 →
      d ∈ commonDirs.map (fun t => φ t.1) := by
    intro d _ hId hJd
    have hmemJ : ∃ p ∈ dirsOfRow5 J', φ p.1 = d := by
      by_cases hex : ∃ p ∈ dirsOfRow5 J', φ p.1 = d
      · exact hex
      · exfalso
        have h3 : idxDir n (J'.map ψ) d = 3 := hdirs_ev.2 d (fun p hp heq => hex ⟨p, hp, heq⟩)
        omega
    rcases hmemJ with ⟨⟨y, kj⟩, hdJ, rfl⟩
    have hyB := hdirs_lt (y, kj) hdJ
    rcases hI with rfl | rfl | ⟨hr1, rfl⟩ | ⟨hr2, rfl⟩
    · simp [idxDir] at hId
    · simp [idxDir] at hId
    · simp only [List.map_cons, List.map_nil, idxDir] at hId
      have hsub10 : f3Sub n (ψ 1) (ψ 0) = φ 1 := by
        rw [affMap_sub hli.1, f3Sub_embed hr1 (by decide) (by decide)]; rfl
      have hneg1 : f3Neg n (f3Sub n (ψ 1) (ψ 0)) = φ 2 := by
        rw [hsub10, ← linComb_neg n B hli.1, f3Neg_embed hr1 (by decide)]; rfl
      rw [hneg1, hsub10] at hId
      have hy12 : (y == 1 || y == 2) = true := by
        by_cases hor : (φ y == φ 1 || φ y == φ 2) = true
        · simp only [Bool.or_eq_true, beq_iff_eq] at hor ⊢
          rcases hor with e | e
          · exact Or.inl (linComb_inj hli hyB.2 (Nat.lt_of_lt_of_le (by decide) (pow3_mono hr1)) e)
          · exact Or.inr (linComb_inj hli hyB.2 (Nat.lt_of_lt_of_le (by decide) (pow3_mono hr1)) e)
        · simp [φ, hor] at hId
      exact List.mem_map.mpr ⟨(y, y, kj), by simp only [commonDirs]; exact (foldr_filter_map_mem _ _ _ _).mpr ⟨(y, kj), hdJ, hy12, rfl⟩, rfl⟩
    · simp only [List.map_cons, List.map_nil, idxDir] at hId
      have hfdpos : 0 < findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ y) := by
        by_cases hp : 0 < findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ y)
        · exact hp
        · have h0 : findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ y) = 0 := by omega
          rw [h0] at hId; simp [dirOrbF32] at hId
      rcases findDirIdx_of_pos hfdpos with ⟨hfd9, hhit⟩
      generalize hk_def : findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ y) = k at hfd9 hhit
      simp only [ψ, φ] at hhit
      rw [affMap_sub hli.1, affMap_sub hli.1, linComb_dirPt hli.1, dirPt_13 hr2 hfd9] at hhit
      have hy9 : y < 9 := by
        have := linComb_inj hli (Nat.lt_of_lt_of_le hfd9 (pow3_mono hr2)) hyB.2 hhit; omega
      exact List.mem_map.mpr ⟨(y, y, kj), by simp only [commonDirs]; exact (foldr_filter_map_mem _ _ _ _).mpr ⟨(y, kj), hdJ, hy9, rfl⟩, rfl⟩
  -- Unfold `K_total` and `K_fast5` and match all 7 terms!
  unfold K_total K_fast5
  simp only [sumListP_eq]
  -- Match Term 1 (`Glob`)
  have ht1 : M_pad 4 M_Glob (idxGlob (I'.map ψ)) (idxGlob (J'.map ψ)) = M_Glob I'.length J'.length := by
    unfold M_pad idxGlob
    simp only [List.length_map, hIval.1, hJ.1, ite_true]
    have h1 : I'.length < 4 := by have := hIval.1; omega
    have h2 : J'.length < 4 := by have := hJ.1; omega
    simp [h1, h2]
  -- Match Term 2 (`Pt`)
  have ht2 : sumRange (pow3 n) (fun z => M_pad 6 M_Pt (idxPt n (I'.map ψ) z) (idxPt n (J'.map ψ) z)) =
      sumList commonPts (fun (_, ki, kj) => M_Pt (ptIdxOf ki I'.length) (ptIdxOf kj J'.length)) := by
    rw [sumRange_eq_sumList_of_support hcPts_nd
      (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact affMap_lt n p0 B _)
      (fun z _ hne => by
        unfold M_pad at hne
        by_cases h6 : idxPt n (I'.map ψ) z < 6 ∧ idxPt n (J'.map ψ) z < 6
        · exact hcPts_supp z h6.1 h6.2
        · simp [h6] at hne)]
    rw [sumList_map]
    exact sumList_congr (fun ⟨y, ki, kj⟩ hm => by
      have hm' := hcPts_mem y ki kj hm
      unfold M_pad
      rw [hm'.2.2.1, hm'.2.2.2.2.1]
      simp [hm'.2.2.2.1, hm'.2.2.2.2.2])
  -- Match Term 3 (`Dir`)
  have ht3 : sumRange (pow3 n) (fun d => if d = 0 then 0 else M_pad 3 M_Dir (idxDir n (I'.map ψ) d) (idxDir n (J'.map ψ) d)) =
      sumList commonDirs (fun (_, ki, kj) => M_Dir (dirIdxOf ki I'.length) (dirIdxOf kj J'.length)) := by
    rw [sumRange_eq_sumList_of_support hcDirs_nd
      (fun d hd => by rw [List.mem_map] at hd; rcases hd with ⟨_, _, rfl⟩; exact linComb_lt n B _)
      (fun d _ hne => by
        by_cases hd0 : d = 0
        · simp [hd0] at hne
        · simp only [hd0, ite_false, M_pad] at hne
          by_cases h3 : idxDir n (I'.map ψ) d < 3 ∧ idxDir n (J'.map ψ) d < 3
          · exact hcDirs_supp d hd0 h3.1 h3.2
          · simp [h3] at hne)]
    rw [sumList_map]
    exact sumList_congr (fun ⟨y, ki, kj⟩ hm => by
      have hm' := hcDirs_mem y ki kj hm
      simp only [hm'.2.2.2.1, ite_false, M_pad, hm'.2.2.2.2.1, hm'.2.2.2.2.2.2.1,
        hm'.2.2.2.2.2.1, hm'.2.2.2.2.2.2.2, and_self, ite_true])
  -- Match Term 4 (`Op`)
  have ht4 : (432 : Int) * sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
        if u = w then 0 else M_pad 18 M_Op (idxOp n (I'.map ψ) u w) (idxOp n (J'.map ψ) u w))) =
      if (I'.length ≤ 1 || J'.length ≤ 1) = true then (0 : Int) else
      (432 : Int) * sumList commonPts (fun (xu, kiu, kju) => sumList commonPts (fun (xw, kiw, kjw) =>
        if xu = xw then 0 else M_Op (opIdxOf kiu kiw I'.length) (opIdxOf kju kjw J'.length))) := by
    have hop_lt_pt : ∀ {S : List Nat} (hS : ValidRow3 B.length S) (u w : Nat),
        idxOp n (S.map ψ) u w < 18 → idxPt n (S.map ψ) u < 6 ∧ idxPt n (S.map ψ) w < 6 ∧ 2 ≤ S.length := by
      intro S hS u w hop
      match S, hS.1 with
      | [], _ | [_], _ => simp [idxOp] at hop
      | [a, b], _ =>
        simp only [List.map_cons, List.map_nil, idxOp, idxPt, List.length_cons, List.length_nil] at hop ⊢
        by_cases h0 : (u == ψ a && w == ψ b || u == ψ b && w == ψ a) = true
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h0
          rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ψ]
        · simp only [h0, Bool.false_eq_true, ite_false] at hop
          by_cases h1 : (u == ψ a && w == f3Third n (ψ a) (ψ b) || u == ψ b && w == f3Third n (ψ a) (ψ b)) = true
          · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ψ]
            · split <;> omega
            · split <;> omega
          · simp only [h1, Bool.false_eq_true, ite_false] at hop
            by_cases h2 : (u == f3Third n (ψ a) (ψ b) && w == ψ a || u == f3Third n (ψ a) (ψ b) && w == ψ b) = true
            · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
              rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ψ]
              · split <;> omega
              · split <;> omega
            · simp [h2] at hop
      | [a, b, c], _ =>
        simp only [List.map_cons, List.map_nil, idxOp, idxPt, List.length_cons, List.length_nil] at hop ⊢
        by_cases hcond : (findPlaneIdx n (ψ a) (ψ b) (ψ c) u < 9 && findPlaneIdx n (ψ a) (ψ b) (ψ c) w < 9 &&
            findPlaneIdx n (ψ a) (ψ b) (ψ c) u != findPlaneIdx n (ψ a) (ψ b) (ψ c) w) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hck : checkAll1 9 (fun t => decide (ptOrbF32 t < 6)) = true := by decide
          exact ⟨of_decide_eq_true (checkAll1_spec hck _ hcond.1.1),
                 of_decide_eq_true (checkAll1_spec hck _ hcond.1.2), by decide⟩
        · simp [hcond] at hop
      | _ :: _ :: _ :: _ :: _, hlen => simp at hlen
    by_cases hle1 : (I'.length ≤ 1 || J'.length ≤ 1) = true
    · simp only [hle1, ite_true]
      have hz : sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
          if u = w then 0 else M_pad 18 M_Op (idxOp n (I'.map ψ) u w) (idxOp n (J'.map ψ) u w))) = 0 :=
        sumRange_eq_zero (fun u _ => sumRange_eq_zero (fun w _ => by
          by_cases huw : u = w
          · simp [huw]
          · simp only [huw, ite_false, M_pad]
            by_cases h18 : idxOp n (I'.map ψ) u w < 18 ∧ idxOp n (J'.map ψ) u w < 18
            · exfalso
              have h1 := (hop_lt_pt hIval u w h18.1).2.2
              have h2 := (hop_lt_pt hJ u w h18.2).2.2
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hle1
              omega
            · simp [h18]))
      rw [hz, Int.mul_zero]
    · simp only [hle1, Bool.false_eq_true, ite_false]
      congr 1
      have hge2 : 2 ≤ I'.length ∧ 2 ≤ J'.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hle1; omega
      have hsupp_u : ∀ u, u < pow3 n →
          sumRange (pow3 n) (fun w => if u = w then 0 else M_pad 18 M_Op (idxOp n (I'.map ψ) u w) (idxOp n (J'.map ψ) u w)) ≠ 0 →
          u ∈ commonPts.map (fun t => ψ t.1) := by
        intro u _ hne
        by_cases hm : u ∈ commonPts.map (fun t => ψ t.1)
        · exact hm
        · exfalso; apply hne
          exact sumRange_eq_zero (fun w _ => by
            by_cases huw : u = w
            · simp [huw]
            · simp only [huw, ite_false, M_pad]
              by_cases h18 : idxOp n (I'.map ψ) u w < 18 ∧ idxOp n (J'.map ψ) u w < 18
              · exact absurd (hcPts_supp u (hop_lt_pt hIval u w h18.1).1 (hop_lt_pt hJ u w h18.2).1) hm
              · simp [h18])
      rw [sumRange_eq_sumList_of_support hcPts_nd
        (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact affMap_lt n p0 B _) hsupp_u]
      rw [sumList_map]
      exact sumList_congr (fun ⟨xu, kiu, kju⟩ hmu => by
        rw [sumRange_eq_sumList_of_support hcPts_nd
          (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact affMap_lt n p0 B _)
          (fun w _ hne => by
            by_cases huw : ψ xu = w
            · simp [huw] at hne
            · simp only [huw, ite_false, M_pad] at hne
              by_cases h18 : idxOp n (I'.map ψ) (ψ xu) w < 18 ∧ idxOp n (J'.map ψ) (ψ xu) w < 18
              · exact hcPts_supp w (hop_lt_pt hIval (ψ xu) w h18.1).2.1 (hop_lt_pt hJ (ψ xu) w h18.2).2.1
              · simp [h18] at hne)]
        rw [sumList_map]
        exact sumList_congr (fun ⟨xw, kiw, kjw⟩ hmw => by
          have hmu' := hcPts_mem xu kiu kju hmu
          have hmw' := hcPts_mem xw kiw kjw hmw
          by_cases heq : xu = xw
          · subst heq; simp
          · have hneq : ψ xu ≠ ψ xw := fun e => heq (affMap_inj hli hmu'.2.1 hmw'.2.1 e)
            simp only [heq, hneq, ite_false]
            -- Helper: evaluate `idxOp n (S.map ψ) (ψ xu) (ψ xw)` for valid `S` of length 2 or 3!
            have hop_eval_I : idxOp n (I'.map ψ) (ψ xu) (ψ xw) = opIdxOf kiu kiw I'.length ∧ opIdxOf kiu kiw I'.length < 18 := by
              rcases hI with rfl | rfl | ⟨hr1, rfl⟩ | ⟨hr2, rfl⟩
              · simp at hge2
              · simp at hge2
              · have hth01 : f3Third n (ψ 0) (ψ 1) = ψ 2 := by
                  rw [affMap_third hli.1, f3Third_embed hr1 (by decide) (by decide)]; rfl
                have hmu_f := hmu; have hmw_f := hmw
                simp only [commonPts] at hmu_f hmw_f
                rw [foldr_filter_map_mem] at hmu_f hmw_f
                rcases hmu_f with ⟨⟨u0, _⟩, _, hu0_3, hxu_p⟩; rcases hmw_f with ⟨⟨w0, _⟩, _, hw0_3, hxw_p⟩
                simp only [Prod.mk.injEq] at hxu_p hxw_p
                have hxu3 : xu < 3 := hxu_p.1 ▸ hu0_3
                have hxw3 : xw < 3 := hxw_p.1 ▸ hw0_3
                have hkiu : kiu = if xu == 2 then 2 else 1 := hxu_p.2.1.symm.trans (by rw [hxu_p.1])
                have hkiw : kiw = if xw == 2 then 2 else 1 := hxw_p.2.1.symm.trans (by rw [hxw_p.1])
                rw [hkiu, hkiw]
                simp only [List.map_cons, List.map_nil, idxOp, List.length_cons, List.length_nil, opIdxOf, hth01]
                have hbeq : ∀ x y, x < 3 → y < 3 → (ψ x == ψ y) = (x == y) := by
                  intro x y hx hy; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
                  exact ⟨fun e => affMap_inj hli (Nat.lt_of_lt_of_le hx (pow3_mono hr1)) (Nat.lt_of_lt_of_le hy (pow3_mono hr1)) e,
                         fun e => by rw [e]⟩
                rw [hbeq xu 0 hxu3 (by decide), hbeq xu 1 hxu3 (by decide), hbeq xu 2 hxu3 (by decide),
                    hbeq xw 0 hxw3 (by decide), hbeq xw 1 hxw3 (by decide), hbeq xw 2 hxw3 (by decide)]
                match xu, xw, hxu3, hxw3, heq with
                | 0, 1, _, _, _ | 1, 0, _, _, _ | 0, 2, _, _, _ | 1, 2, _, _, _ | 2, 0, _, _, _ | 2, 1, _, _, _ => exact ⟨rfl, by decide⟩
                | 0, 0, _, _, h | 1, 1, _, _, h | 2, 2, _, _, h => exact absurd rfl h
              · have hmu_f := hmu; have hmw_f := hmw
                simp only [commonPts] at hmu_f hmw_f
                rw [foldr_filter_map_mem] at hmu_f hmw_f
                rcases hmu_f with ⟨⟨u0, _⟩, _, hu0_9, hxu_p⟩; rcases hmw_f with ⟨⟨w0, _⟩, _, hw0_9, hxw_p⟩
                simp only [Prod.mk.injEq] at hxu_p hxw_p
                have hxu9 : xu < 9 := hxu_p.1 ▸ hu0_9
                have hxw9 : xw < 9 := hxw_p.1 ▸ hw0_9
                have hkiu : kiu = xu := hxu_p.2.1.symm.trans hxu_p.1
                have hkiw : kiw = xw := hxw_p.2.1.symm.trans hxw_p.1
                rw [hkiu, hkiw]
                have hfpu : findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ xu) = xu := by
                  have hp : planePt n (ψ 0) (ψ 1) (ψ 3) xu = ψ xu := by simp only [ψ]; rw [affMap_planePt hli.1, planePt_013 hr2 hxu9]
                  have hhit := findPlaneIdx_hit (planePt_inj_of_valid hImap) hxu9; rw [hp] at hhit; exact hhit
                have hfpw : findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ xw) = xw := by
                  have hp : planePt n (ψ 0) (ψ 1) (ψ 3) xw = ψ xw := by simp only [ψ]; rw [affMap_planePt hli.1, planePt_013 hr2 hxw9]
                  have hhit := findPlaneIdx_hit (planePt_inj_of_valid hImap) hxw9; rw [hp] at hhit; exact hhit
                simp only [List.map_cons, List.map_nil, idxOp, List.length_cons, List.length_nil, opIdxOf]
                change (if (findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ xu) < 9 && findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ xw) < 9 &&
                    findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ xu) != findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ xw)) = true
                    then 3 + opOrbit (findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ xu)) (findPlaneIdx n (ψ 0) (ψ 1) (ψ 3) (ψ xw)) else 18) =
                    3 + opOrbit xu xw ∧ 3 + opOrbit xu xw < 18
                rw [hfpu, hfpw]
                have hne_b : (xu != xw) = true := bne_iff_ne.mpr heq
                simp only [hxu9, hxw9, decide_true, hne_b, Bool.and_self, ite_true, true_and]
                have hck : checkAll2 9 (fun a b => decide (3 + opOrbit a b < 18)) = true := by decide
                exact of_decide_eq_true (checkAll2_spec hck xu xw hxu9 hxw9)
            have hop_eval_J : idxOp n (J'.map ψ) (ψ xu) (ψ xw) = opIdxOf kju kjw J'.length ∧ opIdxOf kju kjw J'.length < 18 := by
              match hJeq : J' with
              | [a, b] =>
                subst hJeq
                rcases validRow3_pair_elim hJ with ⟨ha, hb, hab⟩
                have hju := hmu'.1; have hjw := hmw'.1
                have ht : f3Third5 a b = f3Third B.length a b := by rw [f3Third5_eq, f3Third_embed hr5 ha hb]
                have hta := f3Third_ne_left ha hb hab; have htb := f3Third_ne_right ha hb hab
                have hth_ab : f3Third n (ψ a) (ψ b) = ψ (f3Third B.length a b) := affMap_third hli.1 a b
                simp only [ptsOfRow5, ht, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hju hjw
                simp only [List.map_cons, List.map_nil, idxOp, List.length_cons, List.length_nil, opIdxOf, hth_ab]
                have hbeq : ∀ x y, x < pow3 B.length → y < pow3 B.length → (ψ x == ψ y) = (x == y) := fun x y hx hy => by
                  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
                  exact ⟨fun e => affMap_inj hli hx hy e, fun e => by rw [e]⟩
                rcases hju with ⟨hxu, hk1⟩ | ⟨hxu, hk1⟩ | ⟨hxu, hk1⟩ <;>
                  rcases hjw with ⟨hxw, hk2⟩ | ⟨hxw, hk2⟩ | ⟨hxw, hk2⟩
                all_goals rw [hxu, hxw] at heq; try exact absurd rfl heq
                all_goals rw [hxu, hxw, hk1, hk2]
                · simp [hbeq _ _ ha hb, hbeq _ _ hb ha]
                · simp [hab, hta, htb,
                    hbeq _ _ ha hb,
                    hbeq _ _ (f3Third_lt B.length a b) ha, hbeq _ _ (f3Third_lt B.length a b) hb]
                · simp [hbeq _ _ ha hb, hbeq _ _ hb ha]
                · simp [hta, htb,
                    hbeq _ _ hb ha,
                    hbeq _ _ (f3Third_lt B.length a b) ha, hbeq _ _ (f3Third_lt B.length a b) hb]
                · simp [hab, hta, htb, hta.symm,
                    hbeq _ _ ha hb, hbeq _ _ ha (f3Third_lt B.length a b),
                    hbeq _ _ (f3Third_lt B.length a b) ha, hbeq _ _ (f3Third_lt B.length a b) hb]
                · simp [hta, htb, htb.symm,
                    hbeq _ _ hb ha, hbeq _ _ hb (f3Third_lt B.length a b),
                    hbeq _ _ (f3Third_lt B.length a b) ha, hbeq _ _ (f3Third_lt B.length a b) hb]
              | [a, b, c] =>
                subst hJeq
                rcases validRow3_triple_elim hJ with ⟨ha, hb, hc, _, _, _, _⟩
                have hju := hmu'.1; have hjw := hmw'.1
                rw [ptsOfRow5_triple_eq hr5 ha hb hc, List.mem_map] at hju hjw
                rcases hju with ⟨ku, hku, hpu⟩; rcases hjw with ⟨kw, hkw, hpw⟩
                simp only [Prod.mk.injEq] at hpu hpw
                rcases hpu with ⟨rfl, rfl⟩; rcases hpw with ⟨rfl, rfl⟩
                have hku9 : ku < 9 := List.mem_range.mp hku; have hkw9 : kw < 9 := List.mem_range.mp hkw
                have hne_k : ku ≠ kw := fun e => heq (by rw [e])
                have hfpu : findPlaneIdx n (ψ a) (ψ b) (ψ c) (ψ (planePt B.length a b c ku)) = ku := by
                  simp only [ψ]; rw [← affMap_planePt hli.1]; exact findPlaneIdx_hit (planePt_inj_of_valid hJmap) hku9
                have hfpw : findPlaneIdx n (ψ a) (ψ b) (ψ c) (ψ (planePt B.length a b c kw)) = kw := by
                  simp only [ψ]; rw [← affMap_planePt hli.1]; exact findPlaneIdx_hit (planePt_inj_of_valid hJmap) hkw9
                simp only [List.map_cons, List.map_nil, idxOp, List.length_cons, List.length_nil, opIdxOf]
                change (if (findPlaneIdx n (ψ a) (ψ b) (ψ c) (ψ (planePt B.length a b c ku)) < 9 &&
                    findPlaneIdx n (ψ a) (ψ b) (ψ c) (ψ (planePt B.length a b c kw)) < 9 &&
                    findPlaneIdx n (ψ a) (ψ b) (ψ c) (ψ (planePt B.length a b c ku)) !=
                    findPlaneIdx n (ψ a) (ψ b) (ψ c) (ψ (planePt B.length a b c kw))) = true
                    then 3 + opOrbit (findPlaneIdx n (ψ a) (ψ b) (ψ c) (ψ (planePt B.length a b c ku)))
                                     (findPlaneIdx n (ψ a) (ψ b) (ψ c) (ψ (planePt B.length a b c kw))) else 18) =
                    3 + opOrbit ku kw ∧ 3 + opOrbit ku kw < 18
                rw [hfpu, hfpw]
                have hne_b : (ku != kw) = true := bne_iff_ne.mpr hne_k
                simp only [hku9, hkw9, decide_true, hne_b, Bool.and_self, ite_true, true_and]
                have hck : checkAll2 9 (fun i j => decide (3 + opOrbit i j < 18)) = true := by decide
                exact of_decide_eq_true (checkAll2_spec hck ku kw hku9 hkw9)
              | [] | [_] => simp at hge2
              | _ :: _ :: _ :: _ :: _ => have := hJ.1; simp at this
            unfold M_pad
            rw [hop_eval_I.1, hop_eval_J.1]
            simp [hop_eval_I.2, hop_eval_J.2]))
  -- Match Term 5 (`Fl`)
  have ht5 : (36 : Int) * sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
        if u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u then 0 else M_pad 2 M_Fl (idxFl n (I'.map ψ) u w) (idxFl n (J'.map ψ) u w))) =
      if (I'.length == 3 && J'.length == 3 && commonDirs.length == 8) = true then
        (216 : Int) * sumList commonDirs (fun (_, kiu, kju) =>
          M_Fl (if (kiu == 4 || kiu == 8) = true then 1 else 0) (if (kju == 4 || kju == 8) = true then 1 else 0))
      else (0 : Int) := by
    by_cases h33 : I'.length = 3 ∧ J'.length = 3
    · have hI013 : 2 ≤ B.length ∧ I' = [0, 1, 3] := by
        rcases hI with rfl | rfl | ⟨_, rfl⟩ | ⟨hr2, rfl⟩
        all_goals try (simp at h33)
        exact ⟨hr2, rfl⟩
      rcases hI013 with ⟨hr2, rfl⟩
      match hJeq : J' with
      | [ja, jb, jc] =>
        subst hJeq
        rcases validRow3_triple_elim hJ with ⟨hja, hjb, hjc, _, _, _, _⟩
        have hdirsJ := dirsOfRow5_triple_eq hr5 hja hjb hjc
        let duJ := f3Sub B.length jb ja; let dvJ := f3Sub B.length jc ja
        have hsuI : f3Sub n (ψ 1) (ψ 0) = φ 1 := by rw [affMap_sub hli.1, f3Sub_embed hr2 (by decide) (by decide)]; rfl
        have hsvI : f3Sub n (ψ 3) (ψ 0) = φ 3 := by rw [affMap_sub hli.1, f3Sub_embed hr2 (by decide) (by decide)]; rfl
        have hsuJ : f3Sub n (ψ jb) (ψ ja) = φ duJ := affMap_sub hli.1 jb ja
        have hsvJ : f3Sub n (ψ jc) (ψ ja) = φ dvJ := affMap_sub hli.1 jc ja
        -- Key: `commonDirs.length = 8 ↔ ∀ k ∈ [1..8], dirPt B.length duJ dvJ k < 9`!
        have hcd_all : ∀ k, 1 ≤ k → k < 9 →
            (dirPt B.length duJ dvJ k < 9 ↔ (dirPt B.length duJ dvJ k, dirPt B.length duJ dvJ k, k) ∈ commonDirs) := by
          intro k hk1 hk9
          have hkm : k ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat) := by
            match k with | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp | 0 | _ + 9 => omega
          constructor
          · intro hlt9
            simp only [commonDirs]
            exact (foldr_filter_map_mem _ _ _ _).mpr
              ⟨(dirPt B.length duJ dvJ k, k), by rw [hdirsJ]; exact List.mem_map.mpr ⟨k, hkm, rfl⟩, hlt9, rfl⟩
          · intro hm
            simp only [commonDirs] at hm
            rcases (foldr_filter_map_mem _ _ _ _).mp hm with ⟨⟨y, kj⟩, _, hy9, hpair⟩
            simp only [Prod.mk.injEq] at hpair; rcases hpair with ⟨rfl, _, _⟩
            exact hy9
        have hlen8_iff : commonDirs.length = 8 ↔ ∀ k, 1 ≤ k → k < 9 → dirPt B.length duJ dvJ k < 9 := by
          have hfl_len : ∀ (L : List (Nat × Nat)),
              (L.foldr (fun (p : Nat × Nat) acc => if p.1 < 9 then (p.1, p.1, p.2) :: acc else acc) []).length ≤ L.length ∧
              ((L.foldr (fun (p : Nat × Nat) acc => if p.1 < 9 then (p.1, p.1, p.2) :: acc else acc) []).length = L.length ↔
               ∀ p ∈ L, p.1 < 9) := by
            intro L
            induction L with
            | nil => simp
            | cons p ps ih =>
              simp only [List.foldr_cons, List.length_cons]
              by_cases hp9 : p.1 < 9
              · simp only [hp9, ite_true, List.length_cons, Nat.add_right_cancel_iff]
                exact ⟨Nat.succ_le_succ ih.1, ⟨fun h q hq => by
                  simp only [List.mem_cons] at hq
                  rcases hq with rfl | hq
                  · exact hp9
                  · exact ih.2.mp h q hq,
                  fun h => ih.2.mpr (fun q hq => h q (by simp [hq]))⟩⟩
              · simp only [hp9, ite_false]
                exact ⟨Nat.le_succ_of_le ih.1, ⟨fun h => by have := ih.1; omega, fun h => absurd (h p (by simp)) hp9⟩⟩
          have h8 : (dirsOfRow5 [ja, jb, jc]).length = 8 := by rw [hdirsJ]; rfl
          have h := (hfl_len (dirsOfRow5 [ja, jb, jc])).2
          rw [h8] at h
          change ((dirsOfRow5 [ja, jb, jc]).foldr (fun (p : Nat × Nat) acc => if p.1 < 9 then (p.1, p.1, p.2) :: acc else acc) []).length = 8 ↔ _
          rw [h, hdirsJ]
          constructor
          · intro hall k hk1 hk9
            have hkm : k ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat) := by
              match k with | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp | 0 | _ + 9 => omega
            exact hall (dirPt B.length duJ dvJ k, k) (List.mem_map.mpr ⟨k, hkm, rfl⟩)
          · intro hall p hp
            rw [List.mem_map] at hp; rcases hp with ⟨k, hk, rfl⟩
            have hk19 : 1 ≤ k ∧ k < 9 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
            exact hall k hk19.1 hk19.2
        by_cases hlen8 : commonDirs.length = 8
        · have hall9 := hlen8_iff.mp hlen8
          simp only [List.length_cons, List.length_nil, hlen8, beq_self_eq_true, Bool.and_self, ite_true]
          -- Every `u, w` giving nonzero `M_Fl` lies in `commonDirs.map φ`, and for each `u ∈ commonDirs`,
          -- there are EXACTLY 6 valid `w`s (every `w ∈ commonDirs` with `w ≠ u, w ≠ -u`)!
          have hfl_supp_u : ∀ u, u < pow3 n →
              sumRange (pow3 n) (fun w => if u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u then 0 else
                M_pad 2 M_Fl (idxFl n ([0, 1, 3].map ψ) u w) (idxFl n ([ja, jb, jc].map ψ) u w)) ≠ 0 →
              u ∈ commonDirs.map (fun t => φ t.1) := by
            intro u _ hne
            by_cases hm : u ∈ commonDirs.map (fun t => φ t.1)
            · exact hm
            · exfalso; apply hne; apply sumRange_eq_zero; intro w _
              by_cases hbad : u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u
              · simp [hbad]
              · simp only [hbad, ite_false, M_pad]
                by_cases h2 : idxFl n ([0, 1, 3].map ψ) u w < 2 ∧ idxFl n ([ja, jb, jc].map ψ) u w < 2
                · exfalso
                  have hIpos : 0 < findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) u := by
                    simp only [List.map_cons, List.map_nil, idxFl] at h2
                    by_cases hp : 0 < findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) u
                    · exact hp
                    · have h0 : findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) u = 0 := by omega
                      have := h2.1; rw [h0] at this; simp at this
                  have hJpos : 0 < findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) u := by
                    simp only [List.map_cons, List.map_nil, idxFl] at h2
                    by_cases hp : 0 < findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) u
                    · exact hp
                    · have h0 : findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) u = 0 := by omega
                      have := h2.2; rw [h0] at this; simp at this
                  rcases findDirIdx_of_pos hJpos with ⟨kj9, hhitJ⟩
                  generalize hkj_def : findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) u = kj at hJpos kj9 hhitJ
                  rw [hsuJ, hsvJ] at hhitJ
                  simp only [φ] at hhitJ
                  rw [linComb_dirPt hli.1] at hhitJ
                  have hlt9 := hall9 kj hJpos kj9
                  exact hm (List.mem_map.mpr ⟨(dirPt B.length duJ dvJ kj, dirPt B.length duJ dvJ kj, kj), (hcd_all kj hJpos kj9).mp hlt9, hhitJ⟩)
                · simp only [h2, ite_false]
          rw [sumRange_eq_sumList_of_support hcDirs_nd
            (fun d hd => by rw [List.mem_map] at hd; rcases hd with ⟨_, _, rfl⟩; exact linComb_lt n B _) hfl_supp_u]
          rw [sumList_map]
          have h216 : (216 : Int) * sumList commonDirs (fun (_, kiu, kju) =>
              M_Fl (if (kiu == 4 || kiu == 8) = true then 1 else 0) (if (kju == 4 || kju == 8) = true then 1 else 0)) =
            (36 : Int) * sumList commonDirs (fun (_, kiu, kju) =>
              (6 : Int) * M_Fl (if (kiu == 4 || kiu == 8) = true then 1 else 0) (if (kju == 4 || kju == 8) = true then 1 else 0)) := by
            rw [sumList_mul_left, ← Int.mul_assoc]; rfl
          change (36 : Int) * _ = (216 : Int) * _
          rw [h216]; congr 1
          exact sumList_congr (fun ⟨yu, kiu, kju⟩ hmu => by
            have hmu' := hcDirs_mem yu kiu kju hmu
            have hmu_f := hmu; simp only [commonDirs] at hmu_f
            rcases (foldr_filter_map_mem _ _ _ _).mp hmu_f with ⟨⟨yu0, ku0⟩, hdJ_u, hyu9, hpu⟩
            simp only [Prod.mk.injEq] at hpu; rcases hpu with ⟨hyu0, hkiu, hku0⟩
            rw [hyu0, hku0] at hdJ_u; rw [hyu0] at hyu9
            have hkiu_eq : kiu = yu := hkiu.symm.trans hyu0; subst kiu
            rw [hdirsJ, List.mem_map] at hdJ_u
            rcases hdJ_u with ⟨ku, hku_m, hku_p⟩
            simp only [Prod.mk.injEq] at hku_p; rcases hku_p with ⟨hyu_eq, hkju_eq⟩; subst kju
            have hku19 : 1 ≤ ku ∧ ku < 9 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hku_m
              rcases hku_m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
            have hsupp_w : ∀ w, w < pow3 n →
                (if φ yu = 0 ∨ w = 0 ∨ w = φ yu ∨ w = f3Neg n (φ yu) then (0 : Int) else
                  M_pad 2 M_Fl (idxFl n ([0, 1, 3].map ψ) (φ yu) w) (idxFl n ([ja, jb, jc].map ψ) (φ yu) w)) ≠ 0 →
                w ∈ commonDirs.map (fun t => φ t.1) := by
              intro w _ hne
              by_cases hbad : φ yu = 0 ∨ w = 0 ∨ w = φ yu ∨ w = f3Neg n (φ yu)
              · simp [hbad] at hne
              · simp only [hbad, ite_false, M_pad] at hne
                by_cases h2 : idxFl n ([0, 1, 3].map ψ) (φ yu) w < 2 ∧ idxFl n ([ja, jb, jc].map ψ) (φ yu) w < 2
                · have hJpos : 0 < findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) w := by
                    simp only [List.map_cons, List.map_nil, idxFl] at h2
                    by_cases hp : 0 < findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) w
                    · exact hp
                    · have h0 : findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) w = 0 := by omega
                      have := h2.2; rw [h0] at this; simp at this
                  rcases findDirIdx_of_pos hJpos with ⟨kw9, hhitJ⟩
                  generalize hkw_def : findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) w = kw at hJpos kw9 hhitJ
                  rw [hsuJ, hsvJ] at hhitJ
                  simp only [φ] at hhitJ
                  rw [linComb_dirPt hli.1] at hhitJ
                  exact List.mem_map.mpr ⟨(dirPt B.length duJ dvJ kw, dirPt B.length duJ dvJ kw, kw), (hcd_all kw hJpos kw9).mp (hall9 kw hJpos kw9), hhitJ⟩
                · simp only [h2, ite_false] at hne; exact absurd rfl hne
            rw [sumRange_eq_sumList_of_support hcDirs_nd
              (fun d hd => by rw [List.mem_map] at hd; rcases hd with ⟨_, _, rfl⟩; exact linComb_lt n B _) hsupp_w]
            rw [sumList_map]
            -- Evaluate inner sum over the 8 elements of `commonDirs`: 2 give 0 (`yw = yu`, `yw = -yu`), 6 give `M_Fl`!
            let cval := M_Fl (if (yu == 4 || yu == 8) = true then 1 else 0) (if (ku == 4 || ku == 8) = true then 1 else 0)
            have hinner : sumList commonDirs (fun t =>
                if φ yu = 0 ∨ φ t.1 = 0 ∨ φ t.1 = φ yu ∨ φ t.1 = f3Neg n (φ yu) then 0 else
                M_pad 2 M_Fl (idxFl n ([0, 1, 3].map ψ) (φ yu) (φ t.1)) (idxFl n ([ja, jb, jc].map ψ) (φ yu) (φ t.1))) =
              sumList commonDirs (fun t => if t.1 = yu ∨ t.1 = f3Neg 2 yu then 0 else cval) := by
              apply sumList_congr
              intro ⟨yw, kiw, kjw⟩ hmw
              have hmw' := hcDirs_mem yw kiw kjw hmw
              have hmw_f := hmw; simp only [commonDirs] at hmw_f
              rcases (foldr_filter_map_mem _ _ _ _).mp hmw_f with ⟨⟨yw0, kw0⟩, hdJ_w, hyw9, hpw⟩
              simp only [Prod.mk.injEq] at hpw; rcases hpw with ⟨hyw0, hkiw, hkw0⟩
              rw [hyw0, hkw0] at hdJ_w; rw [hyw0] at hyw9
              rw [hdirsJ, List.mem_map] at hdJ_w
              rcases hdJ_w with ⟨kw, hkw_m, hkw_p⟩
              simp only [Prod.mk.injEq] at hkw_p; rcases hkw_p with ⟨hyw_eq, hkjw_eq⟩; subst kjw
              have hkw19 : 1 ≤ kw ∧ kw < 9 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hkw_m
                rcases hkw_m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
              have hneg_yu : f3Neg n (φ yu) = φ (f3Neg 2 yu) := by
                rw [← linComb_neg n B hli.1, f3Neg_embed hr2 hyu9]
              have hcond_eq : (φ yu = 0 ∨ φ yw = 0 ∨ φ yw = φ yu ∨ φ yw = f3Neg n (φ yu)) ↔ (yw = yu ∨ yw = f3Neg 2 yu) := by
                rw [hneg_yu]
                constructor
                · rintro (h0 | h0 | he | he)
                  · exact absurd h0 hmu'.2.2.2.1
                  · exact absurd h0 hmw'.2.2.2.1
                  · exact Or.inl (linComb_inj hli hmw'.2.2.1 hmu'.2.2.1 he)
                  · exact Or.inr (linComb_inj hli hmw'.2.2.1 (Nat.lt_of_lt_of_le (f3Neg_lt 2 yu) (pow3_mono hr2)) he)
                · rintro (rfl | rfl)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr rfl))
              by_cases hcol : yw = yu ∨ yw = f3Neg 2 yu
              · have hcol' : φ yu = 0 ∨ φ yw = 0 ∨ φ yw = φ yu ∨ φ yw = f3Neg n (φ yu) := hcond_eq.mpr hcol
                simp [hcol, hcol']
              · have hcol' : ¬ (φ yu = 0 ∨ φ yw = 0 ∨ φ yw = φ yu ∨ φ yw = f3Neg n (φ yu)) := fun h => hcol (hcond_eq.mp h)
                simp only [hcol, hcol', ite_false]
                have hne_uw : yw ≠ yu := fun e => hcol (Or.inl e)
                have hne_neg : yw ≠ f3Neg 2 yu := fun e => hcol (Or.inr e)
                -- Also `kw ≠ ku` and `kw ≠ f3Neg 2 ku`!
                have hne_k : kw ≠ ku := fun e => hne_uw (by rw [← hyw_eq, ← hyu_eq, e])
                have hne_kn : kw ≠ f3Neg 2 ku := by
                  intro e
                  have hneg_d : dirPt B.length duJ dvJ (f3Neg 2 ku) = f3Neg B.length (dirPt B.length duJ dvJ ku) := by
                    rw [dirPt_eq_linComb2 _ _ _ _ (f3Neg_lt 2 ku), dirPt_eq_linComb2 _ _ _ _ hku19.2]
                    have hB2 : ∀ x ∈ [duJ, dvJ], x < pow3 B.length := by
                      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl <;> exact f3Sub_lt _ _ _
                    exact linComb_neg B.length [duJ, dvJ] hB2 ku
                  have heq : yw = f3Neg 2 yu := by
                    rw [← hyw_eq, e, hneg_d, hyu_eq, f3Neg_embed hr2 hyu9]
                  exact hne_neg heq
                -- Evaluate `findDirIdx` on `I'` and `J'`!
                have hfdIu : findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ yu) = yu := by
                  have hd : dirPt n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) yu = φ yu := by
                    simp only [ψ, φ]; rw [affMap_sub hli.1, affMap_sub hli.1, linComb_dirPt hli.1, dirPt_13 hr2 hyu9]
                  have hh := findDirIdx_hit (dirPt_inj_of_valid hImap) hmu'.2.1 hyu9; rw [hd] at hh; exact hh
                have hfdIw : findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ yw) = yw := by
                  have hd : dirPt n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) yw = φ yw := by
                    simp only [ψ, φ]; rw [affMap_sub hli.1, affMap_sub hli.1, linComb_dirPt hli.1, dirPt_13 hr2 hyw9]
                  have hh := findDirIdx_hit (dirPt_inj_of_valid hImap) hmw'.2.1 hyw9; rw [hd] at hh; exact hh
                have hfdJu : findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) (φ yu) = ku := by
                  have hd : dirPt n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) ku = φ yu := by
                    rw [hsuJ, hsvJ]; simp only [φ]; rw [linComb_dirPt hli.1, hyu_eq]
                  have hh := findDirIdx_hit (dirPt_inj_of_valid hJmap) hku19.1 hku19.2; rw [hd] at hh; exact hh
                have hfdJw : findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) (φ yw) = kw := by
                  have hd : dirPt n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) kw = φ yw := by
                    rw [hsuJ, hsvJ]; simp only [φ]; rw [linComb_dirPt hli.1, hyw_eq]
                  have hh := findDirIdx_hit (dirPt_inj_of_valid hJmap) hkw19.1 hkw19.2; rw [hd] at hh; exact hh
                simp only [List.map_cons, List.map_nil, idxFl, M_pad]
                change (if ((if (findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ yu) > 0 &&
                        findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ yw) > 0 &&
                        findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ yw) !=
                        findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ yu) &&
                        findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ yw) !=
                        f3Neg 2 (findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ yu))) = true
                      then if (findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ yu) == 4 ||
                               findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) (φ yu) == 8) = true then 1 else 0 else 2) < 2 ∧
                    (if (findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) (φ yu) > 0 &&
                        findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) (φ yw) > 0 &&
                        findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) (φ yw) !=
                        findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) (φ yu) &&
                        findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) (φ yw) !=
                        f3Neg 2 (findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) (φ yu))) = true
                      then if (findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) (φ yu) == 4 ||
                               findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) (φ yu) == 8) = true then 1 else 0 else 2) < 2)
                  then M_Fl _ _ else 0) = cval
                rw [hfdIu, hfdIw, hfdJu, hfdJw]
                have hgt1 : yu > 0 := hmu'.2.1; have hgt2 : yw > 0 := hmw'.2.1
                have hgt3 : ku > 0 := hku19.1; have hgt4 : kw > 0 := hkw19.1
                have hb1 : (yw != yu) = true := bne_iff_ne.mpr hne_uw
                have hb2 : (yw != f3Neg 2 yu) = true := bne_iff_ne.mpr hne_neg
                have hb3 : (kw != ku) = true := bne_iff_ne.mpr hne_k
                have hb4 : (kw != f3Neg 2 ku) = true := bne_iff_ne.mpr hne_kn
                simp only [hgt1, hgt2, hgt3, hgt4, decide_true, hb1, hb2, hb3, hb4, Bool.and_self, ite_true]
                have hlt_a : (if (yu == 4 || yu == 8) = true then 1 else 0) < 2 := by split <;> decide
                have hlt_b : (if (ku == 4 || ku == 8) = true then 1 else 0) < 2 := by split <;> decide
                simp only [hlt_a, hlt_b, and_self, ite_true, cval]
            rw [hinner]
            -- Count the 6 non-collinear entries of `commonDirs` (since `commonDirs.map Prod.fst` is a perm of `[1..8]`)!
            have hperm8 : List.Perm (commonDirs.map Prod.fst) [1, 2, 3, 4, 5, 6, 7, 8] := by
              have hnd_cd : (commonDirs.map Prod.fst).Nodup := by
                simp only [commonDirs]
                exact foldr_filter_map_nodup (key := Prod.fst) (f := fun (p : Nat × Nat) => (p.1, p.1, p.2)) hdirs_nd
              have hnd_8 : ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat).Nodup := by decide
              have hsub8 : ∀ x ∈ commonDirs.map Prod.fst, x ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat) := by
                intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨⟨y, ki, kj⟩, hm, rfl⟩
                have h1 := (hcDirs_mem y ki kj hm).2.1
                simp only [commonDirs] at hm
                rcases (foldr_filter_map_mem _ _ _ _).mp hm with ⟨⟨y0, _⟩, _, h9, hp⟩
                simp only [Prod.mk.injEq] at hp; rcases hp with ⟨hy0, _, _⟩
                rw [hy0] at h9
                match y, h1, h9 with
                | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ => simp
              -- Two nodup lists of equal length 8 with `L1 ⊆ L2` have the exact same elements!
              have hlen_cd : (commonDirs.map Prod.fst).length = 8 := by rw [List.length_map]; exact hlen8
              have hsame : ∀ x, x ∈ commonDirs.map Prod.fst ↔ x ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat) := by
                intro x
                refine ⟨hsub8 x, fun hx => ?_⟩
                by_cases hm : x ∈ commonDirs.map Prod.fst
                · exact hm
                · exfalso
                  have hlt_len : (commonDirs.map Prod.fst).length < ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat).length := by
                    have hsub' : ∀ a ∈ commonDirs.map Prod.fst, a ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List Nat).erase x := by
                      intro a ha; exact (List.mem_erase_of_ne (fun e => by rw [e] at ha; exact hm ha)).mpr (hsub8 a ha)
                    have hle := hnd_cd.length_le_of_subset hsub'
                    have her : (([1, 2, 3, 4, 5, 6, 7, 8] : List Nat).erase x).length = 7 := by
                      rw [List.length_erase_of_mem hx]; rfl
                    omega
                  simp [hlen_cd] at hlt_len
              exact perm_of_nodup_same_mem hnd_cd hnd_8 hsame
            have hsum_perm : ∀ {L1 L2 : List Nat} (hp : List.Perm L1 L2) (f : Nat → Int),
                sumList L1 f = sumList L2 f := by
              intro L1 L2 hp f
              induction hp with
              | nil => rfl
              | cons _ _ ih => simp [sumList, ih]
              | swap x y l => simp only [sumList]; omega
              | trans _ _ ih1 ih2 => rw [ih1, ih2]
            have h6 : sumList commonDirs (fun t => if t.1 = yu ∨ t.1 = f3Neg 2 yu then (0 : Int) else cval) = (6 : Int) * cval := by
              have hm := (sumList_map commonDirs Prod.fst (fun x => if x = yu ∨ x = f3Neg 2 yu then (0 : Int) else cval)).symm
              rw [hm, hsum_perm hperm8]
              have hcnt6 : checkAll1 9 (fun y => if y == 0 then true else
                  decide (sumList [1, 2, 3, 4, 5, 6, 7, 8] (fun x => if x = y ∨ x = f3Neg 2 y then (0 : Int) else 1) = 6)) = true := by decide
              have h1 := checkAll1_spec hcnt6 yu hyu9
              have hne0b : (yu == 0) = false := beq_eq_false_iff_ne.mpr (by have := hmu'.2.1; omega)
              simp only [hne0b] at h1
              have hc6 := of_decide_eq_true h1
              rw [← hc6, ← sumList_mul_right]
              exact sumList_congr (fun x _ => by split <;> simp)
            dsimp only
            rw [hyu0, ← hkju_eq]
            exact h6)
        · -- `commonDirs.length ≠ 8`: NO pair `(u, w)` is a basis of BOTH `Dir(I)` and `Dir(J)`!
          have hne_b : (3 == 3 && 3 == 3 && commonDirs.length == 8) = false := by
            simp only [beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne]; exact hlen8
          simp only [List.length_cons, List.length_nil, hne_b, Bool.false_eq_true, ite_false]
          have hz : sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
              if u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u then 0 else
              M_pad 2 M_Fl (idxFl n ([0, 1, 3].map ψ) u w) (idxFl n ([ja, jb, jc].map ψ) u w))) = 0 := by
            apply sumRange_eq_zero; intro u _; apply sumRange_eq_zero; intro w _
            by_cases hbad : u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u
            · simp [hbad]
            · simp only [hbad, ite_false, M_pad]
              by_cases h2 : idxFl n ([0, 1, 3].map ψ) u w < 2 ∧ idxFl n ([ja, jb, jc].map ψ) u w < 2
              · exfalso; apply hlen8; apply hlen8_iff.mpr
                -- Extract `iu, iw ∈ 1..8` and `ju, jw ∈ 1..8`!
                have hfl_ex : ∀ {a b c : Nat}, idxFl n [a, b, c] u w < 2 →
                    let du := f3Sub n b a; let dv := f3Sub n c a
                    let iu := findDirIdx n du dv u; let iw := findDirIdx n du dv w
                    0 < iu ∧ iu < 9 ∧ 0 < iw ∧ iw < 9 ∧ iw ≠ iu ∧ iw ≠ f3Neg 2 iu ∧
                    dirPt n du dv iu = u ∧ dirPt n du dv iw = w := by
                  intro a b c hlt; simp only [idxFl] at hlt
                  by_cases hc : (findDirIdx n (f3Sub n b a) (f3Sub n c a) u > 0 &&
                      findDirIdx n (f3Sub n b a) (f3Sub n c a) w > 0 &&
                      findDirIdx n (f3Sub n b a) (f3Sub n c a) w != findDirIdx n (f3Sub n b a) (f3Sub n c a) u &&
                      findDirIdx n (f3Sub n b a) (f3Sub n c a) w != f3Neg 2 (findDirIdx n (f3Sub n b a) (f3Sub n c a) u)) = true
                  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
                    rcases findDirIdx_of_pos hc.1.1.1 with ⟨h1, h2⟩
                    rcases findDirIdx_of_pos hc.1.1.2 with ⟨h3, h4⟩
                    exact ⟨hc.1.1.1, h1, hc.1.1.2, h3, hc.1.2, hc.2, h2, h4⟩
                  · simp [hc] at hlt
                rcases hfl_ex h2.1 with ⟨hiu0, hiu9, hiw0, hiw9, _, _, hhitIu, hhitIw⟩
                rcases hfl_ex h2.2 with ⟨hju0, hju9, hjw0, hjw9, hne1, hne2, hhitJu, hhitJw⟩
                generalize hiu_def : findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) u = iu at hiu0 hiu9 hhitIu
                generalize hiw_def : findDirIdx n (f3Sub n (ψ 1) (ψ 0)) (f3Sub n (ψ 3) (ψ 0)) w = iw at hiw0 hiw9 hhitIw
                generalize hju_def : findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) u = ju at hju0 hju9 hne1 hne2 hhitJu
                generalize hjw_def : findDirIdx n (f3Sub n (ψ jb) (ψ ja)) (f3Sub n (ψ jc) (ψ ja)) w = jw at hjw0 hjw9 hne1 hne2 hhitJw
                simp only [ψ] at hhitIu hhitIw
                rw [affMap_sub hli.1, affMap_sub hli.1, linComb_dirPt hli.1, dirPt_13 hr2 hiu9] at hhitIu
                rw [affMap_sub hli.1, affMap_sub hli.1, linComb_dirPt hli.1, dirPt_13 hr2 hiw9] at hhitIw
                rw [hsuJ, hsvJ] at hhitJu hhitJw
                simp only [φ] at hhitJu hhitJw
                rw [linComb_dirPt hli.1] at hhitJu hhitJw
                have heq_u : dirPt B.length duJ dvJ ju = iu := linComb_inj hli (f3Add_lt B.length _ _) (Nat.lt_of_lt_of_le hiu9 (pow3_mono hr2)) (hhitJu.trans hhitIu.symm)
                have heq_w : dirPt B.length duJ dvJ jw = iw := linComb_inj hli (f3Add_lt B.length _ _) (Nat.lt_of_lt_of_le hiw9 (pow3_mono hr2)) (hhitJw.trans hhitIw.symm)
                intro k hk1 hk9
                rcases dirPt_f32_surj hju9 hjw9 (by omega) (by omega) hne1 hne2 k hk9 with ⟨r, hr9, hkr⟩
                rw [← hkr, dirPt_comp_f32 B.length duJ dvJ ju jw r (f3Sub_lt _ _ _) (f3Sub_lt _ _ _) hju9 hjw9,
                    heq_u, heq_w, dirPt_embed hr2 hiu9 hiw9]
                exact f3Add_lt 2 _ _
              · simp only [h2, ite_false]
          rw [hz, Int.mul_zero]
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hJeq] at h33
    · have hne_b : (I'.length == 3 && J'.length == 3 && commonDirs.length == 8) = false := by
        cases h : (I'.length == 3 && J'.length == 3 && commonDirs.length == 8) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact absurd ⟨h.1.1, h.1.2⟩ h33
      simp only [hne_b, Bool.false_eq_true, ite_false]
      have hz : sumRange (pow3 n) (fun u => sumRange (pow3 n) (fun w =>
          if u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u then 0 else
          M_pad 2 M_Fl (idxFl n (I'.map ψ) u w) (idxFl n (J'.map ψ) u w))) = 0 :=
        sumRange_eq_zero (fun u _ => sumRange_eq_zero (fun w _ => by
          by_cases hbad : u = 0 ∨ w = 0 ∨ w = u ∨ w = f3Neg n u
          · simp [hbad]
          · simp only [hbad, ite_false, M_pad]
            have hnot3 : I'.length ≠ 3 ∨ J'.length ≠ 3 := by
              by_cases h1 : I'.length = 3
              · exact Or.inr (fun h2 => h33 ⟨h1, h2⟩)
              · exact Or.inl h1
            rcases hnot3 with hI3 | hJ3
            · have h2 : idxFl n (I'.map ψ) u w = 2 := by
                match I', hI3 with | [_, _, _], h => exact absurd rfl h | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => rfl
              simp [h2]
            · have h2 : idxFl n (J'.map ψ) u w = 2 := by
                match J', hJ3 with | [_, _, _], h => exact absurd rfl h | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => rfl
              simp [h2]))
      rw [hz, Int.mul_zero]
  -- Match Term 6 (`RL`)
  have ht6 : (72 : Int) * sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b =>
        if a = b then 0 else M_pad 3 M_RL (idxRL n (I'.map ψ) a b) (idxRL n (J'.map ψ) a b))) =
      if (I'.length == 2 && J'.length == 2 && commonPts.length == 3) = true then
        (72 : Int) * sumList commonPts (fun (xa, _, _) => sumList commonPts (fun (xb, _, _) =>
          if xa = xb then 0 else M_RL (idxRL5 I' xa xb) (idxRL5 J' xa xb)))
      else (0 : Int) := by
    -- Key: for `ValidRow3 B.length [x, y]`, `idxRL n [ψ x, ψ y] a b < 3` with `a ≠ b` implies `a, b ∈ {ψ x, ψ y, ψ (f3Third B.length x y)}`!
    have hrl_in_line : ∀ {x y a b : Nat}, x < pow3 B.length → y < pow3 B.length → x ≠ y → a < pow3 n → b < pow3 n → a ≠ b →
        idxRL n [ψ x, ψ y] a b < 3 →
        (a = ψ x ∨ a = ψ y ∨ a = ψ (f3Third B.length x y)) ∧
        (b = ψ x ∨ b = ψ y ∨ b = ψ (f3Third B.length x y)) := by
      intro x y a b hx hy hxy ha hb hab hlt
      have hth_eq : f3Third n (ψ x) (ψ y) = ψ (f3Third B.length x y) := affMap_third hli.1 x y
      have h3sym : ∀ p q r, p < pow3 n → q < pow3 n → r < pow3 n → r = f3Third n p q → p = f3Third n q r ∧ q = f3Third n p r := by
        intro p q r hp hq hr h
        have hs := (f3Third_eq_iff hr).mpr h
        refine ⟨((f3Third_eq_iff hp).mp (by rw [f3Add_assoc, f3Add_comm n r p, ← f3Add_assoc, f3Add_comm n q p]; exact hs)),
                ((f3Third_eq_iff hq).mp (by rw [f3Add_assoc, f3Add_comm n r q, ← f3Add_assoc]; exact hs))⟩
      simp only [idxRL] at hlt
      by_cases h0 : (ψ x == a && ψ y == b || ψ x == b && ψ y == a) = true
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h0
        rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · simp only [h0, Bool.false_eq_true, ite_false] at hlt
        by_cases h1 : (ψ x == a && ψ y == f3Third n a b || ψ x == f3Third n a b && ψ y == a) = true
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
          rcases h1 with ⟨hxa, hyf⟩ | ⟨hxf, hya⟩
          · have hb_eq := (h3sym a b (ψ y) ha hb (affMap_lt n p0 B y) hyf).2
            rw [← hxa] at hb_eq
            exact ⟨Or.inl hxa.symm, Or.inr (Or.inr (hb_eq.trans hth_eq))⟩
          · have hb_eq := (h3sym a b (ψ x) ha hb (affMap_lt n p0 B x) hxf).2
            rw [← hya, f3Third_comm] at hb_eq
            exact ⟨Or.inr (Or.inl hya.symm), Or.inr (Or.inr (hb_eq.trans hth_eq))⟩
        · simp only [h1, Bool.false_eq_true, ite_false] at hlt
          by_cases h2 : (ψ x == b && ψ y == f3Third n a b || ψ x == f3Third n a b && ψ y == b) = true
          · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
            rcases h2 with ⟨hxb, hyf⟩ | ⟨hxf, hyb⟩
            · have ha_eq := (h3sym a b (ψ y) ha hb (affMap_lt n p0 B y) hyf).1
              rw [← hxb] at ha_eq
              exact ⟨Or.inr (Or.inr (ha_eq.trans hth_eq)), Or.inl hxb.symm⟩
            · have ha_eq := (h3sym a b (ψ x) ha hb (affMap_lt n p0 B x) hxf).1
              rw [← hyb, f3Third_comm] at ha_eq
              exact ⟨Or.inr (Or.inr (ha_eq.trans hth_eq)), Or.inr (Or.inl hyb.symm)⟩
          · simp [h2] at hlt
    by_cases h22 : I'.length = 2 ∧ J'.length = 2
    · have hI01 : 1 ≤ B.length ∧ I' = [0, 1] := by
        rcases hI with rfl | rfl | ⟨hr1, rfl⟩ | ⟨_, rfl⟩
        all_goals try (simp at h22)
        exact ⟨hr1, rfl⟩
      rcases hI01 with ⟨hr1, rfl⟩
      match hJeq : J' with
      | [ja, jb] =>
        subst hJeq
        rcases validRow3_pair_elim hJ with ⟨hja, hjb, hjab⟩
        have hth_J : f3Third5 ja jb = f3Third B.length ja jb := by rw [f3Third5_eq, f3Third_embed hr5 hja hjb]
        have hcp_len : commonPts.length = 3 ↔ ja < 3 ∧ jb < 3 ∧ f3Third B.length ja jb < 3 := by
          simp only [commonPts, ptsOfRow5, hth_J, List.foldr_cons, List.foldr_nil]
          by_cases h1 : ja < 3 <;> by_cases h2 : jb < 3 <;> by_cases h3 : f3Third B.length ja jb < 3 <;> simp [h1, h2, h3]
        by_cases hlen3 : commonPts.length = 3
        · rcases hcp_len.mp hlen3 with ⟨hja3, hjb3, hjc3⟩
          simp only [List.length_cons, List.length_nil, hlen3, beq_self_eq_true, Bool.and_self, ite_true]
          congr 1
          have hsupp_a : ∀ a, a < pow3 n →
              sumRange (pow3 n) (fun b => if a = b then 0 else M_pad 3 M_RL (idxRL n ([0, 1].map ψ) a b) (idxRL n ([ja, jb].map ψ) a b)) ≠ 0 →
              a ∈ commonPts.map (fun t => ψ t.1) := by
            intro a ha hne
            by_cases hm : a ∈ commonPts.map (fun t => ψ t.1)
            · exact hm
            · exfalso; apply hne; apply sumRange_eq_zero; intro b hb
              by_cases hab : a = b
              · simp [hab]
              · simp only [hab, ite_false, M_pad]
                by_cases h3 : idxRL n ([0, 1].map ψ) a b < 3 ∧ idxRL n ([ja, jb].map ψ) a b < 3
                · have hin := (hrl_in_line hja hjb hjab ha hb hab h3.2).1
                  exfalso; apply hm
                  rcases hin with rfl | rfl | rfl
                  · exact List.mem_map.mpr ⟨_, by simp only [commonPts]; exact (foldr_filter_map_mem _ _ _ _).mpr ⟨(ja, 1), by simp [ptsOfRow5], hja3, rfl⟩, rfl⟩
                  · exact List.mem_map.mpr ⟨_, by simp only [commonPts]; exact (foldr_filter_map_mem _ _ _ _).mpr ⟨(jb, 1), by simp [ptsOfRow5], hjb3, rfl⟩, rfl⟩
                  · exact List.mem_map.mpr ⟨_, by simp only [commonPts]; exact (foldr_filter_map_mem _ _ _ _).mpr ⟨(f3Third B.length ja jb, 2), by simp [ptsOfRow5, hth_J], hjc3, rfl⟩, rfl⟩
                · simp only [h3, ite_false]
          rw [sumRange_eq_sumList_of_support hcPts_nd
            (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact affMap_lt n p0 B _) hsupp_a]
          rw [sumList_map]
          exact sumList_congr (fun ⟨xa, kia, kja⟩ hma => by
            have hma' := hcPts_mem xa kia kja hma
            rw [sumRange_eq_sumList_of_support hcPts_nd
              (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact affMap_lt n p0 B _)
              (fun b hb hne => by
                by_cases hab : ψ xa = b
                · simp [hab] at hne
                · simp only [hab, ite_false, M_pad] at hne
                  by_cases h3 : idxRL n ([0, 1].map ψ) (ψ xa) b < 3 ∧ idxRL n ([ja, jb].map ψ) (ψ xa) b < 3
                  · have hin := (hrl_in_line hja hjb hjab (affMap_lt n p0 B _) hb hab h3.2).2
                    rcases hin with rfl | rfl | rfl
                    · exact List.mem_map.mpr ⟨_, by simp only [commonPts]; exact (foldr_filter_map_mem _ _ _ _).mpr ⟨(ja, 1), by simp [ptsOfRow5], hja3, rfl⟩, rfl⟩
                    · exact List.mem_map.mpr ⟨_, by simp only [commonPts]; exact (foldr_filter_map_mem _ _ _ _).mpr ⟨(jb, 1), by simp [ptsOfRow5], hjb3, rfl⟩, rfl⟩
                    · exact List.mem_map.mpr ⟨_, by simp only [commonPts]; exact (foldr_filter_map_mem _ _ _ _).mpr ⟨(f3Third B.length ja jb, 2), by simp [ptsOfRow5, hth_J], hjc3, rfl⟩, rfl⟩
                  · simp only [h3, ite_false] at hne; exact absurd rfl hne)]
            rw [sumList_map]
            exact sumList_congr (fun ⟨xb, kib, kjb⟩ hmb => by
              have hmb' := hcPts_mem xb kib kjb hmb
              by_cases heq : xa = xb
              · subst heq; simp
              · have hneq : ψ xa ≠ ψ xb := fun e => heq (affMap_inj hli hma'.2.1 hmb'.2.1 e)
                simp only [heq, hneq, ite_false]
                have hrl_eq : ∀ {x y : Nat}, x < 3 → y < 3 → x ≠ y →
                    idxRL n [ψ x, ψ y] (ψ xa) (ψ xb) = idxRL5 [x, y] xa xb ∧ idxRL5 [x, y] xa xb < 3 := by
                  intro x y hx3 hy3 hxy
                  have hxB := Nat.lt_of_lt_of_le hx3 (pow3_mono hr1)
                  have hyB := Nat.lt_of_lt_of_le hy3 (pow3_mono hr1)
                  have hth_ab : f3Third n (ψ xa) (ψ xb) = ψ (f3Third5 xa xb) := by
                    rw [affMap_third hli.1, f3Third5_eq, f3Third_embed hr5 hma'.2.1 hmb'.2.1]
                  have hth_lt : f3Third5 xa xb < pow3 B.length := by
                    rw [f3Third5_eq, f3Third_embed hr5 hma'.2.1 hmb'.2.1]; exact f3Third_lt B.length xa xb
                  have hbeq : ∀ u v, u < pow3 B.length → v < pow3 B.length → (ψ u == ψ v) = (u == v) := fun u v hu hv => by
                    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
                    exact ⟨fun e => affMap_inj hli hu hv e, fun e => by rw [e]⟩
                  simp only [idxRL, idxRL5, hth_ab, hbeq _ _ hxB hma'.2.1, hbeq _ _ hxB hmb'.2.1,
                    hbeq _ _ hyB hma'.2.1, hbeq _ _ hyB hmb'.2.1,
                    hbeq _ _ hxB hth_lt, hbeq _ _ hyB hth_lt, true_and]
                  -- Since `xa, xb < 3` and `xa ≠ xb`, `{xa, xb, f3Third5 xa xb} = {0, 1, 2}` so `{x, y}` matches one of 0, 1, 2!
                  have hxa3 : xa < 3 := by
                    have hma_f := hma; simp only [commonPts] at hma_f
                    rcases (foldr_filter_map_mem _ _ _ _).mp hma_f with ⟨⟨_, _⟩, _, h3, hp⟩
                    simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, _, _⟩; exact h3
                  have hxb3 : xb < 3 := by
                    have hmb_f := hmb; simp only [commonPts] at hmb_f
                    rcases (foldr_filter_map_mem _ _ _ _).mp hmb_f with ⟨⟨_, _⟩, _, h3, hp⟩
                    simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, _, _⟩; exact h3
                  have hck : checkAll1 3 (fun x' => checkAll1 3 (fun y' => checkAll1 3 (fun a' => checkAll1 3 (fun b' =>
                      if x' == y' || a' == b' then true else decide (idxRL5 [x', y'] a' b' < 3))))) = true := by decide
                  have h1 := checkAll1_spec (checkAll1_spec (checkAll1_spec (checkAll1_spec hck x hx3) y hy3) xa hxa3) xb hxb3
                  have hne_b : (x == y || xa == xb) = false := by simp [beq_eq_false_iff_ne.mpr hxy, beq_eq_false_iff_ne.mpr heq]
                  simp only [hne_b] at h1
                  exact of_decide_eq_true h1
                have hIrl := hrl_eq (by decide : 0 < 3) (by decide : 1 < 3) (by decide)
                have hJrl := hrl_eq hja3 hjb3 hjab
                unfold M_pad
                change (if idxRL n [ψ 0, ψ 1] (ψ xa) (ψ xb) < 3 ∧ idxRL n [ψ ja, ψ jb] (ψ xa) (ψ xb) < 3
                        then M_RL (idxRL n [ψ 0, ψ 1] (ψ xa) (ψ xb)) (idxRL n [ψ ja, ψ jb] (ψ xa) (ψ xb)) else 0) = _
                rw [hIrl.1, hJrl.1]; simp [hIrl.2, hJrl.2]))
        · have hne_b : (2 == 2 && 2 == 2 && commonPts.length == 3) = false := by
            simp only [beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne]; exact hlen3
          simp only [List.length_cons, List.length_nil, hne_b, Bool.false_eq_true, ite_false]
          have hz : sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b =>
              if a = b then 0 else M_pad 3 M_RL (idxRL n ([0, 1].map ψ) a b) (idxRL n ([ja, jb].map ψ) a b))) = 0 := by
            apply sumRange_eq_zero; intro a ha; apply sumRange_eq_zero; intro b hb
            by_cases hab : a = b
            · simp [hab]
            · simp only [hab, ite_false, M_pad]
              by_cases h3 : idxRL n ([0, 1].map ψ) a b < 3 ∧ idxRL n ([ja, jb].map ψ) a b < 3
              · exfalso; apply hlen3; apply hcp_len.mpr
                have h0B : 0 < pow3 B.length := pow3_pos _
                have h1B : 1 < pow3 B.length := Nat.lt_of_lt_of_le (by decide) (pow3_mono hr1)
                have hth01 : f3Third B.length 0 1 = 2 := by rw [f3Third_embed hr1 (by decide) (by decide)]; rfl
                have hA := hrl_in_line h0B h1B (by decide) ha hb hab h3.1
                have hB := hrl_in_line hja hjb hjab ha hb hab h3.2
                -- Both `a, b` belong to BOTH `{ψ 0, ψ 1, ψ 2}` and `{ψ ja, ψ jb, ψ jc}`, so their 3rd points also agree!
                rw [hth01] at hA
                have hmem3 : ∀ u v, u < 3 → v < 3 → u ≠ v → f3Third B.length u v < 3 := by
                  intro u v hu3 hv3 huv
                  rw [f3Third_embed hr1 hu3 hv3]; exact f3Third_lt 1 u v
                have hin_of_ab : ∀ w, w < pow3 B.length → (ψ w = a ∨ ψ w = b ∨ ψ w = f3Third n a b) → w < 3 := by
                  intro w hw hcase
                  have h2B : 2 < pow3 B.length := Nat.lt_of_lt_of_le (by decide) (pow3_mono hr1)
                  rcases hA.1 with rfl | rfl | rfl <;> rcases hA.2 with rfl | rfl | rfl
                  all_goals try exact absurd rfl hab
                  all_goals
                    rcases hcase with e | e | e
                    · have := affMap_inj hli hw (by assumption) e; omega
                    · have := affMap_inj hli hw (by assumption) e; omega
                    · rw [affMap_third hli.1] at e
                      have hweq := affMap_inj hli hw (f3Third_lt B.length _ _) e
                      rw [hweq]
                      exact hmem3 _ _ (by decide) (by decide) (by decide)
                -- Show `ψ ja, ψ jb, ψ (f3Third B.length ja jb) ∈ {a, b, f3Third n a b}`!
                have hJc_ab : (ψ ja = a ∨ ψ ja = b ∨ ψ ja = f3Third n a b) ∧
                              (ψ jb = a ∨ ψ jb = b ∨ ψ jb = f3Third n a b) := by
                  have hlt := h3.2; simp only [List.map_cons, List.map_nil, idxRL] at hlt
                  by_cases c0 : (ψ ja == a && ψ jb == b || ψ ja == b && ψ jb == a) = true
                  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c0
                    rcases c0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                  · simp only [c0, Bool.false_eq_true, ite_false] at hlt
                    by_cases c1 : (ψ ja == a && ψ jb == f3Third n a b || ψ ja == f3Third n a b && ψ jb == a) = true
                    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c1
                      rcases c1 with ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ <;> simp [h1a, h2a]
                    · simp only [c1, Bool.false_eq_true, ite_false] at hlt
                      by_cases c2 : (ψ ja == b && ψ jb == f3Third n a b || ψ ja == f3Third n a b && ψ jb == b) = true
                      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c2
                        rcases c2 with ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ <;> simp [h1a, h2a]
                      · simp [c2] at hlt
                have hja3 := hin_of_ab ja hja hJc_ab.1
                have hjb3 := hin_of_ab jb hjb hJc_ab.2
                exact ⟨hja3, hjb3, hmem3 ja jb hja3 hjb3 hjab⟩
              · simp only [h3, ite_false]
          rw [hz, Int.mul_zero]
      | [] | [_] | [_, _, _] | _ :: _ :: _ :: _ :: _ => simp [hJeq] at h22
    · have hne_b : (I'.length == 2 && J'.length == 2 && commonPts.length == 3) = false := by
        cases h : (I'.length == 2 && J'.length == 2 && commonPts.length == 3) with
        | false => rfl
        | true => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd ⟨h.1.1, h.1.2⟩ h22
      simp only [hne_b, Bool.false_eq_true, ite_false]
      have hz : sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b =>
          if a = b then 0 else M_pad 3 M_RL (idxRL n (I'.map ψ) a b) (idxRL n (J'.map ψ) a b))) = 0 :=
        sumRange_eq_zero (fun a _ => sumRange_eq_zero (fun b _ => by
          by_cases hab : a = b
          · simp [hab]
          · simp only [hab, ite_false, M_pad]
            have hnot2 : I'.length ≠ 2 ∨ J'.length ≠ 2 := by
              by_cases h1 : I'.length = 2; exact Or.inr (fun h2 => h22 ⟨h1, h2⟩); exact Or.inl h1
            rcases hnot2 with hI2 | hJ2
            · have h3 : idxRL n (I'.map ψ) a b = 3 := by
                match I', hI2 with | [_, _], h => exact absurd rfl h | [], _ | [_], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _, _ => rfl
              simp [h3]
            · have h3 : idxRL n (J'.map ψ) a b = 3 := by
                match J', hJ2 with | [_, _], h => exact absurd rfl h | [], _ | [_], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _, _ => rfl
              simp [h3]))
      rw [hz, Int.mul_zero]
  -- Match Term 7 (`RP`)
  have ht7 : sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b => sumRange (pow3 n) (fun c =>
        if a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b then 0 else
        M_pad 72 M_RP (idxRP n (I'.map ψ) a b c) (idxRP n (J'.map ψ) a b c)))) =
      match I', J' with
      | [0, 1, 3], [j0, j1, j2] =>
        if (j0 < 9 && j1 < 9 && j2 < 9) = true then
          let (s0, s1, s2) := sort3P j0 j1 j2
          (432 : Int) * M_RP 0 (triF32Idx s0 s1 s2)
        else (0 : Int)
      | _, _ => (0 : Int) := by
    by_cases h33 : I'.length = 3 ∧ J'.length = 3
    · have hI013 : 2 ≤ B.length ∧ I' = [0, 1, 3] := by
        rcases hI with rfl | rfl | ⟨_, rfl⟩ | ⟨hr2, rfl⟩
        all_goals try (simp at h33)
        exact ⟨hr2, rfl⟩
      rcases hI013 with ⟨hr2, rfl⟩
      match hJeq : J' with
      | [j0, j1, j2] =>
        subst hJeq
        rcases validRow3_triple_elim hJ with ⟨hj0, hj1, hj2, hj01, hj02, hj12, hjth⟩
        -- Key lemma: if `(a, b, c)` is a valid frame in `F_3^n` with `idxRP n [ψ 0, ψ 1, ψ 3] a b c < 72`,
        -- then `a, b, c ∈ (List.range 9).map ψ`, AND EVERY point of `planePt n a b c` is in `(List.range 9).map ψ`!
        have hrp_frame_pull : ∀ a b c, a < pow3 n → b < pow3 n → c < pow3 n →
            ¬ (a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b) →
            idxRP n ([0, 1, 3].map ψ) a b c < 72 →
            (∀ p, p < 9 → ∃ r, r < 9 ∧ planePt n a b c p = ψ r) := by
          intro a b c ha hb hc hfr hlt
          simp only [List.map_cons, List.map_nil, idxRP] at hlt
          have h09 : findPlaneIdx n a b c (ψ 0) < 9 ∧ findPlaneIdx n a b c (ψ 1) < 9 ∧ findPlaneIdx n a b c (ψ 3) < 9 := by
            by_cases hc0 : (findPlaneIdx n a b c (ψ 0) < 9 && findPlaneIdx n a b c (ψ 1) < 9 && findPlaneIdx n a b c (ψ 3) < 9) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0; exact ⟨hc0.1.1, hc0.1.2, hc0.2⟩
            · simp [hc0] at hlt
          let k0 := findPlaneIdx n a b c (ψ 0)
          let k1 := findPlaneIdx n a b c (ψ 1)
          let k2 := findPlaneIdx n a b c (ψ 3)
          have hp0 : planePt n a b c k0 = ψ 0 := findPlaneIdx_of_lt h09.1
          have hp1 : planePt n a b c k1 = ψ 1 := findPlaneIdx_of_lt h09.2.1
          have hp2 : planePt n a b c k2 = ψ 3 := findPlaneIdx_of_lt h09.2.2
          have h0B : 0 < pow3 B.length := pow3_pos _
          have h1B : 1 < pow3 B.length := Nat.lt_of_lt_of_le (by decide) (pow3_mono hr2)
          have h3B : 3 < pow3 B.length := Nat.lt_of_lt_of_le (by decide) (pow3_mono hr2)
          have hne01 : k0 ≠ k1 := fun e => by
            have := hp0.symm.trans (e ▸ hp1); have := affMap_inj hli h0B h1B this; omega
          have hne02 : k0 ≠ k2 := fun e => by
            have := hp0.symm.trans (e ▸ hp2); have := affMap_inj hli h0B h3B this; omega
          have hne12 : k1 ≠ k2 := fun e => by
            have := hp1.symm.trans (e ▸ hp2); have := affMap_inj hli h1B h3B this; omega
          have hnth : k2 ≠ f3Third 2 k0 k1 := by
            intro e
            have hB2 : ∀ x ∈ [f3Sub n b a, f3Sub n c a], x < pow3 n := fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact f3Sub_lt n _ _
            have hth_eq : planePt n a b c k2 = f3Third n (planePt n a b c k0) (planePt n a b c k1) := by
              rw [e, planePt_eq_affMap2 n a b c _ (f3Third_lt 2 k0 k1),
                  planePt_eq_affMap2 n a b c k0 h09.1, planePt_eq_affMap2 n a b c k1 h09.2.1]
              exact (affMap_third hB2 k0 k1).symm
            rw [hp0, hp1, hp2, affMap_third hli.1, f3Third_embed hr2 (by decide) (by decide)] at hth_eq
            have h2B : 2 < pow3 B.length := Nat.lt_of_lt_of_le (by decide) (pow3_mono hr2)
            have := affMap_inj hli h3B h2B hth_eq; omega
          have hfr2 : isFrame2 k0 k1 k2 = true := by
            unfold isFrame2
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
            exact ⟨⟨⟨⟨⟨⟨h09.1, h09.2.1⟩, h09.2.2⟩, hne01⟩, hne02⟩, hne12⟩, hnth⟩
          intro p hp
          rcases planePt_f32_surj hfr2 p hp with ⟨r, hr9, hpr⟩
          refine ⟨r, hr9, ?_⟩
          rw [← hpr, planePt_comp_f32 n a b c k0 k1 k2 r h09.1 h09.2.1 h09.2.2,
              hp0, hp1, hp2, affMap_planePt hli.1, planePt_013 hr2 hr9]
        by_cases hj9 : (j0 < 9 && j1 < 9 && j2 < 9) = true
        · simp only [hj9, ite_true]
          have hj9' : j0 < 9 ∧ j1 < 9 ∧ j2 < 9 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hj9; exact ⟨hj9.1.1, hj9.1.2, hj9.2⟩
          -- Support of `(a, b, c)` is `((List.range 9).map ψ)^3`!
          have hnd9 : ((List.range 9).map ψ).Nodup := by
            have hr9nd : (List.range 9).Nodup := by decide
            exact nodup_map_of_inj_on hr9nd (fun x hx y hy hxy =>
              affMap_inj hli (Nat.lt_of_lt_of_le (List.mem_range.mp hx) (pow3_mono hr2))
                             (Nat.lt_of_lt_of_le (List.mem_range.mp hy) (pow3_mono hr2)) hxy)
          have hlt9_map : ∀ z ∈ (List.range 9).map ψ, z < pow3 n := fun z hz => by
            rw [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact affMap_lt n p0 B _
          have hsupp_abc : ∀ a b c, a < pow3 n → b < pow3 n → c < pow3 n →
              ¬ (a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b) →
              idxRP n ([0, 1, 3].map ψ) a b c < 72 →
              a ∈ (List.range 9).map ψ ∧ b ∈ (List.range 9).map ψ ∧ c ∈ (List.range 9).map ψ := by
            intro a b c ha hb hc hfr hlt
            have hp := hrp_frame_pull a b c ha hb hc hfr hlt
            have hpa : planePt n a b c 0 = a := by simp [planePt, f3Smul, f3Add_zero_left n 0 (pow3_pos n), f3Add_zero_right n a ha]
            have hpb : planePt n a b c 1 = b := by
              simp only [planePt, f3Smul, Nat.mod_eq_of_lt (f3Sub_lt n b a), f3Add_zero_right n _ (f3Sub_lt n b a)]
              rw [f3Add_comm, f3Add_sub_cancel n b a hb]
            have hpc : planePt n a b c 3 = c := by
              simp only [planePt, f3Smul, Nat.mod_eq_of_lt (f3Sub_lt n c a), f3Add_zero_left n _ (f3Sub_lt n c a)]
              rw [f3Add_comm, f3Add_sub_cancel n c a hc]
            rcases hp 0 (by decide) with ⟨r0, hr0, e0⟩
            rcases hp 1 (by decide) with ⟨r1, hr1, e1⟩
            rcases hp 3 (by decide) with ⟨r3, hr3, e3⟩
            exact ⟨List.mem_map.mpr ⟨r0, List.mem_range.mpr hr0, (hpa.symm.trans e0).symm⟩,
                   List.mem_map.mpr ⟨r1, List.mem_range.mpr hr1, (hpb.symm.trans e1).symm⟩,
                   List.mem_map.mpr ⟨r3, List.mem_range.mpr hr3, (hpc.symm.trans e3).symm⟩⟩
          -- Collapse all three `sumRange (pow3 n)` to `sumRange 9` via `((List.range 9).map ψ)`!
          have hsumList_range9 : ∀ (f : Nat → Int), sumList (List.range 9) f = sumRange 9 f := by
            intro f
            simp only [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, sumList, sumRange]; omega
          have hcolA : sumRange (pow3 n) (fun a => sumRange (pow3 n) (fun b => sumRange (pow3 n) (fun c =>
              if a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b then 0 else
              M_pad 72 M_RP (idxRP n ([0, 1, 3].map ψ) a b c) (idxRP n ([j0, j1, j2].map ψ) a b c)))) =
            sumRange 9 (fun a' => sumRange 9 (fun b' => sumRange 9 (fun c' =>
              if a' = b' ∨ a' = c' ∨ b' = c' ∨ c' = f3Third 2 a' b' then 0 else
              M_pad 72 M_RP (idxRP 2 [0, 1, 3] a' b' c') (idxRP 2 [j0, j1, j2] a' b' c')))) := by
            rw [sumRange_eq_sumList_of_support hnd9 hlt9_map (fun a ha hne => by
              by_cases hm : a ∈ (List.range 9).map ψ; exact hm
              exfalso; apply hne; apply sumRange_eq_zero; intro b hb; apply sumRange_eq_zero; intro c hc
              by_cases hfr : a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b
              · simp [hfr]
              · simp only [hfr, ite_false, M_pad]
                by_cases h72 : idxRP n ([0, 1, 3].map ψ) a b c < 72 ∧ idxRP n ([j0, j1, j2].map ψ) a b c < 72
                · exact absurd (hsupp_abc a b c ha hb hc hfr h72.1).1 hm
                · simp only [h72, ite_false])]
            rw [sumList_map, hsumList_range9]
            exact sumRange_congr (fun a' ha' => by
              rw [sumRange_eq_sumList_of_support hnd9 hlt9_map (fun b hb hne => by
                by_cases hm : b ∈ (List.range 9).map ψ; exact hm
                exfalso; apply hne; apply sumRange_eq_zero; intro c hc
                by_cases hfr : ψ a' = b ∨ ψ a' = c ∨ b = c ∨ c = f3Third n (ψ a') b
                · simp [hfr]
                · simp only [hfr, ite_false, M_pad]
                  by_cases h72 : idxRP n ([0, 1, 3].map ψ) (ψ a') b c < 72 ∧ idxRP n ([j0, j1, j2].map ψ) (ψ a') b c < 72
                  · exact absurd (hsupp_abc (ψ a') b c (affMap_lt n p0 B _) hb hc hfr h72.1).2.1 hm
                  · simp only [h72, ite_false])]
              rw [sumList_map, hsumList_range9]
              exact sumRange_congr (fun b' hb' => by
                rw [sumRange_eq_sumList_of_support hnd9 hlt9_map (fun c hc hne => by
                  by_cases hm : c ∈ (List.range 9).map ψ; exact hm
                  exfalso; apply hne
                  by_cases hfr : ψ a' = ψ b' ∨ ψ a' = c ∨ ψ b' = c ∨ c = f3Third n (ψ a') (ψ b')
                  · simp [hfr]
                  · simp only [hfr, ite_false, M_pad]
                    by_cases h72 : idxRP n ([0, 1, 3].map ψ) (ψ a') (ψ b') c < 72 ∧ idxRP n ([j0, j1, j2].map ψ) (ψ a') (ψ b') c < 72
                    · exact absurd (hsupp_abc (ψ a') (ψ b') c (affMap_lt n p0 B _) (affMap_lt n p0 B _) hc hfr h72.1).2.2 hm
                    · simp only [h72, ite_false])]
                rw [sumList_map, hsumList_range9]
                exact sumRange_congr (fun c' hc' => by
                  have haB := Nat.lt_of_lt_of_le ha' (pow3_mono hr2)
                  have hbB := Nat.lt_of_lt_of_le hb' (pow3_mono hr2)
                  have hcB := Nat.lt_of_lt_of_le hc' (pow3_mono hr2)
                  have hth_eq : f3Third n (ψ a') (ψ b') = ψ (f3Third 2 a' b') := by
                    rw [affMap_third hli.1, f3Third_embed hr2 ha' hb']
                  have hfr_iff : (ψ a' = ψ b' ∨ ψ a' = ψ c' ∨ ψ b' = ψ c' ∨ ψ c' = f3Third n (ψ a') (ψ b')) ↔
                      (a' = b' ∨ a' = c' ∨ b' = c' ∨ c' = f3Third 2 a' b') := by
                    rw [hth_eq]
                    have h1 : ψ a' = ψ b' ↔ a' = b' := ⟨affMap_inj hli haB hbB, fun e => by rw [e]⟩
                    have h2 : ψ a' = ψ c' ↔ a' = c' := ⟨affMap_inj hli haB hcB, fun e => by rw [e]⟩
                    have h3 : ψ b' = ψ c' ↔ b' = c' := ⟨affMap_inj hli hbB hcB, fun e => by rw [e]⟩
                    have h4 : ψ c' = ψ (f3Third 2 a' b') ↔ c' = f3Third 2 a' b' :=
                      ⟨affMap_inj hli hcB (Nat.lt_of_lt_of_le (f3Third_lt 2 a' b') (pow3_mono hr2)), fun e => by rw [e]⟩
                    exact ⟨fun h => h.elim (Or.inl ∘ h1.mp) (fun h => h.elim (Or.inr ∘ Or.inl ∘ h2.mp)
                            (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl ∘ h3.mp) (Or.inr ∘ Or.inr ∘ Or.inr ∘ h4.mp))),
                           fun h => h.elim (Or.inl ∘ h1.mpr) (fun h => h.elim (Or.inr ∘ Or.inl ∘ h2.mpr)
                            (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl ∘ h3.mpr) (Or.inr ∘ Or.inr ∘ Or.inr ∘ h4.mpr)))⟩
                  by_cases hfr : a' = b' ∨ a' = c' ∨ b' = c' ∨ c' = f3Third 2 a' b'
                  · simp [hfr, hfr_iff.mpr hfr]
                  · have hfr' : ¬ (ψ a' = ψ b' ∨ ψ a' = ψ c' ∨ ψ b' = ψ c' ∨ ψ c' = f3Third n (ψ a') (ψ b')) :=
                      fun h => hfr (hfr_iff.mp h)
                    simp only [hfr, hfr', ite_false]
                    -- Pull back `findPlaneIdx n (ψ a') (ψ b') (ψ c') (ψ x) = findPlaneIdx 2 a' b' c' x`!
                    have hfp_eq : ∀ x, x < 9 → findPlaneIdx n (ψ a') (ψ b') (ψ c') (ψ x) = findPlaneIdx 2 a' b' c' x := by
                      intro x hx
                      have haux : ∀ m, m ≤ 9 →
                          findPlaneIdxAux n (ψ a') (ψ b') (ψ c') (ψ x) m = findPlaneIdxAux 2 a' b' c' x m := by
                        intro m hm
                        induction m with
                        | zero => rfl
                        | succ t ih =>
                          unfold findPlaneIdxAux
                          rw [affMap_planePt hli.1, planePt_embed hr2 ha' hb' hc']
                          have hbeq : (ψ (planePt 2 a' b' c' (8 - t)) == ψ x) = (planePt 2 a' b' c' (8 - t) == x) := by
                            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
                            exact ⟨affMap_inj hli (Nat.lt_of_lt_of_le (f3Add_lt 2 _ _) (pow3_mono hr2))
                                                  (Nat.lt_of_lt_of_le hx (pow3_mono hr2)), fun e => by rw [e]⟩
                          rw [hbeq, ih (by omega)]
                      exact haux 9 (Nat.le_refl 9)
                    have hrpI : idxRP n ([0, 1, 3].map ψ) (ψ a') (ψ b') (ψ c') = idxRP 2 [0, 1, 3] a' b' c' := by
                      simp only [List.map_cons, List.map_nil, idxRP, hfp_eq 0 (by decide), hfp_eq 1 (by decide), hfp_eq 3 (by decide)]
                    have hrpJ : idxRP n ([j0, j1, j2].map ψ) (ψ a') (ψ b') (ψ c') = idxRP 2 [j0, j1, j2] a' b' c' := by
                      simp only [List.map_cons, List.map_nil, idxRP, hfp_eq j0 hj9'.1, hfp_eq j1 hj9'.2.1, hfp_eq j2 hj9'.2.2]
                    rw [hrpI, hrpJ])))
          rw [hcolA]
          -- Now apply `M_RP_frame_inv_f32` and `sumRange_frames_432`!
          have hjth2 : j2 ≠ f3Third 2 j0 j1 := by
            rw [← f3Third_embed hr2 hj9'.1 hj9'.2.1]; exact hjth
          have htri_ok : triF32Idx (sort3 j0 j1 j2).1 (sort3 j0 j1 j2).2.1 (sort3 j0 j1 j2).2.2 < 72 ∧
              triF32 (triF32Idx (sort3 j0 j1 j2).1 (sort3 j0 j1 j2).2.1 (sort3 j0 j1 j2).2.2) = sort3 j0 j1 j2 := by
            have h1 := checkAll1_spec (checkAll1_spec (checkAll1_spec triF32_of_valid_f32 j0 hj9'.1) j1 hj9'.2.1) j2 hj9'.2.2
            have hbad : (j0 == j1 || j0 == j2 || j1 == j2 || j2 == f3Third 2 j0 j1) = false := by
              simp [beq_eq_false_iff_ne.mpr hj01, beq_eq_false_iff_ne.mpr hj02,
                    beq_eq_false_iff_ne.mpr hj12, beq_eq_false_iff_ne.mpr hjth2]
            simp only [hbad] at h1
            exact of_decide_eq_true h1
          let tidx := triF32Idx (sort3 j0 j1 j2).1 (sort3 j0 j1 j2).2.1 (sort3 j0 j1 j2).2.2
          have hconst : sumRange 9 (fun a' => sumRange 9 (fun b' => sumRange 9 (fun c' =>
              if a' = b' ∨ a' = c' ∨ b' = c' ∨ c' = f3Third 2 a' b' then 0 else
              M_pad 72 M_RP (idxRP 2 [0, 1, 3] a' b' c') (idxRP 2 [j0, j1, j2] a' b' c')))) =
            sumRange 9 (fun a' => sumRange 9 (fun b' => sumRange 9 (fun c' =>
              if a' = b' ∨ a' = c' ∨ b' = c' ∨ c' = f3Third 2 a' b' then 0 else M_RP 0 tidx))) := by
            exact sumRange_congr (fun a' ha' => sumRange_congr (fun b' hb' => sumRange_congr (fun c' hc' => by
              by_cases hfr : a' = b' ∨ a' = c' ∨ b' = c' ∨ c' = f3Third 2 a' b'
              · simp [hfr]
              · simp only [hfr, ite_false]
                have hfr2 : isFrame2 a' b' c' = true := by
                  unfold isFrame2
                  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
                  exact ⟨⟨⟨⟨⟨⟨ha', hb'⟩, hc'⟩, fun e => hfr (Or.inl e)⟩, fun e => hfr (Or.inr (Or.inl e))⟩,
                    fun e => hfr (Or.inr (Or.inr (Or.inl e)))⟩, fun e => hfr (Or.inr (Or.inr (Or.inr e)))⟩
                rw [idxRP_sort3_f32 a' b' c' j0 j1 j2]
                have ht_eq : [(sort3 j0 j1 j2).1, (sort3 j0 j1 j2).2.1, (sort3 j0 j1 j2).2.2] =
                    [(triF32 tidx).1, (triF32 tidx).2.1, (triF32 tidx).2.2] := by rw [htri_ok.2]
                rw [ht_eq]
                exact M_RP_frame_inv_f32 a' b' c' tidx hfr2 htri_ok.1)))
          rw [hconst, sumRange_frames_432]
          rfl
        · -- `¬ (j0 < 9 ∧ j1 < 9 ∧ j2 < 9)`: zero frames contain both `I'.map ψ` and `J'.map ψ`!
          simp only [hj9, Bool.false_eq_true, ite_false]
          apply sumRange_eq_zero; intro a ha; apply sumRange_eq_zero; intro b hb; apply sumRange_eq_zero; intro c hc
          by_cases hfr : a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b
          · simp [hfr]
          · simp only [hfr, ite_false, M_pad]
            by_cases h72 : idxRP n ([0, 1, 3].map ψ) a b c < 72 ∧ idxRP n ([j0, j1, j2].map ψ) a b c < 72
            · exfalso
              have hpull := hrp_frame_pull a b c ha hb hc hfr h72.1
              have hJ9 : findPlaneIdx n a b c (ψ j0) < 9 ∧ findPlaneIdx n a b c (ψ j1) < 9 ∧ findPlaneIdx n a b c (ψ j2) < 9 := by
                have h := h72.2; simp only [List.map_cons, List.map_nil, idxRP] at h
                by_cases hc0 : (findPlaneIdx n a b c (ψ j0) < 9 && findPlaneIdx n a b c (ψ j1) < 9 && findPlaneIdx n a b c (ψ j2) < 9) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0; exact ⟨hc0.1.1, hc0.1.2, hc0.2⟩
                · simp [hc0] at h
              have hlt9_of : ∀ j, j < pow3 B.length → findPlaneIdx n a b c (ψ j) < 9 → j < 9 := by
                intro j hjB hfp
                rcases hpull _ hfp with ⟨r, hr9, hpr⟩
                have heq : ψ r = ψ j := hpr.symm.trans (findPlaneIdx_of_lt hfp)
                have := affMap_inj hli (Nat.lt_of_lt_of_le hr9 (pow3_mono hr2)) hjB heq
                omega
              have h0 := hlt9_of j0 hj0 hJ9.1
              have h1 := hlt9_of j1 hj1 hJ9.2.1
              have h2 := hlt9_of j2 hj2 hJ9.2.2
              have htrue : (j0 < 9 && j1 < 9 && j2 < 9) = true := by simp [h0, h1, h2]
              exact hj9 htrue
            · simp only [h72, ite_false]
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hJeq] at h33
    · have hnot3 : I'.length ≠ 3 ∨ J'.length ≠ 3 := by
        by_cases h1 : I'.length = 3; exact Or.inr (fun h2 => h33 ⟨h1, h2⟩); exact Or.inl h1
      have hrhs : (match I', J' with
          | [0, 1, 3], [j0, j1, j2] =>
            if (j0 < 9 && j1 < 9 && j2 < 9) = true then
              let (s0, s1, s2) := sort3P j0 j1 j2
              432 * M_RP 0 (triF32Idx s0 s1 s2)
            else 0
          | _, _ => 0) = 0 := by
        rcases hI with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rfl
        · rfl
        · rfl
        · have hJ3 : J'.length ≠ 3 := by
            rcases hnot3 with h1 | h2
            · exact absurd rfl h1
            · exact h2
          match hJeq : J' with
          | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
          | [_, _, _] => simp [hJeq] at hJ3
      rw [hrhs]
      apply sumRange_eq_zero; intro a _; apply sumRange_eq_zero; intro b _; apply sumRange_eq_zero; intro c _
      by_cases hfr : a = b ∨ a = c ∨ b = c ∨ c = f3Third n a b
      · simp [hfr]
      · simp only [hfr, ite_false, M_pad]
        rcases hnot3 with hI3 | hJ3
        · have h72 : idxRP n (I'.map ψ) a b c = 72 := by
            match I', hI3 with | [_, _, _], h => exact absurd rfl h | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => rfl
          simp [h72]
        · have h72 : idxRP n (J'.map ψ) a b c = 72 := by
            match J', hJ3 with | [_, _, _], h => exact absurd rfl h | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => rfl
          simp [h72]
  -- Combine all 7 matched terms!
  rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  rcases hI with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-! ## Section 6. Constructive Layered Embedding & All-`n` Degree-6 Cap-Set Lasserre Barrier -/

private theorem pow3P_eq : ∀ r, pow3P r = pow3 r
  | 0 => rfl
  | r + 1 => by simp only [pow3P, pow3, pow3P_eq r]

private theorem isSortedStrict_eq_of_mem_iff {A B : List Nat}
    (hA : isSortedStrict A) (hB : isSortedStrict B) (hmem : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr (by simp)) (by simp)
  | cons a as ih =>
    cases B with
    | nil => exact absurd ((hmem a).mp (by simp)) (by simp)
    | cons b bs =>
      have ha_lt : ∀ x ∈ as, a < x := by
        cases as with
        | nil => intro _ hx; cases hx
        | cons a2 as2 =>
          intro x hx
          have h1 : a < a2 := hA.1
          have hge : ∀ (L : List Nat) (u : Nat), isSortedStrict (u :: L) → ∀ z ∈ u :: L, u ≤ z := by
            intro L
            induction L with
            | nil => intro u _ z hz; simp only [List.mem_singleton] at hz; omega
            | cons v vs ihv =>
              intro u hu z hz
              rcases List.mem_cons.mp hz with hzu | hz
              · omega
              · have := ihv v hu.2 z hz; have := hu.1; omega
          have := hge as2 a2 hA.2 x hx; omega
      have hb_lt : ∀ x ∈ bs, b < x := by
        cases bs with
        | nil => intro _ hx; cases hx
        | cons b2 bs2 =>
          intro x hx
          have h1 : b < b2 := hB.1
          have hge : ∀ (L : List Nat) (u : Nat), isSortedStrict (u :: L) → ∀ z ∈ u :: L, u ≤ z := by
            intro L
            induction L with
            | nil => intro u _ z hz; simp only [List.mem_singleton] at hz; omega
            | cons v vs ihv =>
              intro u hu z hz
              rcases List.mem_cons.mp hz with hzu | hz
              · omega
              · have := ihv v hu.2 z hz; have := hu.1; omega
          have := hge bs2 b2 hB.2 x hx; omega
      have hab : a = b := by
        have haB : a ∈ b :: bs := (hmem a).mp (by simp)
        have hbA : b ∈ a :: as := (hmem b).mpr (by simp)
        rcases List.mem_cons.mp haB with rfl | haB'
        · rfl
        · rcases List.mem_cons.mp hbA with rfl | hbA'
          · rfl
          · have h1 := hb_lt a haB'; have h2 := ha_lt b hbA'; omega
      subst hab
      have hA2 : isSortedStrict as := by cases as with | nil => trivial | cons _ _ => exact hA.2
      have hB2 : isSortedStrict bs := by cases bs with | nil => trivial | cons _ _ => exact hB.2
      have hmem2 : ∀ x, x ∈ as ↔ x ∈ bs := by
        intro x
        constructor
        · intro hx
          have hne : x ≠ a := by have := ha_lt x hx; omega
          rcases List.mem_cons.mp ((hmem x).mp (by simp [hx])) with rfl | hxb
          · exact absurd rfl hne
          · exact hxb
        · intro hx
          have hne : x ≠ a := by have := hb_lt x hx; omega
          rcases List.mem_cons.mp ((hmem x).mpr (by simp [hx])) with rfl | hxa
          · exact absurd rfl hne
          · exact hxa
      rw [ih hA2 hB2 hmem2]

private theorem foldr_insertSorted_eq_of_mem_iff {A B : List Nat} (hmem : ∀ x, x ∈ A ↔ x ∈ B) :
    A.foldr insertSorted [] = B.foldr insertSorted [] :=
  isSortedStrict_eq_of_mem_iff (foldr_insertSorted_sorted A) (foldr_insertSorted_sorted B)
    (fun x => by rw [foldr_insertSorted_mem, foldr_insertSorted_mem]; exact hmem x)

private theorem unionDedup_symm (I J : List Nat) : unionDedup I J = unionDedup J I :=
  foldr_insertSorted_eq_of_mem_iff (fun x => by simp only [List.mem_append, or_comm])

private theorem classifyCapOrbit_congr {n : Nat} {A B : List Nat} (hmem : ∀ x, x ∈ A ↔ x ∈ B) :
    classifyCapOrbit n A = classifyCapOrbit n B := by
  unfold classifyCapOrbit
  rw [foldr_insertSorted_eq_of_mem_iff hmem]

private theorem affMap_append_of_lt {n p0 : Nat} {B1 B2 : List Nat} {c : Nat}
    (hc : c < pow3 B1.length) : affMap n p0 (B1 ++ B2) c = affMap n p0 B1 c := by
  induction B2 generalizing B1 with
  | nil => simp
  | cons v vs ih =>
    have h1 : B1 ++ v :: vs = (B1 ++ [v]) ++ vs := by simp [List.append_assoc]
    rw [h1]
    have hc1 : c < pow3 (B1 ++ [v]).length := by
      rw [List.length_append, List.length_singleton]
      exact Nat.lt_of_lt_of_le hc (pow3_mono (Nat.le_succ _))
    rw [ih hc1]
    unfold affMap
    rw [linComb_append_of_lt n B1 v c hc]

private def findAffCoordAux (n p0 : Nat) (B : List Nat) (x : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    let c := pow3 B.length - 1 - k
    if affMap n p0 B c = x then some c else findAffCoordAux n p0 B x k

private def findAffCoord (n p0 : Nat) (B : List Nat) (x : Nat) : Option Nat :=
  findAffCoordAux n p0 B x (pow3 B.length)

private theorem findAffCoordAux_some {n p0 : Nat} {B : List Nat} {x c : Nat} :
    ∀ k, findAffCoordAux n p0 B x k = some c → c < pow3 B.length ∧ affMap n p0 B c = x
  | 0, h => by simp [findAffCoordAux] at h
  | k + 1, h => by
    simp only [findAffCoordAux] at h
    by_cases he : affMap n p0 B (pow3 B.length - 1 - k) = x
    · simp only [he, ite_true, Option.some.injEq] at h
      subst h
      have hpos := pow3_pos B.length
      exact ⟨by omega, he⟩
    · simp only [he, ite_false] at h
      exact findAffCoordAux_some k h

private theorem findAffCoordAux_none {n p0 : Nat} {B : List Nat} {x : Nat} :
    ∀ k, k ≤ pow3 B.length → findAffCoordAux n p0 B x k = none →
    ∀ c, pow3 B.length - k ≤ c → c < pow3 B.length → affMap n p0 B c ≠ x
  | 0, _, _, c, hge, hlt => by omega
  | k + 1, hk, h, c, hge, hlt => by
    simp only [findAffCoordAux] at h
    by_cases he : affMap n p0 B (pow3 B.length - 1 - k) = x
    · simp [he] at h
    · simp only [he, ite_false] at h
      by_cases hc : c = pow3 B.length - 1 - k
      · subst hc; exact he
      · exact findAffCoordAux_none k (by omega) h c (by omega) hlt

private theorem findAffCoord_some {n p0 : Nat} {B : List Nat} {x c : Nat}
    (h : findAffCoord n p0 B x = some c) : c < pow3 B.length ∧ affMap n p0 B c = x :=
  findAffCoordAux_some (pow3 B.length) h

private theorem findAffCoord_none {n p0 : Nat} {B : List Nat} {x : Nat}
    (h : findAffCoord n p0 B x = none) : ∀ c, c < pow3 B.length → affMap n p0 B c ≠ x :=
  fun c hc => findAffCoordAux_none (pow3 B.length) (Nat.le_refl _) h c (by omega) hc

private def minHitCoord (n p0 : Nat) (B : List Nat) : List Nat → Option (Nat × Nat)
  | [] => none
  | x :: xs =>
    match findAffCoord n p0 B x, minHitCoord n p0 B xs with
    | none, r => r
    | some c, none => some (x, c)
    | some c, some (y, cy) => if c ≤ cy then some (x, c) else some (y, cy)

private theorem minHitCoord_none {n p0 : Nat} {B : List Nat} :
    ∀ {rem : List Nat}, minHitCoord n p0 B rem = none → ∀ y ∈ rem, findAffCoord n p0 B y = none
  | [], _, _, hy => by cases hy
  | a :: as, h, y, hy => by
    simp only [minHitCoord] at h
    cases ha : findAffCoord n p0 B a with
    | none =>
      rw [ha] at h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ha
      · exact minHitCoord_none h y hy
    | some ca =>
      rw [ha] at h
      cases hrec : minHitCoord n p0 B as with
      | none => rw [hrec] at h; cases h
      | some p => rcases p with ⟨y0, cy⟩; rw [hrec] at h; by_cases hle : ca ≤ cy <;> simp [hle] at h

private theorem minHitCoord_some {n p0 : Nat} {B : List Nat} (hli : LinIndep n B) :
    ∀ {rem : List Nat} {x c : Nat}, minHitCoord n p0 B rem = some (x, c) →
    x ∈ rem ∧ c < pow3 B.length ∧ affMap n p0 B c = x ∧
    ∀ y ∈ rem, ∀ c', c' < c → affMap n p0 B c' ≠ y
  | [], _, _, h => by simp [minHitCoord] at h
  | a :: as, x, c, h => by
    simp only [minHitCoord] at h
    cases ha : findAffCoord n p0 B a with
    | none =>
      rw [ha] at h
      rcases minHitCoord_some hli h with ⟨hx, hc, hax, hmin⟩
      refine ⟨by simp [hx], hc, hax, fun y hy c' hc' => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact findAffCoord_none ha c' (by omega)
      · exact hmin y hy c' hc'
    | some ca =>
      rw [ha] at h
      have hfa := findAffCoord_some ha
      cases hrec : minHitCoord n p0 B as with
      | none =>
        rw [hrec] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by simp, hfa.1, hfa.2, fun y hy c' hc' => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · intro heq
          have := affMap_inj hli (by omega) hfa.1 (heq.trans hfa.2.symm)
          omega
        · exact findAffCoord_none (minHitCoord_none hrec y hy) c' (by omega)
      | some p =>
        rcases p with ⟨y0, cy⟩
        rw [hrec] at h
        rcases minHitCoord_some hli hrec with ⟨hy0, hcy, hay0, hmin⟩
        by_cases hle : ca ≤ cy
        · simp only [hle, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by simp, hfa.1, hfa.2, fun y hy c' hc' => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · intro heq
            have := affMap_inj hli (by omega) hfa.1 (heq.trans hfa.2.symm)
            omega
          · exact hmin y hy c' (by omega)
        · simp only [hle, ite_false, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by simp [hy0], hcy, hay0, fun y hy c' hc' => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · intro heq
            have := affMap_inj hli (by omega) hfa.1 (heq.trans hfa.2.symm)
            omega
          · exact hmin y hy c' hc'

private theorem isSortedStrict_of_isLayeredJ5 : ∀ (L : List Nat) (r lo : Nat),
    lo ≤ pow3 r → isLayeredJ5 r lo L = true → isSortedStrict L ∧ ∀ x ∈ L, lo ≤ x
  | [], _, _, _, _ => ⟨trivial, fun _ h => by cases h⟩
  | x :: xs, r, lo, hlo, hlay => by
    simp only [isLayeredJ5, pow3P_eq] at hlay
    by_cases h1 : (lo ≤ x && x < pow3 r) = true
    · simp only [h1, ite_true] at hlay
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hrec := isSortedStrict_of_isLayeredJ5 xs r (x + 1) (by omega) hlay
      refine ⟨?_, fun z hz => ?_⟩
      · cases xs with
        | nil => trivial
        | cons y ys => exact ⟨by have := hrec.2 y (by simp); omega, hrec.1⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact h1.1
        · have := hrec.2 z hz; omega
    · simp only [h1, Bool.false_eq_true, ite_false] at hlay
      by_cases h2 : (r < 5 && x == pow3 r) = true
      · simp only [h2, ite_true] at hlay
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
        have hpos := pow3_pos r
        have hx1 : x + 1 ≤ pow3 (r + 1) := by rw [h2.2]; change pow3 r + 1 ≤ 3 * pow3 r; omega
        have hrec := isSortedStrict_of_isLayeredJ5 xs (r + 1) (x + 1) hx1 hlay
        refine ⟨?_, fun z hz => ?_⟩
        · cases xs with
          | nil => trivial
          | cons y ys => exact ⟨by have := hrec.2 y (by simp); omega, hrec.1⟩
        · rcases List.mem_cons.mp hz with rfl | hz
          · omega
          · have := hrec.2 z hz; omega
      · simp [h2] at hlay

private theorem extendLayered_exists (n p0 : Nat) (hp0 : p0 < pow3 n) :
    ∀ (m : Nat) (B rem : List Nat) (lo : Nat),
      rem.length ≤ m → LinIndep n B → B.length + rem.length ≤ 5 → lo ≤ pow3 B.length →
      (∀ x ∈ rem, x < pow3 n) → rem.Nodup →
      (∀ x ∈ rem, ∀ c, c < lo → affMap n p0 B c ≠ x) →
      ∃ (B_ext J' : List Nat),
        LinIndep n (B ++ B_ext) ∧ (B ++ B_ext).length ≤ 5 ∧
        List.Perm rem (J'.map (affMap n p0 (B ++ B_ext))) ∧
        isLayeredJ5 B.length lo J' = true ∧
        (∀ y ∈ J', y < pow3 (B ++ B_ext).length)
  | 0, B, rem, lo, hlen, hli, hr5, _, _, _, _ => by
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], [], by simp [hli], by simp; omega, by simp, rfl, fun _ h => by cases h⟩
  | m + 1, B, rem, lo, hlen, hli, hr5, hlo, hrem_lt, hrem_nd, hrem_ge => by
    match rem with
    | [] => exact ⟨[], [], by simp [hli], by simp; omega, by simp, rfl, fun _ h => by cases h⟩
    | a :: as =>
      cases hmin : minHitCoord n p0 B (a :: as) with
      | some p =>
        rcases p with ⟨x, c⟩
        rcases minHitCoord_some hli hmin with ⟨hx, hc, hax, hless⟩
        have hloc : lo ≤ c := by
          by_cases hlt : c < lo
          · exact absurd hax (hrem_ge x hx c hlt)
          · omega
        let rem1 := (a :: as).erase x
        have hperm_x : List.Perm (a :: as) (x :: rem1) := List.perm_cons_erase hx
        have hnd_x : (x :: rem1).Nodup := hperm_x.nodup_iff.mp hrem_nd
        rw [List.nodup_cons] at hnd_x
        have hlen_er : rem1.length = (a :: as).length - 1 := List.length_erase_of_mem hx
        have hlen1 : rem1.length ≤ m := by simp at hlen hlen_er; omega
        have hr5_1 : B.length + rem1.length ≤ 5 := by simp at hr5 hlen_er; omega
        have hlt1 : ∀ y ∈ rem1, y < pow3 n := fun y hy => hrem_lt y (List.mem_of_mem_erase hy)
        have hge1 : ∀ y ∈ rem1, ∀ c', c' < c + 1 → affMap n p0 B c' ≠ y := by
          intro y hy c' hc'
          by_cases hlt' : c' < c
          · exact hless y (List.mem_of_mem_erase hy) c' hlt'
          · have hce : c' = c := by omega
            subst hce; rw [hax]
            intro heq; exact hnd_x.1 (heq ▸ hy)
        rcases extendLayered_exists n p0 hp0 m B rem1 (c + 1) hlen1 hli hr5_1 (by omega) hlt1 hnd_x.2 hge1 with
          ⟨B_ext, J1', hli', hlenB', hperm1, hlay1, hltJ1⟩
        refine ⟨B_ext, c :: J1', hli', hlenB', ?_, ?_, ?_⟩
        · rw [List.map_cons, affMap_append_of_lt hc, hax]
          exact hperm_x.trans (List.Perm.cons x hperm1)
        · simp only [isLayeredJ5, pow3P_eq, hloc, hc, decide_true, Bool.and_self, ite_true]
          exact hlay1
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Nat.lt_of_lt_of_le hc (pow3_mono (by simp))
          · exact hltJ1 y hy
      | none =>
        have hnone := minHitCoord_none hmin
        have ha : a < pow3 n := hrem_lt a (by simp)
        have hnd_a : a ∉ as ∧ as.Nodup := List.nodup_cons.mp hrem_nd
        let v := f3Sub n a p0
        have hv : v < pow3 n := f3Sub_lt n a p0
        have hnot : ∀ c, c < pow3 B.length → linComb n B c ≠ v := by
          intro c hc heq
          have hax : affMap n p0 B c = a := by
            unfold affMap; rw [heq, f3Add_comm, f3Add_sub_cancel n a p0 ha]
          exact findAffCoord_none (hnone a (by simp)) c hc hax
        let B1 := B ++ [v]
        have hli1 : LinIndep n B1 := linIndep_append hli hv hnot
        have hlenB1 : B1.length = B.length + 1 := by simp [B1]
        have hr5_1 : B1.length + as.length ≤ 5 := by simp [B1] at *; omega
        have hpos := pow3_pos B.length
        have hlo1 : pow3 B.length + 1 ≤ pow3 B1.length := by
          rw [hlenB1]; change pow3 B.length + 1 ≤ 3 * pow3 B.length; omega
        have haff_a : affMap n p0 B1 (pow3 B.length) = a := by
          unfold affMap; rw [linComb_append_basis n B v hv, f3Add_comm, f3Add_sub_cancel n a p0 ha]
        have hge1 : ∀ y ∈ as, ∀ c, c < pow3 B.length + 1 → affMap n p0 B1 c ≠ y := by
          intro y hy c hc
          by_cases hlt' : c < pow3 B.length
          · rw [affMap_append_of_lt hlt']
            exact findAffCoord_none (hnone y (by simp [hy])) c hlt'
          · have hce : c = pow3 B.length := by omega
            subst hce; rw [haff_a]
            intro heq; exact hnd_a.1 (heq ▸ hy)
        rcases extendLayered_exists n p0 hp0 m B1 as (pow3 B.length + 1) (by simp at hlen; omega) hli1 hr5_1 hlo1
            (fun y hy => hrem_lt y (by simp [hy])) hnd_a.2 hge1 with
          ⟨B_ext1, J1', hli', hlenB', hperm1, hlay1, hltJ1⟩
        have hB_eq : B ++ (v :: B_ext1) = B1 ++ B_ext1 := by simp [B1, List.append_assoc]
        refine ⟨v :: B_ext1, pow3 B.length :: J1', hB_eq ▸ hli', hB_eq ▸ hlenB', ?_, ?_, ?_⟩
        · rw [List.map_cons, hB_eq, affMap_append_of_lt (by omega : pow3 B.length < pow3 B1.length), haff_a]
          exact List.Perm.cons a hperm1
        · simp only [isLayeredJ5, pow3P_eq]
          have hf1 : (lo ≤ pow3 B.length && pow3 B.length < pow3 B.length) = false := by simp
          have hr_lt5 : B.length < 5 := by simp at hr5; omega
          have ht2 : (B.length < 5 && pow3 B.length == pow3 B.length) = true := by simp [hr_lt5]
          simp only [hf1, Bool.false_eq_true, ite_false, ht2, ite_true]
          rw [hlenB1] at hlay1; exact hlay1
        · intro y hy
          rw [hB_eq]
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Nat.lt_of_lt_of_le (by omega : pow3 B.length < pow3 B1.length) (pow3_mono (by simp))
          · exact hltJ1 y hy

private theorem validRow3_pullback {n p0 : Nat} {B : List Nat} (hli : LinIndep n B)
    {J J' : List Nat} (hJ : ValidRow3 n J) (hperm : List.Perm J (J'.map (affMap n p0 B)))
    (hlt : ∀ y ∈ J', y < pow3 B.length) : ValidRow3 B.length J' := by
  have hJm : ValidRow3 n (J'.map (affMap n p0 B)) := validRow3_of_perm hJ hperm
  refine ⟨by rw [← List.length_map (affMap n p0 B)]; exact hJm.1, hlt, ?_, ?_⟩
  · have hndm := hJm.2.2.1
    clear hJ hperm hJm hlt
    induction J' with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.map_cons, List.nodup_cons] at hndm
      rw [List.nodup_cons]
      exact ⟨fun hm => hndm.1 (List.mem_map.mpr ⟨a, hm, rfl⟩), ih hndm.2⟩
  · cases hl : HasAffineLine B.length J' with
    | false => rfl
    | true =>
      exfalso
      unfold HasAffineLine at hl
      simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq] at hl
      rcases hl with ⟨a, ha, b, hb, hab, hth⟩
      have htm : HasAffineLine n (J'.map (affMap n p0 B)) = true := by
        unfold HasAffineLine
        simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq, List.mem_map]
        refine ⟨affMap n p0 B a, ⟨a, ha, rfl⟩, affMap n p0 B b, ⟨b, hb, rfl⟩,
          fun e => hab (affMap_inj hli (hlt a ha) (hlt b hb) e),
          ⟨f3Third B.length a b, hth, (affMap_third hli.1 a b).symm⟩⟩
      have hfl := hJm.2.2.2; rw [htm] at hfl; exact Bool.noConfusion hfl

private theorem K_total_eq_432_muCap3_le {n : Nat} {I J : List Nat}
    (hI : ValidRow3 n I) (hJ : ValidRow3 n J) (hle : I.length ≤ J.length) :
    K_total n I J = 432 * muCap3 n (unionDedup I J) := by
  -- Helper: finish once `(p0, B, I', J')` satisfies the canonical pullback + 540-pair hypothesis
  have finish : ∀ (p0 : Nat) (B I' J' : List Nat),
      p0 < pow3 n → LinIndep n B → B.length ≤ 5 →
      (I' = [] ∨ I' = [0] ∨ (1 ≤ B.length ∧ I' = [0, 1]) ∨ (2 ≤ B.length ∧ I' = [0, 1, 3])) →
      List.Perm I (I'.map (affMap n p0 B)) → List.Perm J (J'.map (affMap n p0 B)) →
      (∀ y ∈ J', y < pow3 B.length) →
      ((I' = [] ∧ (J' = [] ∨ J' = [0] ∨ J' = [0, 1] ∨ J' = [0, 1, 3])) ∨
       (I' = [0] ∧ isValidRow5 J' = true ∧ (J'.length = 1 ∨ J'.length = 2 ∨ J'.length = 3) ∧ isLayeredJ5 0 0 J' = true) ∨
       (I' = [0, 1] ∧ isValidRow5 J' = true ∧ (J'.length = 2 ∨ J'.length = 3) ∧ isLayeredJ5 1 0 J' = true) ∨
       (I' = [0, 1, 3] ∧ isValidRow5 J' = true ∧ J'.length = 3 ∧ isLayeredJ5 2 0 J' = true)) →
      K_total n I J = 432 * muCap3 n (unionDedup I J) := by
    intro p0 B I' J' hp0 hli hr5 hIcanon hpI hpJ hltJ h540
    have hJ' : ValidRow3 B.length J' := validRow3_pullback hli hJ hpJ hltJ
    have hltI' : ∀ x ∈ I', x < pow3 B.length := by
      rcases hIcanon with rfl | rfl | ⟨hr1, rfl⟩ | ⟨hr2, rfl⟩
      · intro _ h; cases h
      · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact pow3_pos _
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact pow3_pos _
        · exact Nat.lt_of_lt_of_le (by decide) (pow3_mono hr1)
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact pow3_pos _
        · exact Nat.lt_of_lt_of_le (by decide) (pow3_mono hr2)
        · exact Nat.lt_of_lt_of_le (by decide) (pow3_mono hr2)
    rw [K_total_perm hI hJ hpI hpJ, K_total_affMap_eq_fast5 hli hr5 hIcanon hJ', all540_fast_spec I' J' h540]
    congr 1
    unfold muCap3
    congr 1
    rw [unionDedupP_eq]
    have hU_sorted : isSortedStrict (unionDedup I' J') := foldr_insertSorted_sorted _
    have hU_ltB : ∀ x ∈ unionDedup I' J', x < pow3 B.length := by
      intro x hx
      rw [unionDedup, foldr_insertSorted_mem, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hltI' x hx
      · exact hltJ x hx
    have hU_lt5 : ∀ x ∈ unionDedup I' J', x < 243 := fun x hx => Nat.lt_of_lt_of_le (hU_ltB x hx) (pow3_mono hr5)
    rw [classifyFast5_eq hU_sorted hU_lt5]
    have h5_eq : classifyCapOrbitFromDedup 5 (unionDedup I' J') = classifyCapOrbit 5 (I' ++ J') := rfl
    rw [h5_eq, ← classifyCapOrbit_affMap hli hp0 hr5 (I' ++ J') (fun x hx => by
      rw [List.mem_append] at hx; rcases hx with hx | hx; exact hltI' x hx; exact hltJ x hx)]
    apply classifyCapOrbit_congr
    intro z
    rw [unionDedup, foldr_insertSorted_mem, List.mem_append, List.map_append, List.mem_append,
        hpI.mem_iff, hpJ.mem_iff]
  -- Case split on `I`: `[]`, `[a]`, `[a, b]`, `[a, b, c]`
  match hIeq : I with
  | [] =>
    subst hIeq
    match hJeq : J with
    | [] =>
      subst hJeq
      exact finish 0 [] [] [] (pow3_pos n) ⟨fun _ h => (by cases h), fun c hc _ => by simp [pow3] at hc; exact hc⟩
        (by decide) (Or.inl rfl) List.Perm.nil List.Perm.nil (fun _ h => (by cases h)) (Or.inl ⟨rfl, Or.inl rfl⟩)
    | [a] =>
      subst hJeq
      have ha : a < pow3 n := hJ.2.1 a (by simp)
      have hm : ([0] : List Nat).map (affMap n a []) = [a] := by
        simp only [List.map_cons, List.map_nil, affMap, linComb, f3Add_zero_right n a ha]
      exact finish a [] [] [0] ha ⟨fun _ h => (by cases h), fun c hc _ => by simp [pow3] at hc; exact hc⟩
        (by decide) (Or.inl rfl) List.Perm.nil (hm ▸ List.Perm.refl [a])
        (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact pow3_pos 0)
        (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
    | [a, b] =>
      subst hJeq
      rcases validRow3_pair_elim hJ with ⟨ha, hb, hab⟩
      have hli1 : LinIndep n [f3Sub n b a] := linIndep_pair_of_ne ha hb hab
      have hm : ([0, 1] : List Nat).map (affMap n a [f3Sub n b a]) = [a, b] := by
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        refine ⟨by simp only [affMap, linComb_zero, f3Add_zero_right n a ha], ?_⟩
        simp only [affMap, linComb, f3Smul, Nat.mod_eq_of_lt (f3Sub_lt n b a),
                   f3Add_zero_right n _ (f3Sub_lt n b a)]
        rw [f3Add_comm, f3Add_sub_cancel n b a hb]
      exact finish a [f3Sub n b a] [] [0, 1] ha hli1 (by simp) (Or.inl rfl) List.Perm.nil (hm ▸ List.Perm.refl _)
        (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> simp [pow3])
        (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
    | [a, b, c] =>
      subst hJeq
      rcases validRow3_triple_elim hJ with ⟨ha, hb, hc, hab, hac, hbc, hth⟩
      have hli2 : LinIndep n [f3Sub n b a, f3Sub n c a] := linIndep_triple_of_valid ha hb hc hab hac hbc hth
      have hm : ([0, 1, 3] : List Nat).map (affMap n a [f3Sub n b a, f3Sub n c a]) = [a, b, c] := by
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        refine ⟨by simp only [affMap, linComb_zero, f3Add_zero_right n a ha],
                by simp only [affMap, linComb, f3Smul, Nat.mod_eq_of_lt (f3Sub_lt n b a),
                              f3Add_zero_right n _ (f3Sub_lt n b a), f3Add_zero_left n 0 (pow3_pos n)]
                   rw [f3Add_comm, f3Add_sub_cancel n b a hb],
                by simp only [affMap, linComb, f3Smul, Nat.mod_eq_of_lt (f3Sub_lt n c a),
                              f3Add_zero_right n _ (f3Sub_lt n c a), f3Add_zero_left n _ (f3Sub_lt n c a)]
                   rw [f3Add_comm, f3Add_sub_cancel n c a hc]⟩
      exact finish a [f3Sub n b a, f3Sub n c a] [] [0, 1, 3] ha hli2 (by simp) (Or.inl rfl) List.Perm.nil
        (hm ▸ List.Perm.refl _)
        (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> simp [pow3])
        (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)
    | _ :: _ :: _ :: _ :: _ => have := hJ.1; simp at this
  | [a] =>
    subst hIeq
    have ha : a < pow3 n := hI.2.1 a (by simp)
    have hli0 : LinIndep n [] := ⟨fun _ h => (by cases h), fun c hc _ => by simp [pow3] at hc; exact hc⟩
    rcases extendLayered_exists n a ha 3 [] J 0 hJ.1 hli0 (by simp; have := hJ.1; omega) (by simp [pow3])
        hJ.2.1 hJ.2.2.1 (fun _ _ _ h => by omega) with ⟨B_ext, J', hli', hr5', hpermJ, hlayJ, hltJ⟩
    have hJ' : ValidRow3 ([] ++ B_ext).length J' := validRow3_pullback hli' hJ hpermJ hltJ
    have hsJ : isSortedStrict J' := (isSortedStrict_of_isLayeredJ5 J' 0 0 (by simp [pow3]) hlayJ).1
    have hv5 : isValidRow5 J' = true := isValidRow5_of_validRow3_sorted hr5' hJ' hsJ
    have hlenJ' : J'.length = 1 ∨ J'.length = 2 ∨ J'.length = 3 := by
      have h1 : J'.length = J.length := by rw [hpermJ.length_eq, List.length_map]
      have h2 := hJ.1; simp at hle; omega
    have hmI : ([0] : List Nat).map (affMap n a ([] ++ B_ext)) = [a] := by
      simp only [List.map_cons, List.map_nil, affMap, linComb_zero, f3Add_zero_right n a ha]
    exact finish a ([] ++ B_ext) [0] J' ha hli' hr5' (Or.inr (Or.inl rfl)) (hmI ▸ List.Perm.refl _) hpermJ hltJ
      (Or.inr (Or.inl ⟨rfl, hv5, hlenJ', hlayJ⟩))
  | [a, b] =>
    subst hIeq
    rcases validRow3_pair_elim hI with ⟨ha, hb, hab⟩
    let B0 := [f3Sub n b a]
    have hli0 : LinIndep n B0 := linIndep_pair_of_ne ha hb hab
    rcases extendLayered_exists n a ha 3 B0 J 0 hJ.1 hli0 (by simp [B0]; have := hJ.1; omega) (by simp [B0, pow3])
        hJ.2.1 hJ.2.2.1 (fun _ _ _ h => by omega) with ⟨B_ext, J', hli', hr5', hpermJ, hlayJ, hltJ⟩
    have hJ' : ValidRow3 (B0 ++ B_ext).length J' := validRow3_pullback hli' hJ hpermJ hltJ
    have hsJ : isSortedStrict J' := (isSortedStrict_of_isLayeredJ5 J' 1 0 (by simp [pow3]) hlayJ).1
    have hv5 : isValidRow5 J' = true := isValidRow5_of_validRow3_sorted hr5' hJ' hsJ
    have hlenJ' : J'.length = 2 ∨ J'.length = 3 := by
      have h1 : J'.length = J.length := by rw [hpermJ.length_eq, List.length_map]
      have h2 := hJ.1; simp at hle; omega
    have hmI : ([0, 1] : List Nat).map (affMap n a (B0 ++ B_ext)) = [a, b] := by
      rw [List.map_cons, List.map_cons, List.map_nil,
          affMap_append_of_lt (by simp [B0, pow3] : 0 < pow3 B0.length),
          affMap_append_of_lt (by simp [B0, pow3] : 1 < pow3 B0.length)]
      simp only [List.cons.injEq, and_true]
      refine ⟨by simp only [affMap, linComb_zero, f3Add_zero_right n a ha], ?_⟩
      simp only [B0, affMap, linComb, f3Smul, Nat.mod_eq_of_lt (f3Sub_lt n b a),
                 f3Add_zero_right n _ (f3Sub_lt n b a)]
      rw [f3Add_comm, f3Add_sub_cancel n b a hb]
    exact finish a (B0 ++ B_ext) [0, 1] J' ha hli' hr5' (Or.inr (Or.inr (Or.inl ⟨by simp [B0], rfl⟩)))
      (hmI ▸ List.Perm.refl _) hpermJ hltJ (Or.inr (Or.inr (Or.inl ⟨rfl, hv5, hlenJ', hlayJ⟩)))
  | [a, b, c] =>
    subst hIeq
    rcases validRow3_triple_elim hI with ⟨ha, hb, hc, hab, hac, hbc, hth⟩
    let B0 := [f3Sub n b a, f3Sub n c a]
    have hli0 : LinIndep n B0 := linIndep_triple_of_valid ha hb hc hab hac hbc hth
    rcases extendLayered_exists n a ha 3 B0 J 0 hJ.1 hli0 (by simp [B0]; have := hJ.1; omega) (by simp [B0, pow3])
        hJ.2.1 hJ.2.2.1 (fun _ _ _ h => by omega) with ⟨B_ext, J', hli', hr5', hpermJ, hlayJ, hltJ⟩
    have hJ' : ValidRow3 (B0 ++ B_ext).length J' := validRow3_pullback hli' hJ hpermJ hltJ
    have hsJ : isSortedStrict J' := (isSortedStrict_of_isLayeredJ5 J' 2 0 (by simp [pow3]) hlayJ).1
    have hv5 : isValidRow5 J' = true := isValidRow5_of_validRow3_sorted hr5' hJ' hsJ
    have hlenJ' : J'.length = 3 := by
      have h1 : J'.length = J.length := by rw [hpermJ.length_eq, List.length_map]
      have h2 := hJ.1; simp at hle; omega
    have hmI : ([0, 1, 3] : List Nat).map (affMap n a (B0 ++ B_ext)) = [a, b, c] := by
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil,
          affMap_append_of_lt (by simp [B0, pow3] : 0 < pow3 B0.length),
          affMap_append_of_lt (by simp [B0, pow3] : 1 < pow3 B0.length),
          affMap_append_of_lt (by simp [B0, pow3] : 3 < pow3 B0.length)]
      simp only [List.cons.injEq, and_true]
      refine ⟨by simp only [affMap, linComb_zero, f3Add_zero_right n a ha],
              by simp only [B0, affMap, linComb, f3Smul, Nat.mod_eq_of_lt (f3Sub_lt n b a),
                            f3Add_zero_right n _ (f3Sub_lt n b a), f3Add_zero_left n 0 (pow3_pos n)]
                 rw [f3Add_comm, f3Add_sub_cancel n b a hb],
              by simp only [B0, affMap, linComb, f3Smul, Nat.mod_eq_of_lt (f3Sub_lt n c a),
                            f3Add_zero_right n _ (f3Sub_lt n c a), f3Add_zero_left n _ (f3Sub_lt n c a)]
                 rw [f3Add_comm, f3Add_sub_cancel n c a hc]⟩
    exact finish a (B0 ++ B_ext) [0, 1, 3] J' ha hli' hr5' (Or.inr (Or.inr (Or.inr ⟨by simp [B0], rfl⟩)))
      (hmI ▸ List.Perm.refl _) hpermJ hltJ (Or.inr (Or.inr (Or.inr ⟨rfl, hv5, hlenJ', hlayJ⟩)))
  | _ :: _ :: _ :: _ :: _ => have := hI.1; simp at this

/-- **UNIVERSAL KERNEL IDENTITY (ALL `n`, ALL VALID DEGREE-`<= 3` ROWS `I, J`):**
    `K_total n I J = 432 * muCap3 n (unionDedup I J)`. -/
theorem K_total_eq_432_muCap3 {n : Nat} {I J : List Nat} (hI : ValidRow3 n I) (hJ : ValidRow3 n J) :
    K_total n I J = 432 * muCap3 n (unionDedup I J) := by
  by_cases hle : I.length ≤ J.length
  · exact K_total_eq_432_muCap3_le hI hJ hle
  · rw [K_total_symm n I J, unionDedup_symm I J]
    exact K_total_eq_432_muCap3_le hJ hI (by omega)

/-- **HEADLINE LINK 1A — ALL-`n` DEGREE-6 LASSERRE (`L_3^+`) FEASIBLE POINT:**
    `muCap3` exhibits a feasible point of `FeasibleL3PlusF3`; relaxation validity is standard,
    not formalized.
    For **every** dimension `n : Nat`, `muCap3 n` is a valid, strictly nonnegative, line-vanishing,
    `M_3 ⪰ 0` Degree-6 Sum-of-Squares pseudo-distribution on `H_3(F_3^n)` at `D_cap3 = 1,399,680,000`. -/
theorem lasserre3_capset_feasible_all_n (n : Nat) : FeasibleL3PlusF3 n D_cap3 (muCap3 n) where
  pos_D := by decide
  norm_empty := muCap3_empty n
  nonneg_all := muCap3_nonneg n
  vanish_line := by
    intro S hS
    unfold muCap3 classifyCapOrbit classifyCapOrbitFromDedup
    have hS' : HasAffineLine n (S.foldr insertSorted []) = true := by
      rw [HasAffineLine_congr (foldr_insertSorted_mem S)]; exact hS
    simp [hS', muByOrbit]
  symm_union := by
    intro I J; rw [unionDedup_symm]
  psd_M3 := by
    intro rows hrows v
    have hnn := Q_total_nonneg n rows v
    rw [Q_total_eq_kernel] at hnn
    have heq : sumList rows (fun I => sumList rows (fun J => K_total n I J * v I * v J)) =
        432 * quadRows (muCap3 n) rows v := by
      unfold quadRows
      rw [← sumList_mul_left]
      exact sumList_congr (fun I hI => by
        rw [← sumList_mul_left]
        exact sumList_congr (fun J hJ => by
          rw [K_total_eq_432_muCap3 (hrows I hI) (hrows J hJ), Int.mul_assoc (432 : Int), Int.mul_assoc (432 : Int)]))
    rw [heq] at hnn
    omega

private theorem sumRange_const (m : Nat) (c : Int) : sumRange m (fun _ => c) = (m : Int) * c := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

/-- **HEADLINE LINK 1B — ALL-DIMENSION DEGREE-6 CAP-SET LASSERRE LINEAR BARRIER (`L_3^+(H_3(F_3^n)) >= 3^n / 6`):**
    For **every** dimension `n : Nat`, `muCap3 n` satisfies `FeasibleL3PlusF3 n D_cap3 (muCap3 n)` with exact
    singleton sum `6 * ∑_{x < 3^n} muCap3 n [x] = 3^n * D_cap3` (i.e., objective `(1/6) * 3^n`, strictly
    sharpening the `PG(n, 3)` `3^n / 7` barrier by `+16.7%`). -/
theorem lasserre3_capset_barrier_all_n (n : Nat) :
    FeasibleL3PlusF3 n D_cap3 (muCap3 n) ∧
    6 * sumRange (pow3 n) (fun x => muCap3 n [x]) = (pow3 n : Int) * (D_cap3 : Int) := by
  refine ⟨lasserre3_capset_feasible_all_n n, ?_⟩
  have hcongr : sumRange (pow3 n) (fun x => muCap3 n [x]) = sumRange (pow3 n) (fun _ => (233280000 : Int)) :=
    sumRange_congr (fun x _ => muCap3_singleton n x)
  rw [hcongr, sumRange_const, ← Int.mul_assoc, Int.mul_comm 6 (pow3 n : Int), Int.mul_assoc]
  rfl

/-- **HEADLINE LINK 1C — ARITHMETIC CROSSOVER `6 * 2756^n < 3000^n` (ALL `n >= 22`):**
    For every `n >= 22`, `(3^n / 6) > 2.756^n` (sharp crossover at `n = 22`, 1 dimension earlier than `3^n / 7`).
    This theorem is pure arithmetic. Reading it as an exponential integrality gap
    `L_3^+(H_3(F_3^n)) / r_3(F_3^n) >= (1/6) * (3000/2756)^n` is CONDITIONAL on
    Ellenberg–Gijswijt (Annals 185, 2017) Theorem 4, `|A| <= 3 * m_{floor(2n/3)}` (not formalized;
    Corollary 5 gives `o(2.756^n)`), and on the numeric check `3 * m_{floor(2n/3)} <= 2.756^n` for
    `n = 10..499` (not in Lean; fails at `n = 1, 2, 3, 6, 9`). -/
theorem lasserre3_capset_exponential_gap (n : Nat) (hn : 22 ≤ n) :
    6 * (2756 : Nat) ^ n < (3000 : Nat) ^ n := by
  have hshift : ∀ d : Nat, 6 * (2756 : Nat) ^ (22 + d) < (3000 : Nat) ^ (22 + d) := by
    intro d
    induction d with
    | zero => decide
    | succ k ih =>
      have h1 : 6 * (2756 : Nat) ^ (22 + (k + 1)) = (6 * (2756 : Nat) ^ (22 + k)) * 2756 := by
        rw [show 22 + (k + 1) = (22 + k) + 1 by omega, Nat.pow_succ, Nat.mul_assoc]
      have h2 : (3000 : Nat) ^ (22 + (k + 1)) = (3000 : Nat) ^ (22 + k) * 3000 := by
        rw [show 22 + (k + 1) = (22 + k) + 1 by omega, Nat.pow_succ]
      rw [h1, h2]
      have hlt1 : (6 * (2756 : Nat) ^ (22 + k)) * 2756 < (3000 : Nat) ^ (22 + k) * 2756 :=
        Nat.mul_lt_mul_of_pos_right ih (by decide)
      have hpos : 0 < (3000 : Nat) ^ (22 + k) := Nat.pow_pos (by decide)
      have hlt2 : (3000 : Nat) ^ (22 + k) * 2756 < (3000 : Nat) ^ (22 + k) * 3000 :=
        Nat.mul_lt_mul_of_pos_left (by decide) hpos
      exact Nat.lt_trans hlt1 hlt2
  have heq : n = 22 + (n - 22) := by omega
  rw [heq]
  exact hshift (n - 22)

end Lasserre3CapSetBarrier
