import Init

/-! # Integer enclosures for cosine and the exponential

P is the scale for pointwise enclosures, B for the weights, Q for coordinates.
Positive and negative Taylor terms share a common denominator. -/

namespace Halfspace.G.Cert

def P : Nat := 1000000000000
def B : Nat := 1000000000
def Q : Nat := 1000000
def piLo : Nat := 3141592653589
def piHi : Nat := 3141592653590
def allowance : Nat := 25000

def up (a b : Nat) := a / b + 1

def plus12 (a b : Nat) : Nat :=
  479001600 * b^12 +
  19958400 * a^4 * b^8 +
  11880 * a^8 * b^4 +
  a^12

def minus12 (a b : Nat) : Nat :=
  239500800 * a^2 * b^10 +
  665280 * a^6 * b^6 +
  132 * a^10 * b^2

def den12 (b : Nat) : Nat := 479001600 * b^12

def plus18 (a b : Nat) : Nat :=
  3201186852864000 * a^2 * b^16 +
  8892185702400 * a^6 * b^12 +
  1764322560 * a^10 * b^8 +
  73440 * a^14 * b^4 +
  a^18

def minus18 (a b : Nat) : Nat :=
  266765571072000 * a^4 * b^14 +
  158789030400 * a^8 * b^10 +
  13366080 * a^12 * b^6 +
  306 * a^16 * b^2

def den18 (b : Nat) : Nat := 6402373705728000 * b^18

def cosHi (x y : Nat) : Nat :=
  let a := piLo * x
  let b := P * y
  up (P * (plus12 a b - minus12 a b)) (den12 b)

def lossHi (period x : Nat) : Nat :=
  let a := piLo * x
  let b := P * period
  up (P * (plus18 a b - minus18 a b)) (den18 b) + 1

def foldPhase (period x : Nat) : Nat :=
  let r := x % (2 * period)
  if r ≤ period then r else 2 * period - r

abbrev Row := List (Nat × Nat)

def accum (f : Nat → Nat) : Row → Nat
  | [] => 0
  | (j,w) :: xs => w * f j + accum f xs

def endpoint (mesh : Nat) (row : Row) (i : Nat) : Bool :=
  let period := 5*mesh
  let val := accum (fun j => lossHi period (foldPhase period (j*i))) row
  let curv := accum (fun j => j*j) row * piHi^2
  decide (mesh * (val + up curv (8*period^2*P)) ≤ i*B*P + mesh*allowance*P)

def segment (mesh : Nat) (row : Row) (i : Nat) : Nat → Bool
  | 0 => true
  | m+1 => endpoint mesh row (i+m) && segment mesh row i m

def squareUp : Nat → Nat → Nat
  | 0, x => x
  | m+1, x => up ((squareUp m x)^2) P

def gaussian (a b : Nat) : Nat :=
  let u := 2097152 * P^2 * b
  squareUp 20 (up (P*u) (u + piLo^2*a))

end Halfspace.G.Cert

namespace Halfspace.G.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def MeshOK (row : Row) : Prop :=
  ∃ mesh : Nat, 0 < mesh ∧
  2 * accum (fun _ => 1) row ≤ 5 * B ∧
  ∀ i, i ≤ 5*mesh → endpoint mesh row i = true

theorem segment_ok {row : Row} {mesh i m j : Nat} (h : segment mesh row i m = true)
    (hl : i ≤ j) (hh : j < i+m) : endpoint mesh row j = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [segment,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show j ≤ i+m by omega) with he | he
    · exact he.symm ▸ h.1
    · exact ih h.2 he

end Halfspace.G.Cert
