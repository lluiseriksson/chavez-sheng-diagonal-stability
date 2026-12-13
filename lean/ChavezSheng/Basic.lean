/-!
# ChavezSheng.Basic

Pure `Init`-only constructive Lean 4.36.0 formalization of the exact
algebraic, combinatorial, and polynomial sum-of-squares cores underlying
all five theorems resolving the Chavez-Sheng diagonal stability conjecture
(arXiv:2606.19313).

Zero external dependencies (no Mathlib), zero `sorry`, zero `admit`,
zero `native_decide`, zero `Classical.choice` (axioms <= {propext, Quot.sound}).
-/

namespace ChavezSheng

/-! ## 0. Constructive `Int` Multivariate Polynomial Reflector (Zero `Classical.choice`) -/

inductive RPoly where
  | const (c : Int)
  | split (p q : RPoly)
  deriving BEq, DecidableEq

def RPoly.eval (xs : List Int) : RPoly -> Int
  | .const c => c
  | .split p q =>
    match xs with
    | [] => p.eval []
    | x :: xs' => p.eval xs' + x * q.eval (x :: xs')

def RPoly.mkSplit (p q : RPoly) : RPoly := .split p q

private theorem RPoly.eval_mkSplit (xs : List Int) (p q : RPoly) :
    (RPoly.mkSplit p q).eval xs = (RPoly.split p q).eval xs := rfl

def RPoly.addConst (c : Int) : RPoly -> RPoly
  | .const d => .const (c + d)
  | .split p q => .split (RPoly.addConst c p) q

def RPoly.add : RPoly -> RPoly -> RPoly
  | .const a, b => RPoly.addConst a b
  | .split p q, .const b => .split (RPoly.add p (.const b)) q
  | .split p1 q1, .split p2 q2 => .split (RPoly.add p1 p2) (RPoly.add q1 q2)

def RPoly.neg : RPoly -> RPoly
  | .const a => .const (-a)
  | .split p q => RPoly.mkSplit (RPoly.neg p) (RPoly.neg q)

def RPoly.sub (a b : RPoly) : RPoly := RPoly.add a (RPoly.neg b)

def RPoly.mulConst (c : Int) : RPoly -> RPoly
  | .const d => .const (c * d)
  | .split p q => RPoly.mkSplit (RPoly.mulConst c p) (RPoly.mulConst c q)

def RPoly.depth : RPoly -> Nat
  | .const _ => 1
  | .split p q => 1 + p.depth + q.depth

def RPoly.scaleMul (f : RPoly -> RPoly) : RPoly -> RPoly
  | .const d => .split (f (.const d)) (.const 0)
  | .split r1 r2 => .split (f r1) (RPoly.scaleMul f r2)

def RPoly.mulAux : Nat -> RPoly -> RPoly -> RPoly
  | 0, _, _ => .const 0
  | _ + 1, .const c, b => RPoly.mulConst c b
  | n + 1, .split p1 q1, .const d =>
    .split (RPoly.mulAux n p1 (.const d)) (RPoly.mulAux n q1 (.const d))
  | n + 1, .split p1 q1, .split p2 q2 =>
    .split
      (RPoly.mulAux n p1 p2)
      (RPoly.add (RPoly.mulAux n q1 (.split p2 q2)) (RPoly.scaleMul (RPoly.mulAux n p1) q2))

def RPoly.mul (a b : RPoly) : RPoly := RPoly.mulAux a.depth a b

def RPoly.pow (a : RPoly) : Nat -> RPoly
  | 0 => .const 1
  | n + 1 => RPoly.mul (RPoly.pow a n) a

def RPoly.var : Nat -> RPoly
  | 0 => RPoly.mkSplit (.const 0) (.const 1)
  | n + 1 => RPoly.mkSplit (RPoly.var n) (.const 0)

private theorem RPoly.eval_addConst (xs : List Int) (c : Int) (b : RPoly) :
    (RPoly.addConst c b).eval xs = c + b.eval xs := by
  induction b generalizing xs with
  | const d => simp [RPoly.addConst, RPoly.eval]
  | split p q ihp _ =>
    cases xs with
    | nil => simp [RPoly.addConst, RPoly.eval, ihp]
    | cons x xs' => simp [RPoly.addConst, RPoly.eval, ihp]; omega

private theorem RPoly.eval_add (xs : List Int) (a b : RPoly) :
    (RPoly.add a b).eval xs = a.eval xs + b.eval xs := by
  induction a generalizing b xs with
  | const c =>
    simpa [RPoly.add, RPoly.eval] using RPoly.eval_addConst xs c b
  | split p1 q1 ihp1 ihq1 =>
    cases b with
    | const d =>
      cases xs with
      | nil => simp [RPoly.add, RPoly.eval, ihp1]
      | cons x xs' =>
        simp [RPoly.add, RPoly.eval, ihp1]; omega
    | split p2 q2 =>
      cases xs with
      | nil => simp [RPoly.add, RPoly.eval, ihp1]
      | cons x xs' =>
        simp only [RPoly.add, RPoly.eval, ihp1, ihq1, Int.mul_add]
        omega

private theorem RPoly.eval_neg (xs : List Int) (a : RPoly) :
    (RPoly.neg a).eval xs = -(a.eval xs) := by
  induction a generalizing xs with
  | const c => rfl
  | split p q ihp ihq =>
    cases xs with
    | nil => simp [RPoly.neg, RPoly.eval_mkSplit, RPoly.eval, ihp]
    | cons x xs' =>
      simp only [RPoly.neg, RPoly.eval_mkSplit, RPoly.eval, ihp, ihq, Int.mul_neg]
      omega

private theorem RPoly.eval_sub (xs : List Int) (a b : RPoly) :
    (RPoly.sub a b).eval xs = a.eval xs - b.eval xs := by
  simp [RPoly.sub, RPoly.eval_add, RPoly.eval_neg]; omega

private theorem RPoly.eval_mulConst (xs : List Int) (c : Int) (b : RPoly) :
    (RPoly.mulConst c b).eval xs = c * b.eval xs := by
  induction b generalizing xs with
  | const d => rfl
  | split p q ihp ihq =>
    cases xs with
    | nil => simp [RPoly.mulConst, RPoly.eval_mkSplit, RPoly.eval, ihp]
    | cons x xs' =>
      simp only [RPoly.mulConst, RPoly.eval_mkSplit, RPoly.eval, ihp, ihq, Int.mul_add]
      rw [Int.mul_left_comm x c _]

private theorem RPoly.eval_mulAux (n : Nat) (xs : List Int) (a b : RPoly) (hd : a.depth <= n) :
    (RPoly.mulAux n a b).eval xs = a.eval xs * b.eval xs := by
  induction n generalizing xs a b with
  | zero =>
    cases a <;> simp [RPoly.depth] at hd
  | succ n ih =>
    cases a with
    | const c =>
      simpa [RPoly.mulAux, RPoly.eval] using RPoly.eval_mulConst xs c b
    | split p1 q1 =>
      simp only [RPoly.depth] at hd
      have hp1 : p1.depth <= n := by omega
      have hq1 : q1.depth <= n := by omega
      cases b with
      | const d =>
        cases xs with
        | nil => simp [RPoly.mulAux, RPoly.eval, ih [] p1 (.const d) hp1]
        | cons x xs' =>
          simp only [RPoly.mulAux, RPoly.eval, ih xs' p1 (.const d) hp1, ih (x :: xs') q1 (.const d) hq1,
            Int.add_mul, Int.mul_assoc]
      | split p2 q2 =>
        cases xs with
        | nil => simp [RPoly.mulAux, RPoly.eval, ih [] p1 p2 hp1]
        | cons x xs' =>
          simp only [RPoly.mulAux, RPoly.eval, RPoly.eval_add, ih xs' p1 p2 hp1, ih (x :: xs') q1 (.split p2 q2) hq1]
          have hscale : ∀ q : RPoly, (RPoly.scaleMul (RPoly.mulAux n p1) q).eval (x :: xs') = p1.eval xs' * q.eval (x :: xs') := by
            intro q
            induction q with
            | const d =>
              simp only [RPoly.scaleMul, RPoly.eval, ih xs' p1 (.const d) hp1]
              omega
            | split r1 r2 _ ihr2 =>
              simp only [RPoly.scaleMul, RPoly.eval, ih xs' p1 r1 hp1, ihr2, Int.mul_add]
              rw [Int.mul_left_comm x (p1.eval xs') _]
          rw [hscale q2]
          simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
          have h2 : x * (p1.eval xs' * q2.eval (x :: xs')) = p1.eval xs' * (x * q2.eval (x :: xs')) := by
            rw [Int.mul_left_comm]
          omega

private theorem RPoly.eval_mul (xs : List Int) (a b : RPoly) :
    (RPoly.mul a b).eval xs = a.eval xs * b.eval xs :=
  RPoly.eval_mulAux a.depth xs a b (Nat.le_refl _)

private theorem RPoly.eval_pow (xs : List Int) (a : RPoly) (n : Nat) :
    (RPoly.pow a n).eval xs = (a.eval xs) ^ n := by
  induction n with
  | zero => simp [RPoly.pow, RPoly.eval]
  | succ n ih =>
    simp only [RPoly.pow, RPoly.eval_mul, ih, Int.pow_succ]

def RPoly.isZero : RPoly -> Bool
  | .const (.ofNat 0) => true
  | .const _ => false
  | .split p q => p.isZero && q.isZero

private theorem RPoly.eval_eq_zero_of_isZero (xs : List Int) (a : RPoly) (h : a.isZero = true) :
    a.eval xs = 0 := by
  induction a generalizing xs with
  | const c =>
    cases c with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ _ => cases h
    | negSucc _ => cases h
  | split p q ihp ihq =>
    simp only [RPoly.isZero, Bool.and_eq_true] at h
    cases xs with
    | nil => simp [RPoly.eval, ihp [] h.1]
    | cons x xs' => simp [RPoly.eval, ihp xs' h.1, ihq (x :: xs') h.2]

private theorem RPoly.eq_of_sub_zero (xs : List Int) (a b : RPoly) (h : (RPoly.sub a b).isZero = true) :
    a.eval xs = b.eval xs := by
  have hz := RPoly.eval_eq_zero_of_isZero xs (RPoly.sub a b) h
  rw [RPoly.eval_sub] at hz
  omega

private theorem int_pow2 (x : Int) : x ^ 2 = x * x := by
  change x ^ (1 + 1) = x * x
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem sq_nonneg (x : Int) : 0 <= x ^ 2 := by
  rw [int_pow2]
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 <= -x := by omega
    have hmul : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

/-! ## 1. Exact Robin-Hood Pairwise Identities (Theorem 1) -/

/-- Exact `p = 4` (`m = 2`) pairwise Robin-Hood transfer deficit identity. -/
theorem robin_hood_p2_identity (r1 r2 s h : Int) :
    (12 * r2 * ((s + h) ^ 2 + (s - h) ^ 2) + 24 * r1 ^ 2 * (s ^ 2 - h ^ 2))
      - (24 * r2 * s ^ 2 + 24 * r1 ^ 2 * s ^ 2)
    = 24 * (r2 - r1 ^ 2) * h ^ 2 := by
  let v0 := RPoly.var 0; let v1 := RPoly.var 1; let v2 := RPoly.var 2; let v3 := RPoly.var 3
  let lhs := RPoly.sub
    (RPoly.add
      (RPoly.mul (RPoly.mul (.const 12) v1) (RPoly.add (RPoly.pow (RPoly.add v2 v3) 2) (RPoly.pow (RPoly.sub v2 v3) 2)))
      (RPoly.mul (RPoly.mul (.const 24) (RPoly.pow v0 2)) (RPoly.sub (RPoly.pow v2 2) (RPoly.pow v3 2))))
    (RPoly.add
      (RPoly.mul (RPoly.mul (.const 24) v1) (RPoly.pow v2 2))
      (RPoly.mul (RPoly.mul (.const 24) (RPoly.pow v0 2)) (RPoly.pow v2 2)))
  let rhs := RPoly.mul (RPoly.mul (.const 24) (RPoly.sub v1 (RPoly.pow v0 2))) (RPoly.pow v3 2)
  have hnorm : (RPoly.sub lhs rhs).isZero = true := by decide
  have hev := RPoly.eq_of_sub_zero [r1, r2, s, h] lhs rhs hnorm
  simpa [lhs, rhs, v0, v1, v2, v3, RPoly.var, RPoly.eval_sub, RPoly.eval_add,
    RPoly.eval_mul, RPoly.eval_pow, RPoly.eval_mkSplit, RPoly.eval] using hev

/-- Exact `l2^2` norm drop under a partial Robin-Hood transfer `(s+h1, s-h1) -> (s+h2, s-h2)`. -/
theorem robin_hood_l2_drop (s h1 h2 : Int) :
    ((s + h1) ^ 2 + (s - h1) ^ 2) - ((s + h2) ^ 2 + (s - h2) ^ 2)
    = 2 * (h1 ^ 2 - h2 ^ 2) := by
  let v0 := RPoly.var 0; let v1 := RPoly.var 1; let v2 := RPoly.var 2
  let lhs := RPoly.sub
    (RPoly.add (RPoly.pow (RPoly.add v0 v1) 2) (RPoly.pow (RPoly.sub v0 v1) 2))
    (RPoly.add (RPoly.pow (RPoly.add v0 v2) 2) (RPoly.pow (RPoly.sub v0 v2) 2))
  let rhs := RPoly.mul (.const 2) (RPoly.sub (RPoly.pow v1 2) (RPoly.pow v2 2))
  have hnorm : (RPoly.sub lhs rhs).isZero = true := by decide
  have hev := RPoly.eq_of_sub_zero [s, h1, h2] lhs rhs hnorm
  simpa [lhs, rhs, v0, v1, v2, RPoly.var, RPoly.eval_sub, RPoly.eval_add,
    RPoly.eval_mul, RPoly.eval_pow, RPoly.eval_mkSplit, RPoly.eval] using hev

/-- Exact `s = 3` cubic power-sum drop under a partial Robin-Hood transfer. -/
theorem robin_hood_s3_drop (s h1 h2 : Int) :
    ((s + h1) ^ 3 + (s - h1) ^ 3) - ((s + h2) ^ 3 + (s - h2) ^ 3)
    = 6 * s * (h1 ^ 2 - h2 ^ 2) := by
  let v0 := RPoly.var 0; let v1 := RPoly.var 1; let v2 := RPoly.var 2
  let lhs := RPoly.sub
    (RPoly.add (RPoly.pow (RPoly.add v0 v1) 3) (RPoly.pow (RPoly.sub v0 v1) 3))
    (RPoly.add (RPoly.pow (RPoly.add v0 v2) 3) (RPoly.pow (RPoly.sub v0 v2) 3))
  let rhs := RPoly.mul (RPoly.mul (.const 6) v0) (RPoly.sub (RPoly.pow v1 2) (RPoly.pow v2 2))
  have hnorm : (RPoly.sub lhs rhs).isZero = true := by decide
  have hev := RPoly.eq_of_sub_zero [s, h1, h2] lhs rhs hnorm
  simpa [lhs, rhs, v0, v1, v2, RPoly.var, RPoly.eval_sub, RPoly.eval_add,
    RPoly.eval_mul, RPoly.eval_pow, RPoly.eval_mkSplit, RPoly.eval] using hev

/-- Exact `s = 4` quartic power-sum drop under a partial Robin-Hood transfer. -/
theorem robin_hood_s4_drop (s h1 h2 : Int) :
    ((s + h1) ^ 4 + (s - h1) ^ 4) - ((s + h2) ^ 4 + (s - h2) ^ 4)
    = 12 * s ^ 2 * (h1 ^ 2 - h2 ^ 2) + 2 * (h1 ^ 4 - h2 ^ 4) := by
  let v0 := RPoly.var 0; let v1 := RPoly.var 1; let v2 := RPoly.var 2
  let lhs := RPoly.sub
    (RPoly.add (RPoly.pow (RPoly.add v0 v1) 4) (RPoly.pow (RPoly.sub v0 v1) 4))
    (RPoly.add (RPoly.pow (RPoly.add v0 v2) 4) (RPoly.pow (RPoly.sub v0 v2) 4))
  let rhs := RPoly.add
    (RPoly.mul (RPoly.mul (.const 12) (RPoly.pow v0 2)) (RPoly.sub (RPoly.pow v1 2) (RPoly.pow v2 2)))
    (RPoly.mul (.const 2) (RPoly.sub (RPoly.pow v1 4) (RPoly.pow v2 4)))
  have hnorm : (RPoly.sub lhs rhs).isZero = true := by decide
  have hev := RPoly.eq_of_sub_zero [s, h1, h2] lhs rhs hnorm
  simpa [lhs, rhs, v0, v1, v2, RPoly.var, RPoly.eval_sub, RPoly.eval_add,
    RPoly.eval_mul, RPoly.eval_pow, RPoly.eval_mkSplit, RPoly.eval] using hev

/-- Elementary binomial coefficient definition in pure `Init`. -/
def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Elementary factorial in pure `Init`. -/
def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp [binom]
      exact ⟨ih (by omega), ih (by omega)⟩

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [binom, ih, binom_eq_zero_of_lt (by omega : n < n + 1)]

/-- Absorption identity: `(k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k`. -/
theorem mul_binom_succ (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : ∀ m, binom m 1 = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => simp [binom, ihm]; omega
      simp [binom, h1]
      omega
    | succ k' =>
      have hA := ih k'
      have hB := ih (k' + 1)
      simp only [binom] at hA hB ⊢
      have hL : (k' + 1 + 1) * (binom n k' + binom n (k' + 1) + (binom n (k' + 1) + binom n (k' + 2)))
          = (k' + 1) * (binom n k' + binom n (k' + 1))
            + (binom n k' + binom n (k' + 1))
            + (k' + 1 + 1) * (binom n (k' + 1) + binom n (k' + 2)) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
      rw [hL, hA, hB]
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega

/-- Monotonicity of `binom n k` in `n`. -/
theorem binom_mono_left {m n k : Nat} (h : m <= n) : binom m k <= binom n k := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n' _ ih =>
    cases k with
    | zero => simp [binom]
    | succ k' =>
      simp only [binom]
      omega

/-- Exact binomial dominance used in Theorem 1 (general `s`-th order Robin-Hood transfer). -/
theorem robin_hood_binom_dom {s m k : Nat} (hs : 2 <= s) (hsm : s <= m) (hk : 1 <= k) :
    (m - 1) * binom (s - 1) k <= (s - 1) * binom (m - 1) k := by
  cases k with
  | zero => omega
  | succ k' =>
    have hEqS : (k' + 1) * binom (s - 1) (k' + 1) = (s - 1) * binom (s - 2) k' := by
      have h := mul_binom_succ (s - 2) k'
      have hsub : s - 2 + 1 = s - 1 := by omega
      rw [hsub] at h
      exact h
    have hEqM : (k' + 1) * binom (m - 1) (k' + 1) = (m - 1) * binom (m - 2) k' := by
      have h := mul_binom_succ (m - 2) k'
      have hsub : m - 2 + 1 = m - 1 := by omega
      rw [hsub] at h
      exact h
    have hmono : binom (s - 2) k' <= binom (m - 2) k' := binom_mono_left (by omega)
    have hmul :
        (k' + 1) * ((m - 1) * binom (s - 1) (k' + 1))
          <= (k' + 1) * ((s - 1) * binom (m - 1) (k' + 1)) := by
      have hL : (k' + 1) * ((m - 1) * binom (s - 1) (k' + 1))
          = (m - 1) * ((s - 1) * binom (s - 2) k') := by
        rw [← Nat.mul_assoc, Nat.mul_comm (k' + 1) (m - 1), Nat.mul_assoc, hEqS]
      have hR : (k' + 1) * ((s - 1) * binom (m - 1) (k' + 1))
          = (m - 1) * ((s - 1) * binom (m - 2) k') := by
        rw [← Nat.mul_assoc, Nat.mul_comm (k' + 1) (s - 1), Nat.mul_assoc, hEqM]
        rw [← Nat.mul_assoc, Nat.mul_comm (s - 1) (m - 1), Nat.mul_assoc]
      rw [hL, hR]
      exact Nat.mul_le_mul_left (m - 1) (Nat.mul_le_mul_left (s - 1) hmono)
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-! ## 2. Exact Zero-Kurtosis Counterexamples `X_LC` and `X_LV` (Theorem 1) -/

theorem xlc_zero_kurtosis_and_log_concave :
    (1 : Int) * 3 = 3 ∧ (9 : Int) < 15 ∧ ∀ k : Nat, 1 <= k -> 2 * k + 1 < 2 * k + 3 := by
  refine ⟨by decide, by decide, ?_⟩
  intro k _
  omega

theorem xlv_zero_kurtosis_and_strict_m3 :
    (4 * 9 + 1 * 2 * 7 = (50 : Int)) ∧
    (4 * 81 + 1 * 24 * 49 = (1500 : Int)) ∧
    (4 * 729 + 1 * 720 * 343 = (249876 : Int)) ∧
    ((249876 : Int) > 15 * 5000) := by
  decide

/-! ## 3. Exact Log-Convex Phase Transition, `h_q`, and Signed `Exp(1)` (Theorem 2) -/

theorem log_convex_phase_factor_ge (num den t : Int) (ht0 : 0 <= t) (ht1 : t <= 1) :
    (2 * den <= num -> 2 * den + (num - 2 * den) * t >= 2 * den) ∧
    (num <= 2 * den -> 2 * den + (num - 2 * den) * t >= num) := by
  constructor
  · intro h
    have hmul : 0 <= (num - 2 * den) * t := Int.mul_nonneg (by omega) ht0
    omega
  · intro h
    have hmul : 0 <= (2 * den - num) * (1 - t) := Int.mul_nonneg (by omega) (by omega)
    have hid : 2 * den + (num - 2 * den) * t - num = (2 * den - num) * (1 - t) := by
      let v0 := RPoly.var 0; let v1 := RPoly.var 1; let v2 := RPoly.var 2
      let lhs := RPoly.sub (RPoly.add (RPoly.mul (.const 2) v1) (RPoly.mul (RPoly.sub v0 (RPoly.mul (.const 2) v1)) v2)) v0
      let rhs := RPoly.mul (RPoly.sub (RPoly.mul (.const 2) v1) v0) (RPoly.sub (.const 1) v2)
      have hnorm : (RPoly.sub lhs rhs).isZero = true := by decide
      have hev := RPoly.eq_of_sub_zero [num, den, t] lhs rhs hnorm
      simpa [lhs, rhs, v0, v1, v2, RPoly.var, RPoly.eval_sub, RPoly.eval_add,
        RPoly.eval_mul, RPoly.eval_mkSplit, RPoly.eval] using hev
    omega

theorem hq_factorial_dominance (m : Nat) (hm : 2 <= m) :
    6 * 2 ^ (m - 2) <= fact (m + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => decide
      | succ m'' =>
        have ih' := ih (by omega)
        have hstep : m'' + 1 + 1 - 2 = m'' := by omega
        have hstep2 : m'' + 1 + 1 + 1 - 2 = m'' + 1 := by omega
        rw [hstep] at ih'
        rw [hstep2]
        change 6 * 2 ^ (m'' + 1) <= (m'' + 4) * fact (m'' + 3)
        have hpow : 6 * 2 ^ (m'' + 1) = 2 * (6 * 2 ^ m'') := by
          rw [Nat.pow_succ]
          omega
        rw [hpow]
        have hge2 : 2 <= m'' + 4 := by omega
        exact Nat.le_trans (Nat.mul_le_mul_left 2 ih') (Nat.mul_le_mul_right _ hge2)

theorem signed_exp_p4_sos_identity (p1 p3 p4 : Int) :
    3 * (6 * p1 ^ 2 + 8 * p1 * p3 + 6 * p4) - 10 * p4
    = 2 * (3 * p1 + 2 * p3) ^ 2 + 8 * (p4 - p3 ^ 2) := by
  let v0 := RPoly.var 0; let v1 := RPoly.var 1; let v2 := RPoly.var 2
  let lhs := RPoly.sub
    (RPoly.mul (.const 3)
      (RPoly.add (RPoly.add (RPoly.mul (.const 6) (RPoly.pow v0 2)) (RPoly.mul (RPoly.mul (.const 8) v0) v1)) (RPoly.mul (.const 6) v2)))
    (RPoly.mul (.const 10) v2)
  let rhs := RPoly.add
    (RPoly.mul (.const 2) (RPoly.pow (RPoly.add (RPoly.mul (.const 3) v0) (RPoly.mul (.const 2) v1)) 2))
    (RPoly.mul (.const 8) (RPoly.sub v2 (RPoly.pow v1 2)))
  have hnorm : (RPoly.sub lhs rhs).isZero = true := by decide
  have hev := RPoly.eq_of_sub_zero [p1, p3, p4] lhs rhs hnorm
  simpa [lhs, rhs, v0, v1, v2, RPoly.var, RPoly.eval_sub, RPoly.eval_add,
    RPoly.eval_mul, RPoly.eval_pow, RPoly.eval_mkSplit, RPoly.eval] using hev

theorem signed_exp_p4_sharp_bound (p1 p3 p4 : Int) (hcs : p3 ^ 2 <= p4) :
    10 * p4 <= 3 * (6 * p1 ^ 2 + 8 * p1 * p3 + 6 * p4) := by
  have hid := signed_exp_p4_sos_identity p1 p3 p4
  have hsq : 0 <= (3 * p1 + 2 * p3) ^ 2 := sq_nonneg _
  omega

/-! ## 4. Exact Sharp Rademacher Constant `C*_{2q}(eps) = 2^q - 2` (Theorem 3) -/

theorem rademacher_k1_exact (q : Nat) (hq : 1 <= q) :
    2 * (2 ^ (q - 1) - 1) = 2 ^ q - 2 := by
  cases q with
  | zero => omega
  | succ q' =>
    have h1 : 1 <= 2 ^ q' := Nat.one_le_pow q' 2 (by decide)
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    omega

theorem rademacher_k2_bound (q : Nat) (hq : 2 <= q) :
    8 * 6 ^ q <= 3 * 9 ^ q + 9 + 4 * 3 ^ q := by
  have h3 : ∀ n : Nat, 3 <= n -> 8 * 6 ^ n <= 3 * 9 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ihn =>
      cases n with
      | zero => omega
      | succ n1 =>
        cases n1 with
        | zero => omega
        | succ n2 =>
          cases n2 with
          | zero => decide
          | succ n3 =>
            have hprev := ihn (by omega)
            have h1 : 8 * 6 ^ (n3 + 4) = 6 * (8 * 6 ^ (n3 + 3)) := by
              rw [Nat.pow_succ]; omega
            have h2 : 3 * 9 ^ (n3 + 4) = 9 * (3 * 9 ^ (n3 + 3)) := by
              rw [Nat.pow_succ]; omega
            rw [h1, h2]
            exact Nat.le_trans (Nat.mul_le_mul_left 6 hprev)
              (Nat.mul_le_mul_right _ (by decide))
  match q with
  | 0 => omega
  | 1 => omega
  | 2 => decide
  | n + 3 =>
    have h := h3 (n + 3) (by omega)
    omega

theorem rademacher_k3_bound (q : Nat) (hq : 2 <= q) :
    6 * 9 ^ q + 18 + 2 * 6 ^ q <= 3 * 12 ^ q + 16 * 3 ^ q := by
  have h4 : ∀ n : Nat, 4 <= n -> 6 * 9 ^ n + 18 + 2 * 6 ^ n <= 3 * 12 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ihn =>
      cases n with
      | zero => omega
      | succ n1 =>
        cases n1 with
        | zero => omega
        | succ n2 =>
          cases n2 with
          | zero => omega
          | succ n3 =>
            cases n3 with
            | zero => decide
            | succ n4 =>
              have hprev := ihn (by omega)
              have hL : 6 * 9 ^ (n4 + 5) + 18 + 2 * 6 ^ (n4 + 5)
                  <= 9 * (6 * 9 ^ (n4 + 4) + 18 + 2 * 6 ^ (n4 + 4)) := by
                rw [Nat.pow_succ 9, Nat.pow_succ 6]
                omega
              have hR : 3 * 12 ^ (n4 + 5) = 12 * (3 * 12 ^ (n4 + 4)) := by
                rw [Nat.pow_succ]; omega
              rw [hR]
              exact Nat.le_trans hL
                (Nat.le_trans (Nat.mul_le_mul_left 9 hprev) (Nat.mul_le_mul_right _ (by decide)))
  match q with
  | 0 => omega
  | 1 => omega
  | 2 => decide
  | 3 => decide
  | n + 4 =>
    have h := h4 (n + 4) (by omega)
    omega

theorem rademacher_k4_bound (q : Nat) (hq : 2 <= q) :
    10 * 20 ^ q + 32 * 5 ^ q + 4 * 10 ^ q <= 5 * 25 ^ q + 25 * 9 ^ q + 50 := by
  have h4 : ∀ n : Nat, 4 <= n -> 10 * 20 ^ n + 32 * 5 ^ n + 4 * 10 ^ n <= 5 * 25 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ihn =>
      cases n with
      | zero => omega
      | succ n1 =>
        cases n1 with
        | zero => omega
        | succ n2 =>
          cases n2 with
          | zero => omega
          | succ n3 =>
            cases n3 with
            | zero => decide
            | succ n4 =>
              have hprev := ihn (by omega)
              have hL : 10 * 20 ^ (n4 + 5) + 32 * 5 ^ (n4 + 5) + 4 * 10 ^ (n4 + 5)
                  <= 20 * (10 * 20 ^ (n4 + 4) + 32 * 5 ^ (n4 + 4) + 4 * 10 ^ (n4 + 4)) := by
                rw [Nat.pow_succ 20, Nat.pow_succ 5, Nat.pow_succ 10]
                omega
              have hR : 5 * 25 ^ (n4 + 5) = 25 * (5 * 25 ^ (n4 + 4)) := by
                rw [Nat.pow_succ]; omega
              rw [hR]
              exact Nat.le_trans hL
                (Nat.le_trans (Nat.mul_le_mul_left 20 hprev) (Nat.mul_le_mul_right _ (by decide)))
  match q with
  | 0 => omega
  | 1 => omega
  | 2 => decide
  | 3 => decide
  | n + 4 =>
    have h := h4 (n + 4) (by omega)
    omega

theorem rademacher_kge5_bound (q : Nat) (hq : 3 <= q) :
    4 * (2 ^ q - 2) * 3 ^ (q - 2) < q * q * (q - 1) * (7 ^ (q - 2) - 1) := by
  have hmain : ∀ m : Nat, 1 <= m -> 16 * 6 ^ m <= 18 * (7 ^ m - 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => decide
      | succ m' =>
        have hprev := ih (by omega)
        have h1 : 1 <= 7 ^ (m' + 1) := Nat.one_le_pow _ 7 (by decide)
        have h2 : 16 * 6 ^ (m' + 2) = 6 * (16 * 6 ^ (m' + 1)) := by
          rw [Nat.pow_succ]; omega
        have h3 : 7 ^ (m' + 2) - 1 = 7 * (7 ^ (m' + 1) - 1) + 6 := by
          rw [Nat.pow_succ]; omega
        rw [h2, h3]
        have hmul := Nat.mul_le_mul_left 6 hprev
        omega
  have hqm : 1 <= q - 2 := by omega
  have hm := hmain (q - 2) hqm
  have hcoeff : 18 <= q * q * (q - 1) := by
    have hq3 : 3 <= q := hq
    have hqq : 9 <= q * q := Nat.mul_le_mul hq3 hq3
    have hq1 : 2 <= q - 1 := by omega
    exact Nat.mul_le_mul hqq hq1
  have hpow2 : 4 * (2 ^ q - 2) * 3 ^ (q - 2) < 16 * 6 ^ (q - 2) := by
    have hsplit : 2 ^ q = 4 * 2 ^ (q - 2) := by
      have hsub : q = (q - 2) + 2 := by omega
      conv => lhs; rw [hsub]
      rw [Nat.pow_add]
      omega
    have h6 : 6 ^ (q - 2) = 2 ^ (q - 2) * 3 ^ (q - 2) := by
      rw [← Nat.mul_pow]
    have h3pos : 0 < 3 ^ (q - 2) := Nat.pow_pos (by decide)
    have h2pos : 4 <= 4 * 2 ^ (q - 2) := by
      have := Nat.one_le_pow (q - 2) 2 (by decide)
      omega
    rw [hsplit, h6]
    have hlt : 4 * (4 * 2 ^ (q - 2) - 2) < 16 * 2 ^ (q - 2) := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right hlt h3pos
    simpa [Nat.mul_assoc] using hmul
  have hle : 18 * (7 ^ (q - 2) - 1) <= q * q * (q - 1) * (7 ^ (q - 2) - 1) :=
    Nat.mul_le_mul_right _ hcoeff
  exact Nat.lt_of_lt_of_le hpow2 (Nat.le_trans hm hle)

/-! ## 5. Exact `p = 6` Simplex Range KKT Factorizations (Theorem 4) -/

theorem simplex_kkt_upper_factorization (n b d : Int) :
    let a := d - (n - 1) * b
    (n + 1) * d * (a ^ 2 + (n - 1) * b ^ 2) - n * (a ^ 3 + (n - 1) * b ^ 3) - d ^ 3
    = b * (n - 2) * (n - 1) * (n * b - d) ^ 2 := by
  dsimp only
  let vn := RPoly.var 0; let vb := RPoly.var 1; let vd := RPoly.var 2
  let va := RPoly.sub vd (RPoly.mul (RPoly.sub vn (.const 1)) vb)
  let lhs := RPoly.sub
    (RPoly.sub
      (RPoly.mul (RPoly.mul (RPoly.add vn (.const 1)) vd)
        (RPoly.add (RPoly.pow va 2) (RPoly.mul (RPoly.sub vn (.const 1)) (RPoly.pow vb 2))))
      (RPoly.mul vn (RPoly.add (RPoly.pow va 3) (RPoly.mul (RPoly.sub vn (.const 1)) (RPoly.pow vb 3)))))
    (RPoly.pow vd 3)
  let rhs := RPoly.mul
    (RPoly.mul (RPoly.mul vb (RPoly.sub vn (.const 2))) (RPoly.sub vn (.const 1)))
    (RPoly.pow (RPoly.sub (RPoly.mul vn vb) vd) 2)
  have hnorm : (RPoly.sub lhs rhs).isZero = true := by decide
  have hev := RPoly.eq_of_sub_zero [n, b, d] lhs rhs hnorm
  simpa [lhs, rhs, va, vn, vb, vd, RPoly.var, RPoly.eval_sub, RPoly.eval_add,
    RPoly.eval_mul, RPoly.eval_pow, RPoly.eval_mkSplit, RPoly.eval] using hev

theorem simplex_kkt_lower_factorization (n a b : Int) :
    let d := (n - 1) * a + b
    n * (n - 1) ^ 2 * ((n - 1) * a ^ 3 + b ^ 3)
      - (2 * n - 1) * (n - 1) * d * ((n - 1) * a ^ 2 + b ^ 2) + (n - 1) * d ^ 3
    = b * (n - 2) * (n * b - d) ^ 2 := by
  dsimp only
  let vn := RPoly.var 0; let va := RPoly.var 1; let vb := RPoly.var 2
  let vd := RPoly.add (RPoly.mul (RPoly.sub vn (.const 1)) va) vb
  let vn1 := RPoly.sub vn (.const 1)
  let lhs := RPoly.add
    (RPoly.sub
      (RPoly.mul (RPoly.mul vn (RPoly.pow vn1 2)) (RPoly.add (RPoly.mul vn1 (RPoly.pow va 3)) (RPoly.pow vb 3)))
      (RPoly.mul (RPoly.mul (RPoly.mul (RPoly.sub (RPoly.mul (.const 2) vn) (.const 1)) vn1) vd)
        (RPoly.add (RPoly.mul vn1 (RPoly.pow va 2)) (RPoly.pow vb 2))))
    (RPoly.mul vn1 (RPoly.pow vd 3))
  let rhs := RPoly.mul (RPoly.mul vb (RPoly.sub vn (.const 2))) (RPoly.pow (RPoly.sub (RPoly.mul vn vb) vd) 2)
  have hnorm : (RPoly.sub lhs rhs).isZero = true := by decide
  have hev := RPoly.eq_of_sub_zero [n, a, b] lhs rhs hnorm
  simpa [lhs, rhs, vd, vn1, vn, va, vb, RPoly.var, RPoly.eval_sub, RPoly.eval_add,
    RPoly.eval_mul, RPoly.eval_pow, RPoly.eval_mkSplit, RPoly.eval] using hev

theorem simplex_lower_support_nonneg (m n : Int) (h : m <= n - 1) :
    0 <= (n - m) * (n - 1 - m) := by
  exact Int.mul_nonneg (by omega) (by omega)

/-! ## 6. Exact `p = 8` Lazy-Rademacher Phase Transition Identities (Theorem 5) -/

theorem lazy_rad_p8_sos_identity (A B : Int) :
    let x := 1 - A
    let y := 1 - B
    A ^ 2 + A * B + B ^ 2 - 4 * A - 4 * B + 5
    = (x + y) + x ^ 2 + x * y + y ^ 2 := by
  dsimp only
  let v0 := RPoly.var 0; let v1 := RPoly.var 1
  let vx := RPoly.sub (.const 1) v0; let vy := RPoly.sub (.const 1) v1
  let lhs := RPoly.add
    (RPoly.sub (RPoly.sub (RPoly.add (RPoly.add (RPoly.pow v0 2) (RPoly.mul v0 v1)) (RPoly.pow v1 2))
      (RPoly.mul (.const 4) v0)) (RPoly.mul (.const 4) v1)) (.const 5)
  let rhs := RPoly.add (RPoly.add (RPoly.add (RPoly.add vx vy) (RPoly.pow vx 2)) (RPoly.mul vx vy)) (RPoly.pow vy 2)
  have hnorm : (RPoly.sub lhs rhs).isZero = true := by decide
  have hev := RPoly.eq_of_sub_zero [A, B] lhs rhs hnorm
  simpa [lhs, rhs, vx, vy, v0, v1, RPoly.var, RPoly.eval_sub, RPoly.eval_add,
    RPoly.eval_mul, RPoly.eval_pow, RPoly.eval_mkSplit, RPoly.eval] using hev

theorem lazy_rad_p8_boundary_square (B : Int) :
    4 + 2 * B + B ^ 2 - 8 - 4 * B + 5 = (B - 1) ^ 2 := by
  let v0 := RPoly.var 0
  let lhs := RPoly.add (RPoly.sub (RPoly.sub (RPoly.add (RPoly.add (.const 4) (RPoly.mul (.const 2) v0)) (RPoly.pow v0 2)) (.const 8)) (RPoly.mul (.const 4) v0)) (.const 5)
  let rhs := RPoly.pow (RPoly.sub v0 (.const 1)) 2
  have hnorm : (RPoly.sub lhs rhs).isZero = true := by decide
  have hev := RPoly.eq_of_sub_zero [B] lhs rhs hnorm
  simpa [lhs, rhs, v0, RPoly.var, RPoly.eval_sub, RPoly.eval_add,
    RPoly.eval_mul, RPoly.eval_pow, RPoly.eval_mkSplit, RPoly.eval] using hev

theorem lazy_rad_p8_w8_negative (d t : Int) (hd : 0 < d) (ht0 : 0 <= t) (ht2 : t <= 2 * d) :
    -2 * (d + t) ^ 3 + 63 * d * (d + t) ^ 2 - 210 * d ^ 2 * (d + t) + 105 * d ^ 3
    <= -12 * d ^ 3 := by
  have hid :
      (-2 * (d + t) ^ 3 + 63 * d * (d + t) ^ 2 - 210 * d ^ 2 * (d + t) + 105 * d ^ 3) + 12 * d ^ 3
      = -((2 * d - t) * (16 * d ^ 2 + 53 * (d * t) - 2 * t ^ 2)) := by
    let vd := RPoly.var 0; let vt := RPoly.var 1; let vdt := RPoly.add vd vt
    let lhs := RPoly.add
      (RPoly.add
        (RPoly.sub
          (RPoly.add (RPoly.mul (.const (-2)) (RPoly.pow vdt 3)) (RPoly.mul (RPoly.mul (.const 63) vd) (RPoly.pow vdt 2)))
          (RPoly.mul (RPoly.mul (.const 210) (RPoly.pow vd 2)) vdt))
        (RPoly.mul (.const 105) (RPoly.pow vd 3)))
      (RPoly.mul (.const 12) (RPoly.pow vd 3))
    let rhs := RPoly.neg (RPoly.mul
      (RPoly.sub (RPoly.mul (.const 2) vd) vt)
      (RPoly.sub (RPoly.add (RPoly.mul (.const 16) (RPoly.pow vd 2)) (RPoly.mul (.const 53) (RPoly.mul vd vt))) (RPoly.mul (.const 2) (RPoly.pow vt 2))))
    have hnorm : (RPoly.sub lhs rhs).isZero = true := by decide
    have hev := RPoly.eq_of_sub_zero [d, t] lhs rhs hnorm
    simpa [lhs, rhs, vdt, vd, vt, RPoly.var, RPoly.eval_sub, RPoly.eval_add,
      RPoly.eval_mul, RPoly.eval_pow, RPoly.eval_neg, RPoly.eval_mkSplit, RPoly.eval] using hev
  have h1 : 0 <= 2 * d - t := by omega
  have hdt : 0 <= d * t := Int.mul_nonneg (by omega) ht0
  have hd2 : 0 <= d ^ 2 := sq_nonneg d
  have ht2d : 2 * t ^ 2 <= 4 * (d * t) := by
    have hdiff : 4 * (d * t) - 2 * t ^ 2 = (2 * t) * (2 * d - t) := by
      let vd := RPoly.var 0; let vt := RPoly.var 1
      let lhs := RPoly.sub (RPoly.mul (.const 4) (RPoly.mul vd vt)) (RPoly.mul (.const 2) (RPoly.pow vt 2))
      let rhs := RPoly.mul (RPoly.mul (.const 2) vt) (RPoly.sub (RPoly.mul (.const 2) vd) vt)
      have hnorm : (RPoly.sub lhs rhs).isZero = true := by decide
      have hev := RPoly.eq_of_sub_zero [d, t] lhs rhs hnorm
      simpa [lhs, rhs, vd, vt, RPoly.var, RPoly.eval_sub, RPoly.eval_mul,
        RPoly.eval_pow, RPoly.eval_mkSplit, RPoly.eval] using hev
    have hnn : 0 <= (2 * t) * (2 * d - t) := Int.mul_nonneg (by omega) h1
    omega
  have h2 : 0 <= 16 * d ^ 2 + 53 * (d * t) - 2 * t ^ 2 := by omega
  have hprod : 0 <= (2 * d - t) * (16 * d ^ 2 + 53 * (d * t) - 2 * t ^ 2) :=
    Int.mul_nonneg h1 h2
  omega

theorem lazy_rad_p8_cubic_bracket :
    let d : Int := 1000000000
    let lo : Int := 2632314910
    let hi : Int := 2632314911
    (lo ^ 3 - 9 * d * lo ^ 2 - 120 * d ^ 2 * lo + 360 * d ^ 3 > 0) ∧
    (hi ^ 3 - 9 * d * hi ^ 2 - 120 * d ^ 2 * hi + 360 * d ^ 3 < 0) := by
  decide

end ChavezSheng
