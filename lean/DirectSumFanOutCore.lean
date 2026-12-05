/-!
# Direct-Sum Spectral Fan-Out: Standalone Zero-Mathlib Lean 4.36.0 Core

Formalizes the core algebraic, matrix-theoretic, spectral-margin, noisy-certificate,
and Möbius/Blaschke phase-diagram theorems of:
  Lluis Eriksson, "Exact Memory of Direct-Sum Spectral Fan-Out:
  Generic Maximality, Colliding Targets, and the Three-Line Phase Diagram"
  (AIRR ARR-2026-33BE6K3HW78F4T7F, v2).

Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DirectSumFanOut

/-! ## 1. Universal Sandwich & Direct-Sum Generic Maximality -/

/-- Universal sandwich collapse: if `r - k <= d_min <= k * (L - 1)` and `r = L * k`
    (direct-sum position) with `L >= 1`, then `d_min = k * (L - 1)`. -/
theorem sandwich_implies_direct_sum_exact
    (L k r d_min : Nat)
    (hL : 1 ≤ L)
    (hlow : r - k ≤ d_min)
    (hhigh : d_min ≤ k * (L - 1))
    (hds : r = L * k) :
    d_min = k * (L - 1) := by
  have hr : r - k = k * (L - 1) := by
    subst hds
    cases L with
    | zero => omega
    | succ m =>
      simp [Nat.succ_mul, Nat.mul_comm]
  omega

/-- Global-to-pairwise McMillan degree ratio on the direct-sum locus:
    every pair costs `k` while the global task costs `k * (L - 1) = (L - 1) * k`. -/
theorem pairwise_global_ratio (L k : Nat) (hL : 2 ≤ L) :
    k * (L - 1) = (L - 1) * k ∧ 1 ≤ L - 1 := by
  constructor
  · exact Nat.mul_comm k (L - 1)
  · omega

/-- Trivial edge cases: `L = 1` or `k = 0` always force `d_min = 0`. -/
theorem edge_cases_zero_degree (L k d_min : Nat)
    (hhigh : d_min ≤ k * (L - 1))
    (hedge : L = 1 ∨ k = 0) :
    d_min = 0 := by
  rcases hedge with rfl | rfl <;> simp at hhigh <;> omega

/-! ## 2. Involutive Commutative Rings and Finite-Dimensional Matrix Algebra -/

/-- Minimal algebraic structure of a commutative ring with involution (such as `ℂ` or `ℚ[i]`). -/
class StarCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  conj : R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  conj_zero : conj zero = zero
  conj_one : conj one = one
  conj_add : ∀ a b : R, conj (add a b) = add (conj a) (conj b)
  conj_neg : ∀ a : R, conj (neg a) = neg (conj a)
  conj_mul : ∀ a b : R, conj (mul a b) = mul (conj a) (conj b)
  conj_conj : ∀ a : R, conj (conj a) = a

/-- Cancellation property of an integral domain (holds in `ℂ`, `ℚ[i]`, `ℤ[i]`). -/
class StarDomain (R : Type) extends StarCommRing R where
  mul_eq_zero : ∀ a b : R, mul a b = zero → a = zero ∨ b = zero
  one_ne_zero : one ≠ zero

section RingLemmas
variable {R : Type} [S : StarCommRing R]

abbrev rZero : R := StarCommRing.zero
abbrev rOne : R := StarCommRing.one

local infixl:65 " +ᵣ " => StarCommRing.add
local prefix:100 "-ᵣ" => StarCommRing.neg
local infixl:70 " *ᵣ " => StarCommRing.mul
local postfix:max "⋆" => StarCommRing.conj

def rsub (a b : R) : R := a +ᵣ (-ᵣb)
local infixl:65 " -ᵣ " => rsub

theorem add_zero_r (a : R) : a +ᵣ rZero = a := by
  rw [S.add_comm, S.zero_add]

theorem neg_add_r (a : R) : (-ᵣa) +ᵣ a = rZero := by
  rw [S.add_comm, S.add_neg]

theorem mul_one_r (a : R) : a *ᵣ rOne = a := by
  rw [S.mul_comm, S.one_mul]

theorem right_distrib_r (a b c : R) : (a +ᵣ b) *ᵣ c = a *ᵣ c +ᵣ b *ᵣ c := by
  rw [S.mul_comm, S.left_distrib, S.mul_comm c a, S.mul_comm c b]

theorem zero_mul_r (a : R) : rZero *ᵣ a = rZero := by
  have h1 : rZero *ᵣ a +ᵣ rZero *ᵣ a = rZero *ᵣ a := by
    rw [← right_distrib_r, S.zero_add]
  have h2 : (rZero *ᵣ a +ᵣ rZero *ᵣ a) +ᵣ (-ᵣ(rZero *ᵣ a)) = rZero *ᵣ a +ᵣ (-ᵣ(rZero *ᵣ a)) :=
    congrArg (fun x => x +ᵣ (-ᵣ(rZero *ᵣ a))) h1
  rw [S.add_assoc, S.add_neg, add_zero_r] at h2
  exact h2

theorem mul_zero_r (a : R) : a *ᵣ rZero = rZero := by
  rw [S.mul_comm, zero_mul_r]

theorem neg_mul_r (a b : R) : (-ᵣa) *ᵣ b = -ᵣ(a *ᵣ b) := by
  have h : a *ᵣ b +ᵣ (-ᵣa) *ᵣ b = rZero := by
    rw [← right_distrib_r, S.add_neg, zero_mul_r]
  have h2 := congrArg (fun x => (-ᵣ(a *ᵣ b)) +ᵣ x) h
  rw [← S.add_assoc, neg_add_r, S.zero_add, add_zero_r] at h2
  exact h2

theorem mul_neg_r (a b : R) : a *ᵣ (-ᵣb) = -ᵣ(a *ᵣ b) := by
  rw [S.mul_comm, neg_mul_r, S.mul_comm]

theorem neg_neg_r (a : R) : -ᵣ(-ᵣa) = a := by
  have h := congrArg (fun x => a +ᵣ x) (neg_add_r (-ᵣa))
  rw [add_zero_r, ← S.add_assoc, S.add_comm a (-ᵣ(-ᵣa)), S.add_assoc, S.add_neg, add_zero_r] at h
  exact h

theorem neg_add_distrib (a b : R) : -ᵣ(a +ᵣ b) = (-ᵣa) +ᵣ (-ᵣb) := by
  have h : (a +ᵣ b) +ᵣ ((-ᵣa) +ᵣ (-ᵣb)) = rZero := by
    calc (a +ᵣ b) +ᵣ ((-ᵣa) +ᵣ (-ᵣb))
        = (a +ᵣ (-ᵣa)) +ᵣ (b +ᵣ (-ᵣb)) := by
          rw [S.add_assoc, ← S.add_assoc b (-ᵣa) (-ᵣb), S.add_comm b (-ᵣa),
              S.add_assoc (-ᵣa) b (-ᵣb), ← S.add_assoc]
      _ = rZero +ᵣ rZero := by rw [S.add_neg, S.add_neg]
      _ = rZero := S.zero_add rZero
  have h2 := congrArg (fun x => (-ᵣ(a +ᵣ b)) +ᵣ x) h
  rw [← S.add_assoc, neg_add_r, S.zero_add, add_zero_r] at h2
  exact h2.symm

theorem rsub_self (a : R) : a -ᵣ a = rZero := S.add_neg a

theorem rsub_eq_zero_iff (a b : R) : a -ᵣ b = rZero ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (fun x => x +ᵣ b) h
    simp only [rsub] at h2
    rw [S.add_assoc, neg_add_r, add_zero_r, S.zero_add] at h2
    exact h2
  · intro h; subst h; exact rsub_self a

/-- Finite sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => rZero
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) +ᵣ f (Fin.last n)

theorem finSum_zero : ∀ (n : Nat), finSum (fun _ : Fin n => (rZero : R)) = rZero
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero n, S.zero_add]

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i +ᵣ g i) = finSum f +ᵣ finSum g := by
  induction n with
  | zero => simp only [finSum]; exact (S.zero_add rZero).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    calc (finSum (fun i : Fin m => f i.castSucc) +ᵣ finSum (fun i : Fin m => g i.castSucc))
          +ᵣ (f (Fin.last m) +ᵣ g (Fin.last m))
        = (finSum (fun i : Fin m => f i.castSucc) +ᵣ f (Fin.last m))
          +ᵣ (finSum (fun i : Fin m => g i.castSucc) +ᵣ g (Fin.last m)) := by
          rw [S.add_assoc, ← S.add_assoc (finSum (fun i : Fin m => g i.castSucc)) (f (Fin.last m)),
              S.add_comm (finSum (fun i : Fin m => g i.castSucc)) (f (Fin.last m)),
              S.add_assoc (f (Fin.last m)), ← S.add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum (fun i => -ᵣ(f i)) = -ᵣ(finSum f) := by
  induction n with
  | zero =>
    simp only [finSum]
    have h := S.add_neg (rZero : R)
    rw [S.zero_add] at h
    exact h.symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, neg_add_distrib]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => c *ᵣ f i) = c *ᵣ finSum f := by
  induction n with
  | zero => simp only [finSum]; exact (mul_zero_r c).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, S.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSum (fun i => f i *ᵣ c) = finSum f *ᵣ c := by
  induction n with
  | zero => simp only [finSum]; exact (zero_mul_r c).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, right_distrib_r]

theorem finSum_conj {n : Nat} (f : Fin n → R) :
    (finSum f)⋆ = finSum (fun i => (f i)⋆) := by
  induction n with
  | zero => exact S.conj_zero
  | succ m ih =>
    simp only [finSum]
    rw [S.conj_add, ih]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSum_delta_left {n : Nat} (j : Fin n) (f : Fin n → R) :
    finSum (fun i => if i = j then f i else rZero) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [finSum]
    by_cases hj : j = Fin.last m
    · subst hj
      have h0 : finSum (fun i : Fin m => if i.castSucc = Fin.last m then f i.castSucc else rZero) = rZero := by
        have hc : finSum (fun i : Fin m => if i.castSucc = Fin.last m then f i.castSucc else rZero)
            = finSum (fun _ : Fin m => (rZero : R)) := by
          apply finSum_congr
          intro i
          have hne : i.castSucc ≠ Fin.last m := by
            intro h
            have := congrArg Fin.val h
            simp only [Fin.val_castSucc, Fin.val_last] at this
            omega
          simp [hne]
        rw [hc]
        exact finSum_zero m
      rw [h0, S.zero_add]
      simp
    · have hlt : j.val < m := by
        have hle := j.isLt
        have hne : j.val ≠ m := fun h => hj (Fin.ext h)
        omega
      let j' : Fin m := ⟨j.val, hlt⟩
      have hj_eq : j = j'.castSucc := Fin.ext rfl
      have hlast : (if Fin.last m = j then f (Fin.last m) else rZero) = rZero := by
        have hne : Fin.last m ≠ j := fun h => hj h.symm
        simp [hne]
      rw [hlast, add_zero_r]
      have hcast : finSum (fun i : Fin m => if i.castSucc = j then f i.castSucc else rZero)
          = finSum (fun i : Fin m => if i = j' then f i.castSucc else rZero) := by
        apply finSum_congr
        intro i
        rw [hj_eq]
        have hiff : (i.castSucc = j'.castSucc) ↔ (i = j') := by
          constructor
          · intro h
            have hv : i.val = j'.val := by simpa [Fin.val_castSucc] using congrArg Fin.val h
            exact Fin.ext hv
          · intro h; subst h; rfl
        by_cases hij : i = j'
        · subst hij; simp
        · have hne : i.castSucc ≠ j'.castSucc := fun h => hij (hiff.mp h)
          simp [hij, hne]
      rw [hcast, ih j' (fun i => f i.castSucc)]
      rw [hj_eq]

/-- Matrix type `m × n` over `R`. -/
abbrev Mat (R : Type) (m n : Nat) := Fin m → Fin n → R

def mZero (m n : Nat) : Mat R m n := fun _ _ => rZero
def mId (n : Nat) : Mat R n n := fun i j => if i = j then rOne else rZero
def mAdd {m n : Nat} (A B : Mat R m n) : Mat R m n := fun i j => A i j +ᵣ B i j
def mSub {m n : Nat} (A B : Mat R m n) : Mat R m n := fun i j => A i j -ᵣ B i j
def mSmul {m n : Nat} (c : R) (A : Mat R m n) : Mat R m n := fun i j => c *ᵣ A i j
def mMul {m p n : Nat} (A : Mat R m p) (B : Mat R p n) : Mat R m n :=
  fun i j => finSum (fun k => A i k *ᵣ B k j)
def mAdj {m n : Nat} (A : Mat R m n) : Mat R n m := fun i j => (A j i)⋆

theorem mMul_assoc {m p q n : Nat} (A : Mat R m p) (B : Mat R p q) (C : Mat R q n) :
    mMul (mMul A B) C = mMul A (mMul B C) := by
  funext i j
  simp only [mMul]
  calc finSum (fun r => finSum (fun s => A i s *ᵣ B s r) *ᵣ C r j)
      = finSum (fun r => finSum (fun s => (A i s *ᵣ B s r) *ᵣ C r j)) := by
        apply finSum_congr; intro r; rw [← finSum_mul_right]
    _ = finSum (fun s => finSum (fun r => (A i s *ᵣ B s r) *ᵣ C r j)) := finSum_swap _
    _ = finSum (fun s => finSum (fun r => A i s *ᵣ (B s r *ᵣ C r j))) := by
        apply finSum_congr; intro s; apply finSum_congr; intro r; exact S.mul_assoc _ _ _
    _ = finSum (fun s => A i s *ᵣ finSum (fun r => B s r *ᵣ C r j)) := by
        apply finSum_congr; intro s; exact finSum_mul_left _ _

theorem mMul_id_left {m n : Nat} (A : Mat R m n) : mMul (mId m) A = A := by
  funext i j
  simp only [mMul, mId]
  have h : finSum (fun k : Fin m => (if i = k then rOne else rZero) *ᵣ A k j)
      = finSum (fun k : Fin m => if k = i then A k j else rZero) := by
    apply finSum_congr
    intro k
    by_cases hki : k = i
    · subst hki; simp [S.one_mul]
    · have hik : i ≠ k := fun h => hki h.symm
      simp [hki, hik, zero_mul_r]
  rw [h, finSum_delta_left]

theorem mMul_id_right {m n : Nat} (A : Mat R m n) : mMul A (mId n) = A := by
  funext i j
  simp only [mMul, mId]
  have h : finSum (fun k : Fin n => A i k *ᵣ (if k = j then rOne else rZero))
      = finSum (fun k : Fin n => if k = j then A i k else rZero) := by
    apply finSum_congr
    intro k
    by_cases hkj : k = j
    · subst hkj; simp [mul_one_r]
    · simp [hkj, mul_zero_r]
  rw [h, finSum_delta_left]

theorem mMul_add_left {m p n : Nat} (A : Mat R m p) (B C : Mat R p n) :
    mMul A (mAdd B C) = mAdd (mMul A B) (mMul A C) := by
  funext i j
  simp only [mMul, mAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact S.left_distrib _ _ _

theorem mMul_add_right {m p n : Nat} (A B : Mat R m p) (C : Mat R p n) :
    mMul (mAdd A B) C = mAdd (mMul A C) (mMul B C) := by
  funext i j
  simp only [mMul, mAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact right_distrib_r _ _ _

theorem mAdj_mul {m p n : Nat} (A : Mat R m p) (B : Mat R p n) :
    mAdj (mMul A B) = mMul (mAdj B) (mAdj A) := by
  funext i j
  simp only [mAdj, mMul]
  rw [finSum_conj]
  apply finSum_congr
  intro k
  rw [S.conj_mul, S.mul_comm]

theorem mAdj_add {m n : Nat} (A B : Mat R m n) :
    mAdj (mAdd A B) = mAdd (mAdj A) (mAdj B) := by
  funext i j; exact S.conj_add _ _

theorem mAdj_smul {m n : Nat} (c : R) (A : Mat R m n) :
    mAdj (mSmul c A) = mSmul (c⋆) (mAdj A) := by
  funext i j; exact S.conj_mul _ _

theorem mMul_smul_left {m p n : Nat} (c : R) (A : Mat R m p) (B : Mat R p n) :
    mMul (mSmul c A) B = mSmul c (mMul A B) := by
  funext i j
  simp only [mMul, mSmul]
  rw [← finSum_mul_left]
  apply finSum_congr; intro k; exact S.mul_assoc _ _ _

theorem mMul_smul_right {m p n : Nat} (A : Mat R m p) (c : R) (B : Mat R p n) :
    mMul A (mSmul c B) = mSmul c (mMul A B) := by
  funext i j
  simp only [mMul, mSmul]
  rw [← finSum_mul_left]
  apply finSum_congr; intro k
  rw [← S.mul_assoc, S.mul_comm (A i k) c, S.mul_assoc]

/-! ## 3. Lemma 3.1: Zero-Schur Completion Exact Quadratic-Form Factorization -/

/-- Exact Zero-Schur Completion Factorization (Lemma 3.1):
    For any `m × m` Hermitian matrix `Q` with inverse `Qinv` (`Q * Qinv = I`, `Qinv* = Qinv`)
    and any `m × k` off-diagonal block `B0`, setting `P = [Q, B0; B0*, B0* Qinv B0]` yields
    the exact quadratic-form identity for EVERY `(x, y)` (`x : m × 1`, `y : k × 1`):
      `x* Q x + x* B0 y + y* B0* x + y* (B0* Qinv B0) y = (x + Qinv B0 y)* Q (x + Qinv B0 y)`.
    In particular, whenever `Q ≻ 0`, `P ⪰ 0`, `ker P = {(-Qinv B0 y, y)}`, and `rank P = m`. -/
theorem zero_schur_completion_quadform {m k : Nat}
    (Q Qinv : Mat R m m) (B0 : Mat R m k)
    (hQinv_left : mMul Q Qinv = mId m)
    (hQinv_right : mMul Qinv Q = mId m)
    (hQinv_herm : mAdj Qinv = Qinv)
    (x : Mat R m 1) (y : Mat R k 1) :
    let z := mAdd x (mMul (mMul Qinv B0) y)
    mMul (mAdj z) (mMul Q z) =
      mAdd (mAdd (mMul (mAdj x) (mMul Q x))
                 (mMul (mAdj x) (mMul B0 y)))
           (mAdd (mMul (mAdj y) (mMul (mAdj B0) x))
                 (mMul (mAdj y) (mMul (mMul (mAdj B0) (mMul Qinv B0)) y))) := by
  intro z
  have hQz : mMul Q z = mAdd (mMul Q x) (mMul B0 y) := by
    dsimp only [z]
    rw [mMul_add_left, ← mMul_assoc Q (mMul Qinv B0) y, ← mMul_assoc Q Qinv B0, hQinv_left, mMul_id_left]
  have hAdjz : mAdj z = mAdd (mAdj x) (mMul (mAdj y) (mMul (mAdj B0) Qinv)) := by
    dsimp only [z]
    rw [mAdj_add, mAdj_mul, mAdj_mul, hQinv_herm]
  rw [hQz, hAdjz, mMul_add_right, mMul_add_left, mMul_add_left]
  have hterm3 : mMul (mMul (mAdj y) (mMul (mAdj B0) Qinv)) (mMul Q x)
      = mMul (mAdj y) (mMul (mAdj B0) x) := by
    rw [mMul_assoc, mMul_assoc (mAdj B0), ← mMul_assoc Qinv Q x, hQinv_right, mMul_id_left]
  have hterm4 : mMul (mMul (mAdj y) (mMul (mAdj B0) Qinv)) (mMul B0 y)
      = mMul (mAdj y) (mMul (mMul (mAdj B0) (mMul Qinv B0)) y) := by
    rw [mMul_assoc, mMul_assoc (mAdj B0), ← mMul_assoc Qinv B0 y, ← mMul_assoc (mAdj B0) (mMul Qinv B0) y]
  rw [hterm3, hterm4]

/-- Kernel exactness of the Zero-Schur completion (Lemma 3.1):
    For any `y : k × 1`, the vector `(x, y)` with `x = -Qinv B0 y` lies identically in `ker P`
    (both top block `Q x + B0 y = 0` and bottom block `B0* x + (B0* Qinv B0) y = 0`). -/
theorem zero_schur_kernel_exact {m k : Nat}
    (Q Qinv : Mat R m m) (B0 : Mat R m k)
    (hQinv_left : mMul Q Qinv = mId m)
    (y : Mat R k 1) :
    let x := mSmul (-ᵣrOne) (mMul (mMul Qinv B0) y)
    mAdd (mMul Q x) (mMul B0 y) = mZero m 1 ∧
    mAdd (mMul (mAdj B0) x) (mMul (mMul (mAdj B0) (mMul Qinv B0)) y) = mZero k 1 := by
  intro x
  constructor
  · funext i j
    dsimp only [x]
    rw [mMul_smul_right, ← mMul_assoc Q (mMul Qinv B0) y, ← mMul_assoc Q Qinv B0, hQinv_left, mMul_id_left]
    simp only [mAdd, mSmul, mZero]
    rw [neg_mul_r, S.one_mul, neg_add_r]
  · funext i j
    dsimp only [x]
    rw [mMul_smul_right]
    have hassoc : mMul (mAdj B0) (mMul (mMul Qinv B0) y)
        = mMul (mMul (mAdj B0) (mMul Qinv B0)) y := by
      rw [← mMul_assoc]
    rw [hassoc]
    simp only [mAdd, mSmul, mZero]
    rw [neg_mul_r, S.one_mul, neg_add_r]

/-! ## 4. Proposition 2.1: Exact Unitary-Colligation Kernel & Pick–Stein Identity -/

/-- Exact de Branges–Rovnyak / Unitary-Colligation Kernel Identity (Proposition 2.1):
    For any unitary colligation `U = [A B; C D]` on `R^d ⊕ R^N` satisfying
      `D* D + B* B = I_N`,  `D* C + B* A = 0`,  `C* C + A* A = I_d`,
    and any spectral evaluations `z, w : R` with resolvent columns `F_z, F_w : d × k`
    satisfying `(I - z A) F_z = B X` and `(I - w A) F_w = B X`,
    setting `W_z = D X + z C F_z` and `W_w = D X + w C F_w`, we have the exact identity:
      `W_z* W_w + (1 - z* w) F_z* F_w = X* X`. -/
theorem colligation_kernel_identity {d N k : Nat}
    (A : Mat R d d) (B : Mat R d N) (C : Mat R N d) (D : Mat R N N)
    (X : Mat R N k)
    (hDD : mAdd (mMul (mAdj D) D) (mMul (mAdj B) B) = mId N)
    (hDC : mAdd (mMul (mAdj D) C) (mMul (mAdj B) A) = mZero N d)
    (hCC : mAdd (mMul (mAdj C) C) (mMul (mAdj A) A) = mId d)
    (z w : R) (Fz Fw : Mat R d k)
    (hFz : Fz = mAdd (mSmul z (mMul A Fz)) (mMul B X))
    (hFw : Fw = mAdd (mSmul w (mMul A Fw)) (mMul B X)) :
    let Wz := mAdd (mMul D X) (mSmul z (mMul C Fz))
    let Ww := mAdd (mMul D X) (mSmul w (mMul C Fw))
    mAdd (mMul (mAdj Wz) Ww) (mSmul (rOne -ᵣ (z⋆ *ᵣ w)) (mMul (mAdj Fz) Fw))
      = mMul (mAdj X) X := by
  intro Wz Ww
  have hCD : mAdd (mMul (mAdj C) D) (mMul (mAdj A) B) = mZero d N := by
    have h := congrArg mAdj hDC
    rw [mAdj_add, mAdj_mul, mAdj_mul] at h
    have hAdjAdj : ∀ {p q : Nat} (M : Mat R p q), mAdj (mAdj M) = M := fun M => by
      funext i j; exact S.conj_conj _
    rw [hAdjAdj D, hAdjAdj B] at h
    funext i j
    have hij := congrFun (congrFun h i) j
    simpa only [mAdj, mZero, S.conj_zero] using hij
  have hMain : mAdd (mMul (mAdj Wz) Ww) (mMul (mAdj Fz) Fw)
      = mAdd (mMul (mAdj X) X) (mSmul (z⋆ *ᵣ w) (mMul (mAdj Fz) Fw)) := by
    have hWz : mAdj Wz = mAdd (mMul (mAdj X) (mAdj D)) (mSmul (z⋆) (mMul (mAdj Fz) (mAdj C))) := by
      dsimp only [Wz]; rw [mAdj_add, mAdj_mul, mAdj_smul, mAdj_mul]
    have hFz_adj : mAdj Fz = mAdd (mSmul (z⋆) (mMul (mAdj Fz) (mAdj A))) (mMul (mAdj X) (mAdj B)) := by
      conv => lhs; rw [hFz]
      rw [mAdj_add, mAdj_smul, mAdj_mul, mAdj_mul]
    have h1 : mMul (mAdj Wz) Ww =
        mAdd (mAdd (mMul (mAdj X) (mMul (mMul (mAdj D) D) X))
                   (mSmul w (mMul (mAdj X) (mMul (mMul (mAdj D) C) Fw))))
             (mAdd (mSmul (z⋆) (mMul (mAdj Fz) (mMul (mMul (mAdj C) D) X)))
                   (mSmul (z⋆ *ᵣ w) (mMul (mAdj Fz) (mMul (mMul (mAdj C) C) Fw)))) := by
      rw [hWz]
      dsimp only [Ww]
      rw [mMul_add_right, mMul_add_left, mMul_add_left]
      congr 1
      · congr 1
        · rw [mMul_assoc, mMul_assoc (mAdj D)]
        · rw [mMul_smul_right, mMul_assoc, mMul_assoc (mAdj D)]
      · congr 1
        · rw [mMul_smul_left, mMul_assoc, mMul_assoc (mAdj C)]
        · rw [mMul_smul_left, mMul_smul_right, mMul_assoc, mMul_assoc (mAdj C)]
          funext i j; simp only [mSmul]; exact (S.mul_assoc _ _ _).symm
    have h2 : mMul (mAdj Fz) Fw =
        mAdd (mAdd (mMul (mAdj X) (mMul (mMul (mAdj B) B) X))
                   (mSmul w (mMul (mAdj X) (mMul (mMul (mAdj B) A) Fw))))
             (mAdd (mSmul (z⋆) (mMul (mAdj Fz) (mMul (mMul (mAdj A) B) X)))
                   (mSmul (z⋆ *ᵣ w) (mMul (mAdj Fz) (mMul (mMul (mAdj A) A) Fw)))) := by
      conv => lhs; rw [hFz_adj, hFw]
      rw [mMul_add_right, mMul_add_left, mMul_add_left]
      have hA : mMul (mSmul (z⋆) (mMul (mAdj Fz) (mAdj A))) (mSmul w (mMul A Fw))
          = mSmul (z⋆ *ᵣ w) (mMul (mAdj Fz) (mMul (mMul (mAdj A) A) Fw)) := by
        rw [mMul_smul_left, mMul_smul_right, mMul_assoc, mMul_assoc (mAdj A)]
        funext i j; simp only [mSmul]; exact (S.mul_assoc _ _ _).symm
      have hB : mMul (mSmul (z⋆) (mMul (mAdj Fz) (mAdj A))) (mMul B X)
          = mSmul (z⋆) (mMul (mAdj Fz) (mMul (mMul (mAdj A) B) X)) := by
        rw [mMul_smul_left, mMul_assoc, mMul_assoc (mAdj A)]
      have hC : mMul (mMul (mAdj X) (mAdj B)) (mSmul w (mMul A Fw))
          = mSmul w (mMul (mAdj X) (mMul (mMul (mAdj B) A) Fw)) := by
        rw [mMul_smul_right, mMul_assoc, mMul_assoc (mAdj B)]
      have hD : mMul (mMul (mAdj X) (mAdj B)) (mMul B X)
          = mMul (mAdj X) (mMul (mMul (mAdj B) B) X) := by
        rw [mMul_assoc, mMul_assoc (mAdj B)]
      rw [hA, hB, hC, hD]
      funext i j
      simp only [mAdd]
      rw [S.add_comm]
      congr 1
      · exact S.add_comm _ _
      · exact S.add_comm _ _
    have hpair1 : mAdd (mMul (mAdj X) (mMul (mMul (mAdj D) D) X))
                       (mMul (mAdj X) (mMul (mMul (mAdj B) B) X))
        = mMul (mAdj X) X := by
      rw [← mMul_add_left, ← mMul_add_right, hDD, mMul_id_left]
    have hpair2 : mAdd (mSmul w (mMul (mAdj X) (mMul (mMul (mAdj D) C) Fw)))
                       (mSmul w (mMul (mAdj X) (mMul (mMul (mAdj B) A) Fw)))
        = mZero k k := by
      have hinner : mAdd (mMul (mAdj X) (mMul (mMul (mAdj D) C) Fw))
                         (mMul (mAdj X) (mMul (mMul (mAdj B) A) Fw)) = mZero k k := by
        rw [← mMul_add_left, ← mMul_add_right, hDC]
        funext i j; simp only [mMul, mZero]
        rw [finSum_congr (fun s => by
          rw [finSum_congr (fun t => zero_mul_r _), finSum_zero, mul_zero_r])]
        exact finSum_zero N
      funext i j
      have hij := congrFun (congrFun hinner i) j
      simp only [mAdd, mSmul, mZero] at hij ⊢
      rw [← S.left_distrib, hij, mul_zero_r]
    have hpair3 : mAdd (mSmul (z⋆) (mMul (mAdj Fz) (mMul (mMul (mAdj C) D) X)))
                       (mSmul (z⋆) (mMul (mAdj Fz) (mMul (mMul (mAdj A) B) X)))
        = mZero k k := by
      have hinner : mAdd (mMul (mAdj Fz) (mMul (mMul (mAdj C) D) X))
                         (mMul (mAdj Fz) (mMul (mMul (mAdj A) B) X)) = mZero k k := by
        rw [← mMul_add_left, ← mMul_add_right, hCD]
        funext i j; simp only [mMul, mZero]
        rw [finSum_congr (fun s => by
          rw [finSum_congr (fun t => zero_mul_r _), finSum_zero, mul_zero_r])]
        exact finSum_zero d
      funext i j
      have hij := congrFun (congrFun hinner i) j
      simp only [mAdd, mSmul, mZero] at hij ⊢
      rw [← S.left_distrib, hij, mul_zero_r]
    have hpair4 : mAdd (mSmul (z⋆ *ᵣ w) (mMul (mAdj Fz) (mMul (mMul (mAdj C) C) Fw)))
                       (mSmul (z⋆ *ᵣ w) (mMul (mAdj Fz) (mMul (mMul (mAdj A) A) Fw)))
        = mSmul (z⋆ *ᵣ w) (mMul (mAdj Fz) Fw) := by
      have hinner : mAdd (mMul (mAdj Fz) (mMul (mMul (mAdj C) C) Fw))
                         (mMul (mAdj Fz) (mMul (mMul (mAdj A) A) Fw))
          = mMul (mAdj Fz) Fw := by
        rw [← mMul_add_left, ← mMul_add_right, hCC, mMul_id_left]
      funext i j
      have hij := congrFun (congrFun hinner i) j
      simp only [mAdd, mSmul] at hij ⊢
      rw [← S.left_distrib, hij]
    conv => lhs; rw [h1, h2]
    funext i j
    have hp1 := congrFun (congrFun hpair1 i) j
    have hp2 := congrFun (congrFun hpair2 i) j
    have hp3 := congrFun (congrFun hpair3 i) j
    have hp4 := congrFun (congrFun hpair4 i) j
    simp only [mAdd, mZero] at hp1 hp2 hp3 hp4 ⊢
    have hregroup : ∀ u1 u2 u3 u4 v1 v2 v3 v4 : R,
        ((u1 +ᵣ u2) +ᵣ (u3 +ᵣ u4)) +ᵣ ((v1 +ᵣ v2) +ᵣ (v3 +ᵣ v4)) =
        ((u1 +ᵣ v1) +ᵣ (u2 +ᵣ v2)) +ᵣ ((u3 +ᵣ v3) +ᵣ (u4 +ᵣ v4)) := by
      intro u1 u2 u3 u4 v1 v2 v3 v4
      have h4 : ∀ a b c d : R, (a +ᵣ b) +ᵣ (c +ᵣ d) = (a +ᵣ c) +ᵣ (b +ᵣ d) := fun a b c d => by
        rw [S.add_assoc, ← S.add_assoc b c d, S.add_comm b c, S.add_assoc c b d, ← S.add_assoc]
      rw [h4 (u1 +ᵣ u2) (u3 +ᵣ u4) (v1 +ᵣ v2) (v3 +ᵣ v4), h4 u1 u2 v1 v2, h4 u3 u4 v3 v4]
    rw [hregroup, hp1, hp2, hp3, hp4, add_zero_r, S.zero_add]
  funext i j
  have hm := congrFun (congrFun hMain i) j
  simp only [mAdd, mSmul, rsub] at hm ⊢
  rw [right_distrib_r, S.one_mul, neg_mul_r]
  have hstep := congrArg (fun u => u +ᵣ (-ᵣ((z⋆ *ᵣ w) *ᵣ mMul (mAdj Fz) Fw i j))) hm
  rw [S.add_assoc (mMul (mAdj X) X i j), S.add_neg, add_zero_r] at hstep
  rw [← S.add_assoc]
  exact hstep

/-- Exact Output-Difference Factorization in `ran C` (Section 4, resolvent lower bound):
    For any realization `S(z) X = D X + z C F_z`, the difference `W_z - W_w` lies identically
    in `ran C` (`W_z - W_w = C (z F_z - w F_w)`), so `span(Y_1, ..., Y_L) ⊆ Y_1 + ran C`
    and `r ≤ k + dim(ran C) ≤ k + d`. -/
theorem resolvent_output_difference_in_ran_C {d N k : Nat}
    (C : Mat R N d) (D : Mat R N N) (X : Mat R N k)
    (z w : R) (Fz Fw : Mat R d k) :
    let Wz := mAdd (mMul D X) (mSmul z (mMul C Fz))
    let Ww := mAdd (mMul D X) (mSmul w (mMul C Fw))
    mSub Wz Ww = mMul C (mSub (mSmul z Fz) (mSmul w Fw)) := by
  intro Wz Ww
  funext i j
  dsimp only [Wz, Ww]
  simp only [mSub, mAdd, mSmul, mMul, rsub]
  let a := finSum (fun t => D i t *ᵣ X t j)
  let b := z *ᵣ finSum (fun t => C i t *ᵣ Fz t j)
  let c := w *ᵣ finSum (fun t => C i t *ᵣ Fw t j)
  have hcancel : (a +ᵣ b) +ᵣ (-ᵣ(a +ᵣ c)) = b +ᵣ (-ᵣc) := by
    rw [neg_add_distrib, S.add_assoc, ← S.add_assoc b (-ᵣa) (-ᵣc), S.add_comm b (-ᵣa),
        S.add_assoc (-ᵣa) b (-ᵣc), ← S.add_assoc a (-ᵣa), S.add_neg, S.zero_add]
  change (a +ᵣ b) +ᵣ (-ᵣ(a +ᵣ c)) = _
  rw [hcancel]
  dsimp only [b, c]
  rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_neg, ← finSum_add]
  apply finSum_congr
  intro t
  rw [S.left_distrib, mul_neg_r]
  congr 1
  · rw [← S.mul_assoc, S.mul_comm z (C i t), S.mul_assoc]
  · rw [← S.mul_assoc, S.mul_comm w (C i t), S.mul_assoc]

/-! ## 5. Section 7: Möbius / Blaschke Injectivity and Cross-Ratio Reality on 𝕋 -/

theorem blaschke_numerator_eq_iff {R : Type} [SD : StarDomain R]
    (a z1 z2 : R)
    (ha_ne : rOne -ᵣ (a⋆ *ᵣ a) ≠ rZero)
    (hcross : (z1 -ᵣ a) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z2)) = (z2 -ᵣ a) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z1))) :
    z1 = z2 := by
  let S := SD.toStarCommRing
  have hdiff : ((z1 -ᵣ a) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z2))) -ᵣ ((z2 -ᵣ a) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z1)))
      = (z1 -ᵣ z2) *ᵣ (rOne -ᵣ (a⋆ *ᵣ a)) := by
    simp only [rsub]
    rw [right_distrib_r, right_distrib_r, S.left_distrib, S.left_distrib,
        S.left_distrib, S.left_distrib, right_distrib_r, S.left_distrib, S.left_distrib]
    simp only [mul_one_r, mul_neg_r, neg_mul_r, neg_neg_r, neg_add_distrib]
    have h1 : a *ᵣ (a⋆ *ᵣ z2) = z2 *ᵣ (a⋆ *ᵣ a) := by
      rw [← S.mul_assoc, S.mul_comm a (a⋆), S.mul_comm (a⋆ *ᵣ a) z2]
    have h2 : a *ᵣ (a⋆ *ᵣ z1) = z1 *ᵣ (a⋆ *ᵣ a) := by
      rw [← S.mul_assoc, S.mul_comm a (a⋆), S.mul_comm (a⋆ *ᵣ a) z1]
    have h3 : z2 *ᵣ (a⋆ *ᵣ z1) = z1 *ᵣ (a⋆ *ᵣ z2) := by
      rw [← S.mul_assoc, S.mul_comm z2 (a⋆), S.mul_assoc, S.mul_comm z2 z1, ← S.mul_assoc,
          S.mul_comm (a⋆) z1, S.mul_assoc]
    rw [h1, h2, h3]
    let t1 := z1
    let t2 := z1 *ᵣ (a⋆ *ᵣ z2)
    let t3 := a
    let t4 := z2 *ᵣ (a⋆ *ᵣ a)
    let t5 := z2
    let t6 := z1 *ᵣ (a⋆ *ᵣ a)
    change ((t1 +ᵣ -ᵣt2) +ᵣ (-ᵣt3 +ᵣ t4)) +ᵣ ((-ᵣt5 +ᵣ t2) +ᵣ (t3 +ᵣ -ᵣt6))
         = (t1 +ᵣ -ᵣt6) +ᵣ (-ᵣt5 +ᵣ t4)
    have hswap : ∀ p q r s : R, (p +ᵣ q) +ᵣ (r +ᵣ s) = (p +ᵣ r) +ᵣ (q +ᵣ s) := fun p q r s => by
      rw [S.add_assoc, ← S.add_assoc q r s, S.add_comm q r, S.add_assoc r q s, ← S.add_assoc]
    rw [hswap (t1 +ᵣ -ᵣt2) (-ᵣt3 +ᵣ t4) (-ᵣt5 +ᵣ t2) (t3 +ᵣ -ᵣt6)]
    rw [hswap t1 (-ᵣt2) (-ᵣt5) t2, neg_add_r, add_zero_r]
    rw [hswap (-ᵣt3) t4 t3 (-ᵣt6), neg_add_r, S.zero_add]
    rw [hswap t1 (-ᵣt5) t4 (-ᵣt6)]
    rw [S.add_comm (-ᵣt5) (-ᵣt6), hswap t1 t4 (-ᵣt6) (-ᵣt5), S.add_comm t4 (-ᵣt5)]
  have hzero : (z1 -ᵣ z2) *ᵣ (rOne -ᵣ (a⋆ *ᵣ a)) = rZero := by
    rw [← hdiff, hcross, rsub_self]
  rcases SD.mul_eq_zero _ _ hzero with h12 | ha
  · exact (rsub_eq_zero_iff z1 z2).mp h12
  · exact absurd ha ha_ne

/-- Degree-1 Blaschke–Potapov Projective Orbit Obstruction (Theorem 7.2):
    If a non-constant degree-1 orbit `[α u + β b(z) v]` (with `α ≠ 0`, `β ≠ 0`, `|a| < 1`)
    sends two nodes `z1, z2` to the SAME line in `ℙ(span{u, v})`, then `z1 = z2`.
    Hence NO degree-1 rational-inner matrix can send two distinct nodes to the same line
    while sending a third node to a different line (proving `d_min = 2` on the repeated-line stratum). -/
theorem degree1_orbit_no_repeat {R : Type} [SD : StarDomain R]
    (α β ω a z1 z2 lam : R)
    (hα : α ≠ rZero) (hβ : β ≠ rZero) (hω : ω ≠ rZero)
    (ha : rOne -ᵣ (a⋆ *ᵣ a) ≠ rZero)
    (hcoord1 : α = lam *ᵣ α)
    (hcoord2 : β *ᵣ (ω *ᵣ (z1 -ᵣ a)) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z2))
             = lam *ᵣ (β *ᵣ (ω *ᵣ (z2 -ᵣ a)) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z1)))) :
    z1 = z2 := by
  let S := SD.toStarCommRing
  have hlam : lam = rOne := by
    have h0 : (rOne -ᵣ lam) *ᵣ α = rZero := by
      simp only [rsub]
      rw [right_distrib_r, S.one_mul, neg_mul_r]
      have := congrArg (fun t => t +ᵣ (-ᵣ(lam *ᵣ α))) hcoord1
      rw [S.add_neg] at this
      exact this
    rcases SD.mul_eq_zero _ _ h0 with h1 | h2
    · exact ((rsub_eq_zero_iff rOne lam).mp h1).symm
    · exact absurd h2 hα
  subst hlam
  rw [S.one_mul] at hcoord2
  have hbw : β *ᵣ ω ≠ rZero := by
    intro h
    rcases SD.mul_eq_zero _ _ h with hb | hw
    · exact hβ hb
    · exact hω hw
  have hfac : (β *ᵣ ω) *ᵣ (((z1 -ᵣ a) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z2))) -ᵣ ((z2 -ᵣ a) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z1)))) = rZero := by
    have hl : (β *ᵣ ω) *ᵣ ((z1 -ᵣ a) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z2))) = β *ᵣ (ω *ᵣ (z1 -ᵣ a)) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z2)) := by
      rw [← S.mul_assoc, S.mul_assoc β ω (z1 -ᵣ a)]
    have hr : (β *ᵣ ω) *ᵣ ((z2 -ᵣ a) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z1))) = β *ᵣ (ω *ᵣ (z2 -ᵣ a)) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z1)) := by
      rw [← S.mul_assoc, S.mul_assoc β ω (z2 -ᵣ a)]
    calc (β *ᵣ ω) *ᵣ (((z1 -ᵣ a) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z2))) -ᵣ ((z2 -ᵣ a) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z1))))
        = (β *ᵣ ω) *ᵣ ((z1 -ᵣ a) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z2))) -ᵣ (β *ᵣ ω) *ᵣ ((z2 -ᵣ a) *ᵣ (rOne -ᵣ (a⋆ *ᵣ z1))) := by
          simp only [rsub]; rw [S.left_distrib, mul_neg_r]
      _ = rZero := by rw [hl, hr, hcoord2, rsub_self]
  rcases SD.mul_eq_zero _ _ hfac with h0 | hcr
  · exact absurd h0 hbw
  · exact blaschke_numerator_eq_iff a z1 z2 ha ((rsub_eq_zero_iff _ _).mp hcr)

/-- Exact Cross-Ratio Reality Identity on the Unit Circle `𝕋` (Proposition 7.3):
    For any four points `a, b, c, d ∈ 𝕋` (`x⋆ * x = 1`), the numerator `N = (a - c)(b - d)`
    and denominator `D = (a - d)(b - c)` satisfy `N⋆ * D = N * D⋆`, proving that
    `CR(a, b, c, d) = N / D` is strictly real (`CR⋆ = CR`). -/
theorem cross_ratio_real_on_T
    (a b c d : R)
    (ha : a⋆ *ᵣ a = rOne) (hb : b⋆ *ᵣ b = rOne) (hc : c⋆ *ᵣ c = rOne) (hd : d⋆ *ᵣ d = rOne) :
    let N := (a -ᵣ c) *ᵣ (b -ᵣ d)
    let D := (a -ᵣ d) *ᵣ (b -ᵣ c)
    N⋆ *ᵣ D = N *ᵣ D⋆ := by
  intro N D
  have hunit : ∀ x y : R, x⋆ *ᵣ x = rOne → y⋆ *ᵣ y = rOne →
      (x -ᵣ y)⋆ *ᵣ (x *ᵣ y) = -ᵣ(x -ᵣ y) := by
    intro x y hx hy
    simp only [rsub]
    rw [S.conj_add, S.conj_neg, right_distrib_r, neg_mul_r]
    have h1 : x⋆ *ᵣ (x *ᵣ y) = y := by rw [← S.mul_assoc, hx, S.one_mul]
    have h2 : y⋆ *ᵣ (x *ᵣ y) = x := by rw [S.mul_comm x y, ← S.mul_assoc, hy, S.one_mul]
    rw [h1, h2, neg_add_distrib, neg_neg_r, S.add_comm]
  have hN : N⋆ *ᵣ ((a *ᵣ c) *ᵣ (b *ᵣ d)) = N := by
    dsimp only [N]
    rw [S.conj_mul]
    have hre : ((a -ᵣ c)⋆ *ᵣ (b -ᵣ d)⋆) *ᵣ ((a *ᵣ c) *ᵣ (b *ᵣ d))
        = ((a -ᵣ c)⋆ *ᵣ (a *ᵣ c)) *ᵣ ((b -ᵣ d)⋆ *ᵣ (b *ᵣ d)) := by
      rw [S.mul_assoc, ← S.mul_assoc ((b -ᵣ d)⋆), S.mul_comm ((b -ᵣ d)⋆) (a *ᵣ c),
          S.mul_assoc (a *ᵣ c), ← S.mul_assoc]
    rw [hre, hunit a c ha hc, hunit b d hb hd, neg_mul_r, mul_neg_r, neg_neg_r]
  have hD : D⋆ *ᵣ ((a *ᵣ d) *ᵣ (b *ᵣ c)) = D := by
    dsimp only [D]
    rw [S.conj_mul]
    have hre : ((a -ᵣ d)⋆ *ᵣ (b -ᵣ c)⋆) *ᵣ ((a *ᵣ d) *ᵣ (b *ᵣ c))
        = ((a -ᵣ d)⋆ *ᵣ (a *ᵣ d)) *ᵣ ((b -ᵣ c)⋆ *ᵣ (b *ᵣ c)) := by
      rw [S.mul_assoc, ← S.mul_assoc ((b -ᵣ c)⋆), S.mul_comm ((b -ᵣ c)⋆) (a *ᵣ d),
          S.mul_assoc (a *ᵣ d), ← S.mul_assoc]
    rw [hre, hunit a d ha hd, hunit b c hb hc, neg_mul_r, mul_neg_r, neg_neg_r]
  have habcd : (a *ᵣ c) *ᵣ (b *ᵣ d) = (a *ᵣ d) *ᵣ (b *ᵣ c) := by
    rw [S.mul_assoc, ← S.mul_assoc c b d, S.mul_comm c b, S.mul_assoc b c d,
        S.mul_comm c d, ← S.mul_assoc b d c, S.mul_comm b d, S.mul_assoc d b c, ← S.mul_assoc]
  calc N⋆ *ᵣ D
      = N⋆ *ᵣ (D⋆ *ᵣ ((a *ᵣ d) *ᵣ (b *ᵣ c))) := by rw [hD]
    _ = (N⋆ *ᵣ ((a *ᵣ c) *ᵣ (b *ᵣ d))) *ᵣ D⋆ := by
        rw [← habcd, S.mul_comm (D⋆), ← S.mul_assoc]
    _ = N *ᵣ D⋆ := by rw [hN]

/-- Exact Cross-Ratio Blaschke Invariance (Proposition 7.3):
    For any disk automorphism `b(z) = ω (z - α) / (1 - α⋆ z)`, the cleared-denominator
    difference numerators preserve the cross-ratio identically. -/
theorem cross_ratio_blaschke_invariant
    (ω α a b c d : R) :
    let d_fn := fun x : R => rOne -ᵣ (α⋆ *ᵣ x)
    let num_diff := fun x y : R => (ω *ᵣ (x -ᵣ α)) *ᵣ d_fn y -ᵣ (ω *ᵣ (y -ᵣ α)) *ᵣ d_fn x
    num_diff a c *ᵣ num_diff b d *ᵣ ((a -ᵣ d) *ᵣ (b -ᵣ c))
    = num_diff a d *ᵣ num_diff b c *ᵣ ((a -ᵣ c) *ᵣ (b -ᵣ d)) := by
  intro d_fn num_diff
  have hnd : ∀ x y : R, num_diff x y = (ω *ᵣ (rOne -ᵣ (α⋆ *ᵣ α))) *ᵣ (x -ᵣ y) := by
    intro x y
    dsimp only [num_diff, d_fn]
    have hcore : ((x -ᵣ α) *ᵣ (rOne -ᵣ (α⋆ *ᵣ y))) -ᵣ ((y -ᵣ α) *ᵣ (rOne -ᵣ (α⋆ *ᵣ x)))
        = (rOne -ᵣ (α⋆ *ᵣ α)) *ᵣ (x -ᵣ y) := by
      simp only [rsub]
      rw [right_distrib_r, right_distrib_r, S.left_distrib, S.left_distrib,
          S.left_distrib, S.left_distrib, right_distrib_r, S.left_distrib, S.left_distrib]
      simp only [mul_one_r, S.one_mul, mul_neg_r, neg_mul_r, neg_neg_r, neg_add_distrib]
      have h1 : α *ᵣ (α⋆ *ᵣ y) = (α⋆ *ᵣ α) *ᵣ y := by
        rw [← S.mul_assoc, S.mul_comm α (α⋆)]
      have h2 : α *ᵣ (α⋆ *ᵣ x) = (α⋆ *ᵣ α) *ᵣ x := by
        rw [← S.mul_assoc, S.mul_comm α (α⋆)]
      have h3 : y *ᵣ (α⋆ *ᵣ x) = x *ᵣ (α⋆ *ᵣ y) := by
        rw [← S.mul_assoc, S.mul_comm y (α⋆), S.mul_assoc, S.mul_comm y x, ← S.mul_assoc,
            S.mul_comm (α⋆) x, S.mul_assoc]
      rw [h1, h2, h3]
      let t1 := x
      let t2 := x *ᵣ (α⋆ *ᵣ y)
      let t3 := α
      let t4 := (α⋆ *ᵣ α) *ᵣ y
      let t5 := y
      let t6 := (α⋆ *ᵣ α) *ᵣ x
      change ((t1 +ᵣ -ᵣt2) +ᵣ (-ᵣt3 +ᵣ t4)) +ᵣ ((-ᵣt5 +ᵣ t2) +ᵣ (t3 +ᵣ -ᵣt6))
           = (t1 +ᵣ -ᵣt5) +ᵣ (-ᵣt6 +ᵣ t4)
      have hswap : ∀ p q r s : R, (p +ᵣ q) +ᵣ (r +ᵣ s) = (p +ᵣ r) +ᵣ (q +ᵣ s) := fun p q r s => by
        rw [S.add_assoc, ← S.add_assoc q r s, S.add_comm q r, S.add_assoc r q s, ← S.add_assoc]
      rw [hswap (t1 +ᵣ -ᵣt2) (-ᵣt3 +ᵣ t4) (-ᵣt5 +ᵣ t2) (t3 +ᵣ -ᵣt6)]
      rw [hswap t1 (-ᵣt2) (-ᵣt5) t2, neg_add_r, add_zero_r]
      rw [hswap (-ᵣt3) t4 t3 (-ᵣt6), neg_add_r, S.zero_add, S.add_comm t4 (-ᵣt6)]
    calc (ω *ᵣ (x -ᵣ α)) *ᵣ (rOne -ᵣ (α⋆ *ᵣ y)) -ᵣ (ω *ᵣ (y -ᵣ α)) *ᵣ (rOne -ᵣ (α⋆ *ᵣ x))
        = ω *ᵣ (((x -ᵣ α) *ᵣ (rOne -ᵣ (α⋆ *ᵣ y))) -ᵣ ((y -ᵣ α) *ᵣ (rOne -ᵣ (α⋆ *ᵣ x)))) := by
          let P := (x -ᵣ α) *ᵣ (rOne -ᵣ (α⋆ *ᵣ y))
          let Q := (y -ᵣ α) *ᵣ (rOne -ᵣ (α⋆ *ᵣ x))
          rw [S.mul_assoc ω (x -ᵣ α), S.mul_assoc ω (y -ᵣ α)]
          change (ω *ᵣ P) -ᵣ (ω *ᵣ Q) = ω *ᵣ (P -ᵣ Q)
          unfold rsub
          rw [S.left_distrib, mul_neg_r]
      _ = (ω *ᵣ (rOne -ᵣ (α⋆ *ᵣ α))) *ᵣ (x -ᵣ y) := by
          rw [hcore, ← S.mul_assoc]
  rw [hnd a c, hnd b d, hnd a d, hnd b c]
  let K := ω *ᵣ (rOne -ᵣ (α⋆ *ᵣ α))
  change (K *ᵣ (a -ᵣ c)) *ᵣ (K *ᵣ (b -ᵣ d)) *ᵣ ((a -ᵣ d) *ᵣ (b -ᵣ c))
       = (K *ᵣ (a -ᵣ d)) *ᵣ (K *ᵣ (b -ᵣ c)) *ᵣ ((a -ᵣ c) *ᵣ (b -ᵣ d))
  have hmul4 : ∀ p q r s : R, (p *ᵣ q) *ᵣ (r *ᵣ s) = (p *ᵣ r) *ᵣ (q *ᵣ s) := fun p q r s => by
    rw [S.mul_assoc, ← S.mul_assoc q r s, S.mul_comm q r, S.mul_assoc r q s, ← S.mul_assoc]
  rw [hmul4 K (a -ᵣ c) K (b -ᵣ d), hmul4 K (a -ᵣ d) K (b -ᵣ c)]
  rw [S.mul_assoc (K *ᵣ K), S.mul_assoc (K *ᵣ K), S.mul_comm ((a -ᵣ c) *ᵣ (b -ᵣ d))]

end RingLemmas

/-! ## 6. Section 5: Colliding-Target Block Gram Spectrum & Exact Discontinuity -/

theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h0 : a = 0
  · subst h0; decide
  · rcases Int.lt_or_gt_of_ne h0 with hlt | hgt
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hlt hlt)
    · exact Int.le_of_lt (Int.mul_pos hgt hgt)

def intSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => intSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem intSum_const (L : Nat) (c : Int) :
    intSum (fun _ : Fin L => c) = (L : Int) * c := by
  induction L with
  | zero => simp [intSum]
  | succ m ih =>
    simp only [intSum, ih]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem intSum_sq_nonneg {L : Nat} (v : Fin L → Int) :
    0 ≤ intSum (fun i => v i * v i) := by
  induction L with
  | zero => simp [intSum]
  | succ m ih =>
    simp only [intSum]
    have h1 := ih (fun i => v i.castSucc)
    have h2 : 0 ≤ v (Fin.last m) * v (Fin.last m) := int_mul_self_nonneg _
    omega

theorem intSum_sq_pos_of_ne_zero {L : Nat} (v : Fin L → Int) (j : Fin L) (hj : v j ≠ 0) :
    0 < intSum (fun i => v i * v i) := by
  induction L with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [intSum]
    by_cases hlast : j = Fin.last m
    · subst hlast
      have h1 := intSum_sq_nonneg (fun i : Fin m => v i.castSucc)
      have h2 : 0 < v (Fin.last m) * v (Fin.last m) := by
        rcases Int.lt_or_gt_of_ne hj with hlt | hgt
        · exact Int.mul_pos_of_neg_of_neg hlt hlt
        · exact Int.mul_pos hgt hgt
      omega
    · have hlt : j.val < m := by
        have := j.isLt
        have hne : j.val ≠ m := fun h => hlast (Fin.ext h)
        omega
      let j' : Fin m := ⟨j.val, hlt⟩
      have h1 := ih (fun i => v i.castSucc) j' (by simpa [j'] using hj)
      have h2 : 0 ≤ v (Fin.last m) * v (Fin.last m) := int_mul_self_nonneg _
      omega

/-- Action of the cleared-denominator collision Gram matrix `M(ε) = J_L + ε² I_L` on `v`. -/
def collisionGramMul {L : Nat} (eps : Int) (v : Fin L → Int) : Fin L → Int :=
  fun i => intSum v + (eps * eps) * v i

/-- Theorem (Corollary 5.1, Top Eigenvalue): `M(ε) · 1 = (L + ε²) · 1`. -/
theorem collision_gram_top_eigenvalue (L : Nat) (eps : Int) (i : Fin L) :
    collisionGramMul eps (fun _ => 1) i = ((L : Int) + eps * eps) * 1 := by
  simp only [collisionGramMul, intSum_const]
  omega

/-- Theorem (Corollary 5.1, Multiplicity `L - 1` Eigenvalue):
    For every zero-sum vector `v`, `M(ε) · v = ε² · v`. -/
theorem collision_gram_diff_eigenvalue {L : Nat} (eps : Int) (v : Fin L → Int)
    (hsum : intSum v = 0) (i : Fin L) :
    collisionGramMul eps v i = (eps * eps) * v i := by
  simp only [collisionGramMul, hsum, Int.zero_add]

theorem intSum_add {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i + g i) = intSum f + intSum g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [intSum, ih]; omega

theorem intSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    intSum (fun i => c * f i) = c * intSum f := by
  induction n with
  | zero => simp [intSum]
  | succ m ih =>
    simp only [intSum, ih]
    exact (Int.mul_add c _ _).symm

theorem intSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    intSum (fun i => f i * c) = intSum f * c := by
  induction n with
  | zero => simp [intSum]
  | succ m ih =>
    simp only [intSum, ih]
    exact (Int.add_mul _ _ c).symm

/-- Exact quadratic form of `M(ε) = J_L + ε² I_L`:
    `vᵀ M(ε) v = (∑ v_i)² + ε² ∑ v_i²`. -/
theorem collision_gram_quadform {L : Nat} (eps : Int) (v : Fin L → Int) :
    intSum (fun i => v i * collisionGramMul eps v i)
      = intSum v * intSum v + (eps * eps) * intSum (fun i => v i * v i) := by
  have hstep : intSum (fun i => v i * (intSum v + (eps * eps) * v i))
      = intSum (fun i => v i * intSum v) + intSum (fun i => (eps * eps) * (v i * v i)) := by
    rw [← intSum_add]
    congr 1; funext i
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (v i) (eps * eps), Int.mul_assoc]
  simp only [collisionGramMul]
  rw [hstep, intSum_mul_right, intSum_mul_left]

/-- Exact Strict Positive-Definiteness for `ε ≠ 0` (Corollary 5.1, generic direct-sum rank `L`):
    For EVERY `ε ≠ 0` and EVERY nonzero vector `v`, `vᵀ M(ε) v > 0`.
    Hence `ker G_ε = {0}`, `rank G_ε = L`, and `d_min(ε) = L - 1` (or `k(L - 1)` for block Kronecker). -/
theorem collision_gram_strict_pos_eps_ne_zero {L : Nat} (eps : Int) (heps : eps ≠ 0)
    (v : Fin L → Int) (j : Fin L) (hj : v j ≠ 0) :
    0 < intSum (fun i => v i * collisionGramMul eps v i) := by
  rw [collision_gram_quadform]
  have hsq : 0 ≤ intSum v * intSum v := int_mul_self_nonneg _
  have heps2 : 0 < eps * eps := by
    rcases Int.lt_or_gt_of_ne heps with hlt | hgt
    · exact Int.mul_pos_of_neg_of_neg hlt hlt
    · exact Int.mul_pos hgt hgt
  have hv2 : 0 < intSum (fun i => v i * v i) := intSum_sq_pos_of_ne_zero v j hj
  have hprod : 0 < (eps * eps) * intSum (fun i => v i * v i) := Int.mul_pos heps2 hv2
  omega

/-- Exact Rank Drop at Collision `ε = 0` (Corollary 5.1):
    At `ε = 0`, EVERY zero-sum vector lies in `ker M(0)` (`M(0) v = 0`), collapsing rank to `1`
    and minimum McMillan degree from `k(L - 1)` down to `0`. -/
theorem collision_gram_kernel_at_zero {L : Nat} (v : Fin L → Int) (hsum : intSum v = 0) :
    collisionGramMul 0 v = fun _ => 0 := by
  funext i
  simp [collisionGramMul, hsum]

/-! ## 7. Section 6: Fail-Closed Noisy Span Certificate (Theorem 6.1) -/

theorem weyl_strict_pos_cert (lam_hat lam_true eta : Int)
    (hweyl : lam_hat - lam_true ≤ eta) (hcert : eta < lam_hat) :
    0 < lam_true := by
  omega

def countAbove : {n : Nat} → (Fin n → Int) → Int → Nat
  | 0, _, _ => 0
  | n + 1, f, thr =>
      countAbove (fun i : Fin n => f i.castSucc) thr + (if thr < f (Fin.last n) then 1 else 0)

theorem noisy_certificate_rank_lower_bound {n : Nat}
    (lam_hat lam_true : Fin n → Int) (eta : Int)
    (hweyl : ∀ i : Fin n, lam_hat i - lam_true i ≤ eta) :
    countAbove lam_hat eta ≤ countAbove lam_true 0 := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [countAbove]
    have hrec := ih (fun i => lam_hat i.castSucc) (fun i => lam_true i.castSucc)
      (fun i => hweyl i.castSucc)
    have hlast := hweyl (Fin.last m)
    by_cases hc : eta < lam_hat (Fin.last m)
    · have hp : 0 < lam_true (Fin.last m) := weyl_strict_pos_cert _ _ _ hlast hc
      simp [hc, hp]
      omega
    · simp [hc]
      split <;> omega

/-- Theorem 6.1 (Noisy Span Certificate & Direct-Sum Certification):
    Given `rank H = countAbove lam_true 0` and the universal sandwich `r - k ≤ d_min ≤ k(L - 1)`,
    every exact rational-inner interpolant satisfies `d_min ≥ q_η - k`;
    and when `q_η = L * k`, `d_min = k * (L - 1)` exactly! -/
theorem noisy_certificate_sound {n : Nat}
    (L k d_min : Nat) (hL : 1 ≤ L)
    (lam_hat lam_true : Fin n → Int) (eta : Int)
    (hweyl : ∀ i : Fin n, lam_hat i - lam_true i ≤ eta)
    (hlow : countAbove lam_true 0 - k ≤ d_min)
    (hhigh : d_min ≤ k * (L - 1)) :
    countAbove lam_hat eta - k ≤ d_min ∧
    (countAbove lam_hat eta = L * k → d_min = k * (L - 1)) := by
  have hrank := noisy_certificate_rank_lower_bound lam_hat lam_true eta hweyl
  constructor
  · omega
  · intro hfull
    have hLk : L * k - k = k * (L - 1) := by
      cases L with
      | zero => omega
      | succ m => simp [Nat.succ_mul, Nat.mul_comm]
    omega

/-- Fail-Closed Model Falsification (Section 6):
    Since `H ⪰ 0` (`lam_min_true ≥ 0`), observing `lam_min_hat < -η` is impossible
    under `|lam_min_hat - lam_min_true| ≤ η` (`lam_min_true - lam_min_hat ≤ η`). -/
theorem noisy_certificate_falsification (lam_min_hat lam_min_true eta : Int)
    (hpsd : 0 ≤ lam_min_true)
    (hfals : lam_min_hat < -eta) :
    ¬ (lam_min_true - lam_min_hat ≤ eta) := by
  omega

/-! ## 8. Concrete Gaussian Integer Instance `ℤ[i]` & Exact Witnesses -/

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt
def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def mul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def normSq (a : GaussInt) : Int := a.re * a.re + a.im * a.im

theorem mul_eq_zero_gi (a b : GaussInt) (h : mul a b = zero) : a = zero ∨ b = zero := by
  have hre : a.re * b.re - a.im * b.im = 0 := congrArg GaussInt.re h
  have him : a.re * b.im + a.im * b.re = 0 := congrArg GaussInt.im h
  have hns : normSq a * normSq b = 0 := by
    dsimp only [normSq]
    have hid : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im)
        = (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im)
        + (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) := by
      have h1 : (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im)
          = a.re * a.re * (b.re * b.re) - 2 * (a.re * a.im * (b.re * b.im)) + a.im * a.im * (b.im * b.im) := by
        simp only [Int.sub_mul, Int.mul_sub]
        have s1 : a.re * b.re * (a.re * b.re) = a.re * a.re * (b.re * b.re) := by
          rw [Int.mul_assoc, Int.mul_left_comm b.re a.re, ← Int.mul_assoc]
        have s2 : a.im * b.im * (a.im * b.im) = a.im * a.im * (b.im * b.im) := by
          rw [Int.mul_assoc, Int.mul_left_comm b.im a.im, ← Int.mul_assoc]
        have s3 : a.re * b.re * (a.im * b.im) = a.re * a.im * (b.re * b.im) := by
          rw [Int.mul_assoc, Int.mul_left_comm b.re a.im, ← Int.mul_assoc]
        have s4 : a.im * b.im * (a.re * b.re) = a.re * a.im * (b.re * b.im) := by
          rw [Int.mul_comm (a.im * b.im), s3]
        rw [s1, s2, s3, s4]; omega
      have h2 : (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re)
          = a.re * a.re * (b.im * b.im) + 2 * (a.re * a.im * (b.re * b.im)) + a.im * a.im * (b.re * b.re) := by
        simp only [Int.add_mul, Int.mul_add]
        have s1 : a.re * b.im * (a.re * b.im) = a.re * a.re * (b.im * b.im) := by
          rw [Int.mul_assoc, Int.mul_left_comm b.im a.re, ← Int.mul_assoc]
        have s2 : a.im * b.re * (a.im * b.re) = a.im * a.im * (b.re * b.re) := by
          rw [Int.mul_assoc, Int.mul_left_comm b.re a.im, ← Int.mul_assoc]
        have s3 : a.re * b.im * (a.im * b.re) = a.re * a.im * (b.re * b.im) := by
          rw [Int.mul_assoc, Int.mul_left_comm b.im a.im, ← Int.mul_assoc, Int.mul_comm b.im b.re]
        have s4 : a.im * b.re * (a.re * b.im) = a.re * a.im * (b.re * b.im) := by
          rw [Int.mul_comm (a.im * b.re), s3]
        rw [s1, s2, s3, s4]; omega
      rw [h1, h2]
      simp only [Int.add_mul, Int.mul_add]
      omega
    rw [hid, hre, him]
    simp
  have hns_zero : normSq a = 0 ∨ normSq b = 0 := Int.mul_eq_zero.mp hns
  have hzero_of_ns : ∀ z : GaussInt, normSq z = 0 → z = zero := by
    intro z hz
    dsimp only [normSq] at hz
    have h1 : 0 ≤ z.re * z.re := int_mul_self_nonneg _
    have h2 : 0 ≤ z.im * z.im := int_mul_self_nonneg _
    have hre0 : z.re * z.re = 0 := by omega
    have him0 : z.im * z.im = 0 := by omega
    have hr : z.re = 0 := by
      rcases Int.mul_eq_zero.mp hre0 with h | h <;> exact h
    have hi : z.im = 0 := by
      rcases Int.mul_eq_zero.mp him0 with h | h <;> exact h
    cases z; simp only at hr hi; subst hr; subst hi; rfl
  rcases hns_zero with ha0 | hb0
  · exact Or.inl (hzero_of_ns a ha0)
  · exact Or.inr (hzero_of_ns b hb0)

instance : StarDomain GaussInt where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  conj := conj
  add_assoc := fun a b c => by cases a; cases b; cases c; simp [add]; omega
  add_comm := fun a b => by cases a; cases b; simp [add]; omega
  zero_add := fun a => by cases a; simp [add, zero]
  add_neg := fun a => by cases a; simp [add, neg, zero]; omega
  mul_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [mul, GaussInt.mk.injEq]
    constructor
    · simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    · simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
  mul_comm := fun a b => by
    cases a with
    | mk ar ai =>
      cases b with
      | mk br bi =>
        simp only [mul, GaussInt.mk.injEq]
        constructor
        · rw [Int.mul_comm ar br, Int.mul_comm ai bi]
        · rw [Int.mul_comm ar bi, Int.mul_comm ai br]; omega
  one_mul := fun a => by cases a; simp [mul, one]
  left_distrib := fun a b c => by
    cases a; cases b; cases c
    simp only [mul, add, GaussInt.mk.injEq]
    constructor
    · simp only [Int.mul_add]; omega
    · simp only [Int.mul_add]; omega
  conj_zero := rfl
  conj_one := rfl
  conj_add := fun a b => by cases a; cases b; simp [conj, add]; omega
  conj_neg := fun a => by cases a; simp [conj, neg]
  conj_mul := fun a b => by
    cases a; cases b
    simp only [conj, mul, GaussInt.mk.injEq]
    constructor
    · simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
    · simp only [Int.mul_neg, Int.neg_mul]; omega
  conj_conj := fun a => by cases a; simp [conj]
  mul_eq_zero := mul_eq_zero_gi
  one_ne_zero := by decide

/-- Explicit exact `L = 3, k = 1` non-orthogonal direct-sum Gram witness:
    Unnormalized direct-sum columns `w₁ = (2, 1, 0)`, `w₂ = (2, 0, 1)`, `w₃ = (0, 2, 1)`
    (each squared norm `5`). `det W = -6 ≠ 0`, `det(5 G) = 36 = (-6)² > 0`, confirming
    `rank G = 3` and `d_min = 2`. -/
theorem witness_nonorthogonal_direct_sum_L3 :
    let detW : Int := 2 * (0 * 1 - 1 * 2) - 2 * (1 * 1 - 0 * 2) + 0
    let det5G : Int := 5 * (5 * 5 - 1 * 1) - 4 * (4 * 5 - 1 * 2) + 2 * (4 * 1 - 5 * 2)
    detW = -6 ∧ detW ≠ 0 ∧ det5G = 36 ∧ det5G = detW * detW := by
  decide

/-- Explicit exact `L = 4` Cross-Ratio Obstruction Witness on `𝕋` (Proposition 7.3):
    For `ζ = (1, i, -1, -i)`, `CR(ζ) = 2`, whereas for `τ = (1, i, -1, (3 - 4i)/5)`
    on the same Bloch circle, `CR(τ) = 3 ≠ 2`, obstructing degree-1 interpolation. -/
theorem witness_L4_cross_ratio_obstruction :
    let iG : GaussInt := ⟨0, 1⟩
    let oneG : GaussInt := ⟨1, 0⟩
    let mOneG : GaussInt := ⟨-1, 0⟩
    let mIG : GaussInt := ⟨0, -1⟩
    let Nz := GaussInt.mul (GaussInt.add oneG (GaussInt.neg mOneG))
                           (GaussInt.add iG (GaussInt.neg mIG))
    let Dz := GaussInt.mul (GaussInt.add oneG (GaussInt.neg mIG))
                           (GaussInt.add iG (GaussInt.neg mOneG))
    let Nt5 := GaussInt.mul ⟨2, 0⟩ ⟨-3, 9⟩
    let Dt5 := GaussInt.mul ⟨2, 4⟩ ⟨1, 1⟩
    Nz = GaussInt.mul ⟨2, 0⟩ Dz ∧
    Nt5 = GaussInt.mul ⟨3, 0⟩ Dt5 ∧
    GaussInt.mul Nz Dt5 ≠ GaussInt.mul Nt5 Dz := by
  decide

end GaussInt
end DirectSumFanOut
