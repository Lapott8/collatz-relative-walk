/-
  The relative walk of two orbits of a Collatz-type map on the Gaussian integers:
  machine-checked parts. Lean 4.33, no Mathlib. To check:  lean relative_walk.lean

  Part A (any commutative ring): one step of the relative walk (Lemma 2.2), the digit
          lemma (Lemma 2.1: two points have the same first k digits exactly when they are
          congruent modulo beta^k, and every string of digits occurs), equivariance and mirror pairs (Proposition 2.5).
  Part B (beta = 2+i, the rule of Example 2.6): the rule is well defined, it commutes
          with z -> -z, the pair (x, x+n) follows the finite chain of states, and the
          chain is absorbed at "merged" with probability 185/1033 for n = 1
          (393/1033, 555/1033, 663/1033 for n = i, 1+i, 2), with an explicit rate; the same
          count for starting points, one in each of the 5^k classes modulo beta^k.
  Part C: the integer arithmetic of the certificate of Proposition 4.2.
  Part D (any rule on a commutative ring): Proposition 3.3. If one multiplier is a unit and
          the others are a unit times a fixed non-unit m, then among the q^k classes modulo
          beta^k at least q^k / (q sqrt k) have a pair (z, z+n) that is not merged after
          k steps (Rule.rank_one_lower).
  Part E: Proposition 3.2. If all multipliers are a unit times a fixed m, the pair follows
          an automaton with states (rho, delta) in the ring (Rule.pst_spec); if the states
          stay in a finite list, the classes that are not merged but can still merge decay
          geometrically (Rule.unit_ratio_decay, Rule.unit_ratio_dead); on the Gaussian
          integers with |m| < |beta| the states with rho a unit and |delta| <= B are such a
          list (G.unit_ratio_closed, G.unit_ratio).
  Part F: the hypotheses of Parts D and E are met by the 3x+1 map on the integers
          (collatz_rank_one) and by the rule of Example 2.6 (G.mirror_unit_ratio).

  Part G: Proposition 4.2 without Sylvester's criterion: the two matrices C_h are positive
          definite by explicit sums of squares (Cert.posdef); its hypotheses: multipliers
          congruent to 1 modulo beta, contraction on average, (H2), rank 4
          (G.M4_congr_one, G.M4_contracts, G.M4_H2, G.rank_four); and the finite core of
          Lemma 3.1 for beta = 2+i (G.shift_sum).

  Part H: Theorem 4.1 (the finite criterion, rank three or more). For any rule on a
          commutative ring with multipliers coprime to beta and finitely many classes, if the
          criterion holds for blocks of k steps then there is D with: at every time t at
          least one class out of D has a pair (z, z+n) that is not in the state (1,0)
          (Rule.rank_three). Lemma 3.1 for any rule (Rule.disp_sum_zero). The proof uses a
          rational potential in place of |z|^(-alpha) and no real numbers.
          If all multipliers are independent, the criterion holds by itself
          (Rule.independent_shift, Rule.independent_field).
          From end to end: the rule of Proposition 4.2 (G.prop_4_2); a rule of rank exactly
          three on the Gaussian integers, multipliers 1, -1-i, -3i, -2+i, 2i, beta = 2+i
          (G.rank_three_rule); a rule of rank three on the ordinary integers, multipliers
          1, 6, 11, 16, 1, beta = 5 (Z5.integers_never).

  NOT formalised here (hand proofs in the paper): densities in large squares of the plane,
  Theorem 2.3 for a general rule, Theorem 4.3 (the 120 random rules, checked in Python),
  Section 5 (real and complex starting points). In Theorem 4.1, by hand: from a real matrix Q
  to an integer one, and the labels from the quotient of the ratio group by its torsion.
-/
/-- Gaussian integers re + im*i -/
@[ext] structure G where
  re : Int
  im : Int
deriving DecidableEq, Repr
namespace G
instance (n : Nat) : OfNat G n := ⟨⟨n,0⟩⟩
instance : NatCast G := ⟨fun n => ⟨n,0⟩⟩
instance : IntCast G := ⟨fun n => ⟨n,0⟩⟩
instance : Add G := ⟨fun a b => ⟨a.re+b.re, a.im+b.im⟩⟩
instance : Neg G := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub G := ⟨fun a b => ⟨a.re-b.re, a.im-b.im⟩⟩
instance : Mul G := ⟨fun a b => ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩⟩
@[simp] theorem re_0 : (0 : G).re = 0 := rfl
@[simp] theorem im_0 : (0 : G).im = 0 := rfl
@[simp] theorem re_1 : (1 : G).re = 1 := rfl
@[simp] theorem im_1 : (1 : G).im = 0 := rfl
@[simp] theorem re_2 : (2 : G).re = 2 := rfl
@[simp] theorem im_2 : (2 : G).im = 0 := rfl
@[simp] theorem re_3 : (3 : G).re = 3 := rfl
@[simp] theorem im_3 : (3 : G).im = 0 := rfl
@[simp] theorem natCast_re (n : Nat) : (n : G).re = n := rfl
@[simp] theorem natCast_im (n : Nat) : (n : G).im = 0 := rfl
@[simp] theorem add_re (a b : G) : (a+b).re = a.re+b.re := rfl
@[simp] theorem add_im (a b : G) : (a+b).im = a.im+b.im := rfl
@[simp] theorem sub_re (a b : G) : (a-b).re = a.re-b.re := rfl
@[simp] theorem sub_im (a b : G) : (a-b).im = a.im-b.im := rfl
@[simp] theorem neg_re (a : G) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : G) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : G) : (a*b).re = a.re*b.re-a.im*b.im := rfl
@[simp] theorem mul_im (a b : G) : (a*b).im = a.re*b.im+a.im*b.re := rfl
def npow (a : G) : Nat → G
  | 0 => 1
  | n+1 => npow a n * a
instance : HPow G Nat G := ⟨npow⟩
instance : SMul Nat G := ⟨fun n a => (n:G)*a⟩
instance : SMul Int G := ⟨fun n a => (n:G)*a⟩
instance : Lean.Grind.CommRing G where
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> omega
  add_assoc a b c := by ext <;> simp <;> omega
  mul_assoc a b c := by ext <;> simp <;> grind
  mul_one a := by ext <;> simp
  one_mul a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> grind
  right_distrib a b c := by ext <;> simp <;> grind
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  pow_zero a := rfl
  pow_succ a n := rfl
  neg_add_cancel a := by ext <;> simp <;> omega
  sub_eq_add_neg a b := by ext <;> simp <;> omega
  neg_zsmul i a := by
    ext
    · show (-i)*a.re - 0*a.im = -(i*a.re-0*a.im); grind
    · show (-i)*a.im + 0*a.re = -(i*a.im+0*a.re); grind
  mul_comm a b := by ext <;> simp <;> grind
end G

/-! ## Part A. Abstract statements -/

/-- `iter f k a` applies `f` to `a` exactly `k` times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | k+1, a => f (iter f k a)

/-- Powers of `b` by recursion. -/
def pw {R : Type} [Lean.Grind.CommRing R] (b : R) : Nat → R
  | 0 => 1
  | k+1 => b * pw b k

section Abstract
variable {R : Type} [Lean.Grind.CommRing R]

theorem pw_zero (b : R) : pw b 0 = 1 := rfl
theorem pw_succ (b : R) (k : Nat) : pw b (k+1) = b * pw b k := rfl

/-- Lemma 2.2, one step, without denominators. If `Q*y = P*x + D` (that is `y = (P/Q) x + D/Q`)
and `x' = (Mx*x + ax)/β`, `y' = (My*y + ay)/β`, then `(Q*Mx)*y' = (P*My)*x' + D'` with
`β*D' = Mx*My*D + Q*Mx*ay - P*My*ax`. -/
theorem relative_walk_step (β Q P D Mx My ax ay x y x' y' : R)
    (h : Q * y = P * x + D) (hx : β * x' = Mx * x + ax) (hy : β * y' = My * y + ay) :
    β * (Q * Mx * y' - P * My * x') = Mx * My * D + Q * Mx * ay - P * My * ax := by
  have e : β * (Q * Mx * y' - P * My * x') = Q * Mx * (β * y') - P * My * (β * x') := by grind
  rw [e, hx, hy]
  have e2 : Q * Mx * (My * y + ay) - P * My * (Mx * x + ax)
      = Mx * My * (Q * y) - Mx * My * (P * x) + Q * Mx * ay - P * My * ax := by grind
  rw [e2, h]
  grind

/-- If the two orbits have met while the state is `(P/Q, D/Q)`, then `(Q - P) * x = D`:
with `P = Q` this forces `D = 0`, otherwise it fixes `x`. -/
theorem merged_forces (Q P D x y : R) (h : Q * y = P * x + D) (hxy : y = x) :
    (Q - P) * x = D := by
  subst hxy
  grind

/-- One step when all multipliers are a unit times a fixed `U` (used for Example 2.6). -/
theorem unit_step (β U σ τ ρ δ x y A B p q : R)
    (hA : β * A = σ * U * y + p) (hB : β * B = τ * U * x + q)
    (hy : y = ρ * x + δ) (hτ : τ * τ = 1) :
    σ * U * δ + p - σ * ρ * τ * q = β * (A - σ * ρ * τ * B) := by
  subst hy
  have e : β * (A - σ * ρ * τ * B) = β * A - σ * ρ * τ * (β * B) := by grind
  rw [e, hA, hB]
  have e2 : σ * U * (ρ * x + δ) + p - σ * ρ * τ * (τ * U * x + q)
      = σ * U * δ + p - σ * ρ * τ * q + σ * ρ * U * x * (1 - τ * τ) := by grind
  rw [e2, hτ]
  grind

/-- Proposition 2.5, second half: a map that commutes with `W` keeps mirror pairs. -/
theorem mirror_orbit (T : R → R) (W : R) (hW : ∀ z, T (W * z) = W * T z) (x : R) :
    ∀ k : Nat, iter T k (W * x) = W * iter T k x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show T (iter T k (W * x)) = W * T (iter T k x)
    rw [ih, hW]

end Abstract

/-- A Collatz-type rule `T z = (M_c z + a_c)/β`, `c` the class of `z` modulo `β`,
with multipliers coprime to `β` (hypothesis (H1) of the paper). -/
structure Rule (R C : Type) [Lean.Grind.CommRing R] where
  β : R
  cl : R → C
  T : R → R
  M : C → R
  a : C → R
  cancel : ∀ x y : R, β * x = β * y → x = y
  cl_add : ∀ z w : R, cl (z + β * w) = cl z
  cl_eq : ∀ z z' : R, cl z = cl z' → ∃ w : R, z' = z + β * w
  spec : ∀ z : R, β * T z = M (cl z) * z + a (cl z)
  coprime : ∀ c : C, ∃ u v : R, u * M c + v * β = 1

namespace Rule
variable {R C : Type} [Lean.Grind.CommRing R] (S : Rule R C)

/-- The rule is local: changing `z` by `β*u` changes `T z` by `M_c * u`. -/
theorem T_local (z u : R) : S.T (z + S.β * u) = S.T z + S.M (S.cl z) * u := by
  apply S.cancel
  have h1 := S.spec (z + S.β * u)
  rw [S.cl_add] at h1
  have e : S.β * (S.T z + S.M (S.cl z) * u) = S.β * S.T z + S.β * (S.M (S.cl z) * u) := by grind
  rw [h1, e, S.spec z]
  grind

/-- Proposition 2.5, first half: a symmetry of the multipliers and added terms is a
symmetry of the map. -/
theorem equivariant (W : R) (hM : ∀ z, S.M (S.cl (W * z)) = S.M (S.cl z))
    (ha : ∀ z, S.a (S.cl (W * z)) = W * S.a (S.cl z)) (z : R) : S.T (W * z) = W * S.T z := by
  apply S.cancel
  have h1 := S.spec (W * z)
  rw [hM, ha] at h1
  have e : S.β * (W * S.T z) = W * (S.β * S.T z) := by grind
  rw [h1, e, S.spec z]
  grind

theorem pw_cancel (k : Nat) : ∀ x y : R, pw S.β k * x = pw S.β k * y → x = y := by
  induction k with
  | zero =>
    intro x y h
    rw [pw_zero] at h
    grind
  | succ k ih =>
    intro x y h
    rw [pw_succ] at h
    apply ih
    apply S.cancel
    grind

theorem coprime_pw (c : C) (k : Nat) : ∃ u v : R, u * S.M c + v * pw S.β k = 1 := by
  induction k with
  | zero => exact ⟨0, 1, by rw [pw_zero]; grind⟩
  | succ k ih =>
    obtain ⟨u1, v1, h⟩ := ih
    obtain ⟨u, v, h'⟩ := S.coprime c
    refine ⟨u1 * u * S.M c + u1 * v * S.β + v1 * pw S.β k * u, v1 * v, ?_⟩
    rw [pw_succ]
    have e : (u1 * u * S.M c + u1 * v * S.β + v1 * pw S.β k * u) * S.M c
          + v1 * v * (S.β * pw S.β k)
        = (u1 * S.M c + v1 * pw S.β k) * (u * S.M c + v * S.β) := by grind
    rw [e, h, h']
    grind

theorem dvd_of_mul (c : C) (k : Nat) (u w : R) (h : S.M c * u = pw S.β k * w) :
    ∃ s : R, u = pw S.β k * s := by
  obtain ⟨u1, v1, h1⟩ := S.coprime_pw c k
  refine ⟨u1 * w + v1 * u, ?_⟩
  have e2 : pw S.β k * (u1 * w + v1 * u) = u1 * (pw S.β k * w) + v1 * pw S.β k * u := by grind
  rw [e2, ← h]
  have e3 : u1 * (S.M c * u) + v1 * pw S.β k * u = (u1 * S.M c + v1 * pw S.β k) * u := by grind
  rw [e3, h1]
  grind

/-- `agree k z z'`: the orbits of `z` and `z'` have the same first `k` digits (classes). -/
def agree : Nat → R → R → Prop
  | 0, _, _ => True
  | k+1, z, z' => S.cl z = S.cl z' ∧ agree k (S.T z) (S.T z')

theorem agree_succ (k : Nat) (z z' : R) :
    S.agree (k+1) z z' ↔ (S.cl z = S.cl z' ∧ S.agree k (S.T z) (S.T z')) := Iff.rfl

theorem agree_of_congr : ∀ (k : Nat) (z w : R), S.agree k z (z + pw S.β k * w) := by
  intro k
  induction k with
  | zero => intro z w; exact True.intro
  | succ k ih =>
    intro z w
    have e : z + pw S.β (k+1) * w = z + S.β * (pw S.β k * w) := by rw [pw_succ]; grind
    rw [e]
    refine (S.agree_succ k z _).mpr ⟨(S.cl_add z _).symm, ?_⟩
    rw [S.T_local]
    have e2 : S.M (S.cl z) * (pw S.β k * w) = pw S.β k * (S.M (S.cl z) * w) := by grind
    rw [e2]
    exact ih _ _

theorem congr_of_agree : ∀ (k : Nat) (z z' : R), S.agree k z z' →
    ∃ w : R, z' = z + pw S.β k * w := by
  intro k
  induction k with
  | zero =>
    intro z z' _
    exact ⟨z' - z, by rw [pw_zero]; grind⟩
  | succ k ih =>
    intro z z' h
    obtain ⟨hc, hrest⟩ := (S.agree_succ k z z').mp h
    obtain ⟨u, hu⟩ := S.cl_eq z z' hc
    subst hu
    rw [S.T_local] at hrest
    obtain ⟨w', hw'⟩ := ih _ _ hrest
    have hm : S.M (S.cl z) * u = pw S.β k * w' := by grind
    obtain ⟨s, hs⟩ := S.dvd_of_mul (S.cl z) k u w' hm
    exact ⟨s, by rw [hs, pw_succ]; grind⟩

/-- Lemma 2.1 (digits): the first `k` digits of `z` and `z'` coincide if and only if
`z' ≡ z` modulo `β^k`. -/
theorem digits_iff (k : Nat) (z z' : R) :
    S.agree k z z' ↔ ∃ w : R, z' = z + pw S.β k * w := by
  constructor
  · exact S.congr_of_agree k z z'
  · intro ⟨w, hw⟩
    rw [hw]
    exact S.agree_of_congr k z w

/-! ### Counting: the digit map is onto, so `β^k` has exactly `q^k` classes, one per string -/

/-- The first `k` digits of `z`, as a list. -/
def digits : Nat → R → List C
  | 0, _ => []
  | k+1, z => S.cl z :: digits k (S.T z)

theorem agree_iff_digits : ∀ (k : Nat) (z z' : R),
    S.agree k z z' ↔ S.digits k z = S.digits k z' := by
  intro k
  induction k with
  | zero => intro z z'; exact ⟨fun _ => rfl, fun _ => True.intro⟩
  | succ k ih =>
    intro z z'
    rw [S.agree_succ, ih]
    show _ ↔ S.cl z :: S.digits k (S.T z) = S.cl z' :: S.digits k (S.T z')
    rw [List.cons.injEq]

/-- Any first digit can be put in front of any string of digits. -/
theorem digits_lift (k : Nat) (z0 z' : R) :
    ∃ z : R, S.cl z = S.cl z0 ∧ S.digits k (S.T z) = S.digits k z' := by
  obtain ⟨u, v, h⟩ := S.coprime_pw (S.cl z0) k
  refine ⟨z0 + S.β * (u * (z' - S.T z0)), S.cl_add _ _, ?_⟩
  rw [S.T_local]
  have e : S.T z0 + S.M (S.cl z0) * (u * (z' - S.T z0))
      = z' + pw S.β k * (-(v * (z' - S.T z0))) := by
    have e1 : S.M (S.cl z0) * (u * (z' - S.T z0))
        = (u * S.M (S.cl z0) + v * pw S.β k) * (z' - S.T z0)
          - pw S.β k * (v * (z' - S.T z0)) := by grind
    rw [e1, h]
    grind
  rw [e]
  exact ((S.agree_iff_digits k _ _).mp (S.agree_of_congr k z' _)).symm

theorem iter_succ' {α : Type} (f : α → α) : ∀ (k : Nat) (a : α),
    iter f (k+1) a = iter f k (f a) := by
  intro k
  induction k with
  | zero => intro a; rfl
  | succ k ih =>
    intro a
    show f (iter f (k+1) a) = f (iter f k (f a))
    rw [ih]

theorem digits_snoc : ∀ (k : Nat) (z : R),
    S.digits (k+1) z = S.digits k z ++ [S.cl (iter S.T k z)] := by
  intro k
  induction k with
  | zero => intro z; rfl
  | succ k ih =>
    intro z
    show S.cl z :: S.digits (k+1) (S.T z) = S.cl z :: (S.digits k (S.T z) ++ _)
    rw [ih, iter_succ']

/-- All strings of length `k` over the alphabet `cs`. -/
def strings (cs : List C) : Nat → List (List C)
  | 0 => [[]]
  | k+1 => cs.flatMap (fun c => (strings cs k).map (fun l => c :: l))

theorem length_flatMap_const {α γ : Type} (f : α → List γ) (m : Nat) : ∀ cs : List α,
    (∀ c ∈ cs, (f c).length = m) → (cs.flatMap f).length = cs.length * m := by
  intro cs
  induction cs with
  | nil => intro _; simp
  | cons c cs ih =>
    intro h
    rw [List.flatMap_cons, List.length_append, h c (by simp),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul]
    omega

theorem strings_length (cs : List C) : ∀ k : Nat,
    (strings cs k).length = cs.length ^ k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show (cs.flatMap (fun c => (strings cs k).map (fun l => c :: l))).length = _
    rw [length_flatMap_const _ (cs.length ^ k) cs (fun c _ => by rw [List.length_map, ih]),
      Nat.pow_succ, Nat.mul_comm]

theorem strings_nodup (cs : List C) (h : cs.Pairwise (· ≠ ·)) : ∀ k : Nat,
    (strings cs k).Pairwise (· ≠ ·) := by
  intro k
  induction k with
  | zero => exact List.pairwise_singleton _ _
  | succ k ih =>
    show (cs.flatMap (fun c => (strings cs k).map (fun l => c :: l))).Pairwise (· ≠ ·)
    rw [List.pairwise_flatMap]
    constructor
    · intro c _
      rw [List.pairwise_map]
      exact ih.imp (fun hne he => hne (List.cons.inj he).2)
    · refine h.imp ?_
      intro c c' hne x hx y hy he
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨l', _, rfl⟩ := List.mem_map.mp hy
      exact hne (List.cons.inj he).1

theorem digits_mem (cs : List C) (h : ∀ z, S.cl z ∈ cs) : ∀ (k : Nat) (z : R),
    S.digits k z ∈ strings cs k := by
  intro k
  induction k with
  | zero => intro z; exact List.mem_singleton.mpr rfl
  | succ k ih =>
    intro z
    exact List.mem_flatMap.mpr ⟨S.cl z, h z, List.mem_map.mpr ⟨_, ih _, rfl⟩⟩

/-- Every string of digits occurs. -/
theorem digits_onto (cs : List C) (h : ∀ c ∈ cs, ∃ z, S.cl z = c) : ∀ (k : Nat),
    ∀ l ∈ strings cs k, ∃ z, S.digits k z = l := by
  intro k
  induction k with
  | zero => intro l hl; exact ⟨0, (List.mem_singleton.mp hl).symm⟩
  | succ k ih =>
    intro l hl
    obtain ⟨c, hc, hl'⟩ := List.mem_flatMap.mp hl
    obtain ⟨l', hl'', rfl⟩ := List.mem_map.mp hl'
    obtain ⟨z', hz'⟩ := ih l' hl''
    obtain ⟨z0, hz0⟩ := h c hc
    obtain ⟨z, h1, h2⟩ := S.digits_lift k z0 z'
    refine ⟨z, ?_⟩
    show S.cl z :: S.digits k (S.T z) = c :: l'
    rw [h1, h2, hz0, hz']

theorem exists_preimages {α γ : Type} (f : α → γ) : ∀ ls : List γ,
    (∀ l ∈ ls, ∃ a, f a = l) → ∃ L : List α, L.map f = ls := by
  intro ls
  induction ls with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons l ls ih =>
    intro h
    obtain ⟨a, ha⟩ := h l (by simp)
    obtain ⟨L, hL⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨a :: L, by rw [List.map_cons, ha, hL]⟩

/-- Lemma 2.1, complete. If `cs` lists the classes modulo `β` without repetition, there is a
list `L` of `q^k` points (`q` the number of classes) that meets every class modulo `β^k`
exactly once, and whose digit strings are all the strings of length `k`, each once. -/
theorem complete_system (cs : List C) (h1 : ∀ z, S.cl z ∈ cs)
    (h2 : ∀ c ∈ cs, ∃ z, S.cl z = c) (h3 : cs.Pairwise (· ≠ ·)) (k : Nat) :
    ∃ L : List R, L.map (S.digits k) = strings cs k ∧ L.length = cs.length ^ k ∧
      (∀ z : R, ∃ x ∈ L, ∃ w : R, z = x + pw S.β k * w) ∧
      L.Pairwise (fun x y => ¬ ∃ w : R, y = x + pw S.β k * w) := by
  obtain ⟨L, hL⟩ := exists_preimages (S.digits k) (strings cs k) (S.digits_onto cs h2 k)
  refine ⟨L, hL, ?_, ?_, ?_⟩
  · rw [← strings_length cs k, ← hL, List.length_map]
  · intro z
    have hm := S.digits_mem cs h1 k z
    rw [← hL] at hm
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
    exact ⟨x, hx, (S.digits_iff k x z).mp ((S.agree_iff_digits k x z).mpr he)⟩
  · have hn := strings_nodup cs h3 k
    rw [← hL, List.pairwise_map] at hn
    refine hn.imp ?_
    intro x y hne hw
    exact hne ((S.agree_iff_digits k x y).mp ((S.digits_iff k x y).mpr hw))

end Rule

/-- Powers of an integer. -/
def ip (b : Int) : Nat → Int
  | 0 => 1
  | k+1 => b * ip b k

theorem ip_nonneg (b : Int) (hb : 0 ≤ b) : ∀ k : Nat, 0 ≤ ip b k := by
  intro k
  induction k with
  | zero => show (0 : Int) ≤ 1; decide
  | succ k ih => exact Int.mul_nonneg hb ih

theorem decay_alg (u0 u1 u2 u3 u4 g0 g1 g2 g3 g4 g p q : Int)
    (h0 : u0 * p ≤ g0 * q) (h1 : u1 * p ≤ g1 * q) (h2 : u2 * p ≤ g2 * q)
    (h3 : u3 * p ≤ g3 * q) (h4 : u4 * p ≤ g4 * q)
    (hg : 100 * (g0 + g1 + g2 + g3 + g4) ≤ 342 * g) (hq : 0 ≤ q) :
    (u0 + u1 + u2 + u3 + u4) * (100 * p) ≤ g * (342 * q) := by
  have hm := Int.mul_le_mul_of_nonneg_right hg hq
  have e1 : (u0 + u1 + u2 + u3 + u4) * (100 * p)
      = 100 * (u0 * p) + 100 * (u1 * p) + 100 * (u2 * p) + 100 * (u3 * p) + 100 * (u4 * p) := by
    grind
  have e2 : 100 * (g0 + g1 + g2 + g3 + g4) * q
      = 100 * (g0 * q) + 100 * (g1 * q) + 100 * (g2 * q) + 100 * (g3 * q) + 100 * (g4 * q) := by
    grind
  have e3 : g * (342 * q) = 342 * (g * q) := by grind
  have e4 : 342 * g * q = 342 * (g * q) := by grind
  rw [e1, e3]
  rw [e2, e4] at hm
  omega

/-! ## Part B. The rule of Example 2.6 (β = 2+i, multipliers ±(1+i)) -/

namespace G

def β : G := ⟨2, 1⟩
@[simp] theorem β_re : β.re = 2 := rfl
@[simp] theorem β_im : β.im = 1 := rfl

/-- Class of `z` modulo `2+i`, as a number in `{0,1,2,3,4}` (`i ↦ 3`). -/
def cl (z : G) : Int := (z.re + 3 * z.im) % 5

/-- Division by `2+i` (exact when the class is 0). -/
def divB (z : G) : G := ⟨(2 * z.re + z.im) / 5, (2 * z.im - z.re) / 5⟩
@[simp] theorem divB_re (z : G) : (divB z).re = (2 * z.re + z.im) / 5 := rfl
@[simp] theorem divB_im (z : G) : (divB z).im = (2 * z.im - z.re) / 5 := rfl

theorem divB_mul (w : G) : divB (β * w) = w := by
  ext <;> simp <;> omega

theorem beta_mul_divB (d : G) (h : (d.re + 3 * d.im) % 5 = 0) : β * divB d = d := by
  ext <;> simp <;> omega

theorem beta_cancel (x y : G) (h : β * x = β * y) : x = y := by
  have h1 := congrArg G.re h
  have h2 := congrArg G.im h
  simp at h1 h2
  ext <;> omega

theorem cl_add_mul (z w : G) : cl (z + β * w) = cl z := by
  simp [cl] <;> omega

theorem cl_eq_imp (z z' : G) (h : cl z = cl z') : ∃ w : G, z' = z + β * w := by
  refine ⟨divB (z' - z), ?_⟩
  have h' : (z.re + 3 * z.im) % 5 = (z'.re + 3 * z'.im) % 5 := h
  have hd : ((z' - z).re + 3 * (z' - z).im) % 5 = 0 := by
    show ((z'.re - z.re) + 3 * (z'.im - z.im)) % 5 = 0
    omega
  rw [beta_mul_divB _ hd]
  ext <;> simp <;> omega

theorem cl_range (z : G) : cl z = 0 ∨ cl z = 1 ∨ cl z = 2 ∨ cl z = 3 ∨ cl z = 4 := by
  have h : cl z = (z.re + 3 * z.im) % 5 := rfl
  omega

def U : G := ⟨1, 1⟩
/-- The sign of the multiplier: `-1` on the classes 2 and 3 (those of `-i` and `i`). -/
def sgn (c : Int) : G := if c = 2 ∨ c = 3 then -1 else 1
/-- Multipliers `±(1+i)`. -/
def Mm (c : Int) : G := sgn c * U
/-- Added terms `0, 1, i, -i, -1`. -/
def aa (c : Int) : G :=
  if c = 1 then ⟨1, 0⟩ else if c = 2 then ⟨0, 1⟩ else if c = 3 then ⟨0, -1⟩
  else if c = 4 then ⟨-1, 0⟩ else ⟨0, 0⟩
/-- The map of Example 2.6. -/
def T (z : G) : G := divB (Mm (cl z) * z + aa (cl z))

theorem sgn_cases (c : Int) : sgn c = 1 ∨ sgn c = -1 := by
  unfold sgn
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem sgn_sq (c : Int) : sgn c * sgn c = 1 := by
  rcases sgn_cases c with h | h <;> rw [h] <;> decide

/-- The division in the definition of `T` is exact. -/
theorem T_spec (z : G) : β * T z = Mm (cl z) * z + aa (cl z) := by
  show β * divB (Mm (cl z) * z + aa (cl z)) = Mm (cl z) * z + aa (cl z)
  apply beta_mul_divB
  have hc : cl z = (z.re + 3 * z.im) % 5 := rfl
  rcases cl_range z with h | h | h | h | h <;> rw [h] at hc ⊢ <;>
    simp [Mm, aa, sgn, U] <;> omega

/-- The rule commutes with `z ↦ -z`. -/
theorem T_neg (z : G) : T (-z) = -(T z) := by
  apply beta_cancel
  have e : β * -(T z) = -(β * T z) := by grind
  rw [e, T_spec, T_spec]
  have hc : cl z = (z.re + 3 * z.im) % 5 := rfl
  have hn : cl (-z) = (-z.re + 3 * -z.im) % 5 := rfl
  have h5 : (cl z = 0 ∧ cl (-z) = 0) ∨ (cl z = 1 ∧ cl (-z) = 4) ∨ (cl z = 2 ∧ cl (-z) = 3)
      ∨ (cl z = 3 ∧ cl (-z) = 2) ∨ (cl z = 4 ∧ cl (-z) = 1) := by omega
  rcases h5 with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h, h'] <;> ext <;> simp [Mm, aa, sgn, U] <;> omega

/-- Mirror pairs stay mirror pairs (Proposition 2.5 for this rule). -/
theorem mirror_pairs (x : G) : ∀ k : Nat, iter T k (-x) = -(iter T k x) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show T (iter T k (-x)) = -(T (iter T k x))
    rw [ih, T_neg]

/-- The rule of Example 2.6 satisfies the hypotheses of Part A. -/
def mirrorRule : Rule G Int where
  β := β
  cl := cl
  T := T
  M := Mm
  a := aa
  cancel := beta_cancel
  cl_add := cl_add_mul
  cl_eq := cl_eq_imp
  spec := T_spec
  coprime := by
    intro c
    rcases sgn_cases c with h | h
    · exact ⟨-1, 1, by show (-1 : G) * (sgn c * U) + 1 * β = 1; rw [h]; decide⟩
    · exact ⟨1, 1, by show (1 : G) * (sgn c * U) + 1 * β = 1; rw [h]; decide⟩

/-- Lemma 2.1 for the rule of Example 2.6. -/
theorem mirror_digits (k : Nat) (z z' : G) :
    mirrorRule.agree k z z' ↔ ∃ w : G, z' = z + pw β k * w :=
  mirrorRule.digits_iff k z z'

/-! ### The chain of states `(ρ, δ)`, with `y = ρ*x + δ` and `ρ = ±1` -/

/-- Next state, when the digit of `x` is `r`. -/
def nxt (S : G × G) (r : Int) : G × G :=
  (sgn ((S.1.re * r + cl S.2) % 5) * S.1 * sgn r,
   divB (Mm ((S.1.re * r + cl S.2) % 5) * S.2 + aa ((S.1.re * r + cl S.2) % 5)
        - sgn ((S.1.re * r + cl S.2) % 5) * S.1 * sgn r * aa r))

theorem cl_pair (ρ δ x : G) (hρ : ρ = 1 ∨ ρ = -1) :
    cl (ρ * x + δ) = (ρ.re * cl x + cl δ) % 5 := by
  rcases hρ with rfl | rfl <;> simp [cl] <;> omega

/-- One step of the pair: if `y = ρ*x + δ` then `T y = ρ'*T x + δ'`. -/
theorem pair_step (ρ δ x y : G) (hρ : ρ = 1 ∨ ρ = -1) (h : y = ρ * x + δ) :
    T y = (nxt (ρ, δ) (cl x)).1 * T x + (nxt (ρ, δ) (cl x)).2 := by
  have hs : (ρ.re * cl x + cl δ) % 5 = cl y := by
    rw [h]
    exact (cl_pair ρ δ x hρ).symm
  have key : Mm (cl y) * δ + aa (cl y) - sgn (cl y) * ρ * sgn (cl x) * aa (cl x)
      = β * (T y - sgn (cl y) * ρ * sgn (cl x) * T x) :=
    unit_step β U (sgn (cl y)) (sgn (cl x)) ρ δ x y (T y) (T x) (aa (cl y)) (aa (cl x))
      (T_spec y) (T_spec x) h (sgn_sq (cl x))
  show T y = sgn ((ρ.re * cl x + cl δ) % 5) * ρ * sgn (cl x) * T x
      + divB (Mm ((ρ.re * cl x + cl δ) % 5) * δ + aa ((ρ.re * cl x + cl δ) % 5)
          - sgn ((ρ.re * cl x + cl δ) % 5) * ρ * sgn (cl x) * aa (cl x))
  rw [hs, key, divB_mul]
  grind

theorem nxt_sign (S : G × G) (r : Int) (h : S.1 = 1 ∨ S.1 = -1) :
    (nxt S r).1 = 1 ∨ (nxt S r).1 = -1 := by
  show sgn ((S.1.re * r + cl S.2) % 5) * S.1 * sgn r = 1
     ∨ sgn ((S.1.re * r + cl S.2) % 5) * S.1 * sgn r = -1
  rcases sgn_cases ((S.1.re * r + cl S.2) % 5) with a | a <;>
    rcases sgn_cases r with b | b <;>
    rcases h with c | c <;>
    rw [a, b, c] <;> decide

/-- State of the pair `(x, x+n)` after `k` steps. -/
def st (n : G) : Nat → G → G × G
  | 0, _ => (1, n)
  | k+1, x => nxt (st n k x) (cl (iter T k x))

/-- The pair follows the chain: `T^k (x+n) = ρ_k * T^k x + δ_k`. -/
theorem orbit_state (n x : G) : ∀ k : Nat,
    ((st n k x).1 = 1 ∨ (st n k x).1 = -1) ∧
    iter T k (x + n) = (st n k x).1 * iter T k x + (st n k x).2 := by
  intro k
  induction k with
  | zero =>
    refine ⟨Or.inl rfl, ?_⟩
    show x + n = 1 * x + n
    grind
  | succ k ih =>
    obtain ⟨hρ, hy⟩ := ih
    refine ⟨nxt_sign (st n k x) (cl (iter T k x)) hρ, ?_⟩
    show T (iter T k (x + n)) = (nxt (st n k x) (cl (iter T k x))).1 * T (iter T k x)
        + (nxt (st n k x) (cl (iter T k x))).2
    exact pair_step (st n k x).1 (st n k x).2 (iter T k x) (iter T k (x + n)) hρ hy

/-- State `(1, 0)` means that the two orbits have merged. -/
theorem merged_of_state (n x : G) (k : Nat) (h : st n k x = (1, 0)) :
    iter T k (x + n) = iter T k x := by
  have h2 := (orbit_state n x k).2
  rw [h] at h2
  have h3 : iter T k (x + n) = 1 * iter T k x + 0 := h2
  rw [h3]
  grind

/-- State `(-1, 0)` means that the two orbits are mirror images. -/
theorem mirrored_of_state (n x : G) (k : Nat) (h : st n k x = (-1, 0)) :
    iter T k (x + n) = -(iter T k x) := by
  have h2 := (orbit_state n x k).2
  rw [h] at h2
  have h3 : iter T k (x + n) = -1 * iter T k x + 0 := h2
  rw [h3]
  grind

/-- The 19 states reachable from `(1, n)`, `n = 1, i, 1+i, 2`, each with
`1033 * P(absorbed at merged)` and a potential `g` used for the rate. -/
def tab : List ((G × G) × (Int × Int)) := [
  ((-1, ⟨0, 0⟩), (0, 0)), ((1, ⟨0, 0⟩), (1033, 0)),
  ((-1, ⟨-1, -1⟩), (478, 708)), ((-1, ⟨-1, 0⟩), (848, 501)), ((-1, ⟨-1, 1⟩), (348, 708)),
  ((-1, ⟨0, -1⟩), (640, 501)), ((-1, ⟨0, 1⟩), (640, 501)), ((-1, ⟨1, -1⟩), (348, 708)),
  ((-1, ⟨1, 0⟩), (848, 501)), ((-1, ⟨1, 1⟩), (478, 708)),
  ((1, ⟨-1, -1⟩), (555, 708)), ((1, ⟨-1, 0⟩), (185, 501)), ((1, ⟨-1, 1⟩), (685, 708)),
  ((1, ⟨0, -1⟩), (393, 501)), ((1, ⟨0, 1⟩), (393, 501)), ((1, ⟨1, -1⟩), (685, 708)),
  ((1, ⟨1, 0⟩), (185, 501)), ((1, ⟨1, 1⟩), (555, 708)), ((1, ⟨2, 0⟩), (663, 1000))]

def sts : List (G × G) := tab.map (fun e => e.1)
def num (S : G × G) : Int := match tab.lookup S with
  | some v => v.1
  | none => 0
def gp (S : G × G) : Int := match tab.lookup S with
  | some v => v.2
  | none => 0

/-- Number of digit strings of length `k` that take `S` to the merged state. -/
def hit : Nat → G × G → Int
  | 0, S => if S = ((1 : G), (0 : G)) then 1 else 0
  | k+1, S => hit k (nxt S 0) + hit k (nxt S 1) + hit k (nxt S 2) + hit k (nxt S 3)
      + hit k (nxt S 4)
/-- Number of digit strings of length `k` after which `S` is neither merged nor mirrored. -/
def und : Nat → G × G → Int
  | 0, S => if S = ((1 : G), (0 : G)) ∨ S = ((-1 : G), (0 : G)) then 0 else 1
  | k+1, S => und k (nxt S 0) + und k (nxt S 1) + und k (nxt S 2) + und k (nxt S 3)
      + und k (nxt S 4)

theorem hit_succ (k : Nat) (S : G × G) : hit (k+1) S = hit k (nxt S 0) + hit k (nxt S 1)
    + hit k (nxt S 2) + hit k (nxt S 3) + hit k (nxt S 4) := rfl
theorem und_succ (k : Nat) (S : G × G) : und (k+1) S = und k (nxt S 0) + und k (nxt S 1)
    + und k (nxt S 2) + und k (nxt S 3) + und k (nxt S 4) := rfl

/-- The finite check: the list is closed, `num` is harmonic, `g` decays by 342/500. -/
theorem table_ok : ∀ S ∈ sts,
    (nxt S 0 ∈ sts ∧ nxt S 1 ∈ sts ∧ nxt S 2 ∈ sts ∧ nxt S 3 ∈ sts ∧ nxt S 4 ∈ sts) ∧
    5 * num S = num (nxt S 0) + num (nxt S 1) + num (nxt S 2) + num (nxt S 3) + num (nxt S 4) ∧
    100 * (gp (nxt S 0) + gp (nxt S 1) + gp (nxt S 2) + gp (nxt S 3) + gp (nxt S 4))
      ≤ 342 * gp S ∧
    1033 * hit 0 S ≤ num S ∧ num S ≤ 1033 * (hit 0 S + und 0 S) ∧ und 0 S ≤ gp S := by
  decide +kernel

/-- Among the `5^k` digit strings, the merged ones are at most `num/1033` and the merged
plus undecided ones at least `num/1033`. -/
theorem hit_bounds : ∀ (k : Nat) (S : G × G), S ∈ sts →
    1033 * hit k S ≤ num S * ip 5 k ∧ num S * ip 5 k ≤ 1033 * (hit k S + und k S) := by
  intro k
  induction k with
  | zero =>
    intro S hS
    obtain ⟨_, _, _, h1, h2, _⟩ := table_ok S hS
    show 1033 * hit 0 S ≤ num S * 1 ∧ num S * 1 ≤ 1033 * (hit 0 S + und 0 S)
    omega
  | succ k ih =>
    intro S hS
    obtain ⟨⟨c0, c1, c2, c3, c4⟩, hh, _, _, _, _⟩ := table_ok S hS
    have i0 := ih _ c0
    have i1 := ih _ c1
    have i2 := ih _ c2
    have i3 := ih _ c3
    have i4 := ih _ c4
    have e : num S * ip 5 (k+1) = num (nxt S 0) * ip 5 k + num (nxt S 1) * ip 5 k
        + num (nxt S 2) * ip 5 k + num (nxt S 3) * ip 5 k + num (nxt S 4) * ip 5 k := by
      show num S * (5 * ip 5 k) = _
      have e0 : num S * (5 * ip 5 k) = (5 * num S) * ip 5 k := by grind
      rw [e0, hh]
      grind
    rw [hit_succ, und_succ, e]
    omega

/-- The undecided strings are at most `g * (342/500)^k * 5^k`. -/
theorem und_decay : ∀ (k : Nat) (S : G × G), S ∈ sts →
    und k S * ip 100 k ≤ gp S * ip 342 k := by
  intro k
  induction k with
  | zero =>
    intro S hS
    obtain ⟨_, _, _, _, _, h3⟩ := table_ok S hS
    show und 0 S * 1 ≤ gp S * 1
    omega
  | succ k ih =>
    intro S hS
    obtain ⟨⟨c0, c1, c2, c3, c4⟩, _, hg, _, _, _⟩ := table_ok S hS
    rw [und_succ]
    show (und k (nxt S 0) + und k (nxt S 1) + und k (nxt S 2) + und k (nxt S 3)
        + und k (nxt S 4)) * (100 * ip 100 k) ≤ gp S * (342 * ip 342 k)
    exact decay_alg _ _ _ _ _ _ _ _ _ _ _ _ _ (ih _ c0) (ih _ c1) (ih _ c2) (ih _ c3) (ih _ c4)
      hg (ip_nonneg 342 (by decide) k)

theorem start_states :
    ((1 : G), (⟨1, 0⟩ : G)) ∈ sts ∧ ((1 : G), (⟨0, 1⟩ : G)) ∈ sts ∧
    ((1 : G), (⟨1, 1⟩ : G)) ∈ sts ∧ ((1 : G), (⟨2, 0⟩ : G)) ∈ sts ∧
    num (1, ⟨1, 0⟩) = 185 ∧ num (1, ⟨0, 1⟩) = 393 ∧ num (1, ⟨1, 1⟩) = 555 ∧
    num (1, ⟨2, 0⟩) = 663 ∧ gp (1, ⟨1, 0⟩) = 501 := by
  decide +kernel

/-- Example 2.6 for `n = 1`: the share of digit strings of length `k` after which the pair
`(x, x+1)` is merged lies between `185/1033 - 501 * (342/500)^k` and `185/1033`. -/
theorem mirror_example_one (k : Nat) :
    1033 * hit k (1, ⟨1, 0⟩) ≤ 185 * ip 5 k ∧
    185 * ip 5 k ≤ 1033 * (hit k (1, ⟨1, 0⟩) + und k (1, ⟨1, 0⟩)) ∧
    und k (1, ⟨1, 0⟩) * ip 100 k ≤ 501 * ip 342 k := by
  obtain ⟨m1, _, _, _, n1, _, _, _, g1⟩ := start_states
  have hb := hit_bounds k _ m1
  have hd := und_decay k _ m1
  rw [n1] at hb
  rw [g1] at hd
  exact ⟨hb.1, hb.2, hd⟩

/-! ### From digit strings to starting points -/

def five : List Int := [0, 1, 2, 3, 4]

theorem cl_mem (z : G) : mirrorRule.cl z ∈ five := by
  show cl z ∈ five
  rcases cl_range z with h | h | h | h | h <;> rw [h] <;> decide

theorem cl_onto : ∀ c ∈ five, ∃ z, mirrorRule.cl z = c := by
  intro c hc
  refine ⟨⟨c, 0⟩, ?_⟩
  revert c
  decide

/-- The state after `k` steps is a function of the first `k` digits of `x`. -/
theorem st_eq_fold (n x : G) : ∀ k : Nat,
    st n k x = (mirrorRule.digits k x).foldl nxt (1, n) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mirrorRule.digits_snoc, List.foldl_append, ← ih]
    rfl

/-- Points of the same class modulo `β^k` have the same state after `k` steps. -/
theorem st_congr (n x w : G) (k : Nat) : st n k (x + pw β k * w) = st n k x := by
  rw [st_eq_fold, st_eq_fold]
  have h := (mirrorRule.agree_iff_digits k x (x + pw β k * w)).mp
    (mirrorRule.agree_of_congr k x w)
  rw [h]

/-- Number of digit strings of length `k` that take `S` to a state satisfying `f`. -/
def cnt (f : G × G → Bool) (k : Nat) (S : G × G) : Nat :=
  (Rule.strings five k).countP (fun l => f (l.foldl nxt S))

theorem cnt_succ (f : G × G → Bool) (k : Nat) (S : G × G) :
    cnt f (k+1) S = cnt f k (nxt S 0) + cnt f k (nxt S 1) + cnt f k (nxt S 2)
      + cnt f k (nxt S 3) + cnt f k (nxt S 4) := by
  have e : Rule.strings five (k+1) = (Rule.strings five k).map (fun l => 0 :: l)
      ++ ((Rule.strings five k).map (fun l => 1 :: l)
      ++ ((Rule.strings five k).map (fun l => 2 :: l)
      ++ ((Rule.strings five k).map (fun l => 3 :: l)
      ++ ((Rule.strings five k).map (fun l => 4 :: l) ++ [])))) := rfl
  unfold cnt
  rw [e]
  simp only [List.countP_append, List.countP_map, List.countP_nil]
  show List.countP (fun l : List Int => f (l.foldl nxt (nxt S 0))) _
    + (List.countP (fun l : List Int => f (l.foldl nxt (nxt S 1))) _
    + (List.countP (fun l : List Int => f (l.foldl nxt (nxt S 2))) _
    + (List.countP (fun l : List Int => f (l.foldl nxt (nxt S 3))) _
    + (List.countP (fun l : List Int => f (l.foldl nxt (nxt S 4))) _ + 0)))) = _
  omega

def isMerged (S : G × G) : Bool := decide (S = ((1 : G), (0 : G)))
def isOpen (S : G × G) : Bool := decide (¬ (S = ((1 : G), (0 : G)) ∨ S = ((-1 : G), (0 : G))))

theorem hit_eq_cnt : ∀ (k : Nat) (S : G × G), hit k S = (cnt isMerged k S : Int) := by
  intro k
  induction k with
  | zero =>
    intro S
    show (if S = ((1 : G), (0 : G)) then (1 : Int) else 0)
      = ((List.countP (fun l => isMerged (l.foldl nxt S)) [[]] : Nat) : Int)
    by_cases h : S = ((1 : G), (0 : G)) <;> simp [isMerged, h]
  | succ k ih =>
    intro S
    rw [hit_succ, cnt_succ, ih, ih, ih, ih, ih]
    omega

theorem und_eq_cnt : ∀ (k : Nat) (S : G × G), und k S = (cnt isOpen k S : Int) := by
  intro k
  induction k with
  | zero =>
    intro S
    show (if S = ((1 : G), (0 : G)) ∨ S = ((-1 : G), (0 : G)) then (0 : Int) else 1)
      = ((List.countP (fun l => isOpen (l.foldl nxt S)) [[]] : Nat) : Int)
    have e : List.countP (fun l : List Int => isOpen (l.foldl nxt S)) [[]]
        = if isOpen S then 1 else 0 := by
      rw [List.countP_cons, List.countP_nil, Nat.zero_add]
      rfl
    rw [e]
    by_cases h : S = ((1 : G), (0 : G)) ∨ S = ((-1 : G), (0 : G))
    · have hf : isOpen S = false := decide_eq_false (not_not_intro h)
      rw [if_pos h, hf]
      rfl
    · have ht : isOpen S = true := decide_eq_true h
      rw [if_neg h, ht]
      rfl
  | succ k ih =>
    intro S
    rw [und_succ, cnt_succ, ih, ih, ih, ih, ih]
    omega

/-- `hit` and `und` count starting points: there are `5^k` points, one in each class modulo
`β^k`, among which exactly `hit k (1,n)` reach the state `(1,0)` in `k` steps and exactly
`und k (1,n)` are neither merged nor mirrored. -/
theorem points_count (k : Nat) : ∃ L : List G, L.length = 5 ^ k ∧
    (∀ z : G, ∃ x ∈ L, ∃ w : G, z = x + pw β k * w) ∧
    L.Pairwise (fun x y => ¬ ∃ w : G, y = x + pw β k * w) ∧
    ∀ n : G, ((L.countP (fun x => isMerged (st n k x)) : Nat) : Int) = hit k (1, n) ∧
      ((L.countP (fun x => isOpen (st n k x)) : Nat) : Int) = und k (1, n) := by
  obtain ⟨L, hd, hl, hc, hi⟩ :=
    mirrorRule.complete_system five cl_mem cl_onto (by decide) k
  refine ⟨L, hl, hc, hi, ?_⟩
  intro n
  have key : ∀ f : G × G → Bool, L.countP (fun x => f (st n k x)) = cnt f k (1, n) := by
    intro f
    unfold cnt
    rw [← hd, List.countP_map]
    apply List.countP_congr
    intro x _
    show f (st n k x) = true ↔ f ((mirrorRule.digits k x).foldl nxt (1, n)) = true
    rw [st_eq_fold]
  exact ⟨by rw [key, hit_eq_cnt], by rw [key, und_eq_cnt]⟩

theorem Mm_cancel (c : Int) (x y : G) (h : Mm c * x = Mm c * y) : x = y := by
  have h1 := congrArg G.re h
  have h2 := congrArg G.im h
  rcases sgn_cases c with hs | hs <;> simp [Mm, hs, U] at h1 h2 <;> ext <;> omega

/-- `T^k` is injective on the points with given first `k` digits. -/
theorem iter_inj : ∀ (k : Nat) (x x' : G), mirrorRule.digits k x = mirrorRule.digits k x' →
    iter T k x = iter T k x' → x = x' := by
  intro k
  induction k with
  | zero => intro x x' _ h; exact h
  | succ k ih =>
    intro x x' hd hi
    have hd' : cl x :: mirrorRule.digits k (T x) = cl x' :: mirrorRule.digits k (T x') := hd
    rw [List.cons.injEq] at hd'
    rw [Rule.iter_succ', Rule.iter_succ'] at hi
    have hT := ih _ _ hd'.2 hi
    have s1 := T_spec x
    have s2 := T_spec x'
    rw [hT, hd'.1] at s1
    apply Mm_cancel (cl x')
    grind

/-- Theorem 2.3(a) for this rule: in each class modulo `β^k` whose state is not `(1,0)` there
is at most one point `x` with `T^k x = T^k (x+n)`. -/
theorem merged_exceptional (n x x' : G) (k : Nat)
    (hd : mirrorRule.digits k x = mirrorRule.digits k x') (hs : st n k x ≠ (1, 0))
    (hx : iter T k (x + n) = iter T k x) (hx' : iter T k (x' + n) = iter T k x') : x = x' := by
  apply iter_inj k x x' hd
  have he : st n k x' = st n k x := by rw [st_eq_fold, st_eq_fold, hd]
  obtain ⟨hρ, h1⟩ := orbit_state n x k
  have h2 := (orbit_state n x' k).2
  rw [he] at h2
  rw [hx] at h1
  rw [hx'] at h2
  rcases hρ with h | h
  · exfalso
    apply hs
    rw [h] at h1
    have h0 : (st n k x).2 = 0 := by grind
    exact Prod.ext h h0
  · rw [h] at h1 h2
    have a1 := congrArg G.re h1
    have a2 := congrArg G.im h1
    have b1 := congrArg G.re h2
    have b2 := congrArg G.im h2
    simp at a1 a2 b1 b2
    ext <;> omega

/-- Example 2.6 in terms of starting points, for `n = 1`. -/
theorem mirror_example_points (k : Nat) : ∃ L : List G, L.length = 5 ^ k ∧
    (∀ z : G, ∃ x ∈ L, ∃ w : G, z = x + pw β k * w) ∧
    L.Pairwise (fun x y => ¬ ∃ w : G, y = x + pw β k * w) ∧
    1033 * ((L.countP (fun x => isMerged (st ⟨1, 0⟩ k x)) : Nat) : Int) ≤ 185 * ip 5 k ∧
    185 * ip 5 k ≤ 1033 * (((L.countP (fun x => isMerged (st ⟨1, 0⟩ k x)) : Nat) : Int)
      + ((L.countP (fun x => isOpen (st ⟨1, 0⟩ k x)) : Nat) : Int)) ∧
    ((L.countP (fun x => isOpen (st ⟨1, 0⟩ k x)) : Nat) : Int) * ip 100 k ≤ 501 * ip 342 k := by
  obtain ⟨L, h1, h2, h3, h4⟩ := points_count k
  obtain ⟨a, b, c⟩ := mirror_example_one k
  refine ⟨L, h1, h2, h3, ?_⟩
  rw [(h4 ⟨1, 0⟩).1, (h4 ⟨1, 0⟩).2]
  exact ⟨a, b, c⟩

end G

/-! ## Part C. Certificate of Proposition 4.2 (explicit rule, k = 1, Q = I + J)

Exponent vectors `ℓ(0) = 0`, `ℓ(c) = e_c`; for a shift `h` the increments are
`ξ_r = ℓ(r+h mod 5) - ℓ(r)` and `N_h = Σ_r ξ_r ξ_rᵀ` (five times the covariance).
The criterion `tr(QΣ) > 2 λ_max(Q^½ Σ Q^½)` is equivalent to
`C_h = tr(Q N_h) (5I - J) - 10 N_h` being positive definite, since `(I+J)(5I-J) = 5I`. -/

namespace Cert

def ell (c i : Nat) : Int := if c = i + 1 then 1 else 0
def xi (h r i : Nat) : Int := ell ((r + h) % 5) i - ell r i
def Nm (h i j : Nat) : Int :=
  xi h 0 i * xi h 0 j + xi h 1 i * xi h 1 j + xi h 2 i * xi h 2 j + xi h 3 i * xi h 3 j
    + xi h 4 i * xi h 4 j
def Qm (i j : Nat) : Int := if i = j then 2 else 1
def Qi (i j : Nat) : Int := if i = j then 4 else -1
def sum4 (f : Nat → Int) : Int := f 0 + f 1 + f 2 + f 3
def trQN (h : Nat) : Int := sum4 (fun i => sum4 (fun j => Qm i j * Nm h j i))
def Cm (h i j : Nat) : Int := trQN h * Qi i j - 10 * Nm h i j

def d2 (A : Nat → Nat → Int) (a b p q : Nat) : Int := A a p * A b q - A a q * A b p
def d3 (A : Nat → Nat → Int) (a b c p q r : Nat) : Int :=
  A a p * d2 A b c q r - A a q * d2 A b c p r + A a r * d2 A b c p q
def d4 (A : Nat → Nat → Int) : Int :=
  A 0 0 * d3 A 1 2 3 1 2 3 - A 0 1 * d3 A 1 2 3 0 2 3 + A 0 2 * d3 A 1 2 3 0 1 3
    - A 0 3 * d3 A 1 2 3 0 1 2
/-- The four leading principal minors. -/
def minors (A : Nat → Nat → Int) : List Int := [A 0 0, d2 A 0 1 0 1, d3 A 0 1 2 0 1 2, d4 A]

theorem Q_inverse : ∀ i ∈ [0, 1, 2, 3], ∀ j ∈ [0, 1, 2, 3],
    sum4 (fun k => Qm i k * Qi k j) = if i = j then 5 else 0 := by decide +kernel
theorem mean_zero : ∀ h ∈ [1, 2, 3, 4], ∀ i ∈ [0, 1, 2, 3],
    xi h 0 i + xi h 1 i + xi h 2 i + xi h 3 i + xi h 4 i = 0 := by decide +kernel
theorem trace_term : ∀ h ∈ [1, 2, 3, 4], trQN h = 10 := by decide +kernel
theorem symmetric : ∀ h ∈ [1, 2, 3, 4], ∀ i ∈ [0, 1, 2, 3], ∀ j ∈ [0, 1, 2, 3],
    Cm h i j = Cm h j i := by decide +kernel
theorem minors_1 : minors (Cm 1) = [20, 400, 6000, 50000] := by decide +kernel
theorem minors_2 : minors (Cm 2) = [20, 300, 4000, 50000] := by decide +kernel
theorem minors_3 : minors (Cm 3) = [20, 300, 4000, 50000] := by decide +kernel
theorem minors_4 : minors (Cm 4) = [20, 400, 6000, 50000] := by decide +kernel

end Cert


/-! ## Part D. Rank zero and rank one (Propositions 3.2 and 3.3)

### D.1 Counting lemmas: binomials, paths that avoid 0, sums over lists -/

def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => bin n k + bin n (k+1)

theorem bin_big (n k : Nat) (h : n < k) : bin n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩; rfl
  | succ n ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    simp [bin, ih j (by omega), ih (j+1) (by omega)]
theorem bin_0 (n : Nat) : bin n 0 = 1 := by cases n <;> rfl
theorem bin_nn (n : Nat) : bin n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bin, ih, bin_big n (n+1) (by omega)]
theorem bin_sym (s : Nat) : ∀ i j, i + j = s → bin s i = bin s j := by
  induction s with
  | zero => intro i j h; rw [show i = 0 by omega, show j = 0 by omega]
  | succ s ih =>
    intro i j h
    cases i with
    | zero => rw [show j = s+1 by omega, bin_0, bin_nn]
    | succ i => cases j with
      | zero => rw [show i+1 = s+1 by omega, bin_0, bin_nn]
      | succ j => simp only [bin]; rw [ih i (j+1) (by omega), ih (i+1) j (by omega)]; omega
theorem bin_abs (n k : Nat) : (k+1)*bin (n+1) (k+1) = (n+1)*bin n k := by
  induction n generalizing k with
  | zero => cases k with
    | zero => rfl
    | succ k => simp [bin]
  | succ n ih => cases k with
    | zero =>
      have := ih 0; rw [bin_0] at this
      rw [show bin (n+1+1) (0+1) = bin (n+1) 0 + bin (n+1) (0+1) from rfl, bin_0]; omega
    | succ k =>
      have a := ih k; have b := ih (k+1)
      rw [show bin (n+1+1) (k+1+1) = bin (n+1) (k+1) + bin (n+1) (k+1+1) from rfl]
      have c : bin (n+1) (k+1) = bin n k + bin n (k+1) := rfl
      grind
/-- `C(2m,m) ≥ 4^m / (2√m)`, written without roots. -/
theorem bin_radice (m : Nat) (hm : 1 ≤ m) : (4^m)*(4^m) ≤ 4*m*(bin (2*m) m*bin (2*m) m) := by
  induction hm with
  | refl => decide
  | @step m hm ih =>
    rw [Nat.succ_eq_add_one]
    have a : bin (2*(m+1)) (m+1) = 2*bin (2*m+1) (m+1) := by
      rw [show 2*(m+1) = 2*m+1+1 by omega]; simp only [bin]
      have := bin_sym (2*m+1) m (m+1) (by omega)
      simp only [bin] at this; omega
    have b := bin_abs (2*m) m
    generalize bin (2*(m+1)) (m+1) = x at *; generalize bin (2*m+1) (m+1) = y at *
    generalize bin (2*m) m = c at *
    subst a
    rw [Nat.pow_succ]; generalize 4^m = q at *
    have k1 : (m+1)*(4*(m+1)*(2*y*(2*y))) = 16*(((2*m+1)*c)*((2*m+1)*c)) := by rw [← b]; grind
    have k2 : (m+1)*(q*4*(q*4)) ≤ 16*((m+1)*(4*m*(c*c))) := by
      have := Nat.mul_le_mul_left (m+1) ih; grind
    have k3 : 16*(((2*m+1)*c)*((2*m+1)*c)) = 16*((m+1)*(4*m*(c*c))) + 16*(c*c) := by grind
    exact Nat.le_of_mul_le_mul_left
      (show (m+1)*(q*4*(q*4)) ≤ (m+1)*(4*(m+1)*(2*y*(2*y))) by omega) (by omega)

/-- Number of `±1` paths of length `j` whose total displacement is `d ≥ 0`. -/
def nn (j d : Nat) : Nat := if (j + d) % 2 = 0 then bin j ((j + d) / 2) else 0

theorem nn_succ (j d : Nat) : nn (j+1) (d+1) = nn j d + nn j (d+2) := by
  unfold nn
  by_cases h : (j + d) % 2 = 0
  · have h1 : (j + 1 + (d + 1)) % 2 = 0 := by omega
    have h2 : (j + (d + 2)) % 2 = 0 := by omega
    rw [if_pos h, if_pos h1, if_pos h2]
    have e1 : (j + 1 + (d + 1)) / 2 = (j + d) / 2 + 1 := by omega
    have e2 : (j + (d + 2)) / 2 = (j + d) / 2 + 1 := by omega
    rw [e1, e2]
    rfl
  · have h1 : ¬ (j + 1 + (d + 1)) % 2 = 0 := by omega
    have h2 : ¬ (j + (d + 2)) % 2 = 0 := by omega
    rw [if_neg h, if_neg h1, if_neg h2]

theorem nn_zero (j : Nat) : nn (j+1) 0 = 2 * nn j 1 := by
  unfold nn
  by_cases h : (j + 1) % 2 = 0
  · rw [if_pos (by omega : (j + 1 + 0) % 2 = 0), if_pos h]
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    have e1 : (2 * m + 1 + 1 + 0) / 2 = m + 1 := by omega
    have e2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [e1]
    try rw [e2]
    have hs := bin_sym (2 * m + 1) m (m + 1) (by omega)
    have hp : bin (2 * m + 1 + 1) (m + 1) = bin (2 * m + 1) m + bin (2 * m + 1) (m + 1) := rfl
    omega
  · rw [if_neg (by omega : ¬ (j + 1 + 0) % 2 = 0), if_neg h]

theorem nn_0_succ (d : Nat) : nn 0 (d+1) = 0 := by
  unfold nn
  by_cases h : (0 + (d + 1)) % 2 = 0
  · rw [if_pos h]; exact bin_big 0 _ (by omega)
  · rw [if_neg h]

/-- Paths of length `j` with displacement in `(-a, a]`. -/
def DD (j : Nat) : Nat → Nat
  | 0 => 0
  | a+1 => DD j a + nn j a + nn j (a+1)

theorem DD_rec (j a : Nat) : DD (j+1) (a+1) = DD j (a+2) + DD j a := by
  induction a with
  | zero =>
    show DD (j+1) 1 = DD j 2 + DD j 0
    have e1 : DD (j+1) 1 = 0 + nn (j+1) 0 + nn (j+1) 1 := rfl
    have e2 : DD j 2 = 0 + nn j 0 + nn j 1 + nn j 1 + nn j 2 := rfl
    have e3 : DD j 0 = 0 := rfl
    have e4 := nn_zero j
    have e5 : nn (j+1) 1 = nn j 0 + nn j 2 := nn_succ j 0
    omega
  | succ a ih =>
    have e1 : DD (j+1) (a+1+1) = DD (j+1) (a+1) + nn (j+1) (a+1) + nn (j+1) (a+2) := rfl
    have e2 : DD j (a+1+2) = DD j (a+2) + nn j (a+2) + nn j (a+3) := rfl
    have e3 : DD j (a+1) = DD j a + nn j a + nn j (a+1) := rfl
    have e4 : nn (j+1) (a+1) = nn j a + nn j (a+2) := nn_succ j a
    have e5 : nn (j+1) (a+2) = nn j (a+1) + nn j (a+3) := nn_succ j (a+1)
    omega

theorem DD_0 : ∀ a : Nat, DD 0 (a+1) = 1 := by
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
    have e1 : DD 0 (a+1+1) = DD 0 (a+1) + nn 0 (a+1) + nn 0 (a+2) := rfl
    have e2 := nn_0_succ a
    have e3 : nn 0 (a+2) = 0 := nn_0_succ (a+1)
    omega

/-- `Gn j a`: number of `±1` paths of length `j` that start at `a` and never touch `0`. -/
def Gn : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _+1 => 1
  | j+1, a+1 => Gn j (a+2) + Gn j a

theorem Gn_zero (j : Nat) : Gn j 0 = 0 := by cases j <;> rfl

theorem Gn_eq_DD : ∀ j a : Nat, Gn j a = DD j a := by
  intro j
  induction j with
  | zero =>
    intro a
    cases a with
    | zero => rfl
    | succ a => rw [DD_0]; rfl
  | succ j ih =>
    intro a
    cases a with
    | zero => rfl
    | succ a =>
      show Gn j (a+2) + Gn j a = DD (j+1) (a+1)
      rw [DD_rec, ih, ih]

theorem Gn_0_le (a : Nat) : Gn 0 a ≤ 1 := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ a => exact Nat.le_refl _

/-- One more step at most doubles the count. -/
theorem Gn_le2 : ∀ j a : Nat, Gn (j+1) a ≤ 2 * Gn j a := by
  intro j
  induction j with
  | zero =>
    intro a
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      show Gn 0 (a+2) + Gn 0 a ≤ 2 * 1
      have h1 := Gn_0_le (a+2)
      have h2 := Gn_0_le a
      omega
  | succ j ih =>
    intro a
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      show Gn (j+1) (a+2) + Gn (j+1) a ≤ 2 * (Gn j (a+2) + Gn j a)
      have h1 := ih (a+2)
      have h2 := ih a
      omega

/-- Paths from `1` that avoid `0`: the central binomial coefficient. -/
theorem Gn_one (j : Nat) : Gn j 1 = bin j (j / 2) := by
  rw [Gn_eq_DD]
  have e : DD j 1 = 0 + nn j 0 + nn j 1 := rfl
  rw [e]
  unfold nn
  by_cases h : j % 2 = 0
  · rw [if_pos (by omega : (j + 0) % 2 = 0), if_neg (by omega : ¬ (j + 1) % 2 = 0)]
    rw [show (j + 0) / 2 = j / 2 by omega]
    omega
  · rw [if_neg (by omega : ¬ (j + 0) % 2 = 0), if_pos (by omega : (j + 1) % 2 = 0)]
    have hs := bin_sym j (j / 2) ((j + 1) / 2) (by omega)
    omega

/-- `Gn j 1 / 2^j ≥ 1/√(2(j+1))`, written without roots. -/
theorem Gn_bound (j : Nat) : 2 ^ j * 2 ^ j ≤ 2 * (j + 1) * (Gn j 1 * Gn j 1) := by
  rw [Gn_one]
  by_cases h : j % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    rw [show 2 * m / 2 = m by omega]
    cases m with
    | zero => decide
    | succ m =>
      have b := bin_radice (m+1) (by omega)
      rw [Nat.pow_mul]
      have e : (2:Nat) ^ 2 = 4 := rfl
      rw [e]
      generalize bin (2 * (m+1)) (m+1) = c at *
      generalize 4 ^ (m+1) = p at *
      have k1 : 4 * (m+1) * (c * c) ≤ 2 * (2 * (m+1) + 1) * (c * c) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    rw [show (2 * m + 1) / 2 = m by omega]
    have b := bin_radice (m+1) (by omega)
    have a : bin (2 * (m+1)) (m+1) = 2 * bin (2 * m + 1) m := by
      have hp : bin (2 * m + 1 + 1) (m + 1) = bin (2 * m + 1) m + bin (2 * m + 1) (m + 1) := rfl
      have hs := bin_sym (2 * m + 1) m (m + 1) (by omega)
      rw [show 2 * (m+1) = 2 * m + 1 + 1 by omega]
      omega
    rw [a] at b
    have e1 : (2:Nat) ^ (2 * m + 1) = 4 ^ m * 2 := by
      rw [Nat.pow_succ, Nat.pow_mul]
    have e2 : (4:Nat) ^ (m+1) = 4 ^ m * 4 := by rw [Nat.pow_succ]
    rw [e1]; rw [e2] at b
    generalize bin (2 * m + 1) m = c at *
    generalize 4 ^ m = p at *
    have k1 : 4 * (p * 2 * (p * 2)) = p * 4 * (p * 4) := by grind
    have k2 : 4 * (m + 1) * (2 * c * (2 * c)) = 4 * (2 * (2 * m + 1 + 1) * (c * c)) := by grind
    omega

/-! Sums over a list. -/

theorem sum_map_mul {W : Type} (h : W → Nat) (c : Nat) : ∀ ws : List W,
    (ws.map (fun w => h w * c)).sum = (ws.map h).sum * c := by
  intro ws
  induction ws with
  | nil => simp
  | cons w ws ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Nat.add_mul]

theorem countP_flatMap' {α γ : Type} (p : γ → Bool) (f : α → List γ) : ∀ l : List α,
    (l.flatMap f).countP p = (l.map (fun a => (f a).countP p)).sum := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.countP_append, ih, List.map_cons, List.sum_cons]

theorem sum_const_lb {W : Type} (h : W → Nat) (c : Nat) : ∀ ws : List W,
    (∀ w ∈ ws, c ≤ h w) → ws.length * c ≤ (ws.map h).sum := by
  intro ws
  induction ws with
  | nil => intro _; simp
  | cons w ws ih =>
    intro hp
    have h1 := hp w (by simp)
    have h2 := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

def b2n (b : Bool) : Nat := if b then 1 else 0

theorem countP_cons' {W : Type} (f : W → Bool) (w : W) (ws : List W) :
    (w :: ws).countP f = ws.countP f + b2n (f w) := by
  rw [List.countP_cons]; rfl

/-- If each term is at least `c` times the number of marks it carries, the sum is at least
`c` times the number of marks. -/
theorem sum_pair_lb {W : Type} (f g : W → Bool) (h : W → Nat) (c : Nat) : ∀ ws : List W,
    (∀ w ∈ ws, (b2n (f w) + b2n (g w)) * c ≤ h w) →
    (ws.countP f + ws.countP g) * c ≤ (ws.map h).sum := by
  intro ws
  induction ws with
  | nil => intro _; simp
  | cons w ws ih =>
    intro hp
    have h1 := hp w (by simp)
    have h2 := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, List.sum_cons, countP_cons', countP_cons']
    rw [show ws.countP f + b2n (f w) + (ws.countP g + b2n (g w))
        = (ws.countP f + ws.countP g) + (b2n (f w) + b2n (g w)) by omega, Nat.add_mul]
    omega

/-- The balanced sum: a `+1` mark and a `-1` mark cancel in the total. -/
theorem sum_bal_lb {W : Type} (f g : W → Bool) (h : W → Nat) (s d : Int) : ∀ ws : List W,
    (∀ w ∈ ws, s + ((b2n (f w) : Int) - (b2n (g w) : Int)) * d ≤ 2 * (h w : Int)) →
    (ws.length : Int) * s + ((ws.countP f : Int) - (ws.countP g : Int)) * d
      ≤ 2 * (((ws.map h).sum : Nat) : Int) := by
  intro ws
  induction ws with
  | nil => intro _; simp
  | cons w ws ih =>
    intro hp
    have h1 := hp w (by simp)
    have h2 := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, List.sum_cons, countP_cons', countP_cons', List.length_cons]
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_add, Int.natCast_add]
    generalize (b2n (f w) : Int) = a at *
    generalize (b2n (g w) : Int) = b at *
    generalize ((ws.countP f : Nat) : Int) = cf at *
    generalize ((ws.countP g : Nat) : Int) = cg at *
    generalize ((ws.length : Nat) : Int) = l at *
    generalize (((ws.map h).sum : Nat) : Int) = t at *
    generalize ((h w : Nat) : Int) = hw at *
    have e : (l + ((1 : Nat) : Int)) * s + (cf + a - (cg + b)) * d
        = (l * s + (cf - cg) * d) + (s + (a - b) * d) := by grind
    rw [e]
    omega

theorem countP_eq_one {W : Type} (p : W → Bool) : ∀ l : List W,
    (∃ x ∈ l, p x = true) → l.Pairwise (fun x y => ¬ (p x = true ∧ p y = true)) →
    l.countP p = 1 := by
  intro l
  induction l with
  | nil => intro ⟨x, hx, _⟩ _; cases hx
  | cons a l ih =>
    intro hex hpw
    rw [List.pairwise_cons] at hpw
    rw [countP_cons']
    by_cases ha : p a = true
    · have hz : l.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro y hy hpy
        exact hpw.1 y hy ⟨ha, hpy⟩
      rw [hz, ha]; rfl
    · obtain ⟨x, hx, hpx⟩ := hex
      have hx' : x ∈ l := by
        rcases List.mem_cons.mp hx with h | h
        · rw [h] at hpx; exact absurd hpx ha
        · exact h
      rw [ih ⟨x, hx', hpx⟩ hpw.2]
      have : p a = false := by cases h : p a <;> simp_all
      rw [this]; rfl

theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

/-- One level of the tree, for a walk that moves by `+1` on the children marked by `f`
and by `-1` on those marked by `g`, with as many marks of one kind as of the other. -/
theorem walk_step {W : Type} (reps : List W) (f g : W → Bool) (h : W → Nat) (Y : W → Int)
    (X : Int) (j : Nat) (hfg : reps.countP f = reps.countP g)
    (hY : ∀ w ∈ reps, Y w = X + (b2n (f w) : Int) - (b2n (g w) : Int))
    (hih : ∀ w ∈ reps, reps.length ^ j * Gn j (Y w).natAbs ≤ h w * 2 ^ j) :
    reps.length ^ (j+1) * Gn (j+1) X.natAbs ≤ (reps.map h).sum * 2 ^ (j+1) := by
  cases hX : X.natAbs with
  | zero => rw [Gn_zero, Nat.mul_zero]; exact Nat.zero_le _
  | succ a =>
    have hG : Gn (j+1) (a+1) = Gn j (a+2) + Gn j a := rfl
    have hAB : Gn j (X+1).natAbs + Gn j (X-1).natAbs = Gn j (a+2) + Gn j a := by
      rcases (by omega : ((X+1).natAbs = a+2 ∧ (X-1).natAbs = a)
          ∨ ((X+1).natAbs = a ∧ (X-1).natAbs = a+2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; omega
    have hle := Gn_le2 j (a+1)
    rw [hG] at hle
    have key := sum_bal_lb f g (fun w => h w * 2 ^ j)
      ((reps.length ^ j * (Gn j (X+1).natAbs + Gn j (X-1).natAbs) : Nat) : Int)
      (((reps.length ^ j * Gn j (X+1).natAbs : Nat) : Int)
        - ((reps.length ^ j * Gn j (X-1).natAbs : Nat) : Int)) reps (by
        intro w hw
        have y := hY w hw
        have i := hih w hw
        have bf := b2n_le (f w)
        have bg := b2n_le (g w)
        show ((reps.length ^ j * (Gn j (X+1).natAbs + Gn j (X-1).natAbs) : Nat) : Int)
            + ((b2n (f w) : Int) - (b2n (g w) : Int))
              * (((reps.length ^ j * Gn j (X+1).natAbs : Nat) : Int)
                - ((reps.length ^ j * Gn j (X-1).natAbs : Nat) : Int))
            ≤ 2 * ((h w * 2 ^ j : Nat) : Int)
        have m1 : reps.length ^ j * (Gn j (X+1).natAbs + Gn j (X-1).natAbs)
            = reps.length ^ j * Gn j (X+1).natAbs + reps.length ^ j * Gn j (X-1).natAbs :=
          Nat.mul_add _ _ _
        generalize b2n (f w) = u at *
        generalize b2n (g w) = v at *
        have c : (u = v) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) := by omega
        rcases c with c | ⟨c1, c2⟩ | ⟨c1, c2⟩
        · have y' : Y w = X := by omega
          rw [y', hX] at i
          have m2 : reps.length ^ j * (Gn j (X+1).natAbs + Gn j (X-1).natAbs)
              ≤ reps.length ^ j * (2 * Gn j (a+1)) := Nat.mul_le_mul_left _ (by omega)
          have m3 : reps.length ^ j * (2 * Gn j (a+1)) = 2 * (reps.length ^ j * Gn j (a+1)) :=
            Nat.mul_left_comm _ _ _
          have z : ((u : Int) - (v : Int)) = 0 := by omega
          rw [z, Int.zero_mul]
          omega
        · have y' : Y w = X + 1 := by omega
          rw [y'] at i
          subst c1; subst c2
          have z : (((1 : Nat) : Int) - ((0 : Nat) : Int)) = 1 := rfl
          rw [z, Int.one_mul]
          omega
        · have y' : Y w = X - 1 := by omega
          rw [y'] at i
          subst c1; subst c2
          have z : (((0 : Nat) : Int) - ((1 : Nat) : Int)) = -1 := rfl
          rw [z, Int.neg_mul, Int.one_mul]
          omega)
    rw [hfg, Int.sub_self, Int.zero_mul, Int.add_zero, sum_map_mul, hAB] at key
    have key2 : reps.length * (reps.length ^ j * (Gn j (a+2) + Gn j a))
        ≤ 2 * ((reps.map h).sum * 2 ^ j) := by exact_mod_cast key
    rw [hG, Nat.pow_succ, Nat.pow_succ]
    have e1 : reps.length ^ j * reps.length * (Gn j (a+2) + Gn j a)
        = reps.length * (reps.length ^ j * (Gn j (a+2) + Gn j a)) := by grind
    have e2 : (reps.map h).sum * (2 ^ j * 2) = 2 * ((reps.map h).sum * 2 ^ j) := by grind
    rw [e1, e2]
    exact key2

/-- The level where the walk leaves `0`: one child goes to `+1`, another to `-1`. -/
theorem active_step {W : Type} (reps : List W) (f g : W → Bool) (h : W → Nat) (Y : W → Int)
    (j : Nat) (hf : reps.countP f = 1) (hg : reps.countP g = 1)
    (hno : ∀ w ∈ reps, ¬ (f w = true ∧ g w = true))
    (hY : ∀ w ∈ reps, Y w = (b2n (f w) : Int) - (b2n (g w) : Int))
    (hih : ∀ w ∈ reps, reps.length ^ j * Gn j (Y w).natAbs ≤ h w * 2 ^ j) :
    2 * (reps.length ^ j * Gn j 1) ≤ (reps.map h).sum * 2 ^ j := by
  have key := sum_pair_lb f g (fun w => h w * 2 ^ j) (reps.length ^ j * Gn j 1) reps (by
    intro w hw
    have y := hY w hw
    have i := hih w hw
    have no := hno w hw
    show (b2n (f w) + b2n (g w)) * (reps.length ^ j * Gn j 1) ≤ h w * 2 ^ j
    cases hf' : f w <;> cases hg' : g w
    · show (0 + 0) * _ ≤ _
      rw [Nat.zero_mul]; exact Nat.zero_le _
    · rw [hf', hg'] at y
      have y' : (Y w).natAbs = 1 := by rw [y]; rfl
      rw [y'] at i
      show (0 + 1) * _ ≤ _
      rw [Nat.zero_add, Nat.one_mul]; exact i
    · rw [hf', hg'] at y
      have y' : (Y w).natAbs = 1 := by rw [y]; rfl
      rw [y'] at i
      show (1 + 0) * _ ≤ _
      rw [Nat.add_zero, Nat.one_mul]; exact i
    · exact absurd ⟨hf', hg'⟩ no)
  rw [hf, hg, sum_map_mul] at key
  exact key

/-! ### D.2 The tree of classes modulo `β^t` and the exponent of the multiplier -/

/-- `ind c0 c` is `0` for the class `c0` and `1` for every other class. -/
def ind {C : Type} [DecidableEq C] (c0 c : C) : Nat := if c = c0 then 0 else 1

theorem ind_b2n {C : Type} [DecidableEq C] (c0 c : C) : ind c0 c + b2n (decide (c = c0)) = 1 := by
  by_cases h : c = c0 <;> simp [ind, b2n, h]

section AbstractPw
variable {R : Type} [Lean.Grind.CommRing R]

theorem pw_add (b : R) (m n : Nat) : pw b (m + n) = pw b m * pw b n := by
  induction m with
  | zero => rw [Nat.zero_add, pw_zero]; grind
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega, pw_succ, ih, pw_succ]; grind

theorem pw_cancel_gen (m : R) (hmc : ∀ x y : R, m * x = m * y → x = y) (k : Nat) :
    ∀ x y : R, pw m k * x = pw m k * y → x = y := by
  induction k with
  | zero => intro x y h; rw [pw_zero] at h; grind
  | succ k ih => intro x y h; rw [pw_succ] at h; apply ih; apply hmc; grind

end AbstractPw

namespace Rule
variable {R C : Type} [Lean.Grind.CommRing R] (S : Rule R C)

/-- Product of the multipliers used in the first `k` steps of the orbit of `z`. -/
def mprod : Nat → R → R
  | 0, _ => 1
  | k+1, z => S.M (S.cl z) * mprod k (S.T z)

/-- `T^k` is affine on each class modulo `β^k`, with slope `mprod k z`. -/
theorem iter_local : ∀ (k : Nat) (z w : R),
    iter S.T k (z + pw S.β k * w) = iter S.T k z + S.mprod k z * w := by
  intro k
  induction k with
  | zero =>
    intro z w
    show z + pw S.β 0 * w = z + 1 * w
    rw [pw_zero]
  | succ k ih =>
    intro z w
    rw [iter_succ', iter_succ']
    have e : z + pw S.β (k+1) * w = z + S.β * (pw S.β k * w) := by rw [pw_succ]; grind
    rw [e, S.T_local]
    have e2 : S.M (S.cl z) * (pw S.β k * w) = pw S.β k * (S.M (S.cl z) * w) := by grind
    rw [e2, ih]
    show _ = iter S.T k (S.T z) + S.M (S.cl z) * S.mprod k (S.T z) * w
    grind

theorem coprime_mul (a b : R) (ha : ∃ u v : R, u * a + v * S.β = 1)
    (hb : ∃ u v : R, u * b + v * S.β = 1) : ∃ u v : R, u * (a * b) + v * S.β = 1 := by
  obtain ⟨u1, v1, h1⟩ := ha
  obtain ⟨u2, v2, h2⟩ := hb
  refine ⟨u1 * u2, u1 * a * v2 + v1 * u2 * b + v1 * v2 * S.β, ?_⟩
  have e : u1 * u2 * (a * b) + (u1 * a * v2 + v1 * u2 * b + v1 * v2 * S.β) * S.β
      = (u1 * a + v1 * S.β) * (u2 * b + v2 * S.β) := by grind
  rw [e, h1, h2]
  grind

theorem mprod_coprime : ∀ (k : Nat) (z : R), ∃ u v : R, u * S.mprod k z + v * S.β = 1 := by
  intro k
  induction k with
  | zero => intro z; exact ⟨1, 0, by show (1:R) * 1 + 0 * S.β = 1; grind⟩
  | succ k ih => intro z; exact S.coprime_mul _ _ (S.coprime _) (ih _)

/-- If `A` is invertible modulo `β` and `β` divides `A*d`, then `β` divides `d`. -/
theorem dvd_of_coprime (A d t : R) (hA : ∃ u v : R, u * A + v * S.β = 1)
    (h : A * d = S.β * t) : ∃ s : R, d = S.β * s := by
  obtain ⟨u, v, huv⟩ := hA
  refine ⟨u * t + v * d, ?_⟩
  have e1 : d = (u * A + v * S.β) * d := by rw [huv]; grind
  have e2 : (u * A + v * S.β) * d = u * (A * d) + v * S.β * d := by grind
  have e3 : u * (S.β * t) + v * S.β * d = S.β * (u * t + v * d) := by grind
  rw [← e3, ← h, ← e2]
  exact e1

/-- Among representatives `w` of the classes, exactly one makes `b + A*w` fall in the class
`c0`, when `A` is invertible modulo `β`. -/
theorem zero_digit_unique (c0 : C) [DecidableEq C] (reps : List R)
    (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (hc0 : ∃ z0 : R, S.cl z0 = c0)
    (b A : R) (hA : ∃ u v : R, u * A + v * S.β = 1) :
    reps.countP (fun w => decide (S.cl (b + A * w) = c0)) = 1 := by
  apply countP_eq_one
  · obtain ⟨u, v, huv⟩ := hA
    obtain ⟨z0, hz0⟩ := hc0
    obtain ⟨w, hw, hcl⟩ := hcov (u * (z0 - b))
    obtain ⟨t, ht⟩ := S.cl_eq _ _ hcl
    refine ⟨w, hw, ?_⟩
    show decide (S.cl (b + A * w) = c0) = true
    have e : b + A * w = z0 + S.β * (-(v * (z0 - b)) - A * t) := by
      have e1 : A * w = A * (u * (z0 - b)) - S.β * (A * t) := by rw [ht]; grind
      have e2 : A * (u * (z0 - b))
          = (u * A + v * S.β) * (z0 - b) - S.β * (v * (z0 - b)) := by grind
      rw [e1, e2, huv]
      grind
    rw [e, S.cl_add]
    exact decide_eq_true hz0
  · refine hnd.imp ?_
    intro w w' hne ⟨h1, h2⟩
    apply hne
    have h1' : S.cl (b + A * w) = c0 := of_decide_eq_true h1
    have h2' : S.cl (b + A * w') = c0 := of_decide_eq_true h2
    obtain ⟨t, ht⟩ := S.cl_eq _ _ (h1'.trans h2'.symm)
    obtain ⟨s, hs⟩ := S.dvd_of_coprime A (w' - w) t hA (by grind)
    have e : w' = w + S.β * s := by grind
    rw [e, S.cl_add]

variable [DecidableEq C] (c0 : C)

/-- Number of digits different from `c0` among the first `k` digits of `z`: the exponent of
`m` in the product of the multipliers, under the hypothesis of Proposition 3.3. -/
def wt : Nat → R → Nat
  | 0, _ => 0
  | k+1, z => ind c0 (S.cl z) + wt k (S.T z)

theorem wt_congr : ∀ (k : Nat) (z z' : R), S.agree k z z' → S.wt c0 k z = S.wt c0 k z' := by
  intro k
  induction k with
  | zero => intro z z' _; rfl
  | succ k ih =>
    intro z z' h
    obtain ⟨h1, h2⟩ := (S.agree_succ k z z').mp h
    show ind c0 (S.cl z) + S.wt c0 k (S.T z) = ind c0 (S.cl z') + S.wt c0 k (S.T z')
    rw [h1, ih _ _ h2]

theorem wt_snoc : ∀ (k : Nat) (z : R),
    S.wt c0 (k+1) z = S.wt c0 k z + ind c0 (S.cl (iter S.T k z)) := by
  intro k
  induction k with
  | zero =>
    intro z
    show ind c0 (S.cl z) + 0 = 0 + ind c0 (S.cl z)
    omega
  | succ k ih =>
    intro z
    show ind c0 (S.cl z) + S.wt c0 (k+1) (S.T z)
      = (ind c0 (S.cl z) + S.wt c0 k (S.T z)) + ind c0 (S.cl (iter S.T (k+1) z))
    rw [ih, iter_succ']
    omega

theorem wt_child (t : Nat) (x w : R) :
    S.wt c0 (t+1) (x + pw S.β t * w)
      = S.wt c0 t x + ind c0 (S.cl (iter S.T t x + S.mprod t x * w)) := by
  rw [S.wt_snoc c0, S.iter_local, ← S.wt_congr c0 t x _ (S.agree_of_congr t x w)]

/-- The exponent difference `X_t` of the pair `(z, z+n)`. -/
def Xi (n : R) (t : Nat) (z : R) : Int := (S.wt c0 t (z + n) : Int) - (S.wt c0 t z : Int)

/-- Along the tree, `X` moves by `+1` on the child where the digit of `z` is `c0`, and by
`-1` on the child where the digit of `z+n` is `c0`. -/
theorem Xi_child (n : R) (t : Nat) (x w : R) :
    S.Xi c0 n (t+1) (x + pw S.β t * w)
      = S.Xi c0 n t x + (b2n (decide (S.cl (iter S.T t x + S.mprod t x * w) = c0)) : Int)
          - (b2n (decide (S.cl (iter S.T t (x + n) + S.mprod t (x + n) * w) = c0)) : Int) := by
  unfold Xi
  have e : x + pw S.β t * w + n = (x + n) + pw S.β t * w := by grind
  rw [e, S.wt_child c0, S.wt_child c0]
  have i1 := ind_b2n c0 (S.cl (iter S.T t x + S.mprod t x * w))
  have i2 := ind_b2n c0 (S.cl (iter S.T t (x + n) + S.mprod t (x + n) * w))
  omega

theorem Xi_idle (n n' : R) (t : Nat) (hn : n = pw S.β t * n') (z : R) : S.Xi c0 n t z = 0 := by
  unfold Xi
  rw [hn, ← S.wt_congr c0 t z _ (S.agree_of_congr t z n')]
  omega

omit [DecidableEq C] in
/-- If `β^v` divides `n` and `β^(v+1)` does not, the digits of `z` and `z+n` at step `v`
are different: they cannot both be `c0`. -/
theorem active_digit (n n' : R) (v : Nat) (hn : n = pw S.β v * n')
    (hn' : ¬ ∃ s : R, n = pw S.β (v+1) * s) (x w : R)
    (h1 : S.cl (iter S.T v x + S.mprod v x * w) = c0)
    (h2 : S.cl (iter S.T v (x + n) + S.mprod v (x + n) * w) = c0) : False := by
  apply hn'
  have e : x + n + pw S.β v * w = (x + pw S.β v * w) + n := by grind
  rw [← S.iter_local] at h1 h2
  rw [e] at h2
  have hd : S.digits (v+1) (x + pw S.β v * w) = S.digits (v+1) (x + pw S.β v * w + n) := by
    rw [S.digits_snoc, S.digits_snoc, h1, h2]
    have ha := S.agree_of_congr v (x + pw S.β v * w) n'
    rw [← hn] at ha
    rw [(S.agree_iff_digits v _ _).mp ha]
  obtain ⟨s, hs⟩ := (S.digits_iff (v+1) _ _).mp ((S.agree_iff_digits (v+1) _ _).mpr hd)
  exact ⟨s, by grind⟩

/-- The points below `x` in the tree of classes: `desc reps j t x` lists `q^j` points
congruent to `x` modulo `β^t`, one in each class modulo `β^(t+j)`. -/
def desc (reps : List R) : Nat → Nat → R → List R
  | 0, _, x => [x]
  | j+1, t, x => reps.flatMap (fun w => desc reps j (t+1) (x + pw S.β t * w))

omit [DecidableEq C] in
theorem desc_length (reps : List R) : ∀ (j t : Nat) (x : R),
    (S.desc reps j t x).length = reps.length ^ j := by
  intro j
  induction j with
  | zero => intro t x; rfl
  | succ j ih =>
    intro t x
    show (reps.flatMap (fun w => S.desc reps j (t+1) (x + pw S.β t * w))).length = _
    rw [length_flatMap_const _ (reps.length ^ j) reps (fun w _ => ih _ _), Nat.pow_succ,
      Nat.mul_comm]

omit [DecidableEq C] in
theorem desc_congr (reps : List R) : ∀ (j t : Nat) (x y : R), y ∈ S.desc reps j t x →
    ∃ s : R, y = x + pw S.β t * s := by
  intro j
  induction j with
  | zero =>
    intro t x y hy
    have hy' : y = x := List.mem_singleton.mp hy
    exact ⟨0, by rw [hy']; grind⟩
  | succ j ih =>
    intro t x y hy
    obtain ⟨w, _, hy'⟩ := List.mem_flatMap.mp hy
    obtain ⟨s, hs⟩ := ih (t+1) _ y hy'
    exact ⟨w + S.β * s, by rw [hs, pw_succ]; grind⟩

omit [DecidableEq C] in
theorem desc_cover (reps : List R) (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z) :
    ∀ (j t : Nat) (x z s : R), z = x + pw S.β t * s →
      ∃ y ∈ S.desc reps j t x, ∃ s' : R, z = y + pw S.β (t + j) * s' := by
  intro j
  induction j with
  | zero => intro t x z s h; exact ⟨x, List.mem_singleton.mpr rfl, s, h⟩
  | succ j ih =>
    intro t x z s h
    obtain ⟨w, hw, hcl⟩ := hcov s
    obtain ⟨u, hu⟩ := S.cl_eq _ _ hcl
    obtain ⟨y, hy, s', hs'⟩ := ih (t+1) (x + pw S.β t * w) z u (by rw [h, hu, pw_succ]; grind)
    refine ⟨y, List.mem_flatMap.mpr ⟨w, hw, hy⟩, s', ?_⟩
    rw [show t + (j+1) = t + 1 + j by omega]
    exact hs'

omit [DecidableEq C] in
theorem desc_distinct (reps : List R) (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) :
    ∀ (j t : Nat) (x : R),
      (S.desc reps j t x).Pairwise (fun y y' => ¬ ∃ s : R, y' = y + pw S.β (t + j) * s) := by
  intro j
  induction j with
  | zero => intro t x; exact List.pairwise_singleton _ _
  | succ j ih =>
    intro t x
    show (reps.flatMap (fun w => S.desc reps j (t+1) (x + pw S.β t * w))).Pairwise _
    rw [List.pairwise_flatMap]
    constructor
    · intro w _
      have := ih (t+1) (x + pw S.β t * w)
      rw [show t + 1 + j = t + (j+1) by omega] at this
      exact this
    · refine hnd.imp ?_
      intro w w' hne y hy y' hy' ⟨s, hs⟩
      apply hne
      obtain ⟨a, ha⟩ := S.desc_congr reps j (t+1) _ y hy
      obtain ⟨a', ha'⟩ := S.desc_congr reps j (t+1) _ y' hy'
      have e : pw S.β t * w' = pw S.β t * (w + S.β * (a - a' + pw S.β j * s)) := by
        have e1 : pw S.β (t + (j+1)) = pw S.β t * (S.β * pw S.β j) := by rw [pw_add, pw_succ]
        rw [ha, ha', e1, pw_succ] at hs
        grind
      rw [S.pw_cancel t _ _ e, S.cl_add]

end Rule

/-! ### D.3 Proposition 3.3: at least `q^k / (q √k)` classes are not merged at step `k` -/

section UnitPowers
variable {R : Type} [Lean.Grind.CommRing R]

theorem unit_pw_ne_aux (m : R) (hmc : ∀ x y : R, m * x = m * y → x = y)
    (hmn : ¬ ∃ m' : R, m * m' = 1) (a d : Nat) (u1 u1' u2 : R) (h1 : u1 * u1' = 1)
    (h : u1 * pw m a = u2 * pw m (a + (d + 1))) : False := by
  rw [pw_add, pw_succ] at h
  have e : u1 = u2 * (m * pw m d) := pw_cancel_gen m hmc a _ _ (by grind)
  subst e
  exact hmn ⟨u1' * u2 * pw m d, by grind⟩

/-- If `m` is cancellable and not a unit, a unit times `m^a` determines the exponent `a`. -/
theorem unit_pw_ne (m : R) (hmc : ∀ x y : R, m * x = m * y → x = y)
    (hmn : ¬ ∃ m' : R, m * m' = 1) (a b : Nat) (u1 u1' u2 u2' : R)
    (h1 : u1 * u1' = 1) (h2 : u2 * u2' = 1) (hab : a ≠ b) : u1 * pw m a ≠ u2 * pw m b := by
  intro h
  rcases (by omega : a < b ∨ b < a) with hlt | hgt
  · have hb : b = a + ((b - a - 1) + 1) := by omega
    rw [hb] at h
    exact unit_pw_ne_aux m hmc hmn a (b - a - 1) u1 u1' u2 h1 h
  · have ha : a = b + ((a - b - 1) + 1) := by omega
    rw [ha] at h
    exact unit_pw_ne_aux m hmc hmn b (a - b - 1) u2 u2' u1 h2 h.symm

end UnitPowers

/-- The arithmetic at the end of Proposition 3.3. -/
theorem rank_one_arith (q B g P N j v : Nat) (hP : 0 < P)
    (h : 2 * (B * g) ≤ N * P) (hb : P * P ≤ 2 * (j + 1) * (g * g)) :
    (q * B) * (q * B) ≤ (j + 1 + v) * ((q * N) * (q * N)) := by
  have s1 : (2 * (B * g)) * (2 * (B * g)) ≤ (N * P) * (N * P) := Nat.mul_le_mul h h
  have s2 : 2 * (B * B) * (P * P) ≤ (j + 1) * (N * N) * (P * P) :=
    calc 2 * (B * B) * (P * P) ≤ 2 * (B * B) * (2 * (j + 1) * (g * g)) :=
          Nat.mul_le_mul_left _ hb
      _ = (j + 1) * ((2 * (B * g)) * (2 * (B * g))) := by grind
      _ ≤ (j + 1) * ((N * P) * (N * P)) := Nat.mul_le_mul_left _ s1
      _ = (j + 1) * (N * N) * (P * P) := by grind
  have s3 : 2 * (B * B) ≤ (j + 1) * (N * N) :=
    Nat.le_of_mul_le_mul_right s2 (Nat.mul_pos hP hP)
  have s4 : B * B ≤ (j + 1 + v) * (N * N) :=
    calc B * B ≤ 2 * (B * B) := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ (j + 1) * (N * N) := s3
      _ ≤ (j + 1 + v) * (N * N) := Nat.mul_le_mul_right _ (by omega)
  calc (q * B) * (q * B) = (q * q) * (B * B) := by grind
    _ ≤ (q * q) * ((j + 1 + v) * (N * N)) := Nat.mul_le_mul_left _ s4
    _ = (j + 1 + v) * ((q * N) * (q * N)) := by grind

namespace Rule
variable {R C : Type} [Lean.Grind.CommRing R] (S : Rule R C)

theorem mprod_congr : ∀ (k : Nat) (z z' : R), S.agree k z z' → S.mprod k z = S.mprod k z' := by
  intro k
  induction k with
  | zero => intro z z' _; rfl
  | succ k ih =>
    intro z z' h
    obtain ⟨h1, h2⟩ := (S.agree_succ k z z').mp h
    show S.M (S.cl z) * S.mprod k (S.T z) = S.M (S.cl z') * S.mprod k (S.T z')
    rw [h1, ih _ _ h2]

/-- Whether the pair `(z, z+n)` is in the merged state `(R, δ) = (1, 0)` after `k` steps
depends only on the class of `z` modulo `β^k`. Here `R = 1` is written without
denominators, as the equality of the two products of multipliers. -/
theorem merged_congr (n : R) (k : Nat) (z w : R) :
    (S.mprod k (z + pw S.β k * w + n) = S.mprod k (z + pw S.β k * w)
        ∧ iter S.T k (z + pw S.β k * w + n) = iter S.T k (z + pw S.β k * w))
      ↔ (S.mprod k (z + n) = S.mprod k z ∧ iter S.T k (z + n) = iter S.T k z) := by
  have e : z + pw S.β k * w + n = (z + n) + pw S.β k * w := by grind
  rw [e, S.iter_local, S.iter_local, ← S.mprod_congr k z _ (S.agree_of_congr k z w),
    ← S.mprod_congr k (z + n) _ (S.agree_of_congr k (z + n) w)]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1] at h2
    grind
  · intro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1, h2]

/-- `unmerged n k z` says that the pair `(z, z+n)` is not in the state `(R, δ) = (1, 0)`
after `k` steps. -/
def unmerged [DecidableEq R] (n : R) (k : Nat) (z : R) : Bool :=
  decide (¬ (S.mprod k (z + n) = S.mprod k z ∧ iter S.T k (z + n) = iter S.T k z))

theorem unmerged_iff [DecidableEq R] (n : R) (k : Nat) (z : R) :
    S.unmerged n k z = true
      ↔ ¬ (S.mprod k (z + n) = S.mprod k z ∧ iter S.T k (z + n) = iter S.T k z) := by
  unfold unmerged
  exact decide_eq_true_iff

/-- The count of unmerged classes does not depend on the representatives chosen. -/
theorem unmerged_congr [DecidableEq R] (n : R) (k : Nat) (z w : R) :
    S.unmerged n k (z + pw S.β k * w) = S.unmerged n k z := by
  rw [Bool.eq_iff_iff, S.unmerged_iff, S.unmerged_iff, S.merged_congr n k z w]

variable [DecidableEq C] (c0 : C)

/-- The walk of the exponent difference along the tree: below a node at depth `t` where the
difference is `X`, at least `q^j * Gn j |X| / 2^j` of the `q^j` descendants at depth
`t + j` still have a nonzero difference. -/
theorem walk_lb (reps : List R) (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (hc0 : ∃ z0 : R, S.cl z0 = c0)
    (n : R) (k : Nat) : ∀ (j t : Nat) (x : R), t + j = k →
      reps.length ^ j * Gn j (S.Xi c0 n t x).natAbs
        ≤ (S.desc reps j t x).countP (fun z => decide (S.Xi c0 n k z ≠ 0)) * 2 ^ j := by
  intro j
  induction j with
  | zero =>
    intro t x ht
    have ht' : k = t := by omega
    rw [ht']
    show reps.length ^ 0 * Gn 0 (S.Xi c0 n t x).natAbs
      ≤ [x].countP (fun z => decide (S.Xi c0 n t z ≠ 0)) * 2 ^ 0
    rw [countP_cons', Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    show Gn 0 (S.Xi c0 n t x).natAbs ≤ 0 + b2n (decide (S.Xi c0 n t x ≠ 0))
    rw [Nat.zero_add]
    by_cases hx : S.Xi c0 n t x = 0
    · have e0 : Gn 0 (S.Xi c0 n t x).natAbs = 0 := by rw [hx]; rfl
      rw [e0]; exact Nat.zero_le _
    · have e1 : b2n (decide (S.Xi c0 n t x ≠ 0)) = 1 := by simp [b2n, hx]
      rw [e1]; exact Gn_0_le _
  | succ j ih =>
    intro t x ht
    show reps.length ^ (j+1) * Gn (j+1) (S.Xi c0 n t x).natAbs
      ≤ (reps.flatMap (fun w => S.desc reps j (t+1) (x + pw S.β t * w))).countP
          (fun z => decide (S.Xi c0 n k z ≠ 0)) * 2 ^ (j+1)
    rw [countP_flatMap']
    exact walk_step reps
      (fun w => decide (S.cl (iter S.T t x + S.mprod t x * w) = c0))
      (fun w => decide (S.cl (iter S.T t (x + n) + S.mprod t (x + n) * w) = c0))
      (fun w => (S.desc reps j (t+1) (x + pw S.β t * w)).countP
        (fun z => decide (S.Xi c0 n k z ≠ 0)))
      (fun w => S.Xi c0 n (t+1) (x + pw S.β t * w))
      (S.Xi c0 n t x) j
      ((S.zero_digit_unique c0 reps hcov hnd hc0 (iter S.T t x) (S.mprod t x)
          (S.mprod_coprime t x)).trans
        (S.zero_digit_unique c0 reps hcov hnd hc0 (iter S.T t (x + n)) (S.mprod t (x + n))
          (S.mprod_coprime t (x + n))).symm)
      (fun w _ => S.Xi_child c0 n t x w)
      (fun w _ => ih (t+1) (x + pw S.β t * w) (by omega))

/-- Below a node at the depth `v` where `β^v` exactly divides `n`: one child goes to `+1`,
another to `-1`. -/
theorem active_lb (reps : List R) (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (hc0 : ∃ z0 : R, S.cl z0 = c0)
    (n n' : R) (v : Nat) (hn : n = pw S.β v * n') (hn' : ¬ ∃ s : R, n = pw S.β (v+1) * s)
    (k j : Nat) (hk : v + 1 + j = k) (x : R) :
    2 * (reps.length ^ j * Gn j 1)
      ≤ (S.desc reps (j+1) v x).countP (fun z => decide (S.Xi c0 n k z ≠ 0)) * 2 ^ j := by
  show 2 * (reps.length ^ j * Gn j 1)
      ≤ (reps.flatMap (fun w => S.desc reps j (v+1) (x + pw S.β v * w))).countP
          (fun z => decide (S.Xi c0 n k z ≠ 0)) * 2 ^ j
  rw [countP_flatMap']
  exact active_step reps
    (fun w => decide (S.cl (iter S.T v x + S.mprod v x * w) = c0))
    (fun w => decide (S.cl (iter S.T v (x + n) + S.mprod v (x + n) * w) = c0))
    (fun w => (S.desc reps j (v+1) (x + pw S.β v * w)).countP
      (fun z => decide (S.Xi c0 n k z ≠ 0)))
    (fun w => S.Xi c0 n (v+1) (x + pw S.β v * w)) j
    (S.zero_digit_unique c0 reps hcov hnd hc0 (iter S.T v x) (S.mprod v x)
      (S.mprod_coprime v x))
    (S.zero_digit_unique c0 reps hcov hnd hc0 (iter S.T v (x + n)) (S.mprod v (x + n))
      (S.mprod_coprime v (x + n)))
    (fun w _ hh => S.active_digit c0 n n' v hn hn' x w (of_decide_eq_true hh.1)
      (of_decide_eq_true hh.2))
    (fun w _ => by
      have e := S.Xi_child c0 n v x w
      rw [S.Xi_idle c0 n n' v hn x, Int.zero_add] at e
      exact e)
    (fun w _ => S.walk_lb c0 reps hcov hnd hc0 n k j (v+1) (x + pw S.β v * w) (by omega))

/-- Above the depth `v` nothing happens: every child inherits the bound. -/
theorem idle_lb (reps : List R) (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (hc0 : ∃ z0 : R, S.cl z0 = c0)
    (n n' : R) (v : Nat) (hn : n = pw S.β v * n') (hn' : ¬ ∃ s : R, n = pw S.β (v+1) * s)
    (k j : Nat) (hk : v + 1 + j = k) : ∀ (i t : Nat) (x : R), t + i = v →
      2 * (reps.length ^ i * (reps.length ^ j * Gn j 1))
        ≤ (S.desc reps (j+1+i) t x).countP (fun z => decide (S.Xi c0 n k z ≠ 0)) * 2 ^ j := by
  intro i
  induction i with
  | zero =>
    intro t x ht
    have ht' : t = v := by omega
    rw [ht', Nat.pow_zero, Nat.one_mul]
    exact S.active_lb c0 reps hcov hnd hc0 n n' v hn hn' k j hk x
  | succ i ih =>
    intro t x ht
    show 2 * (reps.length ^ (i+1) * (reps.length ^ j * Gn j 1))
      ≤ (reps.flatMap (fun w => S.desc reps (j+1+i) (t+1) (x + pw S.β t * w))).countP
          (fun z => decide (S.Xi c0 n k z ≠ 0)) * 2 ^ j
    rw [countP_flatMap', ← sum_map_mul]
    have key := sum_const_lb
      (fun w => (S.desc reps (j+1+i) (t+1) (x + pw S.β t * w)).countP
          (fun z => decide (S.Xi c0 n k z ≠ 0)) * 2 ^ j)
      (2 * (reps.length ^ i * (reps.length ^ j * Gn j 1))) reps
      (fun w _ => ih (t+1) (x + pw S.β t * w) (by omega))
    have e : 2 * (reps.length ^ (i+1) * (reps.length ^ j * Gn j 1))
        = reps.length * (2 * (reps.length ^ i * (reps.length ^ j * Gn j 1))) := by
      rw [Nat.pow_succ]; grind
    rw [e]
    exact key

/-- Under the hypothesis of Proposition 3.3 the product of the multipliers is a unit times
`m` to the number of digits different from `c0`. -/
theorem mprod_form (m : R) (hM0 : ∃ u' : R, u' * S.M c0 = 1)
    (hM : ∀ c : C, c ≠ c0 → ∃ u u' : R, u * u' = 1 ∧ S.M c = u * m) :
    ∀ (k : Nat) (z : R), ∃ u u' : R, u * u' = 1 ∧ S.mprod k z = u * pw m (S.wt c0 k z) := by
  intro k
  induction k with
  | zero =>
    intro z
    refine ⟨1, 1, by grind, ?_⟩
    show (1 : R) = 1 * pw m 0
    rw [pw_zero]; grind
  | succ k ih =>
    intro z
    obtain ⟨u, u', huu, hu⟩ := ih (S.T z)
    show ∃ u u' : R, u * u' = 1 ∧
      S.M (S.cl z) * S.mprod k (S.T z) = u * pw m (ind c0 (S.cl z) + S.wt c0 k (S.T z))
    by_cases hc : S.cl z = c0
    · obtain ⟨v', hv'⟩ := hM0
      have hi : ind c0 (S.cl z) = 0 := by
        show (if S.cl z = c0 then 0 else 1) = 0
        exact if_pos hc
      refine ⟨S.M c0 * u, v' * u', ?_, ?_⟩
      · have e : S.M c0 * u * (v' * u') = (v' * S.M c0) * (u * u') := by grind
        rw [e, hv', huu]; grind
      · rw [hi, Nat.zero_add, hc, hu]; grind
    · obtain ⟨v, v', hvv, hv⟩ := hM (S.cl z) hc
      have hi : ind c0 (S.cl z) = 1 := by
        show (if S.cl z = c0 then 0 else 1) = 1
        exact if_neg hc
      refine ⟨v * u, v' * u', ?_, ?_⟩
      · have e : v * u * (v' * u') = (v * v') * (u * u') := by grind
        rw [e, hvv, huu]; grind
      · rw [hi, Nat.add_comm 1 _, pw_succ, hv, hu]; grind

theorem mprod_ne_of_wt (m : R) (hM0 : ∃ u' : R, u' * S.M c0 = 1)
    (hM : ∀ c : C, c ≠ c0 → ∃ u u' : R, u * u' = 1 ∧ S.M c = u * m)
    (hmc : ∀ x y : R, m * x = m * y → x = y) (hmn : ¬ ∃ m' : R, m * m' = 1)
    (k : Nat) (a b : R) (h : S.wt c0 k a ≠ S.wt c0 k b) : S.mprod k a ≠ S.mprod k b := by
  obtain ⟨u1, u1', h1, e1⟩ := S.mprod_form c0 m hM0 hM k a
  obtain ⟨u2, u2', h2, e2⟩ := S.mprod_form c0 m hM0 hM k b
  rw [e1, e2]
  exact unit_pw_ne m hmc hmn _ _ u1 u1' u2 u2' h1 h2 h

theorem mprod_cancel (m : R) (hM0 : ∃ u' : R, u' * S.M c0 = 1)
    (hM : ∀ c : C, c ≠ c0 → ∃ u u' : R, u * u' = 1 ∧ S.M c = u * m)
    (hmc : ∀ x y : R, m * x = m * y → x = y)
    (k : Nat) (z x y : R) (h : S.mprod k z * x = S.mprod k z * y) : x = y := by
  obtain ⟨u, u', huu, e⟩ := S.mprod_form c0 m hM0 hM k z
  rw [e] at h
  apply pw_cancel_gen m hmc (S.wt c0 k z)
  calc pw m (S.wt c0 k z) * x = (u * u') * (pw m (S.wt c0 k z) * x) := by rw [huu]; grind
    _ = u' * (u * pw m (S.wt c0 k z) * x) := by grind
    _ = u' * (u * pw m (S.wt c0 k z) * y) := by rw [h]
    _ = (u * u') * (pw m (S.wt c0 k z) * y) := by grind
    _ = pw m (S.wt c0 k z) * y := by rw [huu]; grind

/-- **Proposition 3.3.** Let the multiplier of the class `c0` be a unit and every other
multiplier a unit times `m`, with `m` cancellable and not a unit. Let `n` be divisible by
`β^v` and not by `β^(v+1)` (so `n ≠ 0`). Then for every `k ≥ 1` there is a complete system
`L` of the `q^k` classes modulo `β^k` in which the number `N` of starting points `z` whose
pair `(z, z+n)` is not merged at step `k` satisfies `(q^k)^2 ≤ k (q N)^2`, that is
`N / q^k ≥ 1 / (q √k)`. By `unmerged_congr` the number `N` is the same for every complete
system. -/
theorem rank_one_lower [DecidableEq R] (reps : List R)
    (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (hc0 : ∃ z0 : R, S.cl z0 = c0)
    (m : R) (hM0 : ∃ u' : R, u' * S.M c0 = 1)
    (hM : ∀ c : C, c ≠ c0 → ∃ u u' : R, u * u' = 1 ∧ S.M c = u * m)
    (hmc : ∀ x y : R, m * x = m * y → x = y) (hmn : ¬ ∃ m' : R, m * m' = 1)
    (n n' : R) (v : Nat) (hn : n = pw S.β v * n') (hn' : ¬ ∃ s : R, n = pw S.β (v+1) * s)
    (k : Nat) (hk : 1 ≤ k) :
    ∃ L : List R, L.length = reps.length ^ k ∧
      (∀ z : R, ∃ x ∈ L, ∃ w : R, z = x + pw S.β k * w) ∧
      L.Pairwise (fun x y => ¬ ∃ w : R, y = x + pw S.β k * w) ∧
      reps.length ^ k * reps.length ^ k ≤ k *
        ((reps.length * L.countP (S.unmerged n k))
          * (reps.length * L.countP (S.unmerged n k))) := by
  refine ⟨S.desc reps k 0 0, S.desc_length reps k 0 0, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨y, hy, s', hs'⟩ := S.desc_cover reps hcov k 0 0 z z (by rw [pw_zero]; grind)
    rw [Nat.zero_add] at hs'
    exact ⟨y, hy, s', hs'⟩
  · have h := S.desc_distinct reps hnd k 0 0
    rw [Nat.zero_add] at h
    exact h
  · have hq : 1 ≤ reps.length := by
      obtain ⟨w, hw, _⟩ := hcov 0
      exact List.length_pos_of_mem hw
    by_cases hkv : k ≤ v
    · obtain ⟨d, rfl⟩ : ∃ d, v = k + d := ⟨v - k, by omega⟩
      have e : n = pw S.β k * (pw S.β d * n') := by rw [hn, pw_add]; grind
      have hall : (S.desc reps k 0 0).countP (S.unmerged n k)
          = (S.desc reps k 0 0).length := by
        apply List.countP_eq_length.mpr
        intro z _
        rw [S.unmerged_iff]
        intro ⟨_, h2⟩
        rw [e, S.iter_local] at h2
        have h3 : S.mprod k z * (pw S.β d * n') = S.mprod k z * 0 := by grind
        have h4 := S.mprod_cancel c0 m hM0 hM hmc k z _ _ h3
        exact hn' ⟨0, by rw [e, h4]; grind⟩
      rw [hall, S.desc_length reps k 0 0]
      have h1 : reps.length ^ k ≤ reps.length * reps.length ^ k :=
        Nat.le_mul_of_pos_left _ hq
      exact Nat.le_trans (Nat.mul_le_mul h1 h1) (Nat.le_mul_of_pos_left _ hk)
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + v := ⟨k - v - 1, by omega⟩
      have hidle := S.idle_lb c0 reps hcov hnd hc0 n n' v hn hn' (j + 1 + v) j (by omega)
        v 0 0 (by omega)
      have hmono : (S.desc reps (j + 1 + v) 0 0).countP
            (fun z => decide (S.Xi c0 n (j + 1 + v) z ≠ 0))
          ≤ (S.desc reps (j + 1 + v) 0 0).countP (S.unmerged n (j + 1 + v)) := by
        apply List.countP_mono_left
        intro z _ hz
        have hz' : S.Xi c0 n (j + 1 + v) z ≠ 0 := of_decide_eq_true hz
        rw [S.unmerged_iff]
        intro ⟨h1, _⟩
        refine S.mprod_ne_of_wt c0 m hM0 hM hmc hmn (j + 1 + v) (z + n) z ?_ h1
        intro e
        apply hz'
        unfold Xi
        rw [e]
        omega
      have hN : 2 * (reps.length ^ v * reps.length ^ j * Gn j 1)
          ≤ (S.desc reps (j + 1 + v) 0 0).countP (S.unmerged n (j + 1 + v)) * 2 ^ j := by
        rw [Nat.mul_assoc]
        exact Nat.le_trans hidle (Nat.mul_le_mul_right _ hmono)
      have eq : reps.length ^ (j + 1 + v)
          = reps.length * (reps.length ^ v * reps.length ^ j) := by
        rw [Nat.pow_add, Nat.pow_succ]; grind
      rw [eq]
      exact rank_one_arith reps.length (reps.length ^ v * reps.length ^ j) (Gn j 1) (2 ^ j) _
        j v (Nat.two_pow_pos j) hN (Gn_bound j)

end Rule

/-! ## Part E. Proposition 3.2: unit ratios give a finite chain and geometric convergence

### E.1 A finite automaton read along uniform strings -/

theorem sum_const_ub {W : Type} (h : W → Nat) (c : Nat) : ∀ ws : List W,
    (∀ w ∈ ws, h w ≤ c) → (ws.map h).sum ≤ ws.length * c := by
  intro ws
  induction ws with
  | nil => intro _; simp
  | cons w ws ih =>
    intro hp
    have h1 := hp w (by simp)
    have h2 := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem sum_map_add_mul {W : Type} (f g : W → Nat) (b : Nat) : ∀ ws : List W,
    (ws.map (fun w => f w + g w * b)).sum = (ws.map f).sum + (ws.map g).sum * b := by
  intro ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons, Nat.add_mul]
    omega

theorem pow_pos' (b n : Nat) (h : 0 < b) : 0 < b ^ n := by
  induction n with
  | zero => show 0 < 1; decide
  | succ n ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih h

theorem decay_arith (X E b Q : Nat) (h : X + E * b ≤ Q * b) (h1 : 1 ≤ E) :
    X ≤ (Q - 1) * b := by
  have h2 : b ≤ E * b := Nat.le_mul_of_pos_left _ h1
  rw [Nat.sub_mul, Nat.one_mul]
  omega

/-- A sequence that never decreases and stays below `K` repeats a value within `K` steps. -/
theorem exists_plateau (c : Nat → Nat) (K : Nat) (hmono : ∀ l, c l ≤ c (l+1))
    (hK : ∀ l, c l ≤ K) : ∃ l, l ≤ K ∧ c l = c (l+1) := by
  apply Classical.byContradiction
  intro hno
  have hstrict : ∀ l, l ≤ K → c l < c (l+1) := by
    intro l hl
    have h1 := hmono l
    have h2 : c l ≠ c (l+1) := fun h => hno ⟨l, hl, h⟩
    omega
  have hgrow : ∀ i, i ≤ K + 1 → i ≤ c i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hstrict i (by omega)
      omega
  have h1 := hgrow (K+1) (Nat.le_refl _)
  have h2 := hK (K+1)
  omega

theorem countP_eq_of_le {W : Type} (p q : W → Bool) : ∀ l : List W,
    (∀ x ∈ l, p x = true → q x = true) → l.countP p = l.countP q →
    ∀ x ∈ l, q x = true → p x = true := by
  intro l
  induction l with
  | nil => intro _ _ x hx; cases hx
  | cons a l ih =>
    intro himp heq x hx hq
    have hm : l.countP p ≤ l.countP q :=
      List.countP_mono_left (fun y hy => himp y (List.mem_cons_of_mem _ hy))
    rw [countP_cons', countP_cons'] at heq
    have ha := himp a (by simp)
    have e0 : b2n false = 0 := rfl
    have e1 : b2n true = 1 := rfl
    rcases List.mem_cons.mp hx with hxa | hx'
    · rw [hxa] at hq
      rw [hxa]
      cases hp : p a with
      | true => rfl
      | false =>
        rw [hp, hq] at heq
        exfalso
        omega
    · have hb : b2n (p a) ≤ b2n (q a) := by
        cases hp : p a with
        | false => rw [e0]; exact Nat.zero_le _
        | true => rw [ha hp]; exact Nat.le_refl _
      exact ih (fun y hy => himp y (List.mem_cons_of_mem _ hy)) (by omega) x hx' hq

section Automaton
variable {σ C : Type} (F : σ → C → σ) (cs : List C)

theorem mem_strings_succ (w : List C) (l : Nat) :
    w ∈ Rule.strings cs (l+1) ↔ ∃ c ∈ cs, ∃ w' ∈ Rule.strings cs l, w = c :: w' := by
  show w ∈ cs.flatMap (fun c => (Rule.strings cs l).map (fun x => c :: x)) ↔ _
  rw [List.mem_flatMap]
  constructor
  · intro ⟨c, hc, hw⟩
    obtain ⟨w', hw', e⟩ := List.mem_map.mp hw
    exact ⟨c, hc, w', hw', e.symm⟩
  · intro ⟨c, hc, w', hw', e⟩
    exact ⟨c, hc, List.mem_map.mpr ⟨w', hw', e.symm⟩⟩

/-- Number of strings `w` of length `t` over `cs` such that `f` holds in the state reached
from `s` by reading `w`. -/
def cntg (f : σ → Bool) : Nat → σ → Nat
  | 0, s => b2n (f s)
  | t+1, s => (cs.map (fun c => cntg f t (F s c))).sum

theorem cntg_eq (f : σ → Bool) : ∀ (t : Nat) (s : σ),
    cntg F cs f t s = (Rule.strings cs t).countP (fun w => f (w.foldl F s)) := by
  intro t
  induction t with
  | zero =>
    intro s
    show b2n (f s) = [([] : List C)].countP (fun w => f (w.foldl F s))
    rw [countP_cons']
    show b2n (f s) = 0 + b2n (f s)
    rw [Nat.zero_add]
  | succ t ih =>
    intro s
    show (cs.map (fun c => cntg F cs f t (F s c))).sum
      = (cs.flatMap (fun c => (Rule.strings cs t).map (fun l => c :: l))).countP
          (fun w => f (w.foldl F s))
    rw [countP_flatMap']
    congr 1
    apply List.map_congr_left
    intro c _
    show cntg F cs f t (F s c)
      = ((Rule.strings cs t).map (fun l => c :: l)).countP (fun w => f (w.foldl F s))
    rw [ih, List.countP_map]
    rfl

theorem cntg_le (f : σ → Bool) : ∀ (t : Nat) (s : σ), cntg F cs f t s ≤ cs.length ^ t := by
  intro t
  induction t with
  | zero => intro s; exact b2n_le _
  | succ t ih =>
    intro s
    show (cs.map (fun c => cntg F cs f t (F s c))).sum ≤ cs.length ^ (t+1)
    rw [Nat.pow_succ, Nat.mul_comm]
    exact sum_const_ub _ _ cs (fun c _ => ih (F s c))

theorem cntg_zero (S : List σ) (hcl : ∀ s ∈ S, ∀ c ∈ cs, F s c ∈ S) (bad : σ → Bool)
    (hstay : ∀ s ∈ S, bad s = false → ∀ c ∈ cs, bad (F s c) = false) :
    ∀ (t : Nat) (s : σ), s ∈ S → bad s = false → cntg F cs bad t s = 0 := by
  intro t
  induction t with
  | zero => intro s _ hb; show b2n (bad s) = 0; rw [hb]; rfl
  | succ t ih =>
    intro s hs hb
    show (cs.map (fun c => cntg F cs bad t (F s c))).sum = 0
    have h := sum_const_ub (fun c => cntg F cs bad t (F s c)) 0 cs
      (fun c hc => Nat.le_of_eq (ih (F s c) (hcl s hs c hc) (hstay s hs hb c hc)))
    omega

theorem cntg_block (S : List σ) (hcl : ∀ s ∈ S, ∀ c ∈ cs, F s c ∈ S) (bad : σ → Bool)
    (hstay : ∀ s ∈ S, bad s = false → ∀ c ∈ cs, bad (F s c) = false)
    (t b : Nat) (hb : ∀ s ∈ S, cntg F cs bad t s ≤ b) : ∀ (l : Nat) (s : σ), s ∈ S →
      cntg F cs bad (l + t) s + cntg F cs (fun x => !bad x) l s * b ≤ cs.length ^ l * b := by
  intro l
  induction l with
  | zero =>
    intro s hs
    rw [Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    show cntg F cs bad t s + b2n (!bad s) * b ≤ b
    cases hbs : bad s with
    | false =>
      rw [cntg_zero F cs S hcl bad hstay t s hs hbs]
      show 0 + 1 * b ≤ b
      omega
    | true =>
      have h := hb s hs
      show cntg F cs bad t s + 0 * b ≤ b
      omega
  | succ l ih =>
    intro s hs
    rw [show l + 1 + t = (l + t) + 1 by omega]
    show (cs.map (fun c => cntg F cs bad (l + t) (F s c))).sum
        + (cs.map (fun c => cntg F cs (fun x => !bad x) l (F s c))).sum * b
        ≤ cs.length ^ (l+1) * b
    rw [← sum_map_add_mul]
    have h := sum_const_ub
      (fun c => cntg F cs bad (l + t) (F s c) + cntg F cs (fun x => !bad x) l (F s c) * b)
      (cs.length ^ l * b) cs (fun c hc => ih (F s c) (hcl s hs c hc))
    have e : cs.length ^ (l+1) * b = cs.length * (cs.length ^ l * b) := by
      rw [Nat.pow_succ]; grind
    rw [e]
    exact h

/-- If the states outside `bad` are never left, and from every state some string of length
`K` leads outside `bad`, the number of strings of length `K a + r` that end in `bad` is at
most `(q^K - 1)^a q^r`. -/
theorem cntg_decay (S : List σ) (hcl : ∀ s ∈ S, ∀ c ∈ cs, F s c ∈ S) (bad : σ → Bool)
    (hstay : ∀ s ∈ S, bad s = false → ∀ c ∈ cs, bad (F s c) = false) (K : Nat)
    (hesc : ∀ s ∈ S, 1 ≤ cntg F cs (fun x => !bad x) K s) : ∀ (a r : Nat) (s : σ), s ∈ S →
      cntg F cs bad (K * a + r) s ≤ (cs.length ^ K - 1) ^ a * cs.length ^ r := by
  intro a
  induction a with
  | zero =>
    intro r s _
    rw [Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    exact cntg_le F cs bad r s
  | succ a ih =>
    intro r s hs
    have h := cntg_block F cs S hcl bad hstay (K * a + r)
      ((cs.length ^ K - 1) ^ a * cs.length ^ r) (fun s' hs' => ih r s' hs') K s hs
    have e : (cs.length ^ K - 1) ^ (a+1) * cs.length ^ r
        = (cs.length ^ K - 1) * ((cs.length ^ K - 1) ^ a * cs.length ^ r) := by
      rw [Nat.pow_succ]; grind
    rw [show K * (a + 1) + r = K + (K * a + r) by rw [Nat.mul_succ]; omega, e]
    exact decay_arith _ _ _ _ h (hesc s hs)

/-- `can good l s`: some string of length `l` leads from `s` to a good state. -/
def can (good : σ → Bool) : Nat → σ → Bool
  | 0, s => good s
  | l+1, s => cs.any (fun c => can good l (F s c))

theorem can_succ_iff (good : σ → Bool) (l : Nat) (s : σ) :
    can F cs good (l+1) s = true ↔ ∃ c ∈ cs, can F cs good l (F s c) = true := by
  show cs.any (fun c => can F cs good l (F s c)) = true ↔ _
  exact List.any_eq_true

theorem can_iff (good : σ → Bool) : ∀ (l : Nat) (s : σ),
    can F cs good l s = true ↔ ∃ w ∈ Rule.strings cs l, good (w.foldl F s) = true := by
  intro l
  induction l with
  | zero =>
    intro s
    constructor
    · intro h; exact ⟨[], List.mem_singleton.mpr rfl, h⟩
    · intro ⟨w, hw, h⟩
      have e : w = [] := List.mem_singleton.mp hw
      rw [e] at h; exact h
  | succ l ih =>
    intro s
    rw [can_succ_iff]
    constructor
    · intro ⟨c, hc, h⟩
      obtain ⟨w, hw, hg⟩ := (ih (F s c)).mp h
      exact ⟨c :: w, (mem_strings_succ cs _ l).mpr ⟨c, hc, w, hw, rfl⟩, hg⟩
    · intro ⟨w, hw, hg⟩
      obtain ⟨c, hc, w', hw', e⟩ := (mem_strings_succ cs w l).mp hw
      rw [e] at hg
      exact ⟨c, hc, (ih (F s c)).mpr ⟨w', hw', hg⟩⟩

theorem can_mono (good : σ → Bool) (c1 : C) (hc1 : c1 ∈ cs)
    (habs : ∀ s, good s = true → ∀ c ∈ cs, good (F s c) = true) :
    ∀ (l : Nat) (s : σ), can F cs good l s = true → can F cs good (l+1) s = true := by
  intro l
  induction l with
  | zero =>
    intro s h
    exact (can_succ_iff F cs good 0 s).mpr ⟨c1, hc1, habs s h c1 hc1⟩
  | succ l ih =>
    intro s h
    obtain ⟨c, hc, h'⟩ := (can_succ_iff F cs good l s).mp h
    exact (can_succ_iff F cs good (l+1) s).mpr ⟨c, hc, ih (F s c) h'⟩

/-- In a closed list `S` of states, what can be reached at all can be reached in exactly
`S.length` steps. -/
theorem can_stable (S : List σ) (hcl : ∀ s ∈ S, ∀ c ∈ cs, F s c ∈ S) (good : σ → Bool)
    (c1 : C) (hc1 : c1 ∈ cs) (habs : ∀ s, good s = true → ∀ c ∈ cs, good (F s c) = true) :
    ∀ (j : Nat) (s : σ), s ∈ S → can F cs good j s = true →
      can F cs good S.length s = true := by
  obtain ⟨l, hl, heq⟩ := exists_plateau (fun l => S.countP (can F cs good l)) S.length
    (fun l => List.countP_mono_left (fun s _ h => can_mono F cs good c1 hc1 habs l s h))
    (fun l => List.countP_le_length)
  have hback : ∀ s ∈ S, can F cs good (l+1) s = true → can F cs good l s = true :=
    countP_eq_of_le (can F cs good l) (can F cs good (l+1)) S
      (fun s _ h => can_mono F cs good c1 hc1 habs l s h) heq
  have hprop : ∀ (j : Nat) (s : σ), s ∈ S → can F cs good (l + j) s = true →
      can F cs good l s = true := by
    intro j
    induction j with
    | zero => intro s _ h; exact h
    | succ j ih =>
      intro s hs h
      obtain ⟨c, hc, h'⟩ := (can_succ_iff F cs good (l + j) s).mp h
      have h'' := ih (F s c) (hcl s hs c hc) h'
      exact hback s hs ((can_succ_iff F cs good l s).mpr ⟨c, hc, h''⟩)
  have hup : ∀ (d i : Nat) (s : σ), can F cs good i s = true →
      can F cs good (i + d) s = true := by
    intro d
    induction d with
    | zero => intro i s h; exact h
    | succ d ih => intro i s h; exact can_mono F cs good c1 hc1 habs (i + d) s (ih i s h)
  intro j s hs h
  have h1 : can F cs good l s = true := by
    by_cases hj : j ≤ l
    · have h2 := hup (l - j) j s h
      rw [show j + (l - j) = l by omega] at h2
      exact h2
    · have hj' : j = l + (j - l) := by omega
      rw [hj'] at h
      exact hprop (j - l) s hs h
  have h3 := hup (S.length - l) l s h1
  rw [show l + (S.length - l) = S.length by omega] at h3
  exact h3

theorem bad_stays (S : List σ) (hcl : ∀ s ∈ S, ∀ c ∈ cs, F s c ∈ S) (bad : σ → Bool)
    (hstay : ∀ s ∈ S, bad s = false → ∀ c ∈ cs, bad (F s c) = false) :
    ∀ (l : Nat) (s : σ), s ∈ S → bad s = false →
      ∀ w ∈ Rule.strings cs l, bad (w.foldl F s) = false := by
  intro l
  induction l with
  | zero =>
    intro s _ hb w hw
    have e : w = [] := List.mem_singleton.mp hw
    rw [e]; exact hb
  | succ l ih =>
    intro s hs hb w hw
    obtain ⟨c, hc, w', hw', e⟩ := (mem_strings_succ cs w l).mp hw
    rw [e]
    exact ih (F s c) (hcl s hs c hc) (hstay s hs hb c hc) w' hw'

/-- A state is undecided when it is not good and a good state can still be reached. -/
def undec (good : σ → Bool) (K : Nat) (s : σ) : Bool := !good s && can F cs good K s

/-- **Geometric decay in a finite chain.** Let `S` be a closed list of states, `K` its
length and `q` the number of letters. The number of strings of length `K a + r` that lead
from a state of `S` to an undecided state is at most `(q^K - 1)^a q^r`. -/
theorem undec_decay (S : List σ) (hcl : ∀ s ∈ S, ∀ c ∈ cs, F s c ∈ S) (good : σ → Bool)
    (c1 : C) (hc1 : c1 ∈ cs) (habs : ∀ s, good s = true → ∀ c ∈ cs, good (F s c) = true) :
    ∀ (a r : Nat) (s : σ), s ∈ S →
      (Rule.strings cs (S.length * a + r)).countP
          (fun w => undec F cs good S.length (w.foldl F s))
        ≤ (cs.length ^ S.length - 1) ^ a * cs.length ^ r := by
  have hstay : ∀ s ∈ S, undec F cs good S.length s = false →
      ∀ c ∈ cs, undec F cs good S.length (F s c) = false := by
    intro s hs hb c hc
    show (!good (F s c) && can F cs good S.length (F s c)) = false
    cases hg : good (F s c) with
    | true => rfl
    | false =>
      cases hcan : can F cs good S.length (F s c) with
      | false => rfl
      | true =>
        exfalso
        have h1 : can F cs good S.length s = true :=
          can_stable F cs S hcl good c1 hc1 habs (S.length + 1) s hs
            ((can_succ_iff F cs good S.length s).mpr ⟨c, hc, hcan⟩)
        have hb' : (!good s && can F cs good S.length s) = false := hb
        rw [h1, Bool.and_true] at hb'
        have h2 : good s = true := by
          cases hgs : good s with
          | true => rfl
          | false => rw [hgs] at hb'; exact absurd hb' (by decide)
        have h3 := habs s h2 c hc
        rw [hg] at h3
        exact absurd h3 (by decide)
  have hesc : ∀ s ∈ S, 1 ≤ cntg F cs (fun x => !undec F cs good S.length x) S.length s := by
    intro s hs
    rw [cntg_eq]
    apply List.countP_pos_iff.mpr
    cases hcan : can F cs good S.length s with
    | true =>
      obtain ⟨w, hw, hg⟩ := (can_iff F cs good S.length s).mp hcan
      refine ⟨w, hw, ?_⟩
      show (!(!good (w.foldl F s) && can F cs good S.length (w.foldl F s))) = true
      rw [hg]; rfl
    | false =>
      have hb : undec F cs good S.length s = false := by
        show (!good s && can F cs good S.length s) = false
        rw [hcan, Bool.and_false]
      have hne : 0 < (Rule.strings cs S.length).length := by
        rw [Rule.strings_length]; exact pow_pos' _ _ (List.length_pos_of_mem hc1)
      obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hne
      refine ⟨w, hw, ?_⟩
      have h := bad_stays F cs S hcl (undec F cs good S.length) hstay S.length s hs hb w hw
      show (!undec F cs good S.length (w.foldl F s)) = true
      rw [h]; rfl
  intro a r s hs
  rw [← cntg_eq]
  exact cntg_decay F cs S hcl (undec F cs good S.length) hstay S.length hesc a r s hs

end Automaton

section Automaton2
variable {σ C : Type} (F : σ → C → σ) (cs : List C)

/-- A state of a closed list from which no good state can be reached keeps this property. -/
theorem cannot_stays (S : List σ) (hcl : ∀ s ∈ S, ∀ c ∈ cs, F s c ∈ S) (good : σ → Bool)
    (c1 : C) (hc1 : c1 ∈ cs) (habs : ∀ s, good s = true → ∀ c ∈ cs, good (F s c) = true)
    (s : σ) (hs : s ∈ S) (h : can F cs good S.length s = false) (c : C) (hc : c ∈ cs) :
    can F cs good S.length (F s c) = false := by
  cases hcan : can F cs good S.length (F s c) with
  | false => rfl
  | true =>
    have h1 := can_stable F cs S hcl good c1 hc1 habs (S.length + 1) s hs
      ((can_succ_iff F cs good S.length s).mpr ⟨c, hc, hcan⟩)
    rw [h] at h1
    exact absurd h1 (by decide)

theorem cannot_good (S : List σ) (hcl : ∀ s ∈ S, ∀ c ∈ cs, F s c ∈ S) (good : σ → Bool)
    (c1 : C) (hc1 : c1 ∈ cs) (habs : ∀ s, good s = true → ∀ c ∈ cs, good (F s c) = true)
    (s : σ) (hs : s ∈ S) (h : can F cs good S.length s = false) : good s = false := by
  cases hg : good s with
  | false => rfl
  | true =>
    have h1 := can_stable F cs S hcl good c1 hc1 habs 0 s hs hg
    rw [h] at h1
    exact absurd h1 (by decide)

end Automaton2

/-! ### E.2 The pair automaton of a rule whose multipliers differ by units

Here `M c = m * u c` with units `u c`. If `y = ρ x + δ`, then `T y = ρ' T x + δ'` with
`ρ' = ρ u(c') / u(c)` and `β δ' = m u(c') δ + a(c') - ρ' a(c)`, where `c` is the class of `x`
and `c'` the class of `y`, which depends only on `c` and on the state `(ρ, δ)`. -/

namespace Rule
variable {R C : Type} [Lean.Grind.CommRing R] (S : Rule R C)

open Classical in
/-- Exact division by `β` where it is possible, the fallback value `d` otherwise. -/
noncomputable def divβ (d x : R) : R :=
  if h : ∃ w : R, S.β * w = x then Classical.choose h else d

open Classical in
theorem divβ_eq (d x w : R) (h : S.β * w = x) : S.divβ d x = w := by
  have hex : ∃ w : R, S.β * w = x := ⟨w, h⟩
  unfold divβ
  rw [dif_pos hex]
  apply S.cancel
  rw [Classical.choose_spec hex, h]

open Classical in
theorem divβ_cases (d x : R) : S.divβ d x = d ∨ S.β * S.divβ d x = x := by
  unfold divβ
  by_cases hex : ∃ w : R, S.β * w = x
  · rw [dif_pos hex]; exact Or.inr (Classical.choose_spec hex)
  · rw [dif_neg hex]; exact Or.inl rfl

/-- The class of the second point, from the state `(ρ, δ)` and the class of the first. -/
def pcl (rep : C → R) (s : R × R) (c : C) : C := S.cl (s.1 * rep c + s.2)

/-- One step of the pair automaton. -/
noncomputable def pstep (m : R) (u uinv rep : C → R) (s : R × R) (c : C) : R × R :=
  (s.1 * u (S.pcl rep s c) * uinv c,
   S.divβ s.2 (m * u (S.pcl rep s c) * s.2 + S.a (S.pcl rep s c)
     - s.1 * u (S.pcl rep s c) * uinv c * S.a c))

theorem pstep_spec (m : R) (u uinv rep : C → R) (hu : ∀ c, u c * uinv c = 1)
    (hM : ∀ c, S.M c = m * u c) (hrep : ∀ z, S.cl (rep (S.cl z)) = S.cl z)
    (s : R × R) (x y : R) (hy : y = s.1 * x + s.2) :
    S.T y = (S.pstep m u uinv rep s (S.cl x)).1 * S.T x
      + (S.pstep m u uinv rep s (S.cl x)).2 := by
  obtain ⟨w, hw⟩ := S.cl_eq (rep (S.cl x)) x (hrep x)
  have hc : S.pcl rep s (S.cl x) = S.cl y := by
    have e : y = (s.1 * rep (S.cl x) + s.2) + S.β * (s.1 * w) :=
      calc y = s.1 * x + s.2 := hy
        _ = s.1 * (rep (S.cl x) + S.β * w) + s.2 := by rw [← hw]
        _ = (s.1 * rep (S.cl x) + s.2) + S.β * (s.1 * w) := by grind
    show S.cl (s.1 * rep (S.cl x) + s.2) = S.cl y
    rw [e, S.cl_add]
  have hd : S.β * (S.T y - s.1 * u (S.cl y) * uinv (S.cl x) * S.T x)
      = m * u (S.cl y) * s.2 + S.a (S.cl y)
        - s.1 * u (S.cl y) * uinv (S.cl x) * S.a (S.cl x) := by
    have e1 := S.spec y
    have e2 := S.spec x
    rw [hM] at e1 e2
    have e3 := hu (S.cl x)
    calc S.β * (S.T y - s.1 * u (S.cl y) * uinv (S.cl x) * S.T x)
        = S.β * S.T y - s.1 * u (S.cl y) * uinv (S.cl x) * (S.β * S.T x) := by grind
      _ = (m * u (S.cl y) * y + S.a (S.cl y))
            - s.1 * u (S.cl y) * uinv (S.cl x) * (m * u (S.cl x) * x + S.a (S.cl x)) := by
          rw [e1, e2]
      _ = m * u (S.cl y) * (y - s.1 * x * (u (S.cl x) * uinv (S.cl x))) + S.a (S.cl y)
            - s.1 * u (S.cl y) * uinv (S.cl x) * S.a (S.cl x) := by grind
      _ = m * u (S.cl y) * s.2 + S.a (S.cl y)
            - s.1 * u (S.cl y) * uinv (S.cl x) * S.a (S.cl x) := by rw [e3, hy]; grind
  have h2 : (S.pstep m u uinv rep s (S.cl x)).2
      = S.T y - s.1 * u (S.cl y) * uinv (S.cl x) * S.T x := by
    show S.divβ s.2 (m * u (S.pcl rep s (S.cl x)) * s.2 + S.a (S.pcl rep s (S.cl x))
      - s.1 * u (S.pcl rep s (S.cl x)) * uinv (S.cl x) * S.a (S.cl x)) = _
    rw [hc]
    exact S.divβ_eq _ _ _ hd
  have h1 : (S.pstep m u uinv rep s (S.cl x)).1 = s.1 * u (S.cl y) * uinv (S.cl x) := by
    show s.1 * u (S.pcl rep s (S.cl x)) * uinv (S.cl x) = _
    rw [hc]
  rw [h1, h2]
  grind

/-- The merged state `(1, 0)` does not move. -/
theorem pstep_one (m : R) (u uinv rep : C → R) (hu : ∀ c, u c * uinv c = 1) (c : C)
    (hc : S.cl (rep c) = c) :
    S.pstep m u uinv rep ((1 : R), (0 : R)) c = ((1 : R), (0 : R)) := by
  have hp : S.pcl rep ((1 : R), (0 : R)) c = c := by
    show S.cl ((1 : R) * rep c + 0) = c
    have e : (1 : R) * rep c + 0 = rep c := by grind
    rw [e]
    exact hc
  have e3 := hu c
  have h1 : (1 : R) * u c * uinv c = 1 := by grind
  have h2 : S.β * 0 = m * u c * 0 + S.a c - (1 : R) * u c * uinv c * S.a c := by grind
  apply Prod.ext
  · show (1 : R) * u (S.pcl rep ((1 : R), (0 : R)) c) * uinv c = 1
    rw [hp]
    exact h1
  · show S.divβ (0 : R) (m * u (S.pcl rep ((1 : R), (0 : R)) c) * 0
        + S.a (S.pcl rep ((1 : R), (0 : R)) c)
        - (1 : R) * u (S.pcl rep ((1 : R), (0 : R)) c) * uinv c * S.a c) = 0
    rw [hp]
    exact S.divβ_eq 0 _ 0 h2

/-- The state of the pair `(z, z + n)` after `t` steps. -/
noncomputable def pst (m : R) (u uinv rep : C → R) (n : R) : Nat → R → R × R
  | 0, _ => (1, n)
  | t+1, z => S.pstep m u uinv rep (pst m u uinv rep n t z) (S.cl (iter S.T t z))

/-- **Proposition 3.2, first part.** For a rule with `M c = m * u c`, units `u c`, the two
orbits satisfy `T^t (z + n) = ρ_t T^t z + δ_t` with `(ρ_t, δ_t)` in the ring. -/
theorem pst_spec (m : R) (u uinv rep : C → R) (hu : ∀ c, u c * uinv c = 1)
    (hM : ∀ c, S.M c = m * u c) (hrep : ∀ z, S.cl (rep (S.cl z)) = S.cl z) (n : R) :
    ∀ (t : Nat) (z : R), iter S.T t (z + n)
      = (S.pst m u uinv rep n t z).1 * iter S.T t z + (S.pst m u uinv rep n t z).2 := by
  intro t
  induction t with
  | zero => intro z; show z + n = (1 : R) * z + n; grind
  | succ t ih =>
    intro z
    exact S.pstep_spec m u uinv rep hu hM hrep (S.pst m u uinv rep n t z) (iter S.T t z)
      (iter S.T t (z + n)) (ih z)

theorem pst_merged (m : R) (u uinv rep : C → R) (hu : ∀ c, u c * uinv c = 1)
    (hM : ∀ c, S.M c = m * u c) (hrep : ∀ z, S.cl (rep (S.cl z)) = S.cl z) (n : R)
    (t : Nat) (z : R) (h : S.pst m u uinv rep n t z = ((1 : R), (0 : R))) :
    iter S.T t (z + n) = iter S.T t z := by
  have e := S.pst_spec m u uinv rep hu hM hrep n t z
  rw [h] at e
  rw [e]
  show (1 : R) * iter S.T t z + 0 = iter S.T t z
  grind

/-- The state is the automaton read along the digits of `z`. -/
theorem pst_eq_fold (m : R) (u uinv rep : C → R) (n : R) : ∀ (t : Nat) (z : R),
    S.pst m u uinv rep n t z = (S.digits t z).foldl (S.pstep m u uinv rep) (1, n) := by
  intro t
  induction t with
  | zero => intro z; rfl
  | succ t ih =>
    intro z
    rw [S.digits_snoc, List.foldl_append, ← ih z]
    rfl

theorem pst_mem (cs : List C) (h1 : ∀ z, S.cl z ∈ cs) (m : R) (u uinv rep : C → R) (n : R)
    (St : List (R × R)) (hn : ((1 : R), n) ∈ St)
    (hcl : ∀ s ∈ St, ∀ c ∈ cs, S.pstep m u uinv rep s c ∈ St) :
    ∀ (t : Nat) (z : R), S.pst m u uinv rep n t z ∈ St := by
  intro t
  induction t with
  | zero => intro z; exact hn
  | succ t ih => intro z; exact hcl _ (ih z) _ (h1 _)

/-- The merged state. -/
def isOne [DecidableEq R] (s : R × R) : Bool := decide (s = ((1 : R), (0 : R)))

theorem isOne_abs [DecidableEq R] (cs : List C) (m : R) (u uinv rep : C → R)
    (hu : ∀ c, u c * uinv c = 1) (hrep : ∀ c ∈ cs, S.cl (rep c) = c) :
    ∀ s : R × R, isOne s = true → ∀ c ∈ cs, isOne (S.pstep m u uinv rep s c) = true := by
  intro s hs c hc
  have e : s = ((1 : R), (0 : R)) := of_decide_eq_true hs
  rw [e, S.pstep_one m u uinv rep hu c (hrep c hc)]
  exact decide_eq_true rfl

/-- **Proposition 3.2, geometric convergence.** Let the states of the pair stay in a
finite list `St` (closed under the automaton, containing the initial state `(1, n)`), let
`K` be its length and `q` the number of classes. Among the `q^(K a + r)` starting classes
modulo `β^(K a + r)`, those whose pair is not merged but can still merge are at most
`(q^K - 1)^a q^r`. -/
theorem unit_ratio_decay [DecidableEq R] (cs : List C) (h1 : ∀ z, S.cl z ∈ cs)
    (h3 : cs.Pairwise (· ≠ ·)) (m : R) (u uinv rep : C → R) (hu : ∀ c, u c * uinv c = 1)
    (hrep : ∀ c ∈ cs, S.cl (rep c) = c) (n : R) (St : List (R × R))
    (hn : ((1 : R), n) ∈ St) (hcl : ∀ s ∈ St, ∀ c ∈ cs, S.pstep m u uinv rep s c ∈ St)
    (a r : Nat) :
    ∃ L : List R, L.length = cs.length ^ (St.length * a + r) ∧
      (∀ z : R, ∃ x ∈ L, ∃ w : R, z = x + pw S.β (St.length * a + r) * w) ∧
      L.Pairwise (fun x y => ¬ ∃ w : R, y = x + pw S.β (St.length * a + r) * w) ∧
      L.countP (fun z => undec (S.pstep m u uinv rep) cs isOne St.length
          (S.pst m u uinv rep n (St.length * a + r) z))
        ≤ (cs.length ^ St.length - 1) ^ a * cs.length ^ r := by
  obtain ⟨L, hL, hlen, hcov, hpw⟩ := S.complete_system cs h1
    (fun c hc => ⟨rep c, hrep c hc⟩) h3 (St.length * a + r)
  refine ⟨L, hlen, hcov, hpw, ?_⟩
  have key := undec_decay (S.pstep m u uinv rep) cs St hcl isOne (S.cl 0) (h1 0)
    (S.isOne_abs cs m u uinv rep hu hrep) a r ((1 : R), n) hn
  rw [← hL, List.countP_map] at key
  have e : (fun z => undec (S.pstep m u uinv rep) cs isOne St.length
        (S.pst m u uinv rep n (St.length * a + r) z))
      = (fun w : List C => undec (S.pstep m u uinv rep) cs isOne St.length
        (w.foldl (S.pstep m u uinv rep) ((1 : R), n))) ∘ S.digits (St.length * a + r) := by
    funext z
    show _ = undec (S.pstep m u uinv rep) cs isOne St.length
      ((S.digits (St.length * a + r) z).foldl (S.pstep m u uinv rep) ((1 : R), n))
    rw [S.pst_eq_fold]
  rw [e]
  exact key

/-- A pair that is neither merged nor undecided at time `t` never merges afterwards. -/
theorem unit_ratio_dead [DecidableEq R] (cs : List C) (h1 : ∀ z, S.cl z ∈ cs) (m : R)
    (u uinv rep : C → R) (hu : ∀ c, u c * uinv c = 1) (hrep : ∀ c ∈ cs, S.cl (rep c) = c)
    (n : R) (St : List (R × R)) (hn : ((1 : R), n) ∈ St)
    (hcl : ∀ s ∈ St, ∀ c ∈ cs, S.pstep m u uinv rep s c ∈ St) (t : Nat) (z : R)
    (hne : S.pst m u uinv rep n t z ≠ ((1 : R), (0 : R)))
    (hund : undec (S.pstep m u uinv rep) cs isOne St.length
      (S.pst m u uinv rep n t z) = false) :
    ∀ j : Nat, S.pst m u uinv rep n (t + j) z ≠ ((1 : R), (0 : R)) := by
  have habs := S.isOne_abs cs m u uinv rep hu hrep
  have hg : isOne (S.pst m u uinv rep n t z) = false := decide_eq_false hne
  have hcan : can (S.pstep m u uinv rep) cs isOne St.length
      (S.pst m u uinv rep n t z) = false := by
    have h' : (!isOne (S.pst m u uinv rep n t z)
        && can (S.pstep m u uinv rep) cs isOne St.length (S.pst m u uinv rep n t z))
        = false := hund
    rw [hg] at h'
    exact h'
  have hall : ∀ j : Nat, can (S.pstep m u uinv rep) cs isOne St.length
      (S.pst m u uinv rep n (t + j) z) = false := by
    intro j
    induction j with
    | zero => exact hcan
    | succ j ih =>
      show can (S.pstep m u uinv rep) cs isOne St.length
        (S.pstep m u uinv rep (S.pst m u uinv rep n (t + j) z)
          (S.cl (iter S.T (t + j) z))) = false
      exact cannot_stays (S.pstep m u uinv rep) cs St hcl isOne (S.cl 0) (h1 0) habs
        (S.pst m u uinv rep n (t + j) z)
        (S.pst_mem cs h1 m u uinv rep n St hn hcl (t + j) z) ih _ (h1 _)
  intro j heq
  have hf := cannot_good (S.pstep m u uinv rep) cs St hcl isOne (S.cl 0) (h1 0) habs
    (S.pst m u uinv rep n (t + j) z)
    (S.pst_mem cs h1 m u uinv rep n St hn hcl (t + j) z) (hall j)
  have ht : isOne (S.pst m u uinv rep n (t + j) z) = true := decide_eq_true heq
  rw [hf] at ht
  exact absurd ht (by decide)

end Rule

/-! ### E.3 On the Gaussian integers the states are finitely many when `|m| < |β|` -/

theorem sq_nn (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rw [Int.neg_mul_neg] at h'
    exact h'

theorem sq_lt (a b : Int) (ha : 0 ≤ a) (h : a < b) : a * a < b * b := by
  have hb : 0 < b := Int.lt_of_le_of_lt ha h
  have h1 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h) ha
  have h2 : a * b < b * b := Int.mul_lt_mul_of_pos_right h hb
  omega

theorem abs_le_of_sq (a B : Int) (hB : 0 ≤ B) (h : a * a ≤ B * B) : -B ≤ a ∧ a ≤ B := by
  constructor
  · apply Int.not_lt.mp
    intro hlt
    have h1 := sq_lt B (-a) hB (by omega)
    rw [Int.neg_mul_neg] at h1
    omega
  · apply Int.not_lt.mp
    intro hlt
    have h1 := sq_lt B a hB hlt
    omega

theorem eq_one_of_mul (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b = 1) :
    a = 1 ∧ b = 1 := by
  have ha1 : 1 ≤ a := by
    apply Int.not_lt.mp
    intro hlt
    have e : a = 0 := by omega
    rw [e, Int.zero_mul] at h
    omega
  have hb1 : 1 ≤ b := by
    apply Int.not_lt.mp
    intro hlt
    have e : b = 0 := by omega
    rw [e, Int.mul_zero] at h
    omega
  have h1 : a * 1 ≤ a * b := Int.mul_le_mul_of_nonneg_left hb1 ha
  have h2 : 1 * b ≤ a * b := Int.mul_le_mul_of_nonneg_right ha1 hb
  rw [Int.mul_one] at h1
  rw [Int.one_mul] at h2
  omega

/-- The triangle inequality for squared lengths, without square roots. -/
theorem tri_int (X Y D E p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) (hX : X ≤ p * p)
    (hY : Y ≤ q * q) (h0Y : 0 ≤ Y) (hXY : X * Y = D * D + E * E) :
    X + Y + 2 * D ≤ (p + q) * (p + q) := by
  have hE := sq_nn E
  have h1 : X * Y ≤ (p * p) * (q * q) := Int.mul_le_mul hX hY h0Y (sq_nn p)
  have e : (p * p) * (q * q) = (p * q) * (p * q) := by grind
  have hD : D ≤ p * q := by
    apply Int.not_lt.mp
    intro hlt
    have h2 := sq_lt (p * q) D (Int.mul_nonneg hp hq) hlt
    omega
  have e2 : (p + q) * (p + q) = p * p + q * q + 2 * (p * q) := by grind
  omega

namespace G

/-- The norm `re² + im²`. -/
def nrm (z : G) : Int := z.re * z.re + z.im * z.im

theorem nrm_nonneg (z : G) : 0 ≤ nrm z := Int.add_nonneg (sq_nn _) (sq_nn _)

theorem nrm_mul (x y : G) : nrm (x * y) = nrm x * nrm y := by
  show (x.re * y.re - x.im * y.im) * (x.re * y.re - x.im * y.im)
      + (x.re * y.im + x.im * y.re) * (x.re * y.im + x.im * y.re)
    = (x.re * x.re + x.im * x.im) * (y.re * y.re + y.im * y.im)
  grind

theorem nrm_one : nrm (1 : G) = 1 := rfl

theorem nrm_unit (x y : G) (h : x * y = 1) : nrm x = 1 ∧ nrm y = 1 := by
  have h1 : nrm x * nrm y = 1 := by
    rw [← nrm_mul, h]
    exact nrm_one
  exact eq_one_of_mul _ _ (nrm_nonneg x) (nrm_nonneg y) h1

theorem nrm_add_le (x y : G) (s p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : s * s * nrm x ≤ p * p) (hy : s * s * nrm y ≤ q * q) :
    s * s * nrm (x + y) ≤ (p + q) * (p + q) := by
  have e1 : s * s * nrm (x + y) = s * s * nrm x + s * s * nrm y
      + 2 * (s * s * (x.re * y.re + x.im * y.im)) := by
    show s * s * ((x.re + y.re) * (x.re + y.re) + (x.im + y.im) * (x.im + y.im))
      = s * s * (x.re * x.re + x.im * x.im) + s * s * (y.re * y.re + y.im * y.im)
        + 2 * (s * s * (x.re * y.re + x.im * y.im))
    grind
  have e2 : (s * s * nrm x) * (s * s * nrm y)
      = (s * s * (x.re * y.re + x.im * y.im)) * (s * s * (x.re * y.re + x.im * y.im))
        + (s * s * (x.re * y.im - x.im * y.re)) * (s * s * (x.re * y.im - x.im * y.re)) := by
    show (s * s * (x.re * x.re + x.im * x.im)) * (s * s * (y.re * y.re + y.im * y.im)) = _
    grind
  rw [e1]
  exact tri_int _ _ _ _ p q hp hq hx hy (Int.mul_nonneg (sq_nn s) (nrm_nonneg y)) e2

theorem nrm_sub_le (x y : G) (s p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : s * s * nrm x ≤ p * p) (hy : s * s * nrm y ≤ q * q) :
    s * s * nrm (x - y) ≤ (p + q) * (p + q) := by
  have e1 : s * s * nrm (x - y) = s * s * nrm x + s * s * nrm y
      + 2 * (-(s * s * (x.re * y.re + x.im * y.im))) := by
    show s * s * ((x.re - y.re) * (x.re - y.re) + (x.im - y.im) * (x.im - y.im))
      = s * s * (x.re * x.re + x.im * x.im) + s * s * (y.re * y.re + y.im * y.im)
        + 2 * (-(s * s * (x.re * y.re + x.im * y.im)))
    grind
  have e2 : (s * s * nrm x) * (s * s * nrm y)
      = (-(s * s * (x.re * y.re + x.im * y.im))) * (-(s * s * (x.re * y.re + x.im * y.im)))
        + (s * s * (x.re * y.im - x.im * y.re)) * (s * s * (x.re * y.im - x.im * y.re)) := by
    show (s * s * (x.re * x.re + x.im * x.im)) * (s * s * (y.re * y.re + y.im * y.im)) = _
    grind
  rw [e1]
  exact tri_int _ _ _ _ p q hp hq hx hy (Int.mul_nonneg (sq_nn s) (nrm_nonneg y)) e2

/-- All Gaussian integers with both coordinates between `-B` and `B`. -/
def box (B : Nat) : List G :=
  (List.range (2 * B + 1)).flatMap (fun (i : Nat) =>
    (List.range (2 * B + 1)).map (fun (j : Nat) => (⟨(i : Int) - (B : Int), (j : Int) - (B : Int)⟩ : G)))

theorem mem_box (z : G) (B : Nat) (h : nrm z ≤ (B : Int) * B) : z ∈ box B := by
  have hre : z.re * z.re ≤ (B : Int) * B := by
    have h0 := sq_nn z.im
    unfold nrm at h
    omega
  have him : z.im * z.im ≤ (B : Int) * B := by
    have h0 := sq_nn z.re
    unfold nrm at h
    omega
  have h1 := abs_le_of_sq z.re B (by omega) hre
  have h2 := abs_le_of_sq z.im B (by omega) him
  apply List.mem_flatMap.mpr
  refine ⟨(z.re + B).toNat, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨(z.im + B).toNat, List.mem_range.mpr (by omega), ?_⟩
  apply G.ext
  · show (((z.re + B).toNat : Nat) : Int) - B = z.re
    omega
  · show (((z.im + B).toNat : Nat) : Int) - B = z.im
    omega

/-- The states `(ρ, δ)` with `ρ` of norm 1 and `|δ| ≤ B`. -/
def states (B : Nat) : List (G × G) :=
  ((box 1).flatMap (fun r => (box B).map (fun d => (r, d)))).filter
    (fun s => decide (nrm s.1 = 1 ∧ nrm s.2 ≤ (B : Int) * B))

theorem mem_states (B : Nat) (s : G × G) :
    s ∈ states B ↔ (nrm s.1 = 1 ∧ nrm s.2 ≤ (B : Int) * B) := by
  unfold states
  rw [List.mem_filter]
  constructor
  · intro ⟨_, h⟩
    exact of_decide_eq_true h
  · intro h
    refine ⟨?_, decide_eq_true h⟩
    apply List.mem_flatMap.mpr
    refine ⟨s.1, mem_box s.1 1 (by have h0 := h.1; omega), ?_⟩
    exact List.mem_map.mpr ⟨s.2, mem_box s.2 B h.2, rfl⟩

end G

/-- **Proposition 3.2, the bound.** Let `M c = m u c` with units `u c` on the Gaussian
integers, and let `|m| < |β|` in the form `b ≤ s|β|`, `s|m| ≤ μ`, `μ B + 2 s α ≤ b B`,
with `|a c| ≤ α` (all lengths squared, no square roots). Then the states `(ρ, δ)` with
`ρ` a unit and `|δ| ≤ B` are closed under the pair automaton. -/
theorem G.unit_ratio_closed {C : Type} (S : Rule G C) (m : G) (u uinv rep : C → G)
    (hu : ∀ c, u c * uinv c = 1) (s b μ α : Int) (B : Nat)
    (hb : 0 < b) (hμ : 0 ≤ μ) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (hβ : b * b ≤ s * s * G.nrm S.β) (hm : s * s * G.nrm m ≤ μ * μ)
    (ha : ∀ c, G.nrm (S.a c) ≤ α * α) (hB : μ * B + 2 * (s * α) ≤ b * B)
    (st : G × G) (hst : st ∈ G.states B) (c : C) :
    S.pstep m u uinv rep st c ∈ G.states B := by
  obtain ⟨hρ, hδ⟩ := (G.mem_states B st).mp hst
  rw [G.mem_states]
  have hu1 : ∀ c, G.nrm (u c) = 1 := fun c => (G.nrm_unit (u c) (uinv c) (hu c)).1
  have hu2 : ∀ c, G.nrm (uinv c) = 1 := fun c => (G.nrm_unit (u c) (uinv c) (hu c)).2
  have hμB : 0 ≤ μ * B := Int.mul_nonneg hμ (by omega)
  have hsα : 0 ≤ s * α := Int.mul_nonneg hs hα
  have key : ∀ (c' : C) (w : G),
      S.β * w = m * u c' * st.2 + S.a c' - st.1 * u c' * uinv c * S.a c →
      G.nrm w ≤ (B : Int) * B := by
    intro c' w hw
    have n1 : s * s * G.nrm (m * u c' * st.2) ≤ (μ * B) * (μ * B) := by
      rw [G.nrm_mul, G.nrm_mul, hu1 c', Int.mul_one]
      calc s * s * (G.nrm m * G.nrm st.2) = (s * s * G.nrm m) * G.nrm st.2 := by grind
        _ ≤ (μ * μ) * ((B : Int) * B) := Int.mul_le_mul hm hδ (G.nrm_nonneg _) (sq_nn μ)
        _ = (μ * B) * (μ * B) := by grind
    have n2 : s * s * G.nrm (S.a c') ≤ (s * α) * (s * α) := by
      calc s * s * G.nrm (S.a c') ≤ s * s * (α * α) :=
            Int.mul_le_mul_of_nonneg_left (ha c') (sq_nn s)
        _ = (s * α) * (s * α) := by grind
    have n3 : s * s * G.nrm (st.1 * u c' * uinv c * S.a c) ≤ (s * α) * (s * α) := by
      rw [G.nrm_mul, G.nrm_mul, G.nrm_mul, hρ, hu1 c', hu2 c]
      calc s * s * (1 * 1 * 1 * G.nrm (S.a c)) = s * s * G.nrm (S.a c) := by grind
        _ ≤ s * s * (α * α) := Int.mul_le_mul_of_nonneg_left (ha c) (sq_nn s)
        _ = (s * α) * (s * α) := by grind
    have n4 := G.nrm_add_le _ _ s (μ * B) (s * α) hμB hsα n1 n2
    have n5 := G.nrm_sub_le _ _ s (μ * B + s * α) (s * α) (by omega) hsα n4 n3
    have n6 : G.nrm S.β * G.nrm w
        = G.nrm (m * u c' * st.2 + S.a c' - st.1 * u c' * uinv c * S.a c) := by
      rw [← G.nrm_mul, hw]
    have h7 : (μ * B + s * α + s * α) * (μ * B + s * α + s * α) ≤ (b * B) * (b * B) :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h8 : (b * b) * G.nrm w ≤ (b * b) * ((B : Int) * B) :=
      calc (b * b) * G.nrm w ≤ (s * s * G.nrm S.β) * G.nrm w :=
            Int.mul_le_mul_of_nonneg_right hβ (G.nrm_nonneg w)
        _ = s * s * (G.nrm S.β * G.nrm w) := by grind
        _ = s * s * G.nrm (m * u c' * st.2 + S.a c' - st.1 * u c' * uinv c * S.a c) := by
            rw [n6]
        _ ≤ (μ * B + s * α + s * α) * (μ * B + s * α + s * α) := n5
        _ ≤ (b * B) * (b * B) := h7
        _ = (b * b) * ((B : Int) * B) := by grind
    exact Int.le_of_mul_le_mul_left h8 (Int.mul_pos hb hb)
  constructor
  · show G.nrm (st.1 * u (S.pcl rep st c) * uinv c) = 1
    have e : G.nrm (st.1 * u (S.pcl rep st c) * uinv c)
        = G.nrm st.1 * G.nrm (u (S.pcl rep st c)) * G.nrm (uinv c) := by
      rw [G.nrm_mul, G.nrm_mul]
    have e2 : G.nrm st.1 * G.nrm (u (S.pcl rep st c)) * G.nrm (uinv c) = 1 * 1 * 1 := by
      rw [hρ, hu1, hu2]
    exact e.trans (e2.trans (by decide))
  · rcases S.divβ_cases st.2 (m * u (S.pcl rep st c) * st.2 + S.a (S.pcl rep st c)
        - st.1 * u (S.pcl rep st c) * uinv c * S.a c) with h | h
    · have e : (S.pstep m u uinv rep st c).2 = st.2 := h
      rw [e]
      exact hδ
    · exact key (S.pcl rep st c) _ h

/-- **Proposition 3.2 on the Gaussian integers.** With the hypotheses above, for every
`n` with `|n| ≤ B`: the pair `(z, z + n)` has a state in a finite list of `K` states, and
among the `q^(K a + r)` starting classes modulo `β^(K a + r)` those that are not merged
but can still merge are at most `(q^K - 1)^a q^r`. -/
theorem G.unit_ratio {C : Type} (S : Rule G C) (cs : List C) (h1 : ∀ z, S.cl z ∈ cs)
    (h3 : cs.Pairwise (· ≠ ·)) (m : G) (u uinv rep : C → G) (hu : ∀ c, u c * uinv c = 1)
    (hrep : ∀ c ∈ cs, S.cl (rep c) = c) (s b μ α : Int) (B : Nat)
    (hb : 0 < b) (hμ : 0 ≤ μ) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (hβ : b * b ≤ s * s * G.nrm S.β) (hm : s * s * G.nrm m ≤ μ * μ)
    (ha : ∀ c, G.nrm (S.a c) ≤ α * α) (hB : μ * B + 2 * (s * α) ≤ b * B)
    (n : G) (hn : G.nrm n ≤ (B : Int) * B) (a r : Nat) :
    ∃ L : List G, L.length = cs.length ^ ((G.states B).length * a + r) ∧
      (∀ z : G, ∃ x ∈ L, ∃ w : G, z = x + pw S.β ((G.states B).length * a + r) * w) ∧
      L.Pairwise (fun x y => ¬ ∃ w : G, y = x + pw S.β ((G.states B).length * a + r) * w) ∧
      L.countP (fun z => undec (S.pstep m u uinv rep) cs Rule.isOne (G.states B).length
          (S.pst m u uinv rep n ((G.states B).length * a + r) z))
        ≤ (cs.length ^ (G.states B).length - 1) ^ a * cs.length ^ r :=
  S.unit_ratio_decay cs h1 h3 m u uinv rep hu hrep n (G.states B)
    ((G.mem_states B _).mpr ⟨G.nrm_one, hn⟩)
    (fun st hst c _ => G.unit_ratio_closed S m u uinv rep hu s b μ α B hb hμ hα hs hβ hm ha hB
      st hst c) a r

/-! ## Part F. The hypotheses of Propositions 3.2 and 3.3 can be met

### F.1 Proposition 3.2 on the rule of Example 2.6 (`m = 1 + i`, `|m|² = 2 < 5 = |β|²`) -/

namespace G

theorem aa_nrm (c : Int) : nrm (aa c) ≤ 1 * 1 := by
  unfold aa
  repeat' split
  all_goals decide

/-- For the rule of Example 2.6 and every `n` with `|n| ≤ 3`, the pair `(z, z + n)` keeps
`|δ| ≤ 3`; with `K` the number of states, at most `(5^K - 1)^a 5^r` of the `5^(K a + r)`
starting classes are still undecided after `K a + r` steps. -/
theorem mirror_unit_ratio (n : G) (hn : nrm n ≤ 9) (a r : Nat) :
    ∃ L : List G, L.length = five.length ^ ((states 3).length * a + r) ∧
      (∀ z : G, ∃ x ∈ L, ∃ w : G,
        z = x + pw mirrorRule.β ((states 3).length * a + r) * w) ∧
      L.Pairwise (fun x y => ¬ ∃ w : G,
        y = x + pw mirrorRule.β ((states 3).length * a + r) * w) ∧
      L.countP (fun z => undec (mirrorRule.pstep U sgn sgn (fun c => ⟨c, 0⟩)) five Rule.isOne
          (states 3).length
          (mirrorRule.pst U sgn sgn (fun c => ⟨c, 0⟩) n ((states 3).length * a + r) z))
        ≤ (five.length ^ (states 3).length - 1) ^ a * five.length ^ r :=
  unit_ratio mirrorRule five cl_mem (by decide) U sgn sgn (fun c => ⟨c, 0⟩) sgn_sq (by decide)
    10 22 15 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    aa_nrm (by decide) n (by have h := hn; omega) a r

end G

/-! ### F.2 Proposition 3.3 on the `3x+1` map of the integers -/

/-- The `3x+1` map on the integers as a rule: `β = 2`, classes modulo 2, multipliers 1, 3. -/
def collatzRule : Rule Int Int where
  β := 2
  cl := fun z => z % 2
  T := fun z => if z % 2 = 0 then z / 2 else (3 * z + 1) / 2
  M := fun c => if c = 0 then 1 else 3
  a := fun c => if c = 0 then 0 else 1
  cancel := by
    intro x y h
    have h' : (2 : Int) * x = 2 * y := h
    omega
  cl_add := by
    intro z w
    show (z + 2 * w) % 2 = z % 2
    omega
  cl_eq := by
    intro z z' h
    have h' : z % 2 = z' % 2 := h
    exact ⟨(z' - z) / 2, by show z' = z + 2 * ((z' - z) / 2); omega⟩
  spec := by
    intro z
    show (2 : Int) * (if z % 2 = 0 then z / 2 else (3 * z + 1) / 2)
      = (if z % 2 = 0 then 1 else 3) * z + (if z % 2 = 0 then 0 else 1)
    by_cases h : z % 2 = 0
    · simp only [if_pos h]; omega
    · simp only [if_neg h]; omega
  coprime := by
    intro c
    by_cases h : c = 0
    · exact ⟨1, 0, by show (1 : Int) * (if c = 0 then 1 else 3) + 0 * 2 = 1; simp only [if_pos h]; decide⟩
    · exact ⟨1, -1, by show (1 : Int) * (if c = 0 then 1 else 3) + (-1) * 2 = 1; simp only [if_neg h]; decide⟩

/-- Proposition 3.3 for the `3x+1` map and `n = 1`: among the `2^k` classes modulo `2^k`,
the number `N` of those whose pair `(z, z + 1)` is not merged after `k` steps satisfies
`(2^k)² ≤ k (2 N)²`, that is `N / 2^k ≥ 1 / (2 √k)`. -/
theorem collatz_rank_one (k : Nat) (hk : 1 ≤ k) :
    ∃ L : List Int, L.length = 2 ^ k ∧
      (∀ z : Int, ∃ x ∈ L, ∃ w : Int, z = x + pw 2 k * w) ∧
      L.Pairwise (fun x y => ¬ ∃ w : Int, y = x + pw 2 k * w) ∧
      2 ^ k * 2 ^ k ≤ k * ((2 * L.countP (collatzRule.unmerged 1 k))
        * (2 * L.countP (collatzRule.unmerged 1 k))) :=
  collatzRule.rank_one_lower 0 [0, 1]
    (by
      intro z
      by_cases h : z % 2 = 0
      · exact ⟨0, by decide, by show (0 : Int) % 2 = z % 2; omega⟩
      · exact ⟨1, by decide, by show (1 : Int) % 2 = z % 2; omega⟩)
    (by decide) ⟨0, by decide⟩ 3 ⟨1, by decide⟩
    (fun c hc => ⟨1, 1, by decide, (if_neg hc).trans (by decide)⟩)
    (by
      intro x y h
      have h' : (3 : Int) * x = 3 * y := h
      omega)
    (by
      intro ⟨m', h⟩
      have h' : (3 : Int) * m' = 1 := h
      omega)
    1 1 0 (by decide)
    (by
      intro ⟨s, h⟩
      have h' : (1 : Int) = 2 * 1 * s := h
      omega)
    k hk

/-! ## Part G. Proposition 4.2 without Sylvester's criterion, its hypotheses, and the
finite core of Lemma 3.1

### G.1 The matrices `C_h` are positive definite: explicit sums of squares -/

theorem sq_pos_of_ne (a : Int) (h : a ≠ 0) : 0 < a * a := by
  have h1 : a < 0 ∨ 0 < a := by omega
  rcases h1 with h1 | h1
  · exact Int.mul_pos_of_neg_of_neg h1 h1
  · exact Int.mul_pos h1 h1

namespace Cert

/-- The quadratic form `xᵀ A x` of a `4 × 4` matrix. -/
def qf (A : Nat → Nat → Int) (x : Nat → Int) : Int :=
  sum4 (fun i => sum4 (fun j => x i * A i j * x j))

/-- Ten times the matrix with `2` on the diagonal, `0` next to it and `-1` elsewhere. -/
def isA (A : Nat → Nat → Int) : Prop :=
  (A 0 0 = 20 ∧ A 0 1 = 0 ∧ A 0 2 = -10 ∧ A 0 3 = -10) ∧
  (A 1 0 = 0 ∧ A 1 1 = 20 ∧ A 1 2 = 0 ∧ A 1 3 = -10) ∧
  (A 2 0 = -10 ∧ A 2 1 = 0 ∧ A 2 2 = 20 ∧ A 2 3 = 0) ∧
  (A 3 0 = -10 ∧ A 3 1 = -10 ∧ A 3 2 = 0 ∧ A 3 3 = 20)

/-- Ten times the matrix with `2` on the diagonal, `-1` next to it and `0` elsewhere. -/
def isB (A : Nat → Nat → Int) : Prop :=
  (A 0 0 = 20 ∧ A 0 1 = -10 ∧ A 0 2 = 0 ∧ A 0 3 = 0) ∧
  (A 1 0 = -10 ∧ A 1 1 = 20 ∧ A 1 2 = -10 ∧ A 1 3 = 0) ∧
  (A 2 0 = 0 ∧ A 2 1 = -10 ∧ A 2 2 = 20 ∧ A 2 3 = -10) ∧
  (A 3 0 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = -10 ∧ A 3 3 = 20)

theorem Cm_1 : isA (Cm 1) := by unfold isA; decide +kernel
theorem Cm_4 : isA (Cm 4) := by unfold isA; decide +kernel
theorem Cm_2 : isB (Cm 2) := by unfold isB; decide +kernel
theorem Cm_3 : isB (Cm 3) := by unfold isB; decide +kernel

theorem sos_A (A : Nat → Nat → Int) (hA : isA A) (x : Nat → Int) :
    qf A x = 10 * ((x 0 - x 2) * (x 0 - x 2) + (x 0 - x 3) * (x 0 - x 3)
      + (x 1 - x 3) * (x 1 - x 3) + x 1 * x 1 + x 2 * x 2) := by
  unfold isA at hA
  obtain ⟨⟨a00, a01, a02, a03⟩, ⟨a10, a11, a12, a13⟩, ⟨a20, a21, a22, a23⟩,
    ⟨a30, a31, a32, a33⟩⟩ := hA
  simp only [qf, sum4, a00, a01, a02, a03, a10, a11, a12, a13, a20, a21, a22, a23,
    a30, a31, a32, a33]
  grind

theorem sos_B (A : Nat → Nat → Int) (hA : isB A) (x : Nat → Int) :
    qf A x = 10 * (x 0 * x 0 + (x 0 - x 1) * (x 0 - x 1) + (x 1 - x 2) * (x 1 - x 2)
      + (x 2 - x 3) * (x 2 - x 3) + x 3 * x 3) := by
  unfold isB at hA
  obtain ⟨⟨a00, a01, a02, a03⟩, ⟨a10, a11, a12, a13⟩, ⟨a20, a21, a22, a23⟩,
    ⟨a30, a31, a32, a33⟩⟩ := hA
  simp only [qf, sum4, a00, a01, a02, a03, a10, a11, a12, a13, a20, a21, a22, a23,
    a30, a31, a32, a33]
  grind

theorem posdef_A (A : Nat → Nat → Int) (hA : isA A) (x : Nat → Int)
    (hx : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0)) : 0 < qf A x := by
  rw [sos_A A hA x]
  have n1 := sq_nn (x 0 - x 2)
  have n2 := sq_nn (x 0 - x 3)
  have n3 := sq_nn (x 1 - x 3)
  have n4 := sq_nn (x 1)
  have n5 := sq_nn (x 2)
  have key : x 0 - x 2 ≠ 0 ∨ x 0 - x 3 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by omega
  rcases key with h | h | h | h
  · have p := sq_pos_of_ne _ h; omega
  · have p := sq_pos_of_ne _ h; omega
  · have p := sq_pos_of_ne _ h; omega
  · have p := sq_pos_of_ne _ h; omega

theorem posdef_B (A : Nat → Nat → Int) (hA : isB A) (x : Nat → Int)
    (hx : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0)) : 0 < qf A x := by
  rw [sos_B A hA x]
  have n1 := sq_nn (x 0)
  have n2 := sq_nn (x 0 - x 1)
  have n3 := sq_nn (x 1 - x 2)
  have n4 := sq_nn (x 2 - x 3)
  have n5 := sq_nn (x 3)
  have key : x 0 ≠ 0 ∨ x 0 - x 1 ≠ 0 ∨ x 1 - x 2 ≠ 0 ∨ x 2 - x 3 ≠ 0 := by omega
  rcases key with h | h | h | h
  · have p := sq_pos_of_ne _ h; omega
  · have p := sq_pos_of_ne _ h; omega
  · have p := sq_pos_of_ne _ h; omega
  · have p := sq_pos_of_ne _ h; omega

/-- Proposition 4.2, the inequality: for every shift `h ≠ 0` the matrix
`C_h = tr(Q N_h)(5I - J) - 10 N_h` is positive definite on integer vectors. The proof is an
identity of polynomials (`sos_A`, `sos_B`), so the same holds for real vectors. -/
theorem posdef (h : Nat) (hh : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4) (x : Nat → Int)
    (hx : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0)) : 0 < qf (Cm h) x := by
  rcases hh with rfl | rfl | rfl | rfl
  · exact posdef_A _ Cm_1 x hx
  · exact posdef_B _ Cm_2 x hx
  · exact posdef_B _ Cm_3 x hx
  · exact posdef_A _ Cm_4 x hx

end Cert

/-! ### G.2 Powers of distinct primes: the exponents are determined -/

theorem pow_factor_unique (p : Int) (hp : p ≠ 0) : ∀ (a b : Nat) (x y : Int),
    x % p ≠ 0 → y % p ≠ 0 → p ^ a * x = p ^ b * y → a = b ∧ x = y := by
  intro a
  induction a with
  | zero =>
    intro b x y hx hy h
    cases b with
    | zero =>
      rw [Int.pow_zero, Int.one_mul, Int.one_mul] at h
      exact ⟨rfl, h⟩
    | succ b =>
      exfalso
      rw [Int.pow_zero, Int.one_mul, Int.pow_succ, Int.mul_assoc] at h
      apply hx
      rw [h]
      exact Int.emod_eq_zero_of_dvd ⟨p ^ b * y, Int.mul_left_comm _ _ _⟩
  | succ a ih =>
    intro b x y hx hy h
    cases b with
    | zero =>
      exfalso
      rw [Int.pow_zero, Int.one_mul, Int.pow_succ, Int.mul_assoc] at h
      apply hy
      rw [← h]
      exact Int.emod_eq_zero_of_dvd ⟨p ^ a * x, Int.mul_left_comm _ _ _⟩
    | succ b =>
      have e1 : p ^ (a + 1) * x = p * (p ^ a * x) := by
        rw [Int.pow_succ, Int.mul_assoc]; exact Int.mul_left_comm _ _ _
      have e2 : p ^ (b + 1) * y = p * (p ^ b * y) := by
        rw [Int.pow_succ, Int.mul_assoc]; exact Int.mul_left_comm _ _ _
      rw [e1, e2] at h
      obtain ⟨f1, f2⟩ := ih b x y hx hy (Int.eq_of_mul_eq_mul_left hp h)
      exact ⟨by omega, f2⟩

theorem mod2_mul (x y : Int) (hx : x % 2 ≠ 0) (hy : y % 2 ≠ 0) : (x * y) % 2 ≠ 0 := by
  have h1 : x % 2 = 1 := by omega
  have h2 : y % 2 = 1 := by omega
  rw [Int.mul_emod, h1, h2]
  decide

theorem mod3_mul (x y : Int) (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) : (x * y) % 3 ≠ 0 := by
  have h1 : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have h2 : y % 3 = 1 ∨ y % 3 = 2 := by omega
  rw [Int.mul_emod]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide

theorem mod5_mul (x y : Int) (hx : x % 5 ≠ 0) (hy : y % 5 ≠ 0) : (x * y) % 5 ≠ 0 := by
  have h1 : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  have h2 : y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
  rw [Int.mul_emod]
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] <;> decide

theorem pow_emod_ne (p b : Int)
    (hmul : ∀ x y : Int, x % p ≠ 0 → y % p ≠ 0 → (x * y) % p ≠ 0)
    (h1 : (1 : Int) % p ≠ 0) (hb : b % p ≠ 0) (n : Nat) : (b ^ n) % p ≠ 0 := by
  induction n with
  | zero => rw [Int.pow_zero]; exact h1
  | succ n ih => rw [Int.pow_succ]; exact hmul _ _ ih hb

/-- The numbers `2, 9, 5, 13` are multiplicatively independent. -/
theorem four_primes (a b c d a' b' c' d' : Nat)
    (h : (2 : Int) ^ a * (9 ^ b * (5 ^ c * 13 ^ d)) = 2 ^ a' * (9 ^ b' * (5 ^ c' * 13 ^ d'))) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have o1 : ∀ b c d : Nat, ((9 : Int) ^ b * (5 ^ c * 13 ^ d)) % 2 ≠ 0 := fun b c d =>
    mod2_mul _ _ (pow_emod_ne 2 9 mod2_mul (by decide) (by decide) b)
      (mod2_mul _ _ (pow_emod_ne 2 5 mod2_mul (by decide) (by decide) c)
        (pow_emod_ne 2 13 mod2_mul (by decide) (by decide) d))
  obtain ⟨ea, h2⟩ := pow_factor_unique 2 (by decide) a a' _ _ (o1 b c d) (o1 b' c' d') h
  have o3 : ∀ c d : Nat, ((5 : Int) ^ c * 13 ^ d) % 9 ≠ 0 := fun c d => by
    have t := mod3_mul _ _ (pow_emod_ne 3 5 mod3_mul (by decide) (by decide) c)
      (pow_emod_ne 3 13 mod3_mul (by decide) (by decide) d)
    omega
  obtain ⟨eb, h3⟩ := pow_factor_unique 9 (by decide) b b' _ _ (o3 c d) (o3 c' d') h2
  have o5 : ∀ d : Nat, ((13 : Int) ^ d) % 5 ≠ 0 := fun d =>
    pow_emod_ne 5 13 mod5_mul (by decide) (by decide) d
  obtain ⟨ec, h4⟩ := pow_factor_unique 5 (by decide) c c' _ _ (o5 d) (o5 d') h3
  have h5 : (13 : Int) ^ d * 1 = 13 ^ d' * 1 := by rw [Int.mul_one, Int.mul_one]; exact h4
  obtain ⟨ed, _⟩ := pow_factor_unique 13 (by decide) d d' 1 1 (by decide) (by decide) h5
  exact ⟨ea, eb, ec, ed⟩

/-! ### G.3 The rule of Proposition 4.2: its hypotheses -/

namespace G

/-- The multipliers of Proposition 4.2, by class: `1, -1-i, -3i, -2+i, -3-2i`. -/
def M4 (c : Int) : G :=
  if c = 1 then ⟨-1, -1⟩ else if c = 2 then ⟨0, -3⟩ else if c = 3 then ⟨-2, 1⟩
  else if c = 4 then ⟨-3, -2⟩ else 1

theorem M4_nrm : nrm (M4 0) = 1 ∧ nrm (M4 1) = 2 ∧ nrm (M4 2) = 9 ∧ nrm (M4 3) = 5
    ∧ nrm (M4 4) = 13 := by decide

theorem M4_cl : ∀ c ∈ five, cl (M4 c) = 1 := by decide +kernel

/-- Every multiplier is congruent to `1` modulo `β = 2+i`; so it is coprime to `β` (H1),
and the class of `z + n` is the class of `z` shifted by the class of `δ`. -/
theorem M4_congr_one (c : Int) (hc : c ∈ five) : ∃ w : G, M4 c = 1 + β * w :=
  cl_eq_imp 1 (M4 c) ((show cl (1 : G) = 1 by decide).trans (M4_cl c hc).symm)

/-- The rule contracts on average: the product of the norms, `1170`, is less than
`5^5 = 3125`, that is `λ < 0`. -/
theorem M4_contracts :
    nrm (M4 0) * nrm (M4 1) * nrm (M4 2) * nrm (M4 3) * nrm (M4 4) < nrm β ^ 5 := by decide

/-- (H2), in a strong form: two different classes never have multipliers of the same
norm, so no ratio `M_{r+h}/M_r` with `h ≠ 0` is a root of unity. -/
theorem M4_H2 : ∀ h ∈ ([1, 2, 3, 4] : List Int), ∀ r ∈ five,
    nrm (M4 ((r + h) % 5)) ≠ nrm (M4 r) := by decide +kernel

theorem nrm_pw (x : G) (n : Nat) : nrm (pw x n) = nrm x ^ n := by
  induction n with
  | zero => rw [Int.pow_zero]; exact nrm_one
  | succ n ih =>
    have h1 : nrm (pw x (n + 1)) = nrm x * nrm (pw x n) := nrm_mul x (pw x n)
    rw [h1, ih, Int.pow_succ, Int.mul_comm]

/-- The rank is `4`: a product of powers of the four multipliers determines the exponents,
even up to a unit `u`. -/
theorem rank_four (a b c d a' b' c' d' : Nat) (u : G) (hu : nrm u = 1)
    (h : pw (M4 1) a * (pw (M4 2) b * (pw (M4 3) c * pw (M4 4) d))
      = u * (pw (M4 1) a' * (pw (M4 2) b' * (pw (M4 3) c' * pw (M4 4) d')))) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hn := congrArg nrm h
  obtain ⟨_, n1, n2, n3, n4⟩ := M4_nrm
  simp only [nrm_mul, nrm_pw, hu, Int.one_mul, n1, n2, n3, n4] at hn
  exact four_primes _ _ _ _ _ _ _ _ hn

/-! ### G.4 The finite core of Lemma 3.1 for `β = 2+i` -/

theorem cl_lin (ρ δ : G) (c : Int) (hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) :
    cl (ρ * ⟨c, 0⟩ + δ) = (c * cl ρ + cl δ) % 5 := by
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [cl] <;> omega

/-- If `ρ` is not divisible by `β`, then `r ↦ class of ρ r + δ` permutes the five classes:
the sum of any function over the images is its sum over the classes. With `ℓ` a
coordinate of the exponent vector, the five increments `ℓ(s) - ℓ(r)` sum to zero. -/
theorem shift_sum (ρ δ : G) (hρ : cl ρ ≠ 0) (ℓ : Int → Int) :
    ℓ (cl (ρ * ⟨0, 0⟩ + δ)) + ℓ (cl (ρ * ⟨1, 0⟩ + δ)) + ℓ (cl (ρ * ⟨2, 0⟩ + δ))
      + ℓ (cl (ρ * ⟨3, 0⟩ + δ)) + ℓ (cl (ρ * ⟨4, 0⟩ + δ))
    = ℓ 0 + ℓ 1 + ℓ 2 + ℓ 3 + ℓ 4 := by
  rw [cl_lin ρ δ 0 (by decide), cl_lin ρ δ 1 (by decide), cl_lin ρ δ 2 (by decide),
    cl_lin ρ δ 3 (by decide), cl_lin ρ δ 4 (by decide)]
  rcases cl_range ρ with ha | ha | ha | ha | ha
  · exact absurd ha hρ
  all_goals
    (rcases cl_range δ with hb | hb | hb | hb | hb <;> rw [ha, hb] <;> simp <;> omega)

/-! ### G.5 The digit shift of Proposition 4.2 -/

/-- The class modulo `β = 2+i` is additive. -/
theorem cl_add (a b : G) : cl (a + b) = (cl a + cl b) % 5 := by
  show ((a.re + b.re) + 3 * (a.im + b.im)) % 5
    = ((a.re + 3 * a.im) % 5 + (b.re + 3 * b.im) % 5) % 5
  omega

/-- The class modulo `β = 2+i` is multiplicative (`i ↦ 3` and `3 * 3 = 9 ≡ -1`). -/
theorem cl_mul (a b : G) : cl (a * b) = (cl a * cl b) % 5 := by
  have e : (a.re + 3 * a.im) * (b.re + 3 * b.im)
      = (a.re * b.re - a.im * b.im + 3 * (a.re * b.im + a.im * b.re))
        + 5 * (2 * (a.im * b.im)) := by
    grind
  have h1 : cl (a * b)
      = (a.re * b.re - a.im * b.im + 3 * (a.re * b.im + a.im * b.re)) % 5 := rfl
  have h2 : (cl a * cl b) % 5 = ((a.re + 3 * a.im) * (b.re + 3 * b.im)) % 5 := by
    show ((a.re + 3 * a.im) % 5 * ((b.re + 3 * b.im) % 5)) % 5 = _
    exact (Int.mul_emod _ _ _).symm
  rw [h1, h2, e, Int.add_mul_emod_self_left]

/-- A product of multipliers of Proposition 4.2 is congruent to `1` modulo `β`. -/
theorem M4_prod_cl (c : Int) (hc : c ∈ five) (ρ : G) (hρ : cl ρ = 1) :
    cl (M4 c * ρ) = 1 := by
  rw [cl_mul, M4_cl c hc, hρ]
  decide

/-- The digit shift of Proposition 4.2. Write the relation between the two points of a
pair without denominators, `ρ * y = ρ' * x + Δ`, with `ρ` and `ρ'` congruent to `1`
modulo `β` (every product of multipliers is, by `M4_prod_cl`). Then the digit of `y` is
the digit of `x` shifted by the class of `Δ`. -/
theorem M4_shift (ρ ρ' x y Δ : G) (hρ : cl ρ = 1) (hρ' : cl ρ' = 1)
    (h : ρ * y = ρ' * x + Δ) : cl y = (cl x + cl Δ) % 5 := by
  have h1 : cl (ρ * y) = cl (ρ' * x + Δ) := congrArg cl h
  rw [cl_mul, cl_add, cl_mul, hρ, hρ'] at h1
  have hy := cl_range y
  have hx := cl_range x
  have hd := cl_range Δ
  omega

end G

/-! ## Part H. Theorem 4.1: the finite criterion for rank at least three

### H.1 A potential with rational values that replaces `|z|^(-α)` -/

/-- `phi A n` behaves like `n^(-1/A)`: `phi A (n+1) = phi A n * (1 - 2/((2n+1)A+2))`. -/
def phi (A : Nat) : Nat → Rat
  | 0 => 1
  | n+1 => phi A n * ((2*(n:Rat)+1)*(A:Rat)) / ((2*(n:Rat)+1)*(A:Rat)+2)

theorem ratNat_nonneg (n : Nat) : (0:Rat) ≤ (n:Rat) := by
  have := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
  exact_mod_cast this

theorem phi_den (A n : Nat) : 0 < (2*(n:Rat)+1)*(A:Rat)+2 := by
  have h1 := ratNat_nonneg n
  have h2 := ratNat_nonneg A
  have h3 : 0 ≤ (2*(n:Rat)+1)*(A:Rat) := Rat.mul_nonneg (by grind) h2
  grind

theorem phi_rec (A n : Nat) :
    phi A (n+1) * ((2*(n:Rat)+1)*(A:Rat)+2) = phi A n * ((2*(n:Rat)+1)*(A:Rat)) := by
  have h := phi_den A n
  show phi A n * ((2*(n:Rat)+1)*(A:Rat)) / ((2*(n:Rat)+1)*(A:Rat)+2)
    * ((2*(n:Rat)+1)*(A:Rat)+2) = _
  exact Rat.div_mul_cancel (by grind)

theorem le_of_mul (a b c : Rat) (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b :=
  Rat.le_of_mul_le_mul_right h hc

theorem phi_pos (A : Nat) (hA : 1 ≤ A) : ∀ n : Nat, 0 < phi A n := by
  have hA' : (1:Rat) ≤ (A:Rat) := by exact_mod_cast hA
  intro n
  induction n with
  | zero => show (0:Rat) < 1; decide
  | succ n ih =>
    have h1 := ratNat_nonneg n
    have h2 : 0 < (2*(n:Rat)+1)*(A:Rat) := Rat.mul_pos (by grind) (by grind)
    have h3 := Rat.mul_pos ih h2
    rw [← phi_rec] at h3
    have h4 := phi_den A n
    by_cases hp : 0 < phi A (n+1)
    · exact hp
    · exfalso
      have h5 : phi A (n+1) ≤ 0 := by grind
      have h6 := Rat.mul_le_mul_of_nonneg_right h5 (by grind : (0:Rat) ≤ (2*(n:Rat)+1)*(A:Rat)+2)
      grind

theorem phi_succ_le (A : Nat) (hA : 1 ≤ A) (n : Nat) : phi A (n+1) ≤ phi A n := by
  have h1 := phi_rec A n
  have h2 := phi_pos A hA (n+1)
  have h3 := ratNat_nonneg n
  have hA' : (1:Rat) ≤ (A:Rat) := by exact_mod_cast hA
  have h4 : 0 < (2*(n:Rat)+1)*(A:Rat) := Rat.mul_pos (by grind) (by grind)
  apply le_of_mul _ _ _ h4
  grind

theorem phi_anti (A : Nat) (hA : 1 ≤ A) (m : Nat) : ∀ d : Nat, phi A (m+d) ≤ phi A m := by
  intro d
  induction d with
  | zero => exact Rat.le_refl
  | succ d ih => exact Rat.le_trans (phi_succ_le A hA (m+d)) ih

/-- The value of `phi` after a move up by `m`, against a quadratic polynomial in `m`. -/
theorem phi_up (A s : Nat) (hA : 1 ≤ A) : ∀ m : Nat,
    phi A (s+m) * (2*(A:Rat)*A*s*s)
      ≤ phi A s * (2*(A:Rat)*A*s*s - 2*A*s*m + (A+2)*m*m) := by
  intro m
  have hg := phi_pos A hA s
  have ha := ratNat_nonneg A
  have hs := ratNat_nonneg s
  induction m with
  | zero => 
    have : ((0:Nat):Rat) = 0 := rfl
    rw [this, Nat.add_zero]
    have e : 2*(A:Rat)*A*s*s - 2*A*s*0 + (A+2)*0*0 = 2*(A:Rat)*A*s*s := by grind
    rw [e]
    exact Rat.le_refl
  | succ m ih =>
    have hm := ratNat_nonneg m
    have hden := phi_den A (s+m)
    apply le_of_mul _ _ _ hden
    have hr := phi_rec A (s+m)
    have c1 : ((s+m:Nat):Rat) = (s:Rat)+m := by push_cast; rfl
    have c2 : ((m+1:Nat):Rat) = (m:Rat)+1 := by push_cast; rfl
    rw [c1] at hr hden ⊢
    rw [c2]
    rw [show s + (m+1) = s + m + 1 from rfl]
    have hL : 0 ≤ (2*((s:Rat)+m)+1)*A := Rat.mul_nonneg (by grind) ha
    have h1 := Rat.mul_le_mul_of_nonneg_right ih hL
    have hq : 0 ≤ 4*(A:Rat)*s*m + 2*((A:Rat)+2)*(m+1)*(m+1) + A*((A:Rat)+2)*((2*m+1)*(2*m+1)) := by
      have p1 : 0 ≤ (A:Rat)*s*m := Rat.mul_nonneg (Rat.mul_nonneg ha hs) hm
      have p2 : 0 ≤ ((A:Rat)+2)*((m+1)*(m+1)) :=
        Rat.mul_nonneg (by grind) (Rat.mul_nonneg (by grind) (by grind))
      have p3 : 0 ≤ (A:Rat)*((A:Rat)+2)*((2*m+1)*(2*m+1)) :=
        Rat.mul_nonneg (Rat.mul_nonneg ha (by grind)) (Rat.mul_nonneg (by grind) (by grind))
      grind
    have h2 := Rat.mul_nonneg (Rat.le_of_lt hg) hq
    calc phi A (s+m+1) * (2*(A:Rat)*A*s*s) * ((2*((s:Rat)+m)+1)*A+2)
        = (phi A (s+m+1) * ((2*((s:Rat)+m)+1)*A+2)) * (2*(A:Rat)*A*s*s) := by grind
      _ = (phi A (s+m) * ((2*((s:Rat)+m)+1)*A)) * (2*(A:Rat)*A*s*s) := by rw [hr]
      _ = phi A (s+m) * (2*(A:Rat)*A*s*s) * ((2*((s:Rat)+m)+1)*A) := by grind
      _ ≤ phi A s * (2*(A:Rat)*A*s*s - 2*A*s*m + (A+2)*m*m) * ((2*((s:Rat)+m)+1)*A) := h1
      _ ≤ phi A s * (2*(A:Rat)*A*s*s - 2*A*s*m + (A+2)*m*m) * ((2*((s:Rat)+m)+1)*A)
          + phi A s * (4*(A:Rat)*s*m + 2*((A:Rat)+2)*(m+1)*(m+1)
              + A*((A:Rat)+2)*((2*m+1)*(2*m+1))) := by grind
      _ = phi A s * (2*(A:Rat)*A*s*s - 2*A*s*(m+1) + (A+2)*(m+1)*(m+1))
            * ((2*((s:Rat)+m)+1)*A+2) := by grind

/-- The same for a move down by `m`, when `m` is small compared with `s`. -/
theorem phi_down (A s : Nat) (hA : 2 ≤ A) : ∀ m n : Nat, n + m = s → 5*A*m ≤ 2*s →
    phi A n * (2*(A:Rat)*A*s*s)
      ≤ phi A s * (2*(A:Rat)*A*s*s + 2*A*s*m + (A+2)*m*m) := by
  intro m
  have hg := phi_pos A (by omega) s
  have ha := ratNat_nonneg A
  have ha2 : (2:Rat) ≤ (A:Rat) := by exact_mod_cast hA
  have hs := ratNat_nonneg s
  induction m with
  | zero =>
    intro n hn _
    have e0 : ((0:Nat):Rat) = 0 := rfl
    have hn' : n = s := by omega
    rw [e0, hn']
    have e : 2*(A:Rat)*A*s*s + 2*A*s*0 + (A+2)*0*0 = 2*(A:Rat)*A*s*s := by grind
    rw [e]
    exact Rat.le_refl
  | succ m ih =>
    intro n hn hsm
    have hm := ratNat_nonneg m
    have hsm' : 5*A*m ≤ 2*s := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ m)) hsm
    have ih1 := ih (n+1) (by omega) hsm'
    have c2 : ((m+1:Nat):Rat) = (m:Rat)+1 := by push_cast; rfl
    have hsq : 5*(A:Rat)*(m+1) ≤ 2*s := by
      have : ((5*A*(m+1) : Nat) : Rat) ≤ ((2*s : Nat):Rat) := Rat.natCast_le_natCast.mpr hsm
      push_cast at this
      exact this
    have cn : (n:Rat) = s - m - 1 := by
      have : ((n + (m+1) : Nat) : Rat) = (s:Rat) := by rw [hn]
      push_cast at this
      grind
    have hr := phi_rec A n
    have hn0 := ratNat_nonneg n
    have hL : 0 < (2*(n:Rat)+1)*A := Rat.mul_pos (by grind) (by grind)
    apply le_of_mul _ _ _ hL
    have h1 := Rat.mul_le_mul_of_nonneg_right ih1 (Rat.le_of_lt (phi_den A n))
    rw [c2]
    have hq : 0 ≤ 4*(A:Rat)*s*(m+1) - A*((A:Rat)+2)*((2*m+1)*(2*m+1)) - 2*((A:Rat)+2)*m*m := by
      -- 4As(m+1) ≥ 10A²(m+1)²
      have p1 := Rat.mul_le_mul_of_nonneg_left hsq
        (Rat.mul_nonneg ha (by grind : (0:Rat) ≤ m+1) : (0:Rat) ≤ (A:Rat)*(m+1))
      -- (6A² - 10A - 4) ≥ 0, i.e. (A-2)(6A+2) ≥ 0
      have p2 : 0 ≤ ((A:Rat)-2)*(6*A+2) * ((m+1)*(m+1)) :=
        Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind))
          (Rat.mul_nonneg (by grind) (by grind))
      have p3 : 0 ≤ (A:Rat)*((A:Rat)+2)*(4*m+3) :=
        Rat.mul_nonneg (Rat.mul_nonneg ha (by grind)) (by grind)
      have p4 : 0 ≤ ((A:Rat)+2)*(2*m+1) := Rat.mul_nonneg (by grind) (by grind)
      grind
    have h2 := Rat.mul_nonneg (Rat.le_of_lt hg) hq
    calc phi A n * (2*(A:Rat)*A*s*s) * ((2*(n:Rat)+1)*A)
        = (phi A n * ((2*(n:Rat)+1)*A)) * (2*(A:Rat)*A*s*s) := by grind
      _ = (phi A (n+1) * ((2*(n:Rat)+1)*A+2)) * (2*(A:Rat)*A*s*s) := by rw [hr]
      _ = phi A (n+1) * (2*(A:Rat)*A*s*s) * ((2*(n:Rat)+1)*A+2) := by grind
      _ ≤ phi A s * (2*(A:Rat)*A*s*s + 2*A*s*m + (A+2)*m*m) * ((2*(n:Rat)+1)*A+2) := h1
      _ ≤ phi A s * (2*(A:Rat)*A*s*s + 2*A*s*m + (A+2)*m*m) * ((2*(n:Rat)+1)*A+2)
          + phi A s * (4*(A:Rat)*s*(m+1) - A*((A:Rat)+2)*((2*m+1)*(2*m+1))
              - 2*((A:Rat)+2)*m*m) := by grind
      _ = phi A s * (2*(A:Rat)*A*s*s + 2*A*s*(m+1) + (A+2)*(m+1)*(m+1))
            * ((2*(n:Rat)+1)*A) := by rw [cn]; grind

/-- Both directions together. -/
theorem phi_move (A s s' : Nat) (hA : 2 ≤ A) (Δ : Int) (h : (s':Int) = s + Δ)
    (hd : 5*(A:Int)*(-Δ) ≤ 2*s) :
    phi A s' * (2*(A:Rat)*A*s*s)
      ≤ phi A s * (2*(A:Rat)*A*s*s - 2*A*s*(Δ:Rat) + (A+2)*(Δ:Rat)*(Δ:Rat)) := by
  by_cases hp : 0 ≤ Δ
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    have : s' = s + m := by omega
    rw [this]
    have h1 := phi_up A s (by omega) m
    have c : (((m:Nat):Int):Rat) = (m:Rat) := by norm_cast
    rw [c]
    exact h1
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -Δ)
    have e : Δ = -(m:Int) := by omega
    subst e
    have h1 := phi_down A s hA m s' (by omega) (by
      rw [Int.neg_neg] at hd
      exact_mod_cast hd)
    have c : ((-(m:Int):Int):Rat) = -(m:Rat) := by push_cast; rfl
    rw [c]
    have e : 2*(A:Rat)*A*s*s - 2*A*s*(-(m:Rat)) + (A+2)*(-(m:Rat))*(-(m:Rat))
        = 2*(A:Rat)*A*s*s + 2*A*s*m + (A+2)*m*m := by grind
    rw [e]
    exact h1

/-! ### H.2 Integer quadratic forms, and the step of the supermartingale -/

/-- A symmetric bilinear form with integer values, `B x x ≥ 0`. On `ℤ^d` this is
`B x y = xᵀ Q y` with an integer matrix `Q`. -/
structure Form (V : Type) [Lean.Grind.IntModule V] where
  B : V → V → Int
  symm : ∀ x y, B x y = B y x
  add_left : ∀ x y z, B (x + y) z = B x z + B y z
  nonneg : ∀ x, 0 ≤ B x x

namespace Form
variable {V : Type} [Lean.Grind.IntModule V] (Q : Form V)

/-- The square of the length of `x` in the metric of the form. -/
def sq (x : V) : Int := Q.B x x

theorem zero_left (z : V) : Q.B 0 z = 0 := by
  have h := Q.add_left 0 0 z
  have e : (0:V) + 0 = 0 := by grind
  rw [e] at h
  omega

theorem zero_right (z : V) : Q.B z 0 = 0 := by rw [Q.symm, Q.zero_left]

theorem neg_left (x z : V) : Q.B (-x) z = - Q.B x z := by
  have h := Q.add_left (-x) x z
  have e : -x + x = 0 := by grind
  rw [e, Q.zero_left] at h
  omega

theorem sub_left (x y z : V) : Q.B (x - y) z = Q.B x z - Q.B y z := by
  have e : x - y = x + -y := by grind
  rw [e, Q.add_left, Q.neg_left]
  omega

theorem add_right (x y z : V) : Q.B z (x + y) = Q.B z x + Q.B z y := by
  rw [Q.symm, Q.add_left, Q.symm x, Q.symm y]

theorem sub_right (x y z : V) : Q.B z (x - y) = Q.B z x - Q.B z y := by
  rw [Q.symm, Q.sub_left, Q.symm x, Q.symm y]

/-- `mul T w` is `w + ... + w`, `T` times. -/
def mul (T : Nat) (w : V) : V := match T with
  | 0 => 0
  | T+1 => mul T w + w

theorem mul_left (T : Nat) (w z : V) : Q.B (mul T w) z = T * Q.B w z := by
  induction T with
  | zero => show Q.B 0 z = _; rw [Q.zero_left]; simp
  | succ T ih =>
    show Q.B (mul T w + w) z = _
    rw [Q.add_left, ih]
    push_cast
    grind

theorem sq_zero : Q.sq 0 = 0 := Q.zero_left 0

theorem sq_add (x y : V) : Q.sq (x + y) = Q.sq x + 2 * Q.B x y + Q.sq y := by
  unfold sq
  rw [Q.add_left, Q.add_right, Q.add_right, Q.symm y x]
  omega

theorem sq_neg (x : V) : Q.sq (-x) = Q.sq x := by
  unfold sq
  rw [Q.neg_left, Q.symm, Q.neg_left]
  omega

/-- A weighted form of the Cauchy-Schwarz inequality, without square roots. -/
theorem amgm (T : Nat) (z w : V) :
    2 * ((T:Int) * Q.B z w) ≤ Q.sq z + T * T * Q.sq w ∧
    -(2 * ((T:Int) * Q.B z w)) ≤ Q.sq z + T * T * Q.sq w := by
  have h1 := Q.nonneg (z + mul T w)
  have h2 := Q.nonneg (z + -(mul T w))
  have e1 : Q.B (mul T w) (mul T w) = T * T * Q.sq w := by
    rw [Q.mul_left, Q.symm, Q.mul_left]; unfold sq; grind
  have e2 : Q.B z (mul T w) = T * Q.B z w := by rw [Q.symm, Q.mul_left, Q.symm]
  have f1 := Q.sq_add z (mul T w)
  have f2 := Q.sq_add z (-(mul T w))
  have e3 : Q.B z (-(mul T w)) = -(T * Q.B z w) := by rw [Q.symm, Q.neg_left, Q.symm, e2]
  have e4 := Q.sq_neg (mul T w)
  unfold sq at *
  rw [e1, e2] at f1
  rw [e4, e1, e3] at f2
  constructor <;> omega

/-- `s(x + y) ≤ 2 s(x) + 2 s(y)`. -/
theorem sq_add_le (x y : V) : Q.sq (x + y) ≤ 2 * Q.sq x + 2 * Q.sq y := by
  have h := (Q.amgm 1 x y).1
  have e := Q.sq_add x y
  simp at h
  omega

/-- If `y` has length zero, adding it changes nothing. -/
theorem sq_add_null (x y : V) (h : Q.sq y = 0) : Q.sq (x + y) = Q.sq x := by
  have hb : Q.B x y = 0 := by
    have h1 := Q.amgm (Q.sq x + 1).toNat x y
    have hx : 0 ≤ Q.sq x := Q.nonneg x
    rw [h] at h1
    have e : (((Q.sq x + 1).toNat : Nat) : Int) = Q.sq x + 1 := Int.toNat_of_nonneg (by omega)
    rw [e] at h1
    simp only [Int.mul_zero, Int.add_zero] at h1
    by_cases hb : Q.B x y = 0
    · exact hb
    · exfalso
      by_cases hp : 0 < Q.B x y
      · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ Q.B x y by omega)
          (show 0 ≤ Q.sq x + 1 by omega)
        omega
      · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ -Q.B x y by omega)
          (show 0 ≤ Q.sq x + 1 by omega)
        have e2 : (Q.sq x + 1) * -Q.B x y = -((Q.sq x + 1) * Q.B x y) := by grind
        omega
  rw [Q.sq_add, hb, h]
  omega

end Form

/-! Sums over a list, in the integers and in the rationals. -/

def isum {W : Type} (f : W → Int) : List W → Int
  | [] => 0
  | w :: ws => f w + isum f ws

def rsum {W : Type} (f : W → Rat) : List W → Rat
  | [] => 0
  | w :: ws => f w + rsum f ws

theorem isum_add {W : Type} (f g : W → Int) : ∀ ws : List W,
    isum (fun w => f w + g w) ws = isum f ws + isum g ws := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih => show f w + g w + isum _ ws = _; rw [ih]; simp only [isum]; omega

theorem isum_mul {W : Type} (c : Int) (f : W → Int) : ∀ ws : List W,
    isum (fun w => c * f w) ws = c * isum f ws := by
  intro ws
  induction ws with
  | nil => simp [isum]
  | cons w ws ih => show c * f w + isum _ ws = _; rw [ih]; simp only [isum]; grind

theorem isum_le {W : Type} (f g : W → Int) : ∀ ws : List W, (∀ w ∈ ws, f w ≤ g w) →
    isum f ws ≤ isum g ws := by
  intro ws
  induction ws with
  | nil => intro _; exact Int.le_refl _
  | cons w ws ih =>
    intro h
    have h1 := h w (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show f w + isum f ws ≤ g w + isum g ws
    omega

theorem isum_congr {W : Type} (f g : W → Int) : ∀ ws : List W, (∀ w ∈ ws, f w = g w) →
    isum f ws = isum g ws := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons w ws ih =>
    intro h
    show f w + isum f ws = g w + isum g ws
    rw [h w (by simp), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem isum_const {W : Type} (c : Int) : ∀ ws : List W,
    isum (fun _ => c) ws = ws.length * c := by
  intro ws
  induction ws with
  | nil => simp [isum]
  | cons w ws ih => show c + isum _ ws = _; rw [ih, List.length_cons]; push_cast; grind

theorem isum_map {W W' : Type} (g : W → W') (f : W' → Int) : ∀ ws : List W,
    isum f (ws.map g) = isum (fun w => f (g w)) ws := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih => show f (g w) + isum f (ws.map g) = _; rw [ih]; rfl

theorem isum_append {W : Type} (f : W → Int) : ∀ l l' : List W,
    isum f (l ++ l') = isum f l + isum f l' := by
  intro l l'
  induction l with
  | nil => show isum f l' = 0 + _; omega
  | cons w ws ih => show f w + isum f (ws ++ l') = f w + isum f ws + _; rw [ih]; omega

/-- The step behind `super_step`, with the quadratic bound as a hypothesis. -/
theorem rsum_quad {W : Type} (f : W → Rat) (Δ : W → Int) (g k c0 c1 c2 : Rat) :
    ∀ ws : List W, (∀ w ∈ ws, f w * k ≤ g * (c0 - c1 * (Δ w : Rat) + c2 * (Δ w : Rat) * (Δ w : Rat))) →
    rsum f ws * k ≤ g * ((ws.length : Rat) * c0 - c1 * ((isum Δ ws : Int) : Rat)
      + c2 * ((isum (fun w => Δ w * Δ w) ws : Int) : Rat)) := by
  intro ws
  induction ws with
  | nil =>
    intro _
    show (0:Rat) * k ≤ g * (((0:Nat):Rat) * c0 - c1 * ((0:Int):Rat) + c2 * ((0:Int):Rat))
    have e1 : ((0:Nat):Rat) = 0 := rfl
    have e2 : ((0:Int):Rat) = 0 := rfl
    rw [e1, e2]
    have : (0:Rat) * k = g * (0 * c0 - c1 * 0 + c2 * 0) := by grind
    rw [this]
    exact Rat.le_refl
  | cons w ws ih =>
    intro h
    have h1 := h w (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show (f w + rsum f ws) * k ≤ g * (((ws.length + 1 : Nat) : Rat) * c0
      - c1 * ((Δ w + isum Δ ws : Int) : Rat)
      + c2 * ((Δ w * Δ w + isum (fun w => Δ w * Δ w) ws : Int) : Rat))
    push_cast
    grind

/-- **The supermartingale step.** Let the increments `inc w` have `B z`-sum zero, squared
length at most `b`, and satisfy `(2E+1) Σ B(z, inc)² ≤ E s(z) Σ s(inc)`. If `s(z)` is at
least `1` and at least `(20(2E+1))² b`, the sum of the potential over the new positions is
at most the number of positions times the potential at `z`. -/
theorem super_step {V W : Type} [Lean.Grind.IntModule V] (Q : Form V) (ws : List W)
    (inc : W → V) (z : V) (E b : Nat)
    (hsum : isum (fun w => Q.B z (inc w)) ws = 0)
    (hcrit : (2*(E:Int)+1) * isum (fun w => Q.B z (inc w) * Q.B z (inc w)) ws
      ≤ E * (Q.sq z * isum (fun w => Q.sq (inc w)) ws))
    (hb : ∀ w ∈ ws, Q.sq (inc w) ≤ b)
    (h1 : 1 ≤ Q.sq z) (hz : (20*(2*(E:Int)+1)) * (20*(2*(E:Int)+1)) * b ≤ Q.sq z) :
    rsum (fun w => phi (4*(2*E+1)) (Q.sq (z + inc w)).toNat) ws
      ≤ (ws.length : Rat) * phi (4*(2*E+1)) (Q.sq z).toNat := by
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ Q.sq z by omega)
  obtain ⟨A, hA⟩ : ∃ A, A = 4*(2*E+1) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 20*(2*E+1) := ⟨_, rfl⟩
  have hTi : (T:Int) = 20*(2*(E:Int)+1) := by omega
  rw [← hA]
  rw [hs] at h1 hz hcrit ⊢
  rw [← hTi] at hz
  have hs1 : 1 ≤ s := by omega
  -- facts about one increment
  have fact : ∀ w ∈ ws, (T:Int) * Q.B z (inc w) ≤ s ∧ -((T:Int) * Q.B z (inc w)) ≤ s
      ∧ 0 ≤ Q.sq (inc w) ∧ (T:Int) * T * Q.sq (inc w) ≤ s := by
    intro w hw
    have h2 := hb w hw
    have h3 : 0 ≤ Q.sq (inc w) := Q.nonneg _
    have h4 : (T:Int) * T * Q.sq (inc w) ≤ T * T * b :=
      Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg (by omega) (by omega))
    have h5 := Q.amgm T z (inc w)
    rw [hs] at h5
    refine ⟨by omega, by omega, h3, by omega⟩
  -- the quadratic bound for each term
  have term : ∀ w ∈ ws, phi A (Q.sq (z + inc w)).toNat * (2*(A:Rat)*A*s*s)
      ≤ phi A s * (2*(A:Rat)*A*s*s - 2*A*s*((2 * Q.B z (inc w) + Q.sq (inc w) : Int):Rat)
          + (A+2)*((2 * Q.B z (inc w) + Q.sq (inc w) : Int):Rat)
            *((2 * Q.B z (inc w) + Q.sq (inc w) : Int):Rat)) := by
    intro w hw
    obtain ⟨f1, f2, f3, f4⟩ := fact w hw
    apply phi_move A s _ (by omega)
    · rw [Int.toNat_of_nonneg (show 0 ≤ Q.sq (z + inc w) from Q.nonneg _), Q.sq_add, hs]
      omega
    · -- 5A = T
      have e : 5 * (A:Int) = T := by omega
      rw [e]
      have h6 : 0 ≤ (T:Int) * Q.sq (inc w) := Int.mul_nonneg (by omega) f3
      have e2 : (T:Int) * -(2 * Q.B z (inc w) + Q.sq (inc w))
          = 2 * -((T:Int) * Q.B z (inc w)) - T * Q.sq (inc w) := by grind
      rw [e2]
      omega
  have total := rsum_quad (fun w => phi A (Q.sq (z + inc w)).toNat)
    (fun w => 2 * Q.B z (inc w) + Q.sq (inc w)) (phi A s) (2*(A:Rat)*A*s*s)
    (2*(A:Rat)*A*s*s) (2*(A:Rat)*s) ((A:Rat)+2) ws (by
      intro w hw
      exact term w hw)
  -- the two sums in the integers
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = isum (fun w => Q.sq (inc w)) ws := ⟨_, rfl⟩
  obtain ⟨β2, hβ2⟩ : ∃ β2, β2 = isum (fun w => Q.B z (inc w) * Q.B z (inc w)) ws := ⟨_, rfl⟩
  have s1 : isum (fun w => 2 * Q.B z (inc w) + Q.sq (inc w)) ws = τ := by
    rw [isum_add, isum_mul, hsum, hτ]; omega
  have s2 : (T:Int) * isum (fun w => (2 * Q.B z (inc w) + Q.sq (inc w))
      * (2 * Q.B z (inc w) + Q.sq (inc w))) ws ≤ 4 * T * β2 + 5 * s * τ := by
    rw [hβ2, hτ, ← isum_mul, ← isum_mul, ← isum_mul, ← isum_add]
    apply isum_le
    intro w hw
    obtain ⟨f1, f2, f3, f4⟩ := fact w hw
    have g1 := Int.mul_le_mul_of_nonneg_right f1 f3
    have g2 : (T:Int) * (Q.sq (inc w) * Q.sq (inc w)) ≤ s * Q.sq (inc w) := by
      have g3 := Int.mul_le_mul_of_nonneg_right f4 f3
      have g4 : (T:Int) * (Q.sq (inc w) * Q.sq (inc w))
          ≤ T * (T * (Q.sq (inc w) * Q.sq (inc w))) := by
        have p0 : 0 ≤ (T:Int) * (Q.sq (inc w) * Q.sq (inc w)) :=
          Int.mul_nonneg (by omega) (Int.mul_nonneg f3 f3)
        have := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ T by omega) p0
        omega
      have e : (T:Int) * T * Q.sq (inc w) * Q.sq (inc w)
        = T * (T * (Q.sq (inc w) * Q.sq (inc w))) := by grind
      omega
    have e1 : (T:Int) * ((2 * Q.B z (inc w) + Q.sq (inc w)) * (2 * Q.B z (inc w) + Q.sq (inc w)))
        = 4 * T * (Q.B z (inc w) * Q.B z (inc w)) + 4 * (T * Q.B z (inc w) * Q.sq (inc w))
          + T * (Q.sq (inc w) * Q.sq (inc w)) := by grind
    rw [e1]
    have e2 : 5 * (s:Int) * Q.sq (inc w) = 5 * (s * Q.sq (inc w)) := by grind
    rw [e2]
    omega
  have hτ0 : 0 ≤ τ := by
    rw [hτ]
    have := isum_le (fun _ : W => (0:Int)) (fun w => Q.sq (inc w)) ws (fun w _ => Q.nonneg _)
    rw [isum_const] at this
    omega
  have main : ((A:Int)+2) * isum (fun w => (2 * Q.B z (inc w) + Q.sq (inc w))
      * (2 * Q.B z (inc w) + Q.sq (inc w))) ws ≤ 2 * A * s * τ := by
    rw [← hβ2, ← hτ] at hcrit
    obtain ⟨Y, hY⟩ : ∃ Y, Y = isum (fun w => (2 * Q.B z (inc w) + Q.sq (inc w))
      * (2 * Q.B z (inc w) + Q.sq (inc w))) ws := ⟨_, rfl⟩
    rw [← hY] at s2 ⊢
    have hsτ : 0 ≤ (s:Int) * τ := Int.mul_nonneg (by omega) hτ0
    have q1 : (T:Int) * Y ≤ 80 * (E * (s * τ)) + 5 * (s * τ) := by
      have e : 4 * (T:Int) * β2 = 80 * ((2*(E:Int)+1) * β2) := by rw [hTi]; grind
      have e' : 5 * (s:Int) * τ = 5 * (s * τ) := by grind
      rw [e, e'] at s2
      omega
    have q2 := Int.mul_le_mul_of_nonneg_left q1 (show (0:Int) ≤ A + 2 by omega)
    have q3 : ((A:Int)+2) * (80 * (E * (s * τ)) + 5 * (s * τ)) ≤ T * (2 * A * s * τ) := by
      have hAi : (A:Int) = 4*(2*(E:Int)+1) := by omega
      have e : T * (2 * A * s * τ) - ((A:Int)+2) * (80 * (E * (s * τ)) + 5 * (s * τ))
          = (120 * (E:Int) + 130) * (s * τ) := by rw [hTi, hAi]; grind
      have : 0 ≤ (120 * (E:Int) + 130) * (s * τ) := Int.mul_nonneg (by omega) hsτ
      omega
    have q4 : (T:Int) * (((A:Int)+2) * Y) ≤ T * (2 * A * s * τ) := by
      have e : (T:Int) * (((A:Int)+2) * Y) = ((A:Int)+2) * (T * Y) := by grind
      rw [e]; omega
    exact Int.le_of_mul_le_mul_left q4 (by omega)
  -- conclusion
  rw [s1] at total
  have hφ := phi_pos A (by omega) s
  have sR : (0:Rat) < s := by
    have : ((1:Nat):Rat) ≤ (s:Rat) := Rat.natCast_le_natCast.mpr hs1
    have e : ((1:Nat):Rat) = 1 := rfl
    grind
  have aR : (0:Rat) < A := by
    have : ((1:Nat):Rat) ≤ (A:Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have e : ((1:Nat):Rat) = 1 := rfl
    grind
  have hK : (0:Rat) < 2*(A:Rat)*A*s*s :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by grind) aR) sR) sR
  have es : (((s:Int)).toNat) = s := rfl
  show rsum (fun w => phi A (Q.sq (z + inc w)).toNat) ws ≤ (ws.length : Rat) * phi A s
  apply le_of_mul _ _ _ hK
  have mainR : ((A:Rat)+2) * ((isum (fun w => (2 * Q.B z (inc w) + Q.sq (inc w))
      * (2 * Q.B z (inc w) + Q.sq (inc w))) ws : Int) : Rat) ≤ 2 * A * s * (τ:Rat) := by
    have := Rat.intCast_le_intCast.mpr main
    push_cast at this
    exact this
  have h7 : phi A s * ((ws.length : Rat) * (2*(A:Rat)*A*s*s) - 2*(A:Rat)*s * (τ:Rat)
      + ((A:Rat)+2) * ((isum (fun w => (2 * Q.B z (inc w) + Q.sq (inc w))
        * (2 * Q.B z (inc w) + Q.sq (inc w))) ws : Int) : Rat))
      ≤ phi A s * ((ws.length : Rat) * (2*(A:Rat)*A*s*s)) := by
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt hφ)
    grind
  calc _ ≤ _ := total
    _ ≤ _ := h7
    _ = _ := by grind

/-! ### H.3 Two complete systems of residues give the same sum -/

theorem isum_erase {W : Type} (f : W → Int) (l r : List W) (a : W) :
    isum f (l ++ a :: r) = f a + isum f (l ++ r) := by
  rw [isum_append, isum_append]
  show isum f l + (f a + isum f r) = _
  omega

/-- If two lists without repetitions (up to the relation `e`) meet the same classes of `e`,
a function that is constant on the classes has the same sum over both. -/
theorem isum_transport {W : Type} (e : W → W → Prop) (symm : ∀ a b, e a b → e b a)
    (trans : ∀ a b c, e a b → e b c → e a c) (f : W → Int) (hf : ∀ a b, e a b → f a = f b) :
    ∀ l1 l2 : List W, l1.Pairwise (fun a b => ¬ e a b) → l2.Pairwise (fun a b => ¬ e a b) →
      (∀ a ∈ l1, ∃ b ∈ l2, e a b) → (∀ b ∈ l2, ∃ a ∈ l1, e a b) → isum f l1 = isum f l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ _ h
    cases l2 with
    | nil => rfl
    | cons b l =>
      obtain ⟨a, ha, _⟩ := h b (by simp)
      cases ha
  | cons a l1 ih =>
    intro l2 p1 p2 h12 h21
    obtain ⟨b, hb, hab⟩ := h12 a (by simp)
    obtain ⟨l, r, rfl⟩ := List.append_of_mem hb
    rw [isum_erase]
    show f a + isum f l1 = _
    rw [hf a b hab]
    congr 1
    obtain ⟨p1a, p1b⟩ := List.pairwise_cons.mp p1
    obtain ⟨q1, q2, q3⟩ := List.pairwise_append.mp p2
    obtain ⟨q2a, q2b⟩ := List.pairwise_cons.mp q2
    have hnotb : ∀ c ∈ l ++ r, ¬ e b c := by
      intro c hc hbc
      rcases List.mem_append.mp hc with h | h
      · exact q3 c h b (by simp) (symm _ _ hbc)
      · exact q2a c h hbc
    apply ih (l ++ r) p1b
    · refine List.pairwise_append.mpr ⟨q1, q2b, ?_⟩
      intro x hx y hy
      exact q3 x hx y (List.mem_cons_of_mem _ hy)
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := h12 x (List.mem_cons_of_mem _ hx)
      refine ⟨y, ?_, hxy⟩
      rcases List.mem_append.mp hy with h | h
      · exact List.mem_append.mpr (Or.inl h)
      · rcases List.mem_cons.mp h with h | h
        · exfalso
          rw [h] at hxy
          exact p1a x hx (trans _ _ _ hab (symm _ _ hxy))
        · exact List.mem_append.mpr (Or.inr h)
    · intro y hy
      have hy' : y ∈ l ++ b :: r := by
        rcases List.mem_append.mp hy with h | h
        · exact List.mem_append.mpr (Or.inl h)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))
      obtain ⟨x, hx, hxy⟩ := h21 y hy'
      rcases List.mem_cons.mp hx with h | h
      · exfalso
        rw [h] at hxy
        exact hnotb y hy (trans _ _ _ (symm _ _ hab) hxy)
      · exact ⟨x, h, hxy⟩

namespace Rule
variable {R C : Type} [Lean.Grind.CommRing R] (S : Rule R C)

/-- Congruence modulo `β^k`. -/
def cong (k : Nat) (x y : R) : Prop := ∃ w : R, y = x + pw S.β k * w

theorem cong_symm (k : Nat) (x y : R) (h : S.cong k x y) : S.cong k y x := by
  obtain ⟨w, hw⟩ := h
  exact ⟨-w, by rw [hw]; grind⟩

theorem cong_trans (k : Nat) (x y z : R) (h : S.cong k x y) (h' : S.cong k y z) :
    S.cong k x z := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  exact ⟨w + w', by rw [hw', hw]; grind⟩

/-- The list of all classes modulo `β^k`, one representative each. -/
def res (reps : List R) (k : Nat) : List R := S.desc reps k 0 0

theorem res_length (reps : List R) (k : Nat) : (S.res reps k).length = reps.length ^ k :=
  S.desc_length reps k 0 0

theorem res_cover (reps : List R) (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z) (k : Nat)
    (z : R) : ∃ y ∈ S.res reps k, S.cong k y z := by
  obtain ⟨y, hy, s', hs'⟩ := S.desc_cover reps hcov k 0 0 z z (by rw [pw_zero]; grind)
  rw [Nat.zero_add] at hs'
  exact ⟨y, hy, s', hs'⟩

theorem res_distinct (reps : List R) (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w'))
    (k : Nat) : (S.res reps k).Pairwise (fun x y => ¬ S.cong k x y) := by
  have h := S.desc_distinct reps hnd k 0 0
  rw [Nat.zero_add] at h
  exact h

/-- Inverse modulo `β^k` of a number that is invertible modulo `β`. -/
theorem inv_pw (A : R) (hA : ∃ u v : R, u * A + v * S.β = 1) (k : Nat) :
    ∃ u v : R, u * A + v * pw S.β k = 1 := by
  induction k with
  | zero => exact ⟨0, 1, by rw [pw_zero]; grind⟩
  | succ k ih =>
    obtain ⟨u1, v1, h⟩ := ih
    obtain ⟨u, v, h'⟩ := hA
    refine ⟨u1 * u * A + u1 * v * S.β + v1 * pw S.β k * u, v1 * v, ?_⟩
    rw [pw_succ]
    have e : (u1 * u * A + u1 * v * S.β + v1 * pw S.β k * u) * A + v1 * v * (S.β * pw S.β k)
        = (u1 * A + v1 * pw S.β k) * (u * A + v * S.β) := by grind
    rw [e, h, h']
    grind

/-- Reindexing: `u ↦ b + A*u` permutes the classes modulo `β^k` when `A` is invertible. -/
theorem isum_affine (reps : List R) (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (k : Nat) (A b : R)
    (hA : ∃ u v : R, u * A + v * S.β = 1) (f : R → Int)
    (hf : ∀ x y, S.cong k x y → f x = f y) :
    isum (fun u => f (b + A * u)) (S.res reps k) = isum f (S.res reps k) := by
  obtain ⟨u0, v0, h0⟩ := S.inv_pw A hA k
  rw [← isum_map (fun u => b + A * u) f]
  apply isum_transport (S.cong k) (S.cong_symm k) (S.cong_trans k) f hf
  · rw [List.pairwise_map]
    refine (S.res_distinct reps hnd k).imp ?_
    intro x y hne ⟨w, hw⟩
    apply hne
    refine ⟨u0 * w + v0 * (y - x), ?_⟩
    have e1 : A * (y - x) = pw S.β k * w := by grind
    have e2 : y - x = (u0 * A + v0 * pw S.β k) * (y - x) := by rw [h0]; grind
    have e3 : (u0 * A + v0 * pw S.β k) * (y - x)
      = u0 * (A * (y - x)) + v0 * pw S.β k * (y - x) := by grind
    rw [e3, e1] at e2
    grind
  · exact S.res_distinct reps hnd k
  · intro x _
    obtain ⟨y, hy, h⟩ := S.res_cover reps hcov k x
    exact ⟨y, hy, S.cong_symm k _ _ h⟩
  · intro y _
    obtain ⟨u, hu, w, hw⟩ := S.res_cover reps hcov k (u0 * (y - b))
    refine ⟨b + A * u, List.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
    refine ⟨A * w + v0 * (y - b), ?_⟩
    have e1 : y - b = (u0 * A + v0 * pw S.β k) * (y - b) := by rw [h0]; grind
    have e2 : (u0 * A + v0 * pw S.β k) * (y - b)
      = A * (u0 * (y - b)) + v0 * pw S.β k * (y - b) := by grind
    rw [e2, hw] at e1
    grind

/-! ### H.4 Labels of the classes and the walk `X` along the tree -/

/-- The product of the multipliers along a list of classes. -/
def prodM : List C → R
  | [] => 1
  | c :: l => S.M c * prodM l

theorem mprod_eq_prodM : ∀ (k : Nat) (z : R), S.mprod k z = S.prodM (S.digits k z) := by
  intro k
  induction k with
  | zero => intro z; rfl
  | succ k ih =>
    intro z
    show S.M (S.cl z) * S.mprod k (S.T z) = S.M (S.cl z) * S.prodM (S.digits k (S.T z))
    rw [ih]

theorem digits_length : ∀ (k : Nat) (z : R), (S.digits k z).length = k := by
  intro k
  induction k with
  | zero => intro z; rfl
  | succ k ih => intro z; show (S.digits k (S.T z)).length + 1 = k + 1; rw [ih]

theorem digits_cong (k : Nat) (z z' : R) (h : S.cong k z z') : S.digits k z = S.digits k z' :=
  (S.agree_iff_digits k z z').mp ((S.digits_iff k z z').mpr h)

end Rule

/-- The sum of the labels along a list of classes. -/
def sumL {C V : Type} [Lean.Grind.IntModule V] (ℓ : C → V) : List C → V
  | [] => 0
  | c :: l => ℓ c + sumL ℓ l

theorem sumL_append {C V : Type} [Lean.Grind.IntModule V] (ℓ : C → V) (l l' : List C) :
    sumL ℓ (l ++ l') = sumL ℓ l + sumL ℓ l' := by
  induction l with
  | nil => show sumL ℓ l' = 0 + sumL ℓ l'; grind
  | cons c l ih => show ℓ c + sumL ℓ (l ++ l') = ℓ c + sumL ℓ l + sumL ℓ l'; rw [ih]; grind

namespace Rule
variable {R C V : Type} [Lean.Grind.CommRing R] [Lean.Grind.IntModule V]
  (S : Rule R C) (ℓ : C → V)

/-- The sum of the labels of the first `k` digits of `z`. -/
def lab (k : Nat) (z : R) : V := sumL ℓ (S.digits k z)

/-- The walk `X` of the pair `(z, z+n)` at time `t`, an element of `V = ℤ^d`. -/
def X (n : R) (t : Nat) (z : R) : V := S.lab ℓ t (z + n) - S.lab ℓ t z

theorem lab_cong (k : Nat) (z z' : R) (h : S.cong k z z') : S.lab ℓ k z = S.lab ℓ k z' := by
  unfold lab; rw [S.digits_cong k z z' h]

theorem X_cong (n : R) (k : Nat) (z z' : R) (h : S.cong k z z') : S.X ℓ n k z = S.X ℓ n k z' := by
  unfold X
  obtain ⟨w, hw⟩ := h
  rw [S.lab_cong ℓ k z z' ⟨w, hw⟩, S.lab_cong ℓ k (z+n) (z'+n) ⟨w, by rw [hw]; grind⟩]

theorem digits_add : ∀ (i j : Nat) (z : R),
    S.digits (i + j) z = S.digits i z ++ S.digits j (iter S.T i z) := by
  intro i
  induction i with
  | zero => intro j z; rw [Nat.zero_add]; rfl
  | succ i ih =>
    intro j z
    rw [show i + 1 + j = (i + j) + 1 by omega, iter_succ']
    show S.cl z :: S.digits (i + j) (S.T z) = S.cl z :: (S.digits i (S.T z) ++ _)
    rw [ih]

theorem lab_add (i j : Nat) (z : R) :
    S.lab ℓ (i + j) z = S.lab ℓ i z + S.lab ℓ j (iter S.T i z) := by
  unfold lab; rw [S.digits_add, sumL_append]

theorem iter_add' {α : Type} (f : α → α) (i j : Nat) (a : α) :
    iter f (i + j) a = iter f j (iter f i a) := by
  induction i generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [show i + 1 + j = (i + j) + 1 by omega, iter_succ', iter_succ', ih]

/-- The displacement over `k` steps from a state `(ρ, δ)`, when the first point is `u`. -/
def disp (k : Nat) (ρ δ u : R) : V := S.lab ℓ k (ρ * u + δ) - S.lab ℓ k u

theorem disp_cong (k : Nat) (ρ δ u u' : R) (h : S.cong k u u') :
    S.disp ℓ k ρ δ u = S.disp ℓ k ρ δ u' := by
  unfold disp
  obtain ⟨w, hw⟩ := h
  rw [S.lab_cong ℓ k u u' ⟨w, hw⟩, S.lab_cong ℓ k (ρ*u+δ) (ρ*u'+δ) ⟨ρ*w, by rw [hw]; grind⟩]

/-- `ρ` is, modulo `β^k`, a quotient of two products of the same number of multipliers:
an element of the image of the ratio group modulo `β^k`. -/
def isRatio (k : Nat) (ρ : R) : Prop :=
  ∃ l l' : List C, l.length = l'.length ∧ S.cong k (S.prodM l') (ρ * S.prodM l)

/-- From a node `(t, x)` of the tree, the walk over the next `k` steps is the walk from a
state `(ρ, δ)` with `ρ` in the ratio group: `X_{t+k}(x + β^t u) - X_t(x)` is the displacement
`disp k ρ δ` at the point `T^t x + P u`. -/
theorem node_state (n : R) (t k : Nat) (hk : 1 ≤ k) (x : R) : ∃ ρ δ : R, S.isRatio k ρ ∧
    (∃ u v : R, u * ρ + v * S.β = 1) ∧
    ∀ u : R, S.X ℓ n (t + k) (x + pw S.β t * u) - S.X ℓ n t x
      = S.disp ℓ k ρ δ (iter S.T t x + S.mprod t x * u) := by
  obtain ⟨p, q, hpq⟩ := S.inv_pw (S.mprod t x) (S.mprod_coprime t x) k
  refine ⟨S.mprod t (x + n) * p, iter S.T t (x + n) - S.mprod t (x + n) * p * iter S.T t x,
    ⟨S.digits t x, S.digits t (x + n), ?_, ?_⟩, ?_, ?_⟩
  · rw [S.digits_length, S.digits_length]
  · rw [← S.mprod_eq_prodM, ← S.mprod_eq_prodM]
    refine ⟨-(S.mprod t (x + n) * q), ?_⟩
    have e : S.mprod t (x+n) * p * S.mprod t x
      = S.mprod t (x+n) * (p * S.mprod t x + q * pw S.β k)
        - pw S.β k * (S.mprod t (x+n) * q) := by grind
    rw [e, hpq]
    grind
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hp : ∃ u v : R, u * p + v * S.β = 1 := by
      refine ⟨S.mprod t x, q * pw S.β k, ?_⟩
      rw [pw_succ] at hpq
      grind
    exact S.coprime_mul _ _ (S.mprod_coprime t (x + n)) hp
  · intro u
    unfold X disp
    have e : x + pw S.β t * u + n = (x + n) + pw S.β t * u := by grind
    rw [e, S.lab_add, S.lab_add, S.iter_local, S.iter_local,
      ← S.lab_cong ℓ t x (x + pw S.β t * u) ⟨u, rfl⟩,
      ← S.lab_cong ℓ t (x+n) (x + n + pw S.β t * u) ⟨u, rfl⟩]
    have e2 : S.lab ℓ k (iter S.T t (x + n) + S.mprod t (x + n) * u)
        = S.lab ℓ k (S.mprod t (x + n) * p * (iter S.T t x + S.mprod t x * u)
            + (iter S.T t (x + n) - S.mprod t (x + n) * p * iter S.T t x)) := by
      apply S.lab_cong
      refine ⟨-(S.mprod t (x + n) * q * u), ?_⟩
      have e3 : S.mprod t (x + n) * p * (iter S.T t x + S.mprod t x * u)
            + (iter S.T t (x + n) - S.mprod t (x + n) * p * iter S.T t x)
          = iter S.T t (x + n) + S.mprod t (x+n) * (p * S.mprod t x + q * pw S.β k) * u
            - pw S.β k * (S.mprod t (x+n) * q * u) := by grind
      rw [e3, hpq]
      grind
    rw [e2]
    grind

/-- The displacements over one block sum to zero (Lemma 3.1, for any rule): paired with any
vector `z`. -/
theorem disp_sum_zero (Q : Form V) (reps : List R)
    (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (k : Nat) (ρ δ : R)
    (hρ : ∃ u v : R, u * ρ + v * S.β = 1) (z : V) :
    isum (fun u => Q.B z (S.disp ℓ k ρ δ u)) (S.res reps k) = 0 := by
  have h := S.isum_affine reps hcov hnd k ρ δ hρ (fun u => Q.B z (S.lab ℓ k u))
    (fun x y hxy => by rw [S.lab_cong ℓ k x y hxy])
  have e : isum (fun u => Q.B z (S.disp ℓ k ρ δ u)) (S.res reps k)
      = isum (fun u => Q.B z (S.lab ℓ k (δ + ρ * u)) + (-1) * Q.B z (S.lab ℓ k u))
          (S.res reps k) := by
    apply isum_congr
    intro u _
    unfold disp
    rw [Q.sub_right, show ρ * u + δ = δ + ρ * u by grind]
    omega
  rw [e, isum_add, isum_mul, h]
  omega

/-- The children of a node, `k` levels below, are the points `x + β^t u`. -/
theorem desc_eq_map (reps : List R) : ∀ (j i t : Nat) (x y : R),
    S.desc reps j (t + i) (x + pw S.β t * y)
      = (S.desc reps j i y).map (fun u => x + pw S.β t * u) := by
  intro j
  induction j with
  | zero => intro i t x y; rfl
  | succ j ih =>
    intro i t x y
    show reps.flatMap (fun w => S.desc reps j (t+i+1) (x + pw S.β t * y + pw S.β (t+i) * w))
      = (reps.flatMap (fun w => S.desc reps j (i+1) (y + pw S.β i * w))).map _
    rw [List.map_flatMap]
    congr 1
    funext w
    rw [← ih (i+1) t x (y + pw S.β i * w)]
    rw [show t + i + 1 = t + (i + 1) by omega]
    congr 1
    rw [pw_add]
    grind

theorem desc_block (reps : List R) (k t : Nat) (x : R) :
    S.desc reps k t x = (S.res reps k).map (fun u => x + pw S.β t * u) := by
  have h := S.desc_eq_map reps k 0 t x 0
  rw [Nat.add_zero] at h
  have e : x + pw S.β t * 0 = x := by grind
  rw [e] at h
  exact h

theorem desc_add (reps : List R) : ∀ (i j t : Nat) (x : R),
    S.desc reps (i + j) t x = (S.desc reps i t x).flatMap (fun y => S.desc reps j (t + i) y) := by
  intro i
  induction i with
  | zero =>
    intro j t x
    rw [Nat.zero_add]
    show _ = [x].flatMap _
    simp
  | succ i ih =>
    intro j t x
    rw [show i + 1 + j = (i + j) + 1 by omega]
    show reps.flatMap (fun w => S.desc reps (i+j) (t+1) (x + pw S.β t * w))
      = (reps.flatMap (fun w => S.desc reps i (t+1) (x + pw S.β t * w))).flatMap _
    rw [List.flatMap_assoc]
    congr 1
    funext w
    rw [ih, show t + 1 + i = t + (i + 1) by omega]

end Rule

/-! ### H.5 Counting the merged classes below a node -/

theorem sum_le_const {W : Type} (h : W → Nat) (c : Nat) : ∀ ws : List W,
    (∀ w ∈ ws, h w ≤ c) → (ws.map h).sum ≤ ws.length * c := by
  intro ws
  induction ws with
  | nil => intro _; simp
  | cons w ws ih =>
    intro hp
    have h1 := hp w (by simp)
    have h2 := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem sum_mem_le {W : Type} (h : W → Nat) : ∀ (ws : List W) (w : W), w ∈ ws →
    h w ≤ (ws.map h).sum := by
  intro ws
  induction ws with
  | nil => intro w hw; cases hw
  | cons a ws ih =>
    intro w hw
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hw with e | e
    · rw [e]; omega
    · have := ih w e; omega

theorem sum_le_countP {W : Type} (p : W → Bool) (h : W → Nat) (c : Nat) : ∀ ws : List W,
    (∀ w ∈ ws, h w ≤ b2n (p w) * c) → (ws.map h).sum ≤ ws.countP p * c := by
  intro ws
  induction ws with
  | nil => intro _; simp
  | cons w ws ih =>
    intro hp
    have h1 := hp w (by simp)
    have h2 := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, List.sum_cons, countP_cons', Nat.add_mul]
    omega

theorem isum_mem_le {W : Type} (f : W → Int) (hf : ∀ w, 0 ≤ f w) : ∀ (ws : List W) (w : W),
    w ∈ ws → f w ≤ isum f ws := by
  intro ws
  induction ws with
  | nil => intro w hw; cases hw
  | cons a ws ih =>
    intro w hw
    have h0 : 0 ≤ isum f ws := by
      have := isum_le (fun _ : W => (0:Int)) f ws (fun w _ => hf w)
      rw [isum_const] at this
      omega
    show f w ≤ f a + isum f ws
    rcases List.mem_cons.mp hw with e | e
    · rw [e]; omega
    · have := ih w e; have := hf a; omega

/-- A sum of counts, each bounded after multiplication by `c`. -/
theorem rsum_counts {W : Type} (h : W → Nat) (g : W → Rat) (c e : Rat) : ∀ ws : List W,
    (∀ w ∈ ws, (h w : Rat) * c ≤ e * g w) →
    (((ws.map h).sum : Nat) : Rat) * c ≤ e * rsum g ws := by
  intro ws
  induction ws with
  | nil =>
    intro _
    show (((0:Nat)):Rat) * c ≤ e * 0
    have e1 : ((0:Nat):Rat) = 0 := rfl
    rw [e1]
    have : (0:Rat) * c = e * 0 := by grind
    rw [this]
    exact Rat.le_refl
  | cons w ws ih =>
    intro hp
    have h1 := hp w (by simp)
    have h2 := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, List.sum_cons]
    show ((h w + (ws.map h).sum : Nat) : Rat) * c ≤ e * (g w + rsum g ws)
    push_cast
    grind

namespace Rule
variable {R C V : Type} [Lean.Grind.CommRing R] [Lean.Grind.IntModule V]
  (S : Rule R C) (ℓ : C → V) (Q : Form V)

theorem mprod_add : ∀ (i j : Nat) (z : R),
    S.mprod (i + j) z = S.mprod i z * S.mprod j (iter S.T i z) := by
  intro i
  induction i with
  | zero =>
    intro j z
    rw [Nat.zero_add]
    show S.mprod j z = 1 * S.mprod j z
    grind
  | succ i ih =>
    intro j z
    rw [show i + 1 + j = (i + j) + 1 by omega, iter_succ']
    show S.M (S.cl z) * S.mprod (i + j) (S.T z)
      = S.M (S.cl z) * S.mprod i (S.T z) * S.mprod j (iter S.T i (S.T z))
    rw [ih]
    grind

/-- The state `(1, 0)` is absorbing: a pair merged at time `t` is merged at time `t + i`. -/
theorem merged_absorbing (n : R) (t i : Nat) (z : R)
    (h : S.mprod t (z + n) = S.mprod t z ∧ iter S.T t (z + n) = iter S.T t z) :
    S.mprod (t+i) (z + n) = S.mprod (t+i) z ∧ iter S.T (t+i) (z + n) = iter S.T (t+i) z := by
  obtain ⟨h1, h2⟩ := h
  rw [S.mprod_add, S.mprod_add, iter_add', iter_add', h1, h2]
  exact ⟨rfl, rfl⟩

/-- At a merged pair the walk `X` is at `0`, if equal products of multipliers have equal
sums of labels. -/
theorem X_merged (hℓ : ∀ l l' : List C, l.length = l'.length → S.prodM l = S.prodM l' →
      Q.sq (sumL ℓ l - sumL ℓ l') = 0) (n : R) (t : Nat) (z : R)
    (h : S.mprod t (z + n) = S.mprod t z) : Q.sq (S.X ℓ n t z) = 0 := by
  unfold X lab
  rw [S.mprod_eq_prodM, S.mprod_eq_prodM] at h
  exact hℓ _ _ (by rw [S.digits_length, S.digits_length]) h

variable [DecidableEq R]

/-- The number of unmerged classes, `j` levels below the node `(t, x)`. -/
def unm (reps : List R) (n : R) (j t : Nat) (x : R) : Nat :=
  (S.desc reps j t x).countP (S.unmerged n (t + j))

/-- The number of merged classes, `j` levels below the node `(t, x)`. -/
def mer (reps : List R) (n : R) (j t : Nat) (x : R) : Nat :=
  (S.desc reps j t x).countP (fun z => !S.unmerged n (t + j) z)

theorem unm_add_mer (reps : List R) (n : R) (j t : Nat) (x : R) :
    S.unm reps n j t x + S.mer reps n j t x = reps.length ^ j := by
  rw [← S.desc_length reps j t x]
  unfold unm mer
  have h := List.length_eq_countP_add_countP (S.unmerged n (t+j)) (l := S.desc reps j t x)
  rw [h]
  congr 1
  apply List.countP_congr
  intro z _
  cases S.unmerged n (t+j) z <;> simp

theorem unm_split (reps : List R) (n : R) (i j t : Nat) (x : R) :
    S.unm reps n (i + j) t x
      = ((S.desc reps i t x).map (fun y => S.unm reps n j (t + i) y)).sum := by
  unfold unm
  rw [S.desc_add, countP_flatMap', Nat.add_assoc]

theorem mer_split (reps : List R) (n : R) (i j t : Nat) (x : R) :
    S.mer reps n (i + j) t x
      = ((S.desc reps i t x).map (fun y => S.mer reps n j (t + i) y)).sum := by
  unfold mer
  rw [S.desc_add, countP_flatMap', Nat.add_assoc]

/-- The unmerged share cannot grow. -/
theorem unm_mono (reps : List R) (n : R) (i j t : Nat) (x : R) :
    S.unm reps n (i + j) t x ≤ S.unm reps n i t x * reps.length ^ j := by
  rw [S.unm_split]
  apply sum_le_countP
  intro y _
  by_cases hy : S.unmerged n (t + i) y = true
  · rw [hy]
    have h := S.unm_add_mer reps n j (t+i) y
    show _ ≤ 1 * _
    omega
  · have h0 : S.unm reps n j (t + i) y = 0 := by
      unfold unm
      rw [List.countP_eq_zero]
      intro z hz hu
      obtain ⟨s, hs⟩ := S.desc_congr reps j (t+i) y z hz
      apply hy
      rw [← S.unmerged_congr n (t+i) y s, ← hs, S.unmerged_iff]
      intro hm
      exact (S.unmerged_iff n (t+i+j) z).mp hu (S.merged_absorbing n (t+i) j z hm)
    rw [h0]
    exact Nat.zero_le _

/-- **Far from zero few pairs merge.** If the criterion holds in every state for blocks of
`k` steps, then `j` blocks below the node `(t, x)` the number of merged classes, divided by
the number of all classes, is at most `phi(s(X)) / phi(S0)`. -/
theorem mer_bound (reps : List R)
    (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w'))
    (hℓ : ∀ l l' : List C, l.length = l'.length → S.prodM l = S.prodM l' →
      Q.sq (sumL ℓ l - sumL ℓ l') = 0)
    (k : Nat) (hk : 1 ≤ k) (E b S0 : Nat)
    (hb : ∀ ρ δ u : R, Q.sq (S.disp ℓ k ρ δ u) ≤ b)
    (crit : ∀ ρ δ : R, S.isRatio k ρ → ∀ z : V,
      (2*(E:Int)+1) * isum (fun u => Q.B z (S.disp ℓ k ρ δ u) * Q.B z (S.disp ℓ k ρ δ u))
          (S.res reps k)
        ≤ E * (Q.sq z * isum (fun u => Q.sq (S.disp ℓ k ρ δ u)) (S.res reps k)))
    (hS1 : 1 ≤ S0) (hS0 : (20*(2*(E:Int)+1)) * (20*(2*(E:Int)+1)) * b ≤ S0) (n : R) :
    ∀ (j t : Nat) (x : R),
      (S.mer reps n (j*k) t x : Rat) * phi (4*(2*E+1)) S0
        ≤ ((reps.length ^ (j*k) : Nat) : Rat) * phi (4*(2*E+1)) (Q.sq (S.X ℓ n t x)).toNat := by
  obtain ⟨A, hA⟩ : ∃ A, A = 4*(2*E+1) := ⟨_, rfl⟩
  rw [← hA]
  have hA1 : 1 ≤ A := by omega
  -- the bound that needs nothing: inside the ball the right side is at least q^j phi(S0)
  have near : ∀ (i t : Nat) (x : R), Q.sq (S.X ℓ n t x) ≤ S0 →
      (S.mer reps n i t x : Rat) * phi A S0
        ≤ ((reps.length ^ i : Nat) : Rat) * phi A (Q.sq (S.X ℓ n t x)).toNat := by
    intro i t x hx
    have h1 : S.mer reps n i t x ≤ reps.length ^ i := by
      have := S.unm_add_mer reps n i t x; omega
    have h1' : (S.mer reps n i t x : Rat) ≤ ((reps.length ^ i : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr h1
    have h2 : phi A S0 ≤ phi A (Q.sq (S.X ℓ n t x)).toNat := by
      have e : S0 = (Q.sq (S.X ℓ n t x)).toNat + (S0 - (Q.sq (S.X ℓ n t x)).toNat) := by omega
      rw [e]
      have := phi_anti A hA1 (Q.sq (S.X ℓ n t x)).toNat (S0 - (Q.sq (S.X ℓ n t x)).toNat)
      rw [← e] at this ⊢
      exact this
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1' (Rat.le_of_lt (phi_pos A hA1 S0)))
      (Rat.mul_le_mul_of_nonneg_left h2 (ratNat_nonneg _))
  intro j
  induction j with
  | zero =>
    intro t x
    rw [Nat.zero_mul]
    by_cases hu : S.unmerged n (t + 0) x = true
    · have h0 : S.mer reps n 0 t x = 0 := by
        show [x].countP (fun z => !S.unmerged n (t + 0) z) = 0
        rw [List.countP_eq_zero]
        intro z hz
        rw [List.mem_singleton.mp hz, hu]
        decide
      rw [h0]
      have e0 : ((0:Nat):Rat) = 0 := rfl
      rw [e0, Rat.zero_mul]
      exact Rat.mul_nonneg (ratNat_nonneg _) (Rat.le_of_lt (phi_pos A hA1 _))
    · apply near
      have hm : S.mprod t (x + n) = S.mprod t x ∧ iter S.T t (x + n) = iter S.T t x := by
        by_cases hm : S.mprod t (x + n) = S.mprod t x ∧ iter S.T t (x + n) = iter S.T t x
        · exact hm
        · exact absurd ((S.unmerged_iff n t x).mpr hm) hu
      rw [S.X_merged ℓ Q hℓ n t x hm.1]
      omega
  | succ j ih =>
    intro t x
    by_cases hx : Q.sq (S.X ℓ n t x) ≤ S0
    · exact near _ t x hx
    · obtain ⟨ρ, δ, hρ, hinv, hstep⟩ := S.node_state ℓ n t k hk x
      have hP := S.mprod_coprime t x
      -- the supermartingale step at this node
      have hstep' : ∀ u : R, S.X ℓ n (t + k) (x + pw S.β t * u)
          = S.X ℓ n t x + S.disp ℓ k ρ δ (iter S.T t x + S.mprod t x * u) := by
        intro u; rw [← hstep u]; grind
      have sup := super_step Q (S.res reps k)
        (fun u => S.disp ℓ k ρ δ (iter S.T t x + S.mprod t x * u)) (S.X ℓ n t x) E b
        (by
          rw [S.isum_affine reps hcov hnd k (S.mprod t x) (iter S.T t x) hP
            (fun u => Q.B (S.X ℓ n t x) (S.disp ℓ k ρ δ u))
            (fun a b h => by rw [S.disp_cong ℓ k ρ δ a b h])]
          exact S.disp_sum_zero ℓ Q reps hcov hnd k ρ δ hinv _)
        (by
          rw [S.isum_affine reps hcov hnd k (S.mprod t x) (iter S.T t x) hP
            (fun u => Q.B (S.X ℓ n t x) (S.disp ℓ k ρ δ u) * Q.B (S.X ℓ n t x) (S.disp ℓ k ρ δ u))
            (fun a b h => by rw [S.disp_cong ℓ k ρ δ a b h]),
            S.isum_affine reps hcov hnd k (S.mprod t x) (iter S.T t x) hP
            (fun u => Q.sq (S.disp ℓ k ρ δ u))
            (fun a b h => by rw [S.disp_cong ℓ k ρ δ a b h])]
          exact crit ρ δ hρ _)
        (fun u _ => hb ρ δ _) (by omega) (by omega)
      rw [← hA, S.res_length] at sup
      -- sum over the children
      rw [show (j+1)*k = k + j*k by rw [Nat.succ_mul]; omega, S.mer_split, S.desc_block,
        List.map_map]
      have cnt := rsum_counts
        (fun u => S.mer reps n (j*k) (t+k) (x + pw S.β t * u))
        (fun u => phi A (Q.sq (S.X ℓ n t x
          + S.disp ℓ k ρ δ (iter S.T t x + S.mprod t x * u))).toNat)
        (phi A S0) ((reps.length ^ (j*k) : Nat) : Rat) (S.res reps k)
        (by
          intro u _
          have h := ih (t+k) (x + pw S.β t * u)
          rw [hstep' u] at h
          exact h)
      have h3 := Rat.mul_le_mul_of_nonneg_left sup (ratNat_nonneg (reps.length ^ (j*k)))
      have e : ((reps.length ^ (k + j*k) : Nat) : Rat)
          = ((reps.length ^ (j*k) : Nat) : Rat) * ((reps.length ^ k : Nat) : Rat) := by
        rw [Nat.pow_add, Nat.mul_comm]; push_cast; rfl
      rw [e, Rat.mul_assoc]
      exact Rat.le_trans cnt h3

/-- From a node with `s(X) > S0`, at every later time at least a fixed positive share of the
classes below it is not merged. -/
theorem far_unmerged (reps : List R)
    (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w'))
    (hℓ : ∀ l l' : List C, l.length = l'.length → S.prodM l = S.prodM l' →
      Q.sq (sumL ℓ l - sumL ℓ l') = 0)
    (k : Nat) (hk : 1 ≤ k) (E b S0 : Nat)
    (hb : ∀ ρ δ u : R, Q.sq (S.disp ℓ k ρ δ u) ≤ b)
    (crit : ∀ ρ δ : R, S.isRatio k ρ → ∀ z : V,
      (2*(E:Int)+1) * isum (fun u => Q.B z (S.disp ℓ k ρ δ u) * Q.B z (S.disp ℓ k ρ δ u))
          (S.res reps k)
        ≤ E * (Q.sq z * isum (fun u => Q.sq (S.disp ℓ k ρ δ u)) (S.res reps k)))
    (hS1 : 1 ≤ S0) (hS0 : (20*(2*(E:Int)+1)) * (20*(2*(E:Int)+1)) * b ≤ S0) (n : R)
    (t : Nat) (x : R) (hx : (S0:Int) < Q.sq (S.X ℓ n t x)) (m : Nat) :
    2 * reps.length ^ m ≤ S.unm reps n m t x * ((2*S0+1)*(4*(2*E+1)) + 2) := by
  obtain ⟨A, hA⟩ : ∃ A, A = 4*(2*E+1) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by omega
  have hq : 1 ≤ reps.length := by
    obtain ⟨w, hw, _⟩ := hcov 0
    exact List.length_pos_of_mem hw
  -- first for multiples of k
  have blocks : ∀ j : Nat,
      2 * reps.length ^ (j*k) ≤ S.unm reps n (j*k) t x * ((2*S0+1)*(4*(2*E+1)) + 2) := by
    intro j
    have h := S.mer_bound ℓ Q reps hcov hnd hℓ k hk E b S0 hb crit hS1 hS0 n j t x
    rw [← hA] at h ⊢
    have h1 : phi A (Q.sq (S.X ℓ n t x)).toNat ≤ phi A (S0+1) := by
      have := phi_anti A hA1 (S0+1) ((Q.sq (S.X ℓ n t x)).toNat - (S0+1))
      rw [show S0 + 1 + ((Q.sq (S.X ℓ n t x)).toNat - (S0+1))
        = (Q.sq (S.X ℓ n t x)).toNat by omega] at this
      exact this
    have h2 := Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left h1 (ratNat_nonneg _))
    have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (phi_den A S0))
    have hr := phi_rec A S0
    have hp := phi_pos A hA1 S0
    have h4 : ((S.mer reps n (j*k) t x : Nat) : Rat) * ((2*(S0:Rat)+1)*(A:Rat)+2)
        ≤ ((reps.length ^ (j*k) : Nat) : Rat) * ((2*(S0:Rat)+1)*(A:Rat)) := by
      apply le_of_mul _ _ _ hp
      have e : ((reps.length ^ (j*k) : Nat) : Rat) * phi A (S0+1) * ((2*(S0:Rat)+1)*(A:Rat)+2)
          = ((reps.length ^ (j*k) : Nat) : Rat) * (phi A S0 * ((2*(S0:Rat)+1)*(A:Rat))) := by
        rw [← hr]; grind
      rw [e] at h3
      grind
    have h5 : S.mer reps n (j*k) t x * ((2*S0+1)*A+2)
        ≤ reps.length ^ (j*k) * ((2*S0+1)*A) := by
      apply Rat.natCast_le_natCast.mp
      push_cast
      push_cast at h4
      exact h4
    have h6 := S.unm_add_mer reps n (j*k) t x
    obtain ⟨L, hL⟩ : ∃ L, L = (2*S0+1)*A := ⟨_, rfl⟩
    rw [← hL] at h5 ⊢
    rw [← h6] at h5 ⊢
    have e1 : S.mer reps n (j*k) t x * (L+2) = S.mer reps n (j*k) t x * L
      + 2 * S.mer reps n (j*k) t x := by grind
    have e2 : (S.unm reps n (j*k) t x + S.mer reps n (j*k) t x) * L
      = S.unm reps n (j*k) t x * L + S.mer reps n (j*k) t x * L := by grind
    have e3 : S.unm reps n (j*k) t x * (L+2) = S.unm reps n (j*k) t x * L
      + 2 * S.unm reps n (j*k) t x := by grind
    omega
  have hmk : m ≤ m * k := Nat.le_mul_of_pos_right _ hk
  have h7 := blocks m
  have h8 := S.unm_mono reps n m (m*k - m) t x
  rw [show m + (m*k - m) = m*k by omega] at h8
  have hpos : 0 < reps.length ^ (m*k - m) := Nat.pow_pos hq
  have e : reps.length ^ (m*k) = reps.length ^ m * reps.length ^ (m*k - m) := by
    rw [← Nat.pow_add, show m + (m*k - m) = m*k by omega]
  rw [e] at h7
  have h9 := Nat.le_trans h7 (Nat.mul_le_mul_right _ h8)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc 2 * reps.length ^ m * reps.length ^ (m*k - m)
      = 2 * (reps.length ^ m * reps.length ^ (m*k - m)) := by rw [Nat.mul_assoc]
    _ ≤ _ := h9
    _ = _ := by grind

end Rule

/-! ### H.6 Escape from zero, and the theorem -/

namespace Rule
variable {R C V : Type} [Lean.Grind.CommRing R] [Lean.Grind.IntModule V]
  (S : Rule R C) (ℓ : C → V) (Q : Form V)

/-- The labels are finitely many, so the displacement over `k` steps is bounded. -/
theorem disp_bounded (reps : List R) (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z) :
    ∀ k : Nat, ∃ b : Nat, ∀ x y : R, Q.sq (S.lab ℓ k y - S.lab ℓ k x) ≤ b := by
  -- one step
  obtain ⟨b0, hb0⟩ : ∃ b0 : Int, ∀ x y : R, Q.sq (ℓ (S.cl y) - ℓ (S.cl x)) ≤ b0 := by
    refine ⟨isum (fun w => isum (fun w' => Q.sq (ℓ (S.cl w') - ℓ (S.cl w))) reps) reps, ?_⟩
    intro x y
    obtain ⟨w, hw, h1⟩ := hcov x
    obtain ⟨w', hw', h2⟩ := hcov y
    rw [← h1, ← h2]
    have s1 := isum_mem_le (fun w' => Q.sq (ℓ (S.cl w') - ℓ (S.cl w)))
      (fun _ => Q.nonneg _) reps w' hw'
    have s2 := isum_mem_le (fun w => isum (fun w' => Q.sq (ℓ (S.cl w') - ℓ (S.cl w))) reps)
      (fun w => by
        have := isum_le (fun _ : R => (0:Int)) (fun w' => Q.sq (ℓ (S.cl w') - ℓ (S.cl w))) reps
          (fun _ _ => Q.nonneg _)
        rw [isum_const] at this
        omega) reps w hw
    exact Int.le_trans s1 s2
  intro k
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro x y
    show Q.sq ((0:V) - 0) ≤ _
    have e : (0:V) - 0 = 0 := by grind
    rw [e, Q.sq_zero]
    exact Int.le_refl _
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨(2 * b0 + 2 * b).toNat, ?_⟩
    intro x y
    have e : S.lab ℓ (k+1) y - S.lab ℓ (k+1) x
        = (ℓ (S.cl y) - ℓ (S.cl x)) + (S.lab ℓ k (S.T y) - S.lab ℓ k (S.T x)) := by
      show (ℓ (S.cl y) + S.lab ℓ k (S.T y)) - (ℓ (S.cl x) + S.lab ℓ k (S.T x)) = _
      grind
    rw [e]
    have h1 := Q.sq_add_le (ℓ (S.cl y) - ℓ (S.cl x)) (S.lab ℓ k (S.T y) - S.lab ℓ k (S.T x))
    have h2 := hb0 x y
    have h3 := hb (S.T x) (S.T y)
    omega

/-- The displacements from a node over `j` steps sum to zero, so if one of them is not zero
some descendant is strictly farther from zero. -/
theorem climb (reps : List R)
    (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (n : R) (t j : Nat) (x : R)
    (hlive : ∃ u : R, Q.sq (S.X ℓ n (t + j) (x + pw S.β t * u) - S.X ℓ n t x) ≠ 0) :
    ∃ u : R, Q.sq (S.X ℓ n t x) + 1 ≤ Q.sq (S.X ℓ n (t + j) (x + pw S.β t * u)) := by
  obtain ⟨u0, hu0⟩ := hlive
  by_cases hj : j = 0
  · exfalso
    apply hu0
    rw [hj, Nat.add_zero, ← S.X_cong ℓ n t x (x + pw S.β t * u0) ⟨u0, rfl⟩]
    have e : S.X ℓ n t x - S.X ℓ n t x = 0 := by grind
    rw [e, Q.sq_zero]
  obtain ⟨ρ, δ, _, hinv, hstep⟩ := S.node_state ℓ n t j (by omega) x
  by_cases hex : ∃ u : R, Q.sq (S.X ℓ n t x) + 1 ≤ Q.sq (S.X ℓ n (t + j) (x + pw S.β t * u))
  · exact hex
  · exfalso
    have hall : ∀ u : R, Q.sq (S.X ℓ n (t + j) (x + pw S.β t * u)) ≤ Q.sq (S.X ℓ n t x) := by
      intro u
      by_cases h : Q.sq (S.X ℓ n (t + j) (x + pw S.β t * u)) ≤ Q.sq (S.X ℓ n t x)
      · exact h
      · exact absurd ⟨u, by omega⟩ hex
    have hsum : isum (fun u => Q.B (S.X ℓ n t x)
        (S.disp ℓ j ρ δ (iter S.T t x + S.mprod t x * u))) (S.res reps j) = 0 := by
      rw [S.isum_affine reps hcov hnd j (S.mprod t x) (iter S.T t x) (S.mprod_coprime t x)
        (fun u => Q.B (S.X ℓ n t x) (S.disp ℓ j ρ δ u))
        (fun a b h => by rw [S.disp_cong ℓ j ρ δ a b h])]
      exact S.disp_sum_zero ℓ Q reps hcov hnd j ρ δ hinv _
    -- each term 2B + s(inc) is at most 0
    have hterm : ∀ u : R, 2 * Q.B (S.X ℓ n t x)
          (S.disp ℓ j ρ δ (iter S.T t x + S.mprod t x * u))
        + Q.sq (S.disp ℓ j ρ δ (iter S.T t x + S.mprod t x * u)) ≤ 0 := by
      intro u
      have h1 := hall u
      have e : S.X ℓ n (t + j) (x + pw S.β t * u)
          = S.X ℓ n t x + S.disp ℓ j ρ δ (iter S.T t x + S.mprod t x * u) := by
        rw [← hstep u]; grind
      rw [e, Q.sq_add] at h1
      omega
    have h2 := isum_le _ (fun _ => 0) (S.res reps j) (fun u _ => hterm u)
    rw [isum_add, isum_mul, hsum, isum_const] at h2
    -- the representative of u0 has a positive term
    obtain ⟨y, hy, hyu⟩ := S.res_cover reps hcov j u0
    have h3 := isum_mem_le
      (fun u => Q.sq (S.disp ℓ j ρ δ (iter S.T t x + S.mprod t x * u)))
      (fun _ => Q.nonneg _) (S.res reps j) y hy
    have h4 : Q.sq (S.disp ℓ j ρ δ (iter S.T t x + S.mprod t x * y)) ≠ 0 := by
      have e : S.disp ℓ j ρ δ (iter S.T t x + S.mprod t x * y)
          = S.disp ℓ j ρ δ (iter S.T t x + S.mprod t x * u0) := by
        obtain ⟨w, hw⟩ := hyu
        exact S.disp_cong ℓ j ρ δ _ _ ⟨S.mprod t x * w, by rw [hw]; grind⟩
      rw [e, ← hstep u0]
      exact hu0
    have h5 : 0 ≤ Q.sq (S.disp ℓ j ρ δ (iter S.T t x + S.mprod t x * y)) := Q.nonneg _
    omega

/-- Below the root some class has `X ≠ 0`: at the depth `v` where `β^v` exactly divides `n`
the two digits differ by a class `h ≠ 0`, and hypothesis (H2) applies. -/
theorem root_live
    (H2 : ∀ h : R, (¬ ∃ s : R, h = S.β * s) →
      ∃ x : R, Q.sq (ℓ (S.cl (x + h)) - ℓ (S.cl x)) ≠ 0)
    (n n' : R) (v : Nat) (hn : n = pw S.β v * n') (hn' : ¬ ∃ s : R, n' = S.β * s) :
    ∃ z : R, Q.sq (S.X ℓ n (v+1) z) ≠ 0 := by
  have hP := S.mprod_coprime v (0:R)
  obtain ⟨x, hx⟩ := H2 (S.mprod v 0 * n') (by
    intro ⟨s, hs⟩
    exact hn' (S.dvd_of_coprime _ n' s hP hs))
  obtain ⟨p, q, hpq⟩ := hP
  refine ⟨pw S.β v * (p * (x - iter S.T v 0)), ?_⟩
  have e0 : pw S.β v * (p * (x - iter S.T v 0))
      = 0 + pw S.β v * (p * (x - iter S.T v 0)) := by grind
  have e1 : iter S.T v (pw S.β v * (p * (x - iter S.T v 0)))
      = x + S.β * (-(q * (x - iter S.T v 0))) := by
    rw [e0, S.iter_local]
    have e : S.mprod v 0 * (p * (x - iter S.T v 0))
        = (p * S.mprod v 0 + q * S.β) * (x - iter S.T v 0)
          - S.β * (q * (x - iter S.T v 0)) := by grind
    rw [e, hpq]
    grind
  have e2 : iter S.T v (pw S.β v * (p * (x - iter S.T v 0)) + n)
      = (x + S.mprod v 0 * n') + S.β * (-(q * (x - iter S.T v 0))) := by
    have e : pw S.β v * (p * (x - iter S.T v 0)) + n
        = pw S.β v * (p * (x - iter S.T v 0)) + pw S.β v * n' := by rw [hn]
    rw [e, S.iter_local, e1]
    have e' : S.mprod v (pw S.β v * (p * (x - iter S.T v 0))) = S.mprod v 0 := by
      symm
      apply S.mprod_congr
      rw [S.digits_iff]
      exact ⟨_, e0⟩
    rw [e']
    grind
  have e3 : S.lab ℓ v (pw S.β v * (p * (x - iter S.T v 0)) + n)
      = S.lab ℓ v (pw S.β v * (p * (x - iter S.T v 0))) := by
    symm
    apply S.lab_cong
    exact ⟨n', by rw [hn]⟩
  have one : ∀ z : R, S.lab ℓ 1 z = ℓ (S.cl z) := by
    intro z
    show ℓ (S.cl z) + 0 = ℓ (S.cl z)
    grind
  unfold X
  rw [S.lab_add, S.lab_add, one, one, e1, e2, e3, S.cl_add, S.cl_add]
  have e4 : ∀ a b c : V, a + b - (a + c) = b - c := by intro a b c; grind
  rw [e4]
  exact hx

/-- Walking away from zero: for every `N` there is a class with `s(X) ≥ N`, or a class with
`s(X) ≥ 1` below which `X` never changes. -/
theorem escape (reps : List R)
    (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w'))
    (H2 : ∀ h : R, (¬ ∃ s : R, h = S.β * s) →
      ∃ x : R, Q.sq (ℓ (S.cl (x + h)) - ℓ (S.cl x)) ≠ 0)
    (n n' : R) (v : Nat) (hn : n = pw S.β v * n') (hn' : ¬ ∃ s : R, n' = S.β * s) :
    ∀ N : Nat, ∃ (t : Nat) (x : R), 1 ≤ Q.sq (S.X ℓ n t x) ∧
      ((N:Int) ≤ Q.sq (S.X ℓ n t x) ∨
        ∀ (j : Nat) (u : R), Q.sq (S.X ℓ n (t + j) (x + pw S.β t * u) - S.X ℓ n t x) = 0) := by
  intro N
  induction N with
  | zero =>
    obtain ⟨z, hz⟩ := S.root_live ℓ Q H2 n n' v hn hn'
    have h0 : 0 ≤ Q.sq (S.X ℓ n (v+1) z) := Q.nonneg _
    exact ⟨v+1, z, by omega, Or.inl (by omega)⟩
  | succ N ih =>
    obtain ⟨t, x, h1, h2⟩ := ih
    by_cases hd : ∀ (j : Nat) (u : R),
        Q.sq (S.X ℓ n (t + j) (x + pw S.β t * u) - S.X ℓ n t x) = 0
    · exact ⟨t, x, h1, Or.inr hd⟩
    · rcases h2 with h2 | h2
      · obtain ⟨j, hj⟩ := Classical.not_forall.mp hd
        obtain ⟨u0, hu0⟩ := Classical.not_forall.mp hj
        obtain ⟨u, hu⟩ := S.climb ℓ Q reps hcov hnd n t j x ⟨u0, hu0⟩
        exact ⟨t + j, x + pw S.β t * u, by omega, Or.inl (by omega)⟩
      · exact absurd h2 hd

theorem isRatio_cong (k : Nat) (ρ ρ' : R) (h : S.cong k ρ ρ') (hρ : S.isRatio k ρ) :
    S.isRatio k ρ' := by
  obtain ⟨l, l', hl, w, hw⟩ := hρ
  obtain ⟨w', hw'⟩ := h
  exact ⟨l, l', hl, w + w' * S.prodM l, by rw [hw']; grind⟩

theorem disp_cong2 (k : Nat) (ρ ρ' δ δ' u : R) (h : S.cong k ρ ρ') (h' : S.cong k δ δ') :
    S.disp ℓ k ρ δ u = S.disp ℓ k ρ' δ' u := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  unfold disp
  rw [S.lab_cong ℓ k (ρ * u + δ) (ρ' * u + δ') ⟨w * u + w', by rw [hw, hw']; grind⟩]

/-- The criterion of Theorem 4.1 in the state `(ρ, δ)`, for blocks of `k` steps, with the
margin `1/E`: for every `z` in `V`
`(2 + 1/E) Σ_u B(z, D_u)² ≤ s(z) Σ_u s(D_u)`,
where `D_u` is the displacement of `X` over `k` steps and `u` runs over the `q^k` classes
modulo `β^k`. In matrix form, with `Σ = q^(-k) Σ_u D_u D_uᵀ`, this is
`(2 + 1/E) λ_max(Q^½ Σ Q^½) ≤ tr(QΣ)`. -/
def critAt (reps : List R) (k : Nat) (ρ δ : R) (E : Nat) : Prop :=
  ∀ z : V, (2*(E:Int)+1)
      * isum (fun u => Q.B z (S.disp ℓ k ρ δ u) * Q.B z (S.disp ℓ k ρ δ u)) (S.res reps k)
    ≤ E * (Q.sq z * isum (fun u => Q.sq (S.disp ℓ k ρ δ u)) (S.res reps k))

theorem critAt_mono (reps : List R) (k : Nat) (ρ δ : R) (E E' : Nat) (h : E ≤ E')
    (hc : S.critAt ℓ Q reps k ρ δ E) : S.critAt ℓ Q reps k ρ δ E' := by
  intro z
  have h1 := hc z
  obtain ⟨a, ha⟩ : ∃ a, a = isum (fun u => Q.B z (S.disp ℓ k ρ δ u) * Q.B z (S.disp ℓ k ρ δ u))
    (S.res reps k) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Q.sq z * isum (fun u => Q.sq (S.disp ℓ k ρ δ u)) (S.res reps k) :=
    ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    have := isum_le (fun _ : R => (0:Int))
      (fun u => Q.B z (S.disp ℓ k ρ δ u) * Q.B z (S.disp ℓ k ρ δ u)) (S.res reps k)
      (fun _ _ => sq_nn _)
    rw [isum_const] at this
    omega
  have hy0 : 0 ≤ y := by
    rw [hy]
    apply Int.mul_nonneg (Q.nonneg z)
    have := isum_le (fun _ : R => (0:Int)) (fun u => Q.sq (S.disp ℓ k ρ δ u)) (S.res reps k)
      (fun _ _ => Q.nonneg _)
    rw [isum_const] at this
    omega
  rw [← ha, ← hy] at h1 ⊢
  by_cases hE : E = 0
  · have : a = 0 := by rw [hE] at h1; simp at h1; omega
    rw [this]
    have := Int.mul_nonneg (show (0:Int) ≤ E' by omega) hy0
    omega
  · have e1 : (2*(E:Int)+1) * a = 2 * (E * a) + a := by grind
    have e2 : (2*(E':Int)+1) * a = 2 * (E' * a) + a := by grind
    -- y - 2a ≥ 0
    have p : 0 ≤ y - 2 * a := by
      by_cases hp : 0 ≤ y - 2 * a
      · exact hp
      · exfalso
        have q1 := Int.mul_le_mul_of_nonneg_left (show y - 2*a ≤ -1 by omega)
          (show (0:Int) ≤ E by omega)
        have e3 : (E:Int) * (y - 2*a) = E * y - 2 * (E * a) := by grind
        omega
    have q2 := Int.mul_le_mul_of_nonneg_right (show (E:Int) ≤ E' by omega) p
    have e3 : (E:Int) * (y - 2*a) = E * y - 2 * (E * a) := by grind
    have e4 : (E':Int) * (y - 2*a) = E' * y - 2 * (E' * a) := by grind
    omega

theorem exists_uniform {W : Type} (P : W → Nat → Prop)
    (mono : ∀ w E E', E ≤ E' → P w E → P w E') : ∀ ws : List W, (∀ w ∈ ws, ∃ E, P w E) →
    ∃ E, ∀ w ∈ ws, P w E := by
  intro ws
  induction ws with
  | nil => intro _; exact ⟨0, fun w hw => by cases hw⟩
  | cons a ws ih =>
    intro h
    obtain ⟨E1, h1⟩ := h a (by simp)
    obtain ⟨E2, h2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨E1 + E2, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with e | e
    · rw [e]; exact mono _ _ _ (by omega) h1
    · exact mono _ _ _ (by omega) (h2 w e)

/-- There are finitely many states modulo `β^k`, so one margin `1/E` serves all of them. -/
theorem crit_uniform (reps : List R) (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z) (k : Nat)
    (crit : ∀ ρ δ : R, S.isRatio k ρ → ∃ E : Nat, S.critAt ℓ Q reps k ρ δ E) :
    ∃ E : Nat, ∀ ρ δ : R, S.isRatio k ρ → S.critAt ℓ Q reps k ρ δ E := by
  obtain ⟨E, hE⟩ := exists_uniform
    (fun (p : R × R) E => S.isRatio k p.1 → S.critAt ℓ Q reps k p.1 p.2 E)
    (fun p E E' h hp hr => S.critAt_mono ℓ Q reps k _ _ E E' h (hp hr))
    ((S.res reps k).flatMap (fun a => (S.res reps k).map (fun b => (a, b))))
    (by
      intro p _
      by_cases hr : S.isRatio k p.1
      · obtain ⟨E, h⟩ := crit p.1 p.2 hr
        exact ⟨E, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hr⟩)
  refine ⟨E, ?_⟩
  intro ρ δ hρ
  obtain ⟨a, ha, hac⟩ := S.res_cover reps hcov k ρ
  obtain ⟨b, hb, hbc⟩ := S.res_cover reps hcov k δ
  have h := hE (a, b) (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)
    (S.isRatio_cong k ρ a (S.cong_symm k _ _ hac) hρ)
  intro z
  have h' := h z
  simp only [S.disp_cong2 ℓ k a ρ b δ _ hac hbc] at h'
  exact h'

/-- **Theorem 4.1, in the form for residue classes.** Let `S` be a rule on a commutative ring
with multipliers coprime to `β` and finitely many classes (`reps` has one point in each). Let
`ℓ` give each class a label in `V` (for instance `ℤ^d`), such that equal products of equally
many multipliers have sums of labels at distance zero, and let `Q` be an integer quadratic
form on `V`, nonnegative and possibly degenerate. Suppose that

* (H2) for every `h` not divisible by `β` some `x` has `ℓ[x+h] ≠ ℓ[x]` in the metric `Q`;
* the criterion holds for blocks of `k ≥ 1` steps in every state `(ρ, δ)` with `ρ` in the
  image of the ratio group modulo `β^k`.

Then for every `n = β^v n'` with `β ∤ n'` there is a constant `D` such that at every time
`t` at least `q^t / D` of the `q^t` classes `z` modulo `β^t` have a pair `(z, z+n)` that is
not in the state `(1, 0)`. In the notation of the paper, `f_t(n) ≤ 1 - 1/D` for all `t`, so
`f_∞(n) < 1`.

The theorem of the paper is the case where the labels are `ℓ(c) - ℓ(c') = L(M_c/M_c')` in
`ℤ^d` and `Q` is positive definite. Two steps of that specialisation are by hand: a real
matrix `Q` that satisfies the strict inequalities can be replaced by an integer one, and two
classes have the same label exactly when `M_c/M_c'` is a root of unity. -/
theorem rank_three [DecidableEq R] (reps : List R)
    (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w'))
    (hℓ : ∀ l l' : List C, l.length = l'.length → S.prodM l = S.prodM l' →
      Q.sq (sumL ℓ l - sumL ℓ l') = 0)
    (H2 : ∀ h : R, (¬ ∃ s : R, h = S.β * s) →
      ∃ x : R, Q.sq (ℓ (S.cl (x + h)) - ℓ (S.cl x)) ≠ 0)
    (k : Nat) (hk : 1 ≤ k)
    (crit : ∀ ρ δ : R, S.isRatio k ρ → ∃ E : Nat, S.critAt ℓ Q reps k ρ δ E)
    (n n' : R) (v : Nat) (hn : n = pw S.β v * n') (hn' : ¬ ∃ s : R, n' = S.β * s) :
    ∃ D : Nat, 1 ≤ D ∧ ∀ t : Nat,
      reps.length ^ t ≤ D * (S.res reps t).countP (S.unmerged n t) := by
  obtain ⟨E, hE⟩ := S.crit_uniform ℓ Q reps hcov k crit
  obtain ⟨b, hb⟩ := S.disp_bounded ℓ Q reps hcov k
  have hq : 1 ≤ reps.length := by
    obtain ⟨w, hw, _⟩ := hcov 0
    exact List.length_pos_of_mem hw
  obtain ⟨S0, hS0⟩ : ∃ S0 : Nat, S0 = (20*(2*E+1)) * (20*(2*E+1)) * b + 1 := ⟨_, rfl⟩
  have hS0' : (20*(2*(E:Int)+1)) * (20*(2*(E:Int)+1)) * b ≤ S0 := by
    rw [hS0]; push_cast; omega
  -- a node below which a fixed share is unmerged for ever
  obtain ⟨t0, x0, D0, hD0⟩ : ∃ (t0 : Nat) (x0 : R) (D0 : Nat), ∀ m : Nat,
      reps.length ^ m ≤ D0 * S.unm reps n m t0 x0 := by
    obtain ⟨t, x, h1, h2⟩ := S.escape ℓ Q reps hcov hnd H2 n n' v hn hn' (S0 + 1)
    rcases h2 with h2 | h2
    · refine ⟨t, x, (2*S0+1)*(4*(2*E+1)) + 2, ?_⟩
      intro m
      have h := S.far_unmerged ℓ Q reps hcov hnd hℓ k hk E b S0
        (fun ρ δ u => hb _ _) hE (by omega) hS0' n t x (by omega) m
      rw [Nat.mul_comm (S.unm reps n m t x)] at h
      omega
    · refine ⟨t, x, 1, ?_⟩
      intro m
      have h0 : S.mer reps n m t x = 0 := by
        unfold mer
        rw [List.countP_eq_zero]
        intro z hz hu
        obtain ⟨s, hs⟩ := S.desc_congr reps m t x z hz
        have hm : S.mprod (t+m) (z + n) = S.mprod (t+m) z := by
          by_cases hm : S.mprod (t+m) (z + n) = S.mprod (t+m) z
              ∧ iter S.T (t+m) (z + n) = iter S.T (t+m) z
          · exact hm.1
          · rw [(S.unmerged_iff n (t+m) z).mpr hm] at hu
            exact absurd hu (by decide)
        have h3 := S.X_merged ℓ Q hℓ n (t+m) z hm
        have h4 := h2 m s
        rw [← hs] at h4
        have h5 := Q.sq_add_null (S.X ℓ n t x) _ h4
        have e : S.X ℓ n t x + (S.X ℓ n (t+m) z - S.X ℓ n t x) = S.X ℓ n (t+m) z := by grind
        rw [e, h3] at h5
        omega
      have h1 := S.unm_add_mer reps n m t x
      omega
  -- the node stands for a class modulo β^t0
  obtain ⟨y0, hy0, w0, hw0⟩ := S.res_cover reps hcov t0 x0
  have hnode : ∀ m : Nat, S.unm reps n m t0 y0 = S.unm reps n m t0 x0 := by
    intro m
    unfold unm
    have p1 : ∀ x : R, ((S.desc reps m t0 x).countP (S.unmerged n (t0+m)) : Int)
        = isum (fun u => (b2n (S.unmerged n (t0+m) (x + pw S.β t0 * u)) : Int))
            (S.res reps m) := by
      intro x
      rw [S.desc_block]
      generalize S.res reps m = l
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons, countP_cons']
        show ((_ + _ : Nat) : Int) = _ + isum _ l
        rw [← ih]
        push_cast
        omega
    have p2 := S.isum_affine reps hcov hnd m 1 w0 ⟨1, 0, by grind⟩
      (fun u => (b2n (S.unmerged n (t0+m) (y0 + pw S.β t0 * u)) : Int))
      (by
        intro a b ⟨w, hw⟩
        have e : y0 + pw S.β t0 * b = (y0 + pw S.β t0 * a) + pw S.β (t0+m) * w := by
          rw [hw, pw_add]; grind
        rw [e, S.unmerged_congr])
    have p3 : ((S.desc reps m t0 y0).countP (S.unmerged n (t0+m)) : Int)
        = ((S.desc reps m t0 x0).countP (S.unmerged n (t0+m)) : Int) := by
      rw [p1, p1, ← p2]
      apply isum_congr
      intro u _
      have e : y0 + pw S.β t0 * (w0 + 1 * u) = x0 + pw S.β t0 * u := by rw [hw0]; grind
      rw [e]
    omega
  refine ⟨D0 * reps.length ^ t0 + 1, by omega, ?_⟩
  -- from the node to the root
  have root : ∀ m : Nat, S.unm reps n m t0 y0 ≤ S.unm reps n (t0 + m) 0 0 := by
    intro m
    rw [S.unm_split, Nat.zero_add]
    exact sum_mem_le (fun y => S.unm reps n m t0 y) _ y0 hy0
  have hres : ∀ t : Nat, S.unm reps n t 0 0 = (S.res reps t).countP (S.unmerged n t) := by
    intro t; unfold unm res; rw [Nat.zero_add]
  have key : ∀ m : Nat, reps.length ^ m ≤ D0 * S.unm reps n (t0 + m) 0 0 := by
    intro m
    have h1 := hD0 m
    rw [← hnode m] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (root m))
  intro t
  rw [← hres t]
  -- compare time t with time t0 + t
  have h1 := key t
  have h2 := S.unm_mono reps n t t0 0 0
  rw [Nat.add_comm t t0] at h2
  calc reps.length ^ t ≤ D0 * S.unm reps n (t0 + t) 0 0 := h1
    _ ≤ D0 * (S.unm reps n t 0 0 * reps.length ^ t0) := Nat.mul_le_mul_left _ h2
    _ = (D0 * reps.length ^ t0) * S.unm reps n t 0 0 := by grind
    _ ≤ (D0 * reps.length ^ t0 + 1) * S.unm reps n t 0 0 :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)

end Rule

/-! ### H.7 Independent multipliers: the criterion holds by itself -/

/-- Integer vectors with one coordinate for each element of `C`. -/
def Vec (C : Type) : Type := C → Int

instance {C : Type} : Lean.Grind.IntModule (Vec C) where
  zero := fun _ => 0
  add x y := fun c => x c + y c
  neg x := fun c => -(x c)
  sub x y := fun c => x c - y c
  nsmul := ⟨fun n x => fun c => (n : Int) * x c⟩
  zsmul := ⟨fun n x => fun c => n * x c⟩
  add_zero a := by funext c; exact Int.add_zero (a c)
  add_comm a b := by funext c; exact Int.add_comm (a c) (b c)
  add_assoc a b d := by funext c; exact Int.add_assoc (a c) (b c) (d c)
  neg_add_cancel a := by funext c; exact Int.add_left_neg (a c)
  sub_eq_add_neg a b := by funext c; exact Int.sub_eq_add_neg
  zero_zsmul a := by funext c; exact Int.zero_mul (a c)
  one_zsmul a := by funext c; exact Int.one_mul (a c)
  add_zsmul n m a := by funext c; exact Int.add_mul n m (a c)
  zsmul_natCast_eq_nsmul n a := rfl

theorem Vec.add_at {C : Type} (x y : Vec C) (c : C) : (x + y) c = x c + y c := rfl
theorem Vec.sub_at {C : Type} (x y : Vec C) (c : C) : (x - y) c = x c - y c := rfl

/-- The basis vector of `c`. -/
def Vec.e {C : Type} [DecidableEq C] (c : C) : Vec C := fun c' => if c' = c then 1 else 0

theorem isum_pick0 {W C : Type} [DecidableEq C] (f : W → C) (g : C → Int) (c : C) :
    ∀ ws : List W, (∀ w ∈ ws, f w ≠ c) →
      isum (fun w => g (f w) * Vec.e c (f w)) ws = 0 := by
  intro ws h
  rw [isum_congr _ (fun _ => (0:Int)) ws (fun w hw => by
    show g (f w) * (if f w = c then 1 else 0) = 0
    rw [if_neg (h w hw), Int.mul_zero]), isum_const, Int.mul_zero]

theorem isum_pick {W C : Type} [DecidableEq C] (f : W → C) (g : C → Int) (c : C) :
    ∀ ws : List W, ws.Pairwise (fun w w' => f w ≠ f w') → (∃ w ∈ ws, f w = c) →
      isum (fun w => g (f w) * Vec.e c (f w)) ws = g c := by
  intro ws
  induction ws with
  | nil => intro _ h; obtain ⟨w, hw, _⟩ := h; cases hw
  | cons w ws ih =>
    intro hp h
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
    show g (f w) * (if f w = c then 1 else 0) + isum (fun w => g (f w) * Vec.e c (f w)) ws = g c
    by_cases hc : f w = c
    · rw [if_pos hc, isum_pick0 f g c ws (fun w' hw' => by rw [← hc]; exact (hp1 w' hw').symm), hc]
      omega
    · rw [if_neg hc, ih hp2 (by
        obtain ⟨w', hw', e⟩ := h
        rcases List.mem_cons.mp hw' with rfl | h1
        · exact absurd e hc
        · exact ⟨w', h1, e⟩)]
      omega

theorem countP_le_one {W : Type} (p : W → Bool) : ∀ l : List W,
    l.Pairwise (fun a b => ¬ (p a = true ∧ p b = true)) → l.countP p ≤ 1 := by
  intro l
  induction l with
  | nil => intro _; exact Nat.zero_le _
  | cons a l ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rw [List.countP_cons]
    by_cases ha : p a = true
    · rw [if_pos ha, List.countP_eq_zero.mpr (fun b hb hpb => h1 b hb ⟨ha, hpb⟩)]
      exact Nat.le_refl _
    · rw [if_neg ha]; exact ih h2

namespace Rule
variable {R C : Type} [Lean.Grind.CommRing R] (S : Rule R C)

theorem res_one (reps : List R) : S.res reps 1 = reps := by
  show reps.flatMap (fun w => [0 + pw S.β 0 * w]) = reps
  have e : (fun w => [0 + pw S.β 0 * w]) = (fun w : R => [w]) := by
    funext w; rw [pw_zero]; congr 1; grind
  rw [e]
  exact List.flatMap_singleton' reps

theorem prodM_coprime : ∀ l : List C, ∃ u v : R, u * S.prodM l + v * S.β = 1 := by
  intro l
  induction l with
  | nil => exact ⟨1, 0, by show (1:R) * 1 + 0 * S.β = 1; grind⟩
  | cons c l ih => exact S.coprime_mul _ _ (S.coprime c) ih

theorem isRatio_coprime (ρ : R) (h : S.isRatio 1 ρ) : ∃ u v : R, u * ρ + v * S.β = 1 := by
  obtain ⟨l, l', _, w, hw⟩ := h
  have e : pw S.β 1 = S.β := by rw [pw_succ, pw_zero]; grind
  rw [e] at hw
  obtain ⟨u, v, huv⟩ := S.prodM_coprime l
  obtain ⟨u', v', huv'⟩ := S.prodM_coprime l'
  refine ⟨u' * S.prodM l, v' - u' * w, ?_⟩
  have h1 : ρ * S.prodM l = S.prodM l' + S.β * w := hw
  have h2 : u' * S.prodM l * ρ = u' * (ρ * S.prodM l) := by grind
  rw [h2, h1]
  grind

theorem disp_one {V : Type} [Lean.Grind.IntModule V] (ℓ : C → V) (ρ δ u : R) :
    S.disp ℓ 1 ρ δ u = ℓ (S.cl (ρ * u + δ)) - ℓ (S.cl u) := by
  show (ℓ (S.cl (ρ * u + δ)) + 0) - (ℓ (S.cl u) + 0) = _
  grind

variable [DecidableEq C]

/-- The dot product over the classes. -/
def dot (reps : List R) : Form (Vec C) where
  B x y := isum (fun w => x (S.cl w) * y (S.cl w)) reps
  symm x y := isum_congr _ _ reps (fun w _ => Int.mul_comm _ _)
  add_left x y z := by
    rw [← isum_add]
    exact isum_congr _ _ reps (fun w _ => Int.add_mul _ _ _)
  nonneg x := by
    have h := isum_le (fun _ : R => (0:Int)) (fun w => x (S.cl w) * x (S.cl w)) reps
      (fun w _ => sq_nn _)
    rw [isum_const, Int.mul_zero] at h
    exact h

theorem dot_e (reps : List R) (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (x : Vec C) (z : R) :
    (S.dot reps).B x (Vec.e (S.cl z)) = x (S.cl z) :=
  isum_pick S.cl x (S.cl z) reps hnd (hcov z)

theorem dot_diff (reps : List R) (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (x : Vec C) (z z' : R) :
    (S.dot reps).B x (Vec.e (S.cl z) - Vec.e (S.cl z')) = x (S.cl z) - x (S.cl z') := by
  rw [Form.sub_right, S.dot_e reps hcov hnd, S.dot_e reps hcov hnd]

/-- The squared distance between two different basis vectors is `2`. -/
theorem dot_sq (reps : List R) (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (z z' : R) :
    (S.dot reps).sq (Vec.e (S.cl z) - Vec.e (S.cl z'))
      = 2 * (if S.cl z ≠ S.cl z' then 1 else 0) := by
  show (S.dot reps).B _ _ = _
  rw [S.dot_diff reps hcov hnd, Vec.sub_at, Vec.sub_at]
  unfold Vec.e
  by_cases h : S.cl z = S.cl z'
  · simp [h]
  · have h' : ¬ S.cl z' = S.cl z := fun e => h e.symm
    simp [h, h']

theorem sumL_e (c : C) : ∀ l : List C, sumL (Vec.e (C := C)) l c = (l.count c : Int) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    show Vec.e a c + sumL (Vec.e (C := C)) l c = _
    rw [ih, List.count_cons]
    unfold Vec.e
    by_cases h : c = a
    · subst h; simp; omega
    · have h' : ¬ a = c := fun e => h e.symm
      simp [h, h']

theorem isum_ite_countP {W : Type} (p : W → Prop) [DecidablePred p] : ∀ ws : List W,
    isum (fun w => 2 * (if p w then (1:Int) else 0)) ws
      = 2 * (ws.countP (fun w => decide (p w)) : Int) := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    show 2 * (if p w then (1:Int) else 0) + isum _ ws = _
    rw [ih, List.countP_cons]
    by_cases h : p w
    · simp [h]; omega
    · simp [h]

/-- **Independent multipliers.** Suppose that the multipliers are multiplicatively
independent in the sense that the product of a list of multipliers of given length
determines how often each class occurs in it, and that every affine map `r ↦ ρ r + δ`
modulo `β`, with `ρ` in the image of the ratio group, fixes every class or moves at least
five. Then the criterion holds with `k = 1` in the standard metric, and for every
`n = β^v n'` with `β ∤ n'`, at every time at least a fixed positive share of the classes has a
pair `(z, z+n)` that is not in the state `(1, 0)`. -/
theorem independent_never [DecidableEq R] (reps : List R)
    (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w'))
    (hind : ∀ l l' : List C, l.length = l'.length → S.prodM l = S.prodM l' →
      ∀ c, l.count c = l'.count c)
    (hmove : ∀ ρ δ : R, S.isRatio 1 ρ → (∀ r : R, S.cl (ρ * r + δ) = S.cl r) ∨
      5 ≤ reps.countP (fun r => decide (S.cl (ρ * r + δ) ≠ S.cl r)))
    (n n' : R) (v : Nat) (hn : n = pw S.β v * n') (hn' : ¬ ∃ s : R, n' = S.β * s) :
    ∃ D : Nat, 1 ≤ D ∧ ∀ t : Nat,
      reps.length ^ t ≤ D * (S.res reps t).countP (S.unmerged n t) := by
  refine S.rank_three (Vec.e (C := C)) (S.dot reps) reps hcov hnd ?_ ?_ 1 (Nat.le_refl 1) ?_
    n n' v hn hn'
  · intro l l' h1 h2
    have e : sumL (Vec.e (C := C)) l = sumL (Vec.e (C := C)) l' := by
      funext c
      rw [sumL_e, sumL_e, hind l l' h1 h2 c]
    rw [e, show sumL (Vec.e (C := C)) l' - sumL (Vec.e (C := C)) l' = 0 by grind]
    exact Form.sq_zero _
  · intro h hh
    refine ⟨0, ?_⟩
    rw [S.dot_sq reps hcov hnd]
    have hc : S.cl (0 + h) ≠ S.cl 0 := by
      intro e
      obtain ⟨w, hw⟩ := S.cl_eq 0 (0 + h) e.symm
      exact hh ⟨w, by grind⟩
    rw [if_pos hc]
    decide
  · intro ρ δ hρ
    refine ⟨2, ?_⟩
    intro z
    rw [S.res_one]
    have hρ' := S.isRatio_coprime ρ hρ
    -- the sum of the squared lengths
    have e2 : isum (fun u => (S.dot reps).sq (S.disp (Vec.e (C := C)) 1 ρ δ u)) reps
        = 2 * (reps.countP (fun r => decide (S.cl (ρ * r + δ) ≠ S.cl r)) : Int) := by
      rw [← isum_ite_countP (fun r => S.cl (ρ * r + δ) ≠ S.cl r)]
      exact isum_congr _ _ reps (fun u _ => by rw [S.disp_one, S.dot_sq reps hcov hnd])
    have e1 : isum (fun u => (S.dot reps).B z (S.disp (Vec.e (C := C)) 1 ρ δ u)
          * (S.dot reps).B z (S.disp (Vec.e (C := C)) 1 ρ δ u)) reps
        = isum (fun u => (z (S.cl (ρ * u + δ)) - z (S.cl u))
          * (z (S.cl (ρ * u + δ)) - z (S.cl u))) reps :=
      isum_congr _ _ reps (fun u _ => by rw [S.disp_one, S.dot_diff reps hcov hnd])
    rw [e1, e2]
    have hs : 0 ≤ (S.dot reps).sq z := (S.dot reps).nonneg z
    rcases hmove ρ δ hρ with h | h
    · rw [isum_congr _ (fun _ => (0:Int)) reps (fun u _ => by rw [h u]; grind), isum_const,
        Int.mul_zero, Int.mul_zero]
      exact Int.mul_nonneg (by decide) (Int.mul_nonneg hs (by omega))
    · have a := S.isum_affine reps hcov hnd 1 ρ δ hρ' (fun u => z (S.cl u) * z (S.cl u))
        (fun x y hxy => by
          obtain ⟨w, hw⟩ := hxy
          have : S.cl y = S.cl x := by
            rw [hw, pw_succ, pw_zero, show S.β * 1 * w = S.β * w by grind, S.cl_add]
          rw [this])
      rw [S.res_one] at a
      have b : isum (fun u => z (S.cl u) * z (S.cl u)) reps = (S.dot reps).sq z := rfl
      have le : isum (fun u => (z (S.cl (ρ * u + δ)) - z (S.cl u))
            * (z (S.cl (ρ * u + δ)) - z (S.cl u))) reps
          ≤ isum (fun u => 2 * (z (S.cl (δ + ρ * u)) * z (S.cl (δ + ρ * u)))
            + 2 * (z (S.cl u) * z (S.cl u))) reps := by
        apply isum_le
        intro u _
        rw [show δ + ρ * u = ρ * u + δ by grind]
        have h0 := sq_nn (z (S.cl (ρ * u + δ)) + z (S.cl u))
        grind
      rw [isum_add, isum_mul, isum_mul, a, b] at le
      have h5 : (5:Int) ≤ (reps.countP (fun r => decide (S.cl (ρ * r + δ) ≠ S.cl r)) : Int) := by
        exact_mod_cast h
      have h6 := Int.mul_le_mul_of_nonneg_left h5 hs
      grind

/-- Independent multipliers, all in the same class modulo `β`, and at least five classes. -/
theorem independent_shift [DecidableEq R] (reps : List R)
    (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (hq : 5 ≤ reps.length)
    (hind : ∀ l l' : List C, l.length = l'.length → S.prodM l = S.prodM l' →
      ∀ c, l.count c = l'.count c)
    (hsame : ∀ c c' : C, ∃ w : R, S.M c' = S.M c + S.β * w)
    (n n' : R) (v : Nat) (hn : n = pw S.β v * n') (hn' : ¬ ∃ s : R, n' = S.β * s) :
    ∃ D : Nat, 1 ≤ D ∧ ∀ t : Nat,
      reps.length ^ t ≤ D * (S.res reps t).countP (S.unmerged n t) := by
  refine S.independent_never reps hcov hnd hind ?_ n n' v hn hn'
  have hp : ∀ l l' : List C, l.length = l'.length → ∃ w : R, S.prodM l' = S.prodM l + S.β * w := by
    intro l
    induction l with
    | nil =>
      intro l' h
      cases l' with
      | nil => exact ⟨0, by grind⟩
      | cons _ _ => cases h
    | cons c l ih =>
      intro l' h
      cases l' with
      | nil => cases h
      | cons c' l' =>
        obtain ⟨w, hw⟩ := ih l' (Nat.succ.inj h)
        obtain ⟨w', hw'⟩ := hsame c c'
        refine ⟨S.M c * w + w' * S.prodM l + S.β * (w' * w), ?_⟩
        show S.M c' * S.prodM l' = S.M c * S.prodM l + _
        rw [hw, hw']
        grind
  intro ρ δ hρ
  obtain ⟨l, l', hl, w, hw⟩ := hρ
  obtain ⟨w', hw'⟩ := hp l l' hl
  obtain ⟨u, v', huv⟩ := S.prodM_coprime l
  have e1 : pw S.β 1 = S.β := by rw [pw_succ, pw_zero]; grind
  rw [e1] at hw
  -- `ρ` is congruent to `1`
  have hρ : ∃ s : R, ρ = 1 + S.β * s := by
    refine ⟨u * (w' + w) + v' * (ρ - 1), ?_⟩
    have h1 : (ρ - 1) * S.prodM l = S.β * (w' + w) := by grind
    have h2 : ρ - 1 = u * ((ρ - 1) * S.prodM l) + v' * S.β * (ρ - 1) := by
      have h3 : ρ - 1 = (ρ - 1) * (u * S.prodM l + v' * S.β) := by rw [huv]; grind
      have h4 : (ρ - 1) * (u * S.prodM l + v' * S.β)
        = u * ((ρ - 1) * S.prodM l) + v' * S.β * (ρ - 1) := by grind
      exact h3.trans h4
    rw [h1] at h2
    grind
  obtain ⟨s, hs⟩ := hρ
  have hc : ∀ r : R, S.cl (ρ * r + δ) = S.cl (r + δ) := by
    intro r
    rw [hs, show (1 + S.β * s) * r + δ = (r + δ) + S.β * (s * r) by grind, S.cl_add]
  by_cases hδ : ∃ w : R, δ = S.β * w
  · left
    obtain ⟨w, hw⟩ := hδ
    intro r
    rw [hc, hw, S.cl_add]
  · right
    have hall : ∀ r ∈ reps, decide (S.cl (ρ * r + δ) ≠ S.cl r) = true := by
      intro r _
      rw [decide_eq_true_iff, hc]
      intro e
      obtain ⟨w, hw⟩ := S.cl_eq r (r + δ) e.symm
      exact hδ ⟨w, by grind⟩
    rw [List.countP_eq_length.mpr hall]
    exact hq

/-- Independent multipliers, when the residue ring is a field with at least six (hence
seven) elements: no condition on the classes of the multipliers. -/
theorem independent_field [DecidableEq R] (reps : List R)
    (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (hq : 6 ≤ reps.length)
    (hind : ∀ l l' : List C, l.length = l'.length → S.prodM l = S.prodM l' →
      ∀ c, l.count c = l'.count c)
    (hfield : ∀ x : R, (∃ w : R, x = S.β * w) ∨ ∃ u w : R, u * x + w * S.β = 1)
    (n n' : R) (v : Nat) (hn : n = pw S.β v * n') (hn' : ¬ ∃ s : R, n' = S.β * s) :
    ∃ D : Nat, 1 ≤ D ∧ ∀ t : Nat,
      reps.length ^ t ≤ D * (S.res reps t).countP (S.unmerged n t) := by
  refine S.independent_never reps hcov hnd hind ?_ n n' v hn hn'
  intro ρ δ _
  rcases hfield (ρ - 1) with ⟨s, hs⟩ | ⟨u, w, huw⟩
  · have hc : ∀ r : R, S.cl (ρ * r + δ) = S.cl (r + δ) := by
      intro r
      rw [show ρ * r + δ = (r + δ) + (ρ - 1) * r by grind, hs,
        show S.β * s * r = S.β * (s * r) by grind, S.cl_add]
    by_cases hδ : ∃ w : R, δ = S.β * w
    · left
      obtain ⟨w, hw⟩ := hδ
      intro r
      rw [hc, hw, S.cl_add]
    · right
      have hall : ∀ r ∈ reps, decide (S.cl (ρ * r + δ) ≠ S.cl r) = true := by
        intro r _
        rw [decide_eq_true_iff, hc]
        intro e
        obtain ⟨w, hw⟩ := S.cl_eq r (r + δ) e.symm
        exact hδ ⟨w, by grind⟩
      rw [List.countP_eq_length.mpr hall]
      omega
  · right
    have h1 : reps.countP (fun r => decide (S.cl (ρ * r + δ) = S.cl r)) ≤ 1 := by
      apply countP_le_one
      refine hnd.imp ?_
      intro a b hab ⟨ha, hb⟩
      rw [decide_eq_true_iff] at ha hb
      obtain ⟨wa, ha⟩ := S.cl_eq _ _ ha.symm
      obtain ⟨wb, hb⟩ := S.cl_eq _ _ hb.symm
      apply hab
      have e1 : (ρ - 1) * (a - b) = S.β * (wa - wb) := by grind
      have e2 : a - b = u * ((ρ - 1) * (a - b)) + w * S.β * (a - b) := by
        have e3 : a - b = (a - b) * (u * (ρ - 1) + w * S.β) := by rw [huw]; grind
        have e4 : (a - b) * (u * (ρ - 1) + w * S.β)
          = u * ((ρ - 1) * (a - b)) + w * S.β * (a - b) := by grind
        exact e3.trans e4
      rw [e1] at e2
      have e5 : a = b + S.β * (u * (wa - wb) + w * (a - b)) := by grind
      rw [e5, S.cl_add]
    have h2 := List.length_eq_countP_add_countP
      (fun r => decide (S.cl (ρ * r + δ) = S.cl r)) (l := reps)
    have h3 : reps.countP (fun r => decide (S.cl (ρ * r + δ) ≠ S.cl r))
        = reps.countP (fun r => decide (¬ (decide (S.cl (ρ * r + δ) = S.cl r)) = true)) := by
      congr 1
      funext r
      simp
    rw [h3]
    omega

end Rule

/-! ### H.8 Any complete system of residues -/

theorem countP_isum {W : Type} (p : W → Bool) : ∀ ws : List W,
    isum (fun w => if p w = true then (1:Int) else 0) ws = (ws.countP p : Int) := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    show (if p w = true then (1:Int) else 0) + isum _ ws = _
    rw [ih, List.countP_cons]
    by_cases h : p w = true
    · simp [h]; omega
    · simp [h]

namespace Rule
variable {R C : Type} [Lean.Grind.CommRing R] (S : Rule R C)

/-- `L` has exactly one point in each class modulo `β^t`. -/
def complete (t : Nat) (L : List R) : Prop :=
  L.Pairwise (fun a b => ¬ S.cong t a b) ∧ ∀ z : R, ∃ y ∈ L, S.cong t y z

/-- The number of unmerged classes is the same for every complete system of residues. -/
theorem count_complete [DecidableEq R] (reps : List R)
    (hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z)
    (hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w')) (n : R) (t : Nat) (L : List R)
    (hL : S.complete t L) :
    (S.res reps t).countP (S.unmerged n t) = L.countP (S.unmerged n t) := by
  have h := isum_transport (S.cong t) (S.cong_symm t) (S.cong_trans t)
    (fun w => if S.unmerged n t w = true then (1:Int) else 0)
    (fun a b ⟨w, hw⟩ => by rw [hw, S.unmerged_congr])
    (S.res reps t) L (S.res_distinct reps hnd t) hL.1
    (fun a _ => by
      obtain ⟨y, hy, h⟩ := hL.2 a
      exact ⟨y, hy, S.cong_symm t _ _ h⟩)
    (fun b _ => S.res_cover reps hcov t b)
  rw [countP_isum, countP_isum] at h
  exact_mod_cast h

end Rule

/-! ### H.9 Three by three integer matrices -/

/-- A symmetric matrix with diagonal `a, b, c` and off-diagonal entries `d` (1,2), `e` (1,3),
`f` (2,3). -/
structure Sym3 where
  (a b c d e f : Int)

namespace Sym3

/-- The quadratic form of the matrix. -/
def q (m : Sym3) (x y z : Int) : Int :=
  m.a*(x*x) + m.b*(y*y) + m.c*(z*z) + 2*(m.d*(x*y)) + 2*(m.e*(x*z)) + 2*(m.f*(y*z))

/-- The leading principal minors are positive. -/
def pos (m : Sym3) : Prop :=
  0 < m.a ∧ 0 < m.a*m.b - m.d*m.d ∧
  0 < m.a*(m.b*m.c - m.f*m.f) - m.d*(m.d*m.c - m.f*m.e) + m.e*(m.d*m.f - m.b*m.e)

instance (m : Sym3) : Decidable m.pos := by unfold pos; infer_instance

/-- A matrix with positive leading principal minors is positive definite. -/
theorem q_nonneg (m : Sym3) (h : m.pos) (x y z : Int) :
    0 ≤ m.q x y z ∧ (m.q x y z = 0 → x = 0 ∧ y = 0 ∧ z = 0) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = m.a*m.b - m.d*m.d := ⟨_, rfl⟩
  obtain ⟨D3, hD3⟩ : ∃ D3, D3 = m.a*(m.b*m.c - m.f*m.f) - m.d*(m.d*m.c - m.f*m.e)
    + m.e*(m.d*m.f - m.b*m.e) := ⟨_, rfl⟩
  rw [← hD2] at h2
  rw [← hD3] at h3
  have key : m.a * D2 * m.q x y z
      = D2 * ((m.a*x + m.d*y + m.e*z) * (m.a*x + m.d*y + m.e*z))
        + (D2*y + (m.a*m.f - m.d*m.e)*z) * (D2*y + (m.a*m.f - m.d*m.e)*z)
        + m.a * D3 * (z*z) := by
    unfold q; rw [hD2, hD3]; grind
  have p1 : 0 < m.a * D2 := Int.mul_pos h1 h2
  have p2 : 0 < m.a * D3 := Int.mul_pos h1 h3
  have s1 := Int.mul_nonneg (Int.le_of_lt h2) (sq_nn (m.a*x + m.d*y + m.e*z))
  have s2 := sq_nn (D2*y + (m.a*m.f - m.d*m.e)*z)
  have s3 := Int.mul_nonneg (Int.le_of_lt p2) (sq_nn z)
  refine ⟨?_, ?_⟩
  · apply Int.not_lt.mp
    intro hneg
    have := Int.mul_neg_of_pos_of_neg p1 hneg
    omega
  · intro h0
    rw [h0, Int.mul_zero] at key
    have z0 : z = 0 := by
      apply Classical.byContradiction
      intro hz
      have := Int.mul_pos p2 (sq_pos_of_ne z hz)
      omega
    subst z0
    have y0 : y = 0 := by
      apply Classical.byContradiction
      intro hy
      have hD : D2*y + (m.a*m.f - m.d*m.e)*0 ≠ 0 := by
        rw [Int.mul_zero, Int.add_zero]; exact Int.mul_ne_zero (by omega) hy
      have := sq_pos_of_ne _ hD
      omega
    subst y0
    have x0 : x = 0 := by
      apply Classical.byContradiction
      intro hx
      have hD : m.a*x + m.d*0 + m.e*0 ≠ 0 := by
        rw [Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero]
        exact Int.mul_ne_zero (by omega) hx
      have := Int.mul_pos h2 (sq_pos_of_ne _ hD)
      omega
    exact ⟨x0, rfl, rfl⟩

/-- The metric on `ℤ³` given by a matrix with positive leading principal minors. -/
def form (m : Sym3) (h : m.pos) : Form (Vec (Fin 3)) where
  B x y := x 0 * (m.a * y 0 + m.d * y 1 + m.e * y 2) + x 1 * (m.d * y 0 + m.b * y 1 + m.f * y 2)
    + x 2 * (m.e * y 0 + m.f * y 1 + m.c * y 2)
  symm x y := by grind
  add_left x y z := by rw [Vec.add_at, Vec.add_at, Vec.add_at]; grind
  nonneg x := by
    have h0 := (m.q_nonneg h (x 0) (x 1) (x 2)).1
    unfold q at h0
    grind

theorem form_sq (m : Sym3) (h : m.pos) (x : Vec (Fin 3)) :
    (m.form h).sq x = m.q (x 0) (x 1) (x 2) := by
  show x 0 * _ + x 1 * _ + x 2 * _ = _
  unfold q; grind

/-- The metric is definite, as the article requires. -/
theorem form_definite (m : Sym3) (h : m.pos) (x : Vec (Fin 3)) (h0 : (m.form h).sq x = 0) :
    x = 0 := by
  rw [form_sq] at h0
  obtain ⟨e0, e1, e2⟩ := (m.q_nonneg h _ _ _).2 h0
  funext i
  match i with
  | 0 => exact e0
  | 1 => exact e1
  | 2 => exact e2

end Sym3

/-! ### H.10 Five classes, multipliers congruent to `1`, three coordinates -/

/-- Sum over the five classes. -/
def sum5 (f : Fin 5 → Int) : Int := f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0))))

namespace Five
variable (ℓ : Fin 5 → Vec (Fin 3)) (m : Sym3) (E : Int)

/-- The increment of the walk when the digit `r` is shifted by `h`. -/
def inc (h r : Fin 5) (i : Fin 3) : Int := ℓ (r + h) i - ℓ r i
/-- The vector `Q ξ_r`. -/
def qi (h r : Fin 5) (i : Fin 3) : Int := match i with
  | 0 => m.a * inc ℓ h r 0 + m.d * inc ℓ h r 1 + m.e * inc ℓ h r 2
  | 1 => m.d * inc ℓ h r 0 + m.b * inc ℓ h r 1 + m.f * inc ℓ h r 2
  | 2 => m.e * inc ℓ h r 0 + m.f * inc ℓ h r 1 + m.c * inc ℓ h r 2
/-- `tr(Q N_h)` with `N_h = Σ_r ξ_r ξ_rᵀ`. -/
def tr (h : Fin 5) : Int :=
  sum5 (fun r => inc ℓ h r 0 * qi ℓ m h r 0 + inc ℓ h r 1 * qi ℓ m h r 1
    + inc ℓ h r 2 * qi ℓ m h r 2)
/-- The matrix `E tr(Q N_h) Q - (2E+1) Q N_h Q`; it is positive definite exactly when
`tr(Q N_h) > (2 + 1/E) λ_max(Q^½ N_h Q^½)`. -/
def cert (h : Fin 5) : Sym3 where
  a := E * tr ℓ m h * m.a - (2*E+1) * sum5 (fun r => qi ℓ m h r 0 * qi ℓ m h r 0)
  b := E * tr ℓ m h * m.b - (2*E+1) * sum5 (fun r => qi ℓ m h r 1 * qi ℓ m h r 1)
  c := E * tr ℓ m h * m.c - (2*E+1) * sum5 (fun r => qi ℓ m h r 2 * qi ℓ m h r 2)
  d := E * tr ℓ m h * m.d - (2*E+1) * sum5 (fun r => qi ℓ m h r 0 * qi ℓ m h r 1)
  e := E * tr ℓ m h * m.e - (2*E+1) * sum5 (fun r => qi ℓ m h r 0 * qi ℓ m h r 2)
  f := E * tr ℓ m h * m.f - (2*E+1) * sum5 (fun r => qi ℓ m h r 1 * qi ℓ m h r 2)

theorem sum_sq (u v w : Fin 5 → Int) (x y z : Int) :
    sum5 (fun r => (x * u r + y * v r + z * w r) * (x * u r + y * v r + z * w r))
    = sum5 (fun r => u r * u r) * (x*x) + sum5 (fun r => v r * v r) * (y*y)
      + sum5 (fun r => w r * w r) * (z*z) + 2 * (sum5 (fun r => u r * v r) * (x*y))
      + 2 * (sum5 (fun r => u r * w r) * (x*z)) + 2 * (sum5 (fun r => v r * w r) * (y*z)) := by
  unfold sum5
  grind

/-- From the certificate matrix to the inequality of the criterion. -/
theorem ineq (hm : m.pos) (h : Fin 5) (hc : (cert ℓ m E h).pos) (z : Vec (Fin 3)) :
    (2*E+1) * sum5 (fun r => (m.form hm).B z (ℓ (r + h) - ℓ r) * (m.form hm).B z (ℓ (r + h) - ℓ r))
      ≤ E * ((m.form hm).sq z * sum5 (fun r => (m.form hm).sq (ℓ (r + h) - ℓ r))) := by
  have h0 := ((cert ℓ m E h).q_nonneg hc (z 0) (z 1) (z 2)).1
  have e1 : sum5 (fun r => (m.form hm).B z (ℓ (r + h) - ℓ r) * (m.form hm).B z (ℓ (r + h) - ℓ r))
      = sum5 (fun r => (z 0 * qi ℓ m h r 0 + z 1 * qi ℓ m h r 1 + z 2 * qi ℓ m h r 2)
        * (z 0 * qi ℓ m h r 0 + z 1 * qi ℓ m h r 1 + z 2 * qi ℓ m h r 2)) := rfl
  have e2 : sum5 (fun r => (m.form hm).sq (ℓ (r + h) - ℓ r)) = tr ℓ m h := rfl
  rw [e1, e2, sum_sq, Sym3.form_sq]
  unfold Sym3.q cert at h0
  unfold Sym3.q
  grind

end Five

namespace Rule
variable {R : Type} [Lean.Grind.CommRing R]

/-- **Rank three by a finite check.** A rule with five classes, numbered so that the class is
additive, all multipliers congruent to `1` modulo `β`, and labels in `ℤ³`. If the matrix `m`
and the four certificate matrices have positive leading principal minors, then at every time
at least a fixed positive share of the classes has a pair `(z, z+n)` that is not in the state
`(1, 0)`. Hypothesis (H2) is not asked for: it follows from the certificate. -/
theorem five_never [DecidableEq R] (S : Rule R (Fin 5)) (rep : Fin 5 → R)
    (hrep : ∀ c, S.cl (rep c) = c) (hadd : ∀ x y : R, S.cl (x + y) = S.cl x + S.cl y)
    (hM : ∀ c, ∃ w : R, S.M c = 1 + S.β * w)
    (ℓ : Fin 5 → Vec (Fin 3))
    (hℓ : ∀ l l' : List (Fin 5), l.length = l'.length → S.prodM l = S.prodM l' →
      sumL ℓ l = sumL ℓ l')
    (m : Sym3) (hm : m.pos) (E : Nat)
    (hE : ∀ h : Fin 5, h ≠ 0 → (Five.cert ℓ m E h).pos)
    (n n' : R) (v : Nat) (hn : n = pw S.β v * n') (hn' : ¬ ∃ s : R, n' = S.β * s) :
    ∃ D : Nat, 1 ≤ D ∧ ∀ (t : Nat) (L : List R), S.complete t L →
      5 ^ t ≤ D * L.countP (S.unmerged n t) := by
  have H2 : ∀ h : Fin 5, h ≠ 0 → ∃ r : Fin 5, ∃ i : Fin 3, ℓ (r + h) i ≠ ℓ r i := by
    intro h hh
    apply Classical.byContradiction
    intro hno
    have hz : ∀ r i, Five.inc ℓ h r i = 0 := by
      intro r i
      have h1 : ¬ (ℓ (r + h) i ≠ ℓ r i) := fun e => hno ⟨r, i, e⟩
      have h2 := Classical.not_not.mp h1
      unfold Five.inc
      omega
    have h3 := (hE h hh).1
    simp [Five.cert, Five.tr, Five.qi, sum5, hz] at h3
  obtain ⟨reps, hreps⟩ : ∃ reps, reps = [rep 0, rep 1, rep 2, rep 3, rep 4] := ⟨_, rfl⟩
  have hcov : ∀ z : R, ∃ w ∈ reps, S.cl w = S.cl z := by
    intro z
    refine ⟨rep (S.cl z), ?_, hrep _⟩
    rw [hreps]
    generalize S.cl z = c
    match c with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | 4 => simp
  have hnd : reps.Pairwise (fun w w' => S.cl w ≠ S.cl w') := by
    rw [hreps]
    simp [hrep]
  have hsum : ∀ g : Fin 5 → Int, isum (fun u => g (S.cl u)) reps = sum5 g := by
    intro g
    rw [hreps]
    show g (S.cl (rep 0)) + (g (S.cl (rep 1)) + (g (S.cl (rep 2)) + (g (S.cl (rep 3))
      + (g (S.cl (rep 4)) + 0)))) = _
    rw [hrep, hrep, hrep, hrep, hrep]
    rfl
  have h0 : S.cl (0:R) = 0 := by
    have h := hadd 0 0
    rw [show (0:R) + 0 = 0 by grind] at h
    omega
  have hp : ∀ l : List (Fin 5), ∃ w : R, S.prodM l = 1 + S.β * w := by
    intro l
    induction l with
    | nil => exact ⟨0, by show (1:R) = _; grind⟩
    | cons c l ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨w', hw'⟩ := hM c
      refine ⟨w + w' + S.β * (w' * w), ?_⟩
      show S.M c * S.prodM l = _
      rw [hw, hw']
      grind
  have hρ1 : ∀ ρ δ u : R, S.isRatio 1 ρ → S.cl (ρ * u + δ) = S.cl u + S.cl δ := by
    intro ρ δ u ⟨l, l', _, w, hw⟩
    obtain ⟨a, ha⟩ := hp l
    obtain ⟨b, hb⟩ := hp l'
    rw [pw_succ, pw_zero, ha, hb] at hw
    have e : ρ * u + δ = (u + δ) + S.β * ((b + w - ρ * a) * u) := by grind
    rw [e, S.cl_add, hadd]
  obtain ⟨D, hD, h⟩ := S.rank_three ℓ (m.form hm) reps hcov hnd
    (fun l l' h1 h2 => by
      rw [hℓ l l' h1 h2, show sumL ℓ l' - sumL ℓ l' = 0 by grind]
      exact Form.sq_zero _)
    (by
      intro h hh
      have hc : S.cl h ≠ 0 := by
        intro e
        obtain ⟨w, hw⟩ := S.cl_eq 0 h (h0.trans e.symm)
        exact hh ⟨w, by rw [hw]; grind⟩
      obtain ⟨r, i, hi⟩ := H2 _ hc
      refine ⟨rep r, ?_⟩
      rw [hadd, hrep]
      intro e
      have e' := congrFun (m.form_definite hm _ e) i
      rw [Vec.sub_at] at e'
      have e'' : ℓ (r + S.cl h) i - ℓ r i = 0 := e'
      omega)
    1 (Nat.le_refl 1)
    (by
      intro ρ δ hρ
      refine ⟨E, ?_⟩
      intro z
      rw [S.res_one]
      have e1 : isum (fun u => (m.form hm).B z (S.disp ℓ 1 ρ δ u)
            * (m.form hm).B z (S.disp ℓ 1 ρ δ u)) reps
          = sum5 (fun r => (m.form hm).B z (ℓ (r + S.cl δ) - ℓ r)
            * (m.form hm).B z (ℓ (r + S.cl δ) - ℓ r)) := by
        rw [← hsum]
        exact isum_congr _ _ reps (fun u _ => by rw [S.disp_one, hρ1 ρ δ u hρ])
      have e2 : isum (fun u => (m.form hm).sq (S.disp ℓ 1 ρ δ u)) reps
          = sum5 (fun r => (m.form hm).sq (ℓ (r + S.cl δ) - ℓ r)) := by
        rw [← hsum]
        exact isum_congr _ _ reps (fun u _ => by rw [S.disp_one, hρ1 ρ δ u hρ])
      rw [e1, e2]
      by_cases hc : S.cl δ = 0
      · rw [hc]
        have hz : ∀ r : Fin 5, ℓ (r + 0) - ℓ r = 0 := by
          intro r
          rw [show r + 0 = r by omega]
          grind
        have z1 : (fun r : Fin 5 => (m.form hm).B z (ℓ (r + 0) - ℓ r)
            * (m.form hm).B z (ℓ (r + 0) - ℓ r)) = fun _ => 0 := by
          funext r; rw [hz, Form.zero_right, Int.mul_zero]
        have z2 : (fun r : Fin 5 => (m.form hm).sq (ℓ (r + 0) - ℓ r)) = fun _ => 0 := by
          funext r; rw [hz, Form.sq_zero]
        rw [z1, z2, show sum5 (fun _ => 0) = 0 from rfl]
        simp
      · exact Five.ineq ℓ m E hm _ (hE _ hc) z)
    n n' v hn hn'
  refine ⟨D, hD, ?_⟩
  intro t L hL
  have h1 := h t
  rw [S.count_complete reps hcov hnd n t L hL] at h1
  have hlen : reps.length = 5 := by rw [hreps]; rfl
  rw [hlen] at h1
  exact h1

end Rule

/-! ### H.11 Explicit rules on the Gaussian integers, `β = 2+i` -/

/-- An integer vector with three coordinates. -/
def vec3 (a b c : Int) : Vec (Fin 3) := fun i => match i with
  | 0 => a
  | 1 => b
  | 2 => c

namespace G

/-- The class modulo `2+i` as an element of `ℤ/5`. -/
def cl5 (z : G) : Fin 5 := ⟨(cl z).toNat, by have := cl_range z; omega⟩

theorem cl5_eq (z z' : G) : cl5 z = cl5 z' ↔ cl z = cl z' := by
  have h1 := cl_range z
  have h2 := cl_range z'
  unfold cl5
  rw [Fin.mk.injEq]
  omega

theorem cl5_add (x y : G) : cl5 (x + y) = cl5 x + cl5 y := by
  have h1 := cl_range x
  have h2 := cl_range y
  have h3 := cl_add x y
  apply Fin.ext
  rw [Fin.val_add]
  show (cl (x + y)).toNat = ((cl x).toNat + (cl y).toNat) % 5
  rw [h3]
  omega

/-- The rule `T z = (M_c z + a_c)/(2+i)` for multipliers congruent to `1` modulo `2+i` and
any admissible added terms `a_c`, that is such that the division is exact. -/
def rule (M a : Fin 5 → G) (hM : ∀ c, cl (M c) = 1)
    (ha : ∀ z, cl (M (cl5 z) * z + a (cl5 z)) = 0) : Rule G (Fin 5) where
  β := β
  cl := cl5
  T := fun z => divB (M (cl5 z) * z + a (cl5 z))
  M := M
  a := a
  cancel := beta_cancel
  cl_add z w := by rw [cl5_eq]; exact cl_add_mul z w
  cl_eq z z' h := cl_eq_imp z z' ((cl5_eq z z').mp h)
  spec z := beta_mul_divB _ (ha z)
  coprime c := by
    obtain ⟨w, hw⟩ := cl_eq_imp 1 (M c) ((show cl (1:G) = 1 by decide).trans (hM c).symm)
    exact ⟨1, -w, by rw [hw]; grind⟩

def rep (c : Fin 5) : G := ⟨(c.val : Int), 0⟩

theorem cl5_rep : ∀ c, cl5 (rep c) = c := by decide

/-- A non-zero Gaussian integer is a power of `2+i` times a number not divisible by it. -/
theorem factor_beta : ∀ (k : Nat) (n : G), n ≠ 0 → (nrm n).toNat ≤ k →
    ∃ (v : Nat) (n' : G), n = pw β v * n' ∧ ¬ ∃ s : G, n' = β * s := by
  intro k
  induction k with
  | zero =>
    intro n hn hk
    exfalso
    apply hn
    have h0 : nrm n = n.re * n.re + n.im * n.im := rfl
    have h1 := sq_nn n.re
    have h2 := sq_nn n.im
    have h3 : n.re = 0 := by
      apply Classical.byContradiction; intro h; have := sq_pos_of_ne _ h; omega
    have h4 : n.im = 0 := by
      apply Classical.byContradiction; intro h; have := sq_pos_of_ne _ h; omega
    ext
    · exact h3
    · exact h4
  | succ k ih =>
    intro n hn hk
    by_cases h : ∃ s : G, n = β * s
    · obtain ⟨s, hs⟩ := h
      have hs0 : s ≠ 0 := by
        intro e; apply hn; rw [hs, e]; decide
      have e1 : nrm n = 5 * nrm s := by rw [hs, nrm_mul]; rfl
      have e2 := nrm_nonneg s
      obtain ⟨v, n', h1, h2⟩ := ih s hs0 (by omega)
      exact ⟨v + 1, n', by rw [hs, h1, pw_succ]; grind, h2⟩
    · exact ⟨0, n, by rw [pw_zero]; grind, h⟩

/-! #### The rule of Proposition 4.2 (rank four) -/

/-- The multipliers of Proposition 4.2: `1, -1-i, -3i, -2+i, -3-2i`. -/
def MA : Fin 5 → G
  | 0 => 1
  | 1 => ⟨-1, -1⟩
  | 2 => ⟨0, -3⟩
  | 3 => ⟨-2, 1⟩
  | 4 => ⟨-3, -2⟩

theorem MA_cl : ∀ c, cl (MA c) = 1 := by decide

/-- They are the multipliers `M4` of Part G. -/
theorem MA_eq : ∀ c : Fin 5, MA c = M4 (c.val : Int) := by decide

theorem fin5_cases (c : Fin 5) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega

theorem MA_prod (a) (ha : ∀ z, cl (MA (cl5 z) * z + a (cl5 z)) = 0) (l : List (Fin 5)) :
    nrm ((rule MA a MA_cl ha).prodM l)
      = 2 ^ l.count 1 * (9 ^ l.count 2 * (5 ^ l.count 3 * 13 ^ l.count 4)) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    show nrm (MA c * (rule MA a MA_cl ha).prodM l) = _
    rw [nrm_mul, ih]
    rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl
    · rw [show nrm (MA 0) = 1 by decide]; simp
    · rw [show nrm (MA 1) = 2 by decide]; simp; grind
    · rw [show nrm (MA 2) = 9 by decide]; simp; grind
    · rw [show nrm (MA 3) = 5 by decide]; simp; grind
    · rw [show nrm (MA 4) = 13 by decide]; simp; grind

theorem count_total (l : List (Fin 5)) :
    l.length = l.count 0 + l.count 1 + l.count 2 + l.count 3 + l.count 4 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- **Proposition 4.2, from end to end.** For the rule with `β = 2+i`, multipliers
`1, -1-i, -3i, -2+i, -3-2i` and any admissible added terms, and for every `n ≠ 0`, there is
a constant `D` such that at every time `t`, in every complete system of residues modulo
`β^t`, at least one class out of `D` has a pair `(z, z+n)` that is not in the state `(1, 0)`. -/
theorem prop_4_2 (a : Fin 5 → G) (ha : ∀ z, cl (MA (cl5 z) * z + a (cl5 z)) = 0)
    (n : G) (hn : n ≠ 0) :
    ∃ D : Nat, 1 ≤ D ∧ ∀ (t : Nat) (L : List G), (rule MA a MA_cl ha).complete t L →
      5 ^ t ≤ D * L.countP ((rule MA a MA_cl ha).unmerged n t) := by
  obtain ⟨v, n', h1, h2⟩ := factor_beta _ n hn (Nat.le_refl _)
  have hcov : ∀ z : G, ∃ w ∈ [rep 0, rep 1, rep 2, rep 3, rep 4],
      (rule MA a MA_cl ha).cl w = (rule MA a MA_cl ha).cl z := by
    intro z
    refine ⟨rep (cl5 z), ?_, cl5_rep _⟩
    rcases fin5_cases (cl5 z) with h | h | h | h | h <;> rw [h] <;> simp
  have hnd : [rep 0, rep 1, rep 2, rep 3, rep 4].Pairwise
      (fun w w' => (rule MA a MA_cl ha).cl w ≠ (rule MA a MA_cl ha).cl w') := by
    show [rep 0, rep 1, rep 2, rep 3, rep 4].Pairwise (fun w w' => cl5 w ≠ cl5 w')
    decide
  obtain ⟨D, hD, h⟩ := (rule MA a MA_cl ha).independent_shift [rep 0, rep 1, rep 2, rep 3, rep 4]
    hcov hnd (by decide)
    (by
      intro l l' hl hp c
      have e := congrArg nrm hp
      rw [MA_prod, MA_prod] at e
      obtain ⟨e1, e2, e3, e4⟩ := four_primes _ _ _ _ _ _ _ _ e
      have t1 := count_total l
      have t2 := count_total l'
      rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl <;> omega)
    (fun c c' => cl_eq_imp (MA c) (MA c') ((MA_cl c).trans (MA_cl c').symm))
    n n' v h1 h2
  refine ⟨D, hD, fun t L hL => ?_⟩
  have h3 := h t
  rw [Rule.count_complete _ _ hcov hnd n t L hL] at h3
  exact h3

/-- Admissible added terms exist, for instance the ones of the numerical run:
`0, -1, i, -i, 1`. -/
theorem prop_4_2_added : ∀ z, cl (MA (cl5 z) * z
    + (fun c : Fin 5 => match c with
        | 0 => (0:G) | 1 => ⟨-1, 0⟩ | 2 => ⟨0, 1⟩ | 3 => ⟨0, -1⟩ | 4 => ⟨1, 0⟩) (cl5 z)) = 0 := by
  intro z
  have h := cl_range z
  have hc : ∀ c : Fin 5, cl5 z = c → cl z = (c.val : Int) := by
    intro c hc
    have := congrArg Fin.val hc
    have h' : (cl5 z).val = (cl z).toNat := rfl
    omega
  rw [cl_add, cl_mul, MA_cl]
  rcases fin5_cases (cl5 z) with e | e | e | e | e <;> rw [hc _ e, e] <;> decide

/-! #### A rule of rank three -/

/-- The multipliers of Proposition 4.2 with the last one replaced by `2i = (-1-i)²`:
`1, -1-i, -3i, -2+i, 2i`. -/
def MB : Fin 5 → G
  | 0 => 1
  | 1 => ⟨-1, -1⟩
  | 2 => ⟨0, -3⟩
  | 3 => ⟨-2, 1⟩
  | 4 => ⟨0, 2⟩

theorem MB_cl : ∀ c, cl (MB c) = 1 := by decide

/-- The rule contracts on average: the product of the norms is `360 < 5^5`. -/
theorem MB_contracts :
    nrm (MB 0) * nrm (MB 1) * nrm (MB 2) * nrm (MB 3) * nrm (MB 4) = 360
      ∧ (360 : Int) < nrm β ^ 5 := by decide

/-- The rank is at most three: the last multiplier is the square of the second. -/
theorem MB_relation : MB 0 = 1 ∧ MB 4 = MB 1 * MB 1 := by decide

/-- The rank is at least three: the other three multipliers are independent, even up to a
unit factor. -/
theorem MB_rank (a b c a' b' c' : Nat) (u : G) (hu : nrm u = 1)
    (h : pw (MB 1) a * (pw (MB 2) b * pw (MB 3) c)
      = u * (pw (MB 1) a' * (pw (MB 2) b' * pw (MB 3) c'))) :
    a = a' ∧ b = b' ∧ c = c' := by
  have hn := congrArg nrm h
  have n1 : nrm (MB 1) = 2 := by decide
  have n2 : nrm (MB 2) = 9 := by decide
  have n3 : nrm (MB 3) = 5 := by decide
  simp only [nrm_mul, nrm_pw, hu, Int.one_mul, n1, n2, n3] at hn
  obtain ⟨e1, e2, e3, _⟩ := four_primes a b c 0 a' b' c' 0 (by simpa using hn)
  exact ⟨e1, e2, e3⟩

/-- Labels: the exponents of `-1-i`, `-3i`, `-2+i`. -/
def LB : Fin 5 → Vec (Fin 3)
  | 0 => vec3 0 0 0
  | 1 => vec3 1 0 0
  | 2 => vec3 0 1 0
  | 3 => vec3 0 0 1
  | 4 => vec3 2 0 0

/-- The metric: the matrix with rows `(2,1,2)`, `(1,6,2)`, `(2,2,8)`. -/
def QB : Sym3 := ⟨2, 6, 8, 1, 2, 2⟩

/-- The criterion of Theorem 4.1 with `k = 1` and margin `1/5`, as a check on integers. -/
theorem QB_cert : QB.pos ∧ ∀ h : Fin 5, h ≠ 0 → (Five.cert LB QB 5 h).pos := by
  decide +kernel

theorem LB_sum (a) (ha : ∀ z, cl (MB (cl5 z) * z + a (cl5 z)) = 0) (l : List (Fin 5)) :
    ∃ x y z : Nat, sumL LB l = vec3 x y z ∧
      nrm ((rule MB a MB_cl ha).prodM l) = 2 ^ x * (9 ^ y * (5 ^ z * 13 ^ 0)) := by
  have add3 : ∀ a b c a' b' c' : Int,
      vec3 a b c + vec3 a' b' c' = vec3 (a + a') (b + b') (c + c') := by
    intro a b c a' b' c'
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  induction l with
  | nil =>
    refine ⟨0, 0, 0, ?_, rfl⟩
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  | cons c l ih =>
    obtain ⟨x, y, z, h1, h2⟩ := ih
    have e1 : sumL LB (c :: l) = LB c + sumL LB l := rfl
    have e2 : nrm ((rule MB a MB_cl ha).prodM (c :: l))
      = nrm (MB c) * nrm ((rule MB a MB_cl ha).prodM l) := nrm_mul _ _
    rw [e1, e2, h1, h2]
    rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl
    · refine ⟨x, y, z, ?_, ?_⟩
      · show vec3 0 0 0 + _ = _
        rw [add3]; simp
      · rw [show nrm (MB 0) = 1 by decide]; simp
    · refine ⟨x + 1, y, z, ?_, ?_⟩
      · show vec3 1 0 0 + _ = _
        rw [add3]; simp [Int.add_comm]
      · rw [show nrm (MB 1) = 2 by decide]; grind
    · refine ⟨x, y + 1, z, ?_, ?_⟩
      · show vec3 0 1 0 + _ = _
        rw [add3]; simp [Int.add_comm]
      · rw [show nrm (MB 2) = 9 by decide]; grind
    · refine ⟨x, y, z + 1, ?_, ?_⟩
      · show vec3 0 0 1 + _ = _
        rw [add3]; simp [Int.add_comm]
      · rw [show nrm (MB 3) = 5 by decide]; grind
    · refine ⟨x + 2, y, z, ?_, ?_⟩
      · show vec3 2 0 0 + _ = _
        rw [add3]; simp [Int.add_comm]
      · rw [show nrm (MB 4) = 4 by decide]; grind

/-- **A rule of rank exactly three, from end to end.** The same statement for `β = 2+i`, the
multipliers `1, -1-i, -3i, -2+i, 2i`, any admissible added terms and any `n ≠ 0`. -/
theorem rank_three_rule (a : Fin 5 → G) (ha : ∀ z, cl (MB (cl5 z) * z + a (cl5 z)) = 0)
    (n : G) (hn : n ≠ 0) :
    ∃ D : Nat, 1 ≤ D ∧ ∀ (t : Nat) (L : List G), (rule MB a MB_cl ha).complete t L →
      5 ^ t ≤ D * L.countP ((rule MB a MB_cl ha).unmerged n t) := by
  obtain ⟨v, n', h1, h2⟩ := factor_beta _ n hn (Nat.le_refl _)
  exact (rule MB a MB_cl ha).five_never rep cl5_rep cl5_add
    (fun c => cl_eq_imp 1 (MB c) ((show cl (1:G) = 1 by decide).trans (MB_cl c).symm))
    LB
    (by
      intro l l' _ hp
      have e := congrArg nrm hp
      obtain ⟨x, y, z, f1, f2⟩ := LB_sum a ha l
      obtain ⟨x', y', z', g1, g2⟩ := LB_sum a ha l'
      rw [f2, g2] at e
      obtain ⟨e1, e2, e3, _⟩ := four_primes _ _ _ _ _ _ _ _ e
      rw [f1, g1, e1, e2, e3])
    QB QB_cert.1 5 QB_cert.2 n n' v h1 h2

end G

/-! ### H.12 A rule of rank three on the ordinary integers, `β = 5` -/

namespace Z5

/-- The class modulo `5`. -/
def cl (z : Int) : Fin 5 := ⟨(z % 5).toNat, by omega⟩

theorem cl_iff (z z' : Int) : cl z = cl z' ↔ z % 5 = z' % 5 := by
  unfold cl
  rw [Fin.mk.injEq]
  omega

theorem cl_add (x y : Int) : cl (x + y) = cl x + cl y := by
  apply Fin.ext
  rw [Fin.val_add]
  show ((x + y) % 5).toNat = ((x % 5).toNat + (y % 5).toNat) % 5
  omega

/-- Multipliers `1, 6, 11, 16, 1` on the classes `0, 1, 2, 3, 4`. -/
def M : Fin 5 → Int
  | 0 => 1
  | 1 => 6
  | 2 => 11
  | 3 => 16
  | 4 => 1

/-- Added terms `0, 4, 3, 2, 1`. -/
def a : Fin 5 → Int
  | 0 => 0
  | 1 => 4
  | 2 => 3
  | 3 => 2
  | 4 => 1

/-- The map: `z/5`, `(6z+4)/5`, `(11z+3)/5`, `(16z+2)/5`, `(z+1)/5` for `z ≡ 0, 1, 2, 3, 4`
modulo `5`. On the positive integers it stays positive. -/
def T (z : Int) : Int :=
  if z % 5 = 0 then z / 5 else if z % 5 = 1 then (6 * z + 4) / 5
  else if z % 5 = 2 then (11 * z + 3) / 5 else if z % 5 = 3 then (16 * z + 2) / 5
  else (z + 1) / 5

theorem cases5 (z : Int) :
    (z % 5 = 0 ∧ cl z = 0) ∨ (z % 5 = 1 ∧ cl z = 1) ∨ (z % 5 = 2 ∧ cl z = 2)
      ∨ (z % 5 = 3 ∧ cl z = 3) ∨ (z % 5 = 4 ∧ cl z = 4) := by
  have h : z % 5 = 0 ∨ z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4 := by omega
  rcases h with h | h | h | h | h
  · exact Or.inl ⟨h, by apply Fin.ext; show (z % 5).toNat = 0; omega⟩
  · exact Or.inr (Or.inl ⟨h, by apply Fin.ext; show (z % 5).toNat = 1; omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, by apply Fin.ext; show (z % 5).toNat = 2; omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by apply Fin.ext; show (z % 5).toNat = 3; omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by apply Fin.ext; show (z % 5).toNat = 4; omega⟩)))

def rule : Rule Int (Fin 5) where
  β := 5
  cl := cl
  T := T
  M := M
  a := a
  cancel x y h := by
    have h' : (5:Int) * x = 5 * y := h
    omega
  cl_add z w := by rw [cl_iff]; omega
  cl_eq z z' h := by
    have h' := (cl_iff z z').mp h
    exact ⟨(z' - z) / 5, by show z' = z + 5 * ((z' - z) / 5); omega⟩
  spec z := by
    show (5:Int) * T z = M (cl z) * z + a (cl z)
    unfold T
    rcases cases5 z with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> simp only [h]
    · show 5 * (z / 5) = 1 * z + 0; omega
    · show 5 * ((6 * z + 4) / 5) = 6 * z + 4; omega
    · show 5 * ((11 * z + 3) / 5) = 11 * z + 3; omega
    · show 5 * ((16 * z + 2) / 5) = 16 * z + 2; omega
    · show 5 * ((z + 1) / 5) = 1 * z + 1; omega
  coprime c := by
    rcases G.fin5_cases c with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 0, by decide⟩
    · exact ⟨1, -1, by decide⟩
    · exact ⟨1, -2, by decide⟩
    · exact ⟨1, -3, by decide⟩
    · exact ⟨1, 0, by decide⟩

/-- The rule contracts on average: `1 * 6 * 11 * 16 * 1 = 1056 < 5^5 = 3125`. -/
theorem contracts : M 0 * M 1 * M 2 * M 3 * M 4 = 1056 ∧ (1056:Int) < 5 ^ 5 := by decide

theorem mod11_mul (x y : Int) (hx : x % 11 ≠ 0) (hy : y % 11 ≠ 0) : (x * y) % 11 ≠ 0 := by
  have h1 : x % 11 = 1 ∨ x % 11 = 2 ∨ x % 11 = 3 ∨ x % 11 = 4 ∨ x % 11 = 5 ∨ x % 11 = 6
    ∨ x % 11 = 7 ∨ x % 11 = 8 ∨ x % 11 = 9 ∨ x % 11 = 10 := by omega
  have h2 : y % 11 = 1 ∨ y % 11 = 2 ∨ y % 11 = 3 ∨ y % 11 = 4 ∨ y % 11 = 5 ∨ y % 11 = 6
    ∨ y % 11 = 7 ∨ y % 11 = 8 ∨ y % 11 = 9 ∨ y % 11 = 10 := by omega
  rw [Int.mul_emod]
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h1, h2] <;> decide

/-- The multipliers `6, 11, 16` are independent, so the rank is three. -/
theorem rank (x y z x' y' z' : Nat)
    (h : (6:Int) ^ x * (11 ^ y * 16 ^ z) = 6 ^ x' * (11 ^ y' * 16 ^ z')) :
    x = x' ∧ y = y' ∧ z = z' := by
  have o1 : ∀ x z : Nat, ((6:Int) ^ x * 16 ^ z) % 11 ≠ 0 := fun x z =>
    mod11_mul _ _ (pow_emod_ne 11 6 mod11_mul (by decide) (by decide) x)
      (pow_emod_ne 11 16 mod11_mul (by decide) (by decide) z)
  have h' : (11:Int) ^ y * (6 ^ x * 16 ^ z) = 11 ^ y' * (6 ^ x' * 16 ^ z') := by grind
  obtain ⟨ey, h2⟩ := pow_factor_unique 11 (by decide) y y' _ _ (o1 x z) (o1 x' z') h'
  have o2 : ∀ x z : Nat, ((2:Int) ^ x * 16 ^ z) % 3 ≠ 0 := fun x z =>
    mod3_mul _ _ (pow_emod_ne 3 2 mod3_mul (by decide) (by decide) x)
      (pow_emod_ne 3 16 mod3_mul (by decide) (by decide) z)
  have s : ∀ x : Nat, (6:Int) ^ x = 3 ^ x * 2 ^ x := by
    intro x
    rw [← Int.mul_pow]
    rfl
  rw [s, s, Int.mul_assoc, Int.mul_assoc] at h2
  obtain ⟨ex, h3⟩ := pow_factor_unique 3 (by decide) x x' _ _ (o2 x z) (o2 x' z') h2
  rw [← ex] at h3
  have h4 : (16:Int) ^ z * 1 = 16 ^ z' * 1 := by
    rw [Int.mul_one, Int.mul_one]
    exact Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide)) h3
  obtain ⟨ez, _⟩ := pow_factor_unique 16 (by decide) z z' 1 1 (by decide) (by decide) h4
  exact ⟨ex, ey, ez⟩

/-- Labels: the exponents of `6`, `11`, `16`. -/
def L : Fin 5 → Vec (Fin 3)
  | 0 => vec3 0 0 0
  | 1 => vec3 1 0 0
  | 2 => vec3 0 1 0
  | 3 => vec3 0 0 1
  | 4 => vec3 0 0 0

/-- The metric: the matrix with rows `(3,1,0)`, `(1,4,1)`, `(0,1,3)`. -/
def Q : Sym3 := ⟨3, 4, 3, 1, 0, 1⟩

theorem Q_cert : Q.pos ∧ ∀ h : Fin 5, h ≠ 0 → (Five.cert L Q 5 h).pos := by
  decide +kernel

theorem L_sum (l : List (Fin 5)) :
    ∃ x y z : Nat, sumL L l = vec3 x y z ∧ rule.prodM l = 6 ^ x * (11 ^ y * 16 ^ z) := by
  have add3 : ∀ a b c a' b' c' : Int,
      vec3 a b c + vec3 a' b' c' = vec3 (a + a') (b + b') (c + c') := by
    intro a b c a' b' c'
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  induction l with
  | nil =>
    refine ⟨0, 0, 0, ?_, rfl⟩
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  | cons c l ih =>
    obtain ⟨x, y, z, h1, h2⟩ := ih
    have e1 : sumL L (c :: l) = L c + sumL L l := rfl
    have e2 : rule.prodM (c :: l) = M c * rule.prodM l := rfl
    rw [e1, e2, h1, h2]
    rcases G.fin5_cases c with rfl | rfl | rfl | rfl | rfl
    · exact ⟨x, y, z, by show vec3 0 0 0 + _ = _; rw [add3]; simp, by show (1:Int) * _ = _; grind⟩
    · exact ⟨x + 1, y, z, by show vec3 1 0 0 + _ = _; rw [add3]; simp [Int.add_comm],
        by show (6:Int) * _ = _; grind⟩
    · exact ⟨x, y + 1, z, by show vec3 0 1 0 + _ = _; rw [add3]; simp [Int.add_comm],
        by show (11:Int) * _ = _; grind⟩
    · exact ⟨x, y, z + 1, by show vec3 0 0 1 + _ = _; rw [add3]; simp [Int.add_comm],
        by show (16:Int) * _ = _; grind⟩
    · exact ⟨x, y, z, by show vec3 0 0 0 + _ = _; rw [add3]; simp, by show (1:Int) * _ = _; grind⟩

theorem factor5 : ∀ (k : Nat) (n : Int), n ≠ 0 → n.natAbs ≤ k →
    ∃ (v : Nat) (n' : Int), n = pw 5 v * n' ∧ ¬ ∃ s : Int, n' = 5 * s := by
  intro k
  induction k with
  | zero => intro n hn hk; omega
  | succ k ih =>
    intro n hn hk
    by_cases h : ∃ s : Int, n = 5 * s
    · obtain ⟨s, hs⟩ := h
      obtain ⟨v, n', h1, h2⟩ := ih s (by omega) (by omega)
      exact ⟨v + 1, n', by rw [hs, h1, pw_succ]; grind, h2⟩
    · exact ⟨0, n, by rw [pw_zero]; grind, h⟩

/-- **A contracting Collatz-type map on the integers for which, at every time, at least a fixed
positive share of the neighbouring pairs is not in the state `(1, 0)`.** For the map `T` above and every `n ≠ 0`
there is a constant `D` such that at every time `t`, in every complete system of residues
modulo `5^t`, at least one class out of `D` has a pair `(z, z+n)` that is not in the state
`(1, 0)`. That state asks for the same point at the same time *and* for the same product of
multipliers. Two orbits can meet with different products: `T (-3) = T (-2) = -6`, with the
multipliers `11` and `16`; such a pair counts as not merged here (`meet_unmerged`). -/
theorem integers_never (n : Int) (hn : n ≠ 0) :
    ∃ D : Nat, 1 ≤ D ∧ ∀ (t : Nat) (L : List Int), rule.complete t L →
      5 ^ t ≤ D * L.countP (rule.unmerged n t) := by
  obtain ⟨v, n', h1, h2⟩ := factor5 _ n hn (Nat.le_refl _)
  exact rule.five_never (fun c => (c.val : Int)) (by decide) cl_add
    (by
      intro c
      rcases G.fin5_cases c with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨0, by decide⟩)
    L
    (by
      intro l l' _ hp
      obtain ⟨x, y, z, f1, f2⟩ := L_sum l
      obtain ⟨x', y', z', g1, g2⟩ := L_sum l'
      rw [f2, g2] at hp
      obtain ⟨e1, e2, e3⟩ := rank _ _ _ _ _ _ hp
      rw [f1, g1, e1, e2, e3])
    Q Q_cert.1 5 Q_cert.2 n n' v h1 h2

/-- Meeting is weaker than merging: the orbits of `-3` and `-2` meet after one step, but the
pair is not in the state `(1, 0)`. -/
theorem meet_unmerged : T (-3) = T (-2) ∧ rule.unmerged 1 1 (-3) = true := by decide

end Z5

#print axioms relative_walk_step
#print axioms Rule.digits_iff
#print axioms Rule.equivariant
#print axioms mirror_orbit
#print axioms G.T_neg
#print axioms G.mirror_pairs
#print axioms G.mirror_digits
#print axioms G.orbit_state
#print axioms G.merged_of_state
#print axioms G.mirrored_of_state
#print axioms G.mirror_example_one
#print axioms G.und_decay
#print axioms Cert.minors_1
#print axioms Cert.Q_inverse
#print axioms Rule.complete_system
#print axioms G.points_count
#print axioms G.merged_exceptional
#print axioms G.mirror_example_points
#print axioms Rule.unmerged_congr
#print axioms Rule.rank_one_lower
#print axioms undec_decay
#print axioms Rule.pst_spec
#print axioms Rule.pst_merged
#print axioms Rule.unit_ratio_decay
#print axioms Rule.unit_ratio_dead
#print axioms G.unit_ratio_closed
#print axioms G.unit_ratio
#print axioms G.mirror_unit_ratio
#print axioms collatz_rank_one
#print axioms Cert.sos_A
#print axioms Cert.sos_B
#print axioms Cert.posdef
#print axioms four_primes
#print axioms G.M4_congr_one
#print axioms G.M4_contracts
#print axioms G.M4_H2
#print axioms G.rank_four
#print axioms G.shift_sum
#print axioms G.cl_mul
#print axioms G.M4_prod_cl
#print axioms G.M4_shift
#print axioms Rule.disp_sum_zero
#print axioms super_step
#print axioms Rule.rank_three
#print axioms Rule.independent_never
#print axioms Rule.independent_shift
#print axioms Rule.independent_field
#print axioms Rule.count_complete
#print axioms Sym3.form_definite
#print axioms Rule.five_never
#print axioms G.prop_4_2
#print axioms G.prop_4_2_added
#print axioms G.MB_contracts
#print axioms G.MB_relation
#print axioms G.MB_rank
#print axioms G.QB_cert
#print axioms G.rank_three_rule
#print axioms Z5.contracts
#print axioms Z5.rank
#print axioms Z5.Q_cert
#print axioms Z5.integers_never
#print axioms Z5.meet_unmerged
