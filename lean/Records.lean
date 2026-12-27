import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
An agreement bound for conditionally independent observations and arbitrary
no-signalling responses. H is the full hidden assignment. It need not be
identifiable. An observation is a reader's entire local record. Tapes may
share arbitrary correlations through the hidden assignment.

The score is centred so that zero means chance and one is perfect. The
hypothesis on the reader marginal is the exact algebraic content of the
erasure step. Neither correctness events nor observations are assumed to
be independent conditional on the target.
-/
noncomputable section
namespace Emergence.Records
open Finset
set_option maxHeartbeats 700000

variable {I H Y : Type} [Fintype I] [DecidableEq I] [Fintype H] [Fintype Y]

/-- Average over a product of local kernels at fixed hidden assignment.
All but one coordinate can be integrated out, including on subprobabilities. -/
theorem one_coordinate (k : I → Y → ℝ) (i : I) (g : Y → ℝ) :
    (∑ y : I → Y, (∏ j, k j (y j)) * g (y i)) =
    (∏ j ∈ univ.erase i, ∑ z, k j z) * (∑ z, k i z * g z) := by
  let a : I → Y → ℝ := fun j z => k j z * (if i = j then g z else 1)
  calc
    _ = ∑ y : I → Y, ∏ j, a j (y j) := by
      apply Fintype.sum_congr
      intro y
      simp only [a, prod_mul_distrib]
      rw [Fintype.prod_ite_eq i (fun j => g (y j))]
    _ = ∏ j, ∑ z, a j z := (Fintype.prod_sum (κ := fun _ : I => Y) a).symm
    _ = _ := by
      rw [← prod_erase_mul _ (fun j => ∑ z, a j z) (mem_univ i)]
      congr 1
      · apply prod_congr rfl
        intro j hj
        simp [a, Ne.symm (mem_erase.mp hj).1]
      · simp [a]

/-- Keep the original kernel outside s. Inside s keep only its non-erased part. -/
def part (k d : I → H → Y → ℝ) (s : Finset I) (j : I) (x : H) (z : Y) :=
  if j ∈ s then d j x z else k j x z

def score (p : H → ℝ) (g : H → (I → Y) → ℝ) (k : I → H → Y → ℝ) :=
  ∑ x, p x * ∑ y : I → Y, (∏ j, k j x (y j)) * g x y

theorem peel (p : H → ℝ) (k d : I → H → Y → ℝ) (u : I → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hp : ∀ x, 0 ≤ p x)
    (hk : ∀ i x, ∑ z, k i x z = 1)
    (hd : ∀ i x, ∑ z, d i x z = u i)
    (hn : ∀ i x z, 0 ≤ d i x z)
    (hb : ∀ i x z, d i x z ≤ k i x z)
    (g : H → (I → Y) → ℝ) (m : I → H → Y → ℝ)
    (hlocal : ∀ i x y, g x y ≤ m i x (y i))
    (hchance : ∀ i, ∑ x, p x * ∑ z, (k i x z - d i x z) * m i x z ≤ 0)
    (s : Finset I) (i : I) (hi : i ∉ s) :
    score p g (part k d s) ≤ score p g (part k d (insert i s)) := by
  let v : I → ℝ := fun j => if j ∈ s then u j else 1
  let a : H → I → Y → ℝ := fun x j z =>
    if j = i then k j x z - d j x z else part k d s j x z
  have hv (j : I) : 0 ≤ v j := by
    dsimp [v]
    split
    · exact hu j
    · exact zero_le_one
  have hprod (x : H) (y : I → Y) :
      (∏ j, part k d s j x (y j)) - (∏ j, part k d (insert i s) j x (y j)) =
      ∏ j, a x j (y j) := by
    have he : (∏ j ∈ univ.erase i, part k d (insert i s) j x (y j)) =
        ∏ j ∈ univ.erase i, part k d s j x (y j) := by
      apply prod_congr rfl
      intro j hj
      simp [part, (mem_erase.mp hj).1]
    have hf : (∏ j ∈ univ.erase i, a x j (y j)) =
        ∏ j ∈ univ.erase i, part k d s j x (y j) := by
      apply prod_congr rfl
      intro j hj
      simp [a, (mem_erase.mp hj).1]
    rw [← prod_erase_mul _ (fun j => part k d s j x (y j)) (mem_univ i),
        ← prod_erase_mul _ (fun j => part k d (insert i s) j x (y j)) (mem_univ i),
        ← prod_erase_mul _ (fun j => a x j (y j)) (mem_univ i), he, hf, ← mul_sub]
    simp [a, part, hi]
  have hpos (x : H) (j : I) (z : Y) : 0 ≤ a x j z := by
    dsimp [a, part]
    split
    · exact sub_nonneg.mpr (hb j x z)
    split
    · exact hn j x z
    · exact (hn j x z).trans (hb j x z)
  rw [← sub_nonpos]
  calc
    _ = ∑ x, p x * ∑ y : I → Y, (∏ j, a x j (y j)) * g x y := by
      simp only [score, ← sum_sub_distrib, ← mul_sub, ← sub_mul, hprod]
    _ ≤ ∑ x, p x * ∑ y : I → Y, (∏ j, a x j (y j)) * m i x (y i) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hp x)
      apply sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hlocal i x y)
        (prod_nonneg (fun j _ => hpos x j (y j)))
    _ = (∏ j ∈ univ.erase i, v j) *
          ∑ x, p x * ∑ z, (k i x z - d i x z) * m i x z := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [one_coordinate (a x) i (m i x), mul_left_comm]
      have hv' : (∏ j ∈ univ.erase i, ∑ z, a x j z) =
          ∏ j ∈ univ.erase i, v j := by
        apply prod_congr rfl
        intro j hj
        simp only [a, if_neg (mem_erase.mp hj).1, v, part]
        split
        · exact hd j x
        · exact hk j x
      rw [hv']
      simp [a]
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (prod_nonneg (fun j _ => hv j)) (hchance i)


/-- Remove all erased events, one reader at a time. This statement only
requires the marginal upper bounds, so it applies to every no-signalling
extension, including shared entangled states. -/
theorem agreement (p : H → ℝ) (k d : I → H → Y → ℝ) (u : I → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (hk : ∀ i x, ∑ z, k i x z = 1)
    (hd : ∀ i x, ∑ z, d i x z = u i)
    (hn : ∀ i x z, 0 ≤ d i x z)
    (hb : ∀ i x z, d i x z ≤ k i x z)
    (g : H → (I → Y) → ℝ) (m : I → H → Y → ℝ)
    (hg : ∀ x y, g x y ≤ 1)
    (hlocal : ∀ i x y, g x y ≤ m i x (y i))
    (hchance : ∀ i, ∑ x, p x * ∑ z, (k i x z - d i x z) * m i x z ≤ 0) :
    score p g k ≤ ∏ i, u i := by
  have h (s : Finset I) : score p g k ≤ score p g (part k d s) := by
    induction s using Finset.induction_on with
    | empty => simp [score, part]
    | @insert i s hi ih =>
      exact ih.trans (peel p k d u hu hp hk hd hn hb g m hlocal hchance s i hi)
  have h' : score p g k ≤ score p g d := by
    simpa [score, part] using h univ
  apply h'.trans
  calc
    score p g d ≤ ∑ x, p x * (∏ i, u i) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hp x)
      calc
        _ ≤ ∑ y : I → Y, ∏ j, d j x (y j) := by
          apply sum_le_sum
          intro y _
          exact mul_le_of_le_one_right (prod_nonneg (fun j _ => hn j x (y j))) (hg x y)
        _ = _ := by
          rw [← Fintype.prod_sum (κ := fun _ : I => Y) (fun i z => d i x z)]
          simp only [hd]
    _ = _ := by rw [← sum_mul, h1, one_mul]

/-- Single-use binary specialization. The common part of the two
conditional report laws makes the best local centred score zero. -/
def mass (p : H → ℝ) (k : H → Y → ℝ) (t : H → Bool) (b : Bool) (z : Y) :=
  ∑ x, if t x = b then p x * k x z else 0

theorem pair_disintegrate (p : H → ℝ) (k : H → Y → ℝ) (t : H → Bool)
    (f : Bool → Y → ℝ) :
    (∑ x, p x * ∑ z, k x z * f (t x) z) =
    ∑ z, (mass p k t true z * f true z + mass p k t false z * f false z) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [mass, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases h : t x <;> simp [mul_assoc]

theorem fair_erased (p : H → ℝ) (k d : H → Y → ℝ) (t : H → Bool)
    (f : Bool → Y → ℝ)
    (hf : ∀ y, f true y + f false y = 0)
    (he : ∀ y, mass p (fun x z => k x z - d x z) t true y =
      mass p (fun x z => k x z - d x z) t false y) :
    (∑ x, p x * ∑ z, (k x z - d x z) * f (t x) z) ≤ 0 := by
  rw [pair_disintegrate p (fun x z => k x z - d x z) t f]
  apply sum_nonpos
  intro y _
  rw [he y, ← mul_add, hf, mul_zero]

/-- A concrete microscopic erasure recursion, evaluated at the module used
in the finite example. Real arithmetic throughout. -/
def failure : ℕ → ℝ
| 0 => 1/10
| n+1 => (failure n * (2 - failure n))^2

theorem million_uses : (10:ℝ)^6 * 32^2 * failure 5 / 2 < 335 / 10^8 := by
  norm_num [failure]


/-- The underlying symmetry can move any full assignment to any other.
The other assignments are permuted accordingly, respecting the prior,
target equality and the conditional observation kernel. -/
def Covariant (p : H → ℝ) (k : H → Y → ℝ) (t : H → Bool) : Prop :=
  ∀ x x' : H, ∃ e : H ≃ H, ∃ r : Y ≃ Y,
    e x = x' ∧ (∀ v, p v = p (e v)) ∧ (∀ v, t v = t x ↔ t (e v) = t x') ∧
    (∀ v z, k v z = k (e v) (r z))

def survive (a b : ℝ) := 1 - min a b / a

lemma survive_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ survive a b ∧ survive a b ≤ 1 ∧ a * survive a b = a - min a b := by
  by_cases hz : a = 0
  · simp [hz, survive, min_eq_left hb]
  have hp := ha.lt_of_ne (Ne.symm hz)
  have hq : min a b / a ≤ 1 := (div_le_iff₀ hp).mpr (by simp)
  refine ⟨sub_nonneg.mpr hq, sub_le_self _ (div_nonneg (le_min ha hb) ha), ?_⟩
  unfold survive
  field_simp

def keep (p : H → ℝ) (k : H → Y → ℝ) (t : H → Bool) (x : H) (z : Y) :=
  k x z * survive (mass p k t (t x) z) (mass p k t (!(t x)) z)

def bias (p : H → ℝ) (k : H → Y → ℝ) (t : H → Bool) :=
  ∑ z, |mass p k t true z - mass p k t false z|

omit [Fintype Y] in
lemma mass_nonneg (p : H → ℝ) (k : H → Y → ℝ) (t : H → Bool)
    (hp : ∀ x, 0 ≤ p x) (hk : ∀ x z, 0 ≤ k x z) (b : Bool) (z : Y) :
    0 ≤ mass p k t b z :=
  sum_nonneg (fun x _ => ite_nonneg (mul_nonneg (hp x) (hk x z)) le_rfl)

omit [Fintype Y] in
lemma keep_bounds (p : H → ℝ) (k : H → Y → ℝ) (t : H → Bool)
    (hp : ∀ x, 0 ≤ p x) (hk : ∀ x z, 0 ≤ k x z) (x : H) (z : Y) :
    0 ≤ keep p k t x z ∧ keep p k t x z ≤ k x z := by
  unfold keep
  have h := survive_bounds (mass_nonneg p k t hp hk (t x) z)
    (mass_nonneg p k t hp hk (!(t x)) z)
  exact ⟨mul_nonneg (hk x z) h.1, mul_le_of_le_one_right (hk x z) h.2.1⟩

omit [Fintype Y] in
lemma mass_keep (p : H → ℝ) (k : H → Y → ℝ) (t : H → Bool)
    (hp : ∀ x, 0 ≤ p x) (hk : ∀ x z, 0 ≤ k x z) (b : Bool) (z : Y) :
    mass p (keep p k t) t b z =
      mass p k t b z - min (mass p k t b z) (mass p k t (!b) z) := by
  rw [← (survive_bounds (mass_nonneg p k t hp hk b z)
    (mass_nonneg p k t hp hk (!b) z)).2.2]
  unfold mass
  rw [sum_mul]
  apply sum_congr rfl
  intro v _
  by_cases he : t v = b
  · simp [keep, he, mass, mul_assoc]
  · simp [he]

omit [Fintype Y] in
lemma common_equal (p : H → ℝ) (k : H → Y → ℝ) (t : H → Bool)
    (hp : ∀ x, 0 ≤ p x) (hk : ∀ x z, 0 ≤ k x z) (z : Y) :
    mass p (fun x y => k x y - keep p k t x y) t true z =
    mass p (fun x y => k x y - keep p k t x y) t false z := by
  have h (b : Bool) :
      mass p (fun x y => k x y - keep p k t x y) t b z =
      mass p k t b z - mass p (keep p k t) t b z := by
    unfold mass
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : t x = b <;> simp [hx, mul_sub]
  rw [h, h, mass_keep p k t hp hk, mass_keep p k t hp hk]
  simp [min_comm]

lemma constant_keep (p : H → ℝ) (k : H → Y → ℝ) (t : H → Bool)
    (hs : Covariant p k t) (x x' : H) :
    (∑ z, keep p k t x z) = ∑ z, keep p k t x' z := by
  obtain ⟨e,r,hex,he,hb,hk⟩ := hs x x'
  apply Fintype.sum_equiv r
  intro z
  have mass_eq (b c : Bool) (h : ∀ v, t v = b ↔ t (e v) = c) :
      mass p k t b z = mass p k t c (r z) := by
    apply Fintype.sum_equiv e
    intro v
    simp only [h v, he v, hk v z]
  have hna (v : H) : t v = !(t x) ↔ t (e v) = !(t x') := by
    have hn := not_congr (hb v)
    simpa only [Bool.eq_not_iff] using hn
  unfold keep
  rw [hk x z, hex, mass_eq _ _ hb, mass_eq _ _ hna]

lemma keep_total (p : H → ℝ) (k : H → Y → ℝ) (t : H → Bool)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) (hk : ∀ x z, 0 ≤ k x z)
    (hs : Covariant p k t) (x : H) :
    (∑ z, keep p k t x z) = bias p k t := by
  calc
    _ = (∑ v, p v) * ∑ z, keep p k t x z := by rw [h1, one_mul]
    _ = ∑ v, p v * ∑ z, keep p k t v z * (fun (_ : Bool) (_ : Y) => (1:ℝ)) (t v) z := by
      rw [sum_mul]
      apply sum_congr rfl
      intro v _
      simp [constant_keep p k t hs x v]
    _ = _ := by
      rw [pair_disintegrate p (keep p k t) t (fun _ _ => 1)]
      apply sum_congr rfl
      intro z _
      rw [mass_keep p k t hp hk, mass_keep p k t hp hk]
      simp only [mul_one, Bool.not_true, Bool.not_false]
      rcases le_total (mass p k t true z) (mass p k t false z) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h, min_eq_right h]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h, min_eq_left h]
        ring


/-- No auxiliary mask or erasure assumptions remain. For a fair target,
bias is exactly the total variation between the two conditional laws.
The function f is the centred local probability of being correct on a
specified target. For binary output the two scores sum to zero. -/
theorem binary_agreement (p : H → ℝ) (k : I → H → Y → ℝ) (t : H → Bool)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (hk : ∀ i x, ∑ z, k i x z = 1)
    (hn : ∀ i x z, 0 ≤ k i x z)
    (hs : ∀ i, Covariant p (k i) t)
    (g : H → (I → Y) → ℝ) (f : I → Bool → Y → ℝ)
    (hg : ∀ x y, g x y ≤ 1)
    (hlocal : ∀ i x y, g x y ≤ f i (t x) (y i))
    (hf : ∀ i y, f i true y + f i false y = 0) :
    score p g k ≤ ∏ i, bias p (k i) t := by
  apply agreement p k (fun i => keep p (k i) t) (fun i => bias p (k i) t)
      (fun i => sum_nonneg (fun _ _ => abs_nonneg _)) hp h1 hk
      (fun i => keep_total p (k i) t hp h1 (hn i) (hs i))
      (fun i x z => (keep_bounds p (k i) t hp (hn i) x z).1)
      (fun i x z => (keep_bounds p (k i) t hp (hn i) x z).2)
      g (fun i x => f i (t x)) hg hlocal
  exact fun i => fair_erased p (k i) (keep p (k i) t) t (f i)
    (hf i) (common_equal p (k i) t hp (hn i))


/-! Microscopically, the hidden space consists of signs on vertices.
At one reader the tape consists of observable flags and signed
comparisons. An arbitrary joint law on the reader's flags and error signs
is allowed. Different readers have independent noise given all spins. -/
variable {V E A : Type}
abbrev Spins (V : Type) := V → Bool
abbrev Tape (E A : Type) := E → A × Bool

def change (c : Spins V) : Spins V ≃ Spins V where
  toFun x := fun v => x v ^^ c v
  invFun x := fun v => x v ^^ c v
  left_inv x := by funext v; dsimp; cases x v <;> cases c v <;> rfl
  right_inv x := by funext v; dsimp; cases x v <;> cases c v <;> rfl

def link (l : V × V) (x : Spins V) : Bool := x l.1 ^^ x l.2

def tapeChange (edge : E → V × V) (x : Spins V) : Tape E A ≃ Tape E A where
  toFun z := fun e => ((z e).1, (z e).2 ^^ link (edge e) x)
  invFun z := fun e => ((z e).1, (z e).2 ^^ link (edge e) x)
  left_inv z := by
    funext e
    dsimp
    cases (z e) with
    | mk a b => cases b <;> cases link (edge e) x <;> rfl
  right_inv z := by
    funext e
    dsimp
    cases (z e) with
    | mk a b => cases b <;> cases link (edge e) x <;> rfl

lemma link_change (l : V × V) (x c : Spins V) :
    link l (change c x) = (link l x ^^ link l c) := by
  change ((x l.1 ^^ c l.1) ^^ (x l.2 ^^ c l.2)) =
    ((x l.1 ^^ x l.2) ^^ (c l.1 ^^ c l.2))
  cases x l.1 <;> cases x l.2 <;> cases c l.1 <;> cases c l.2 <;> rfl

lemma link_eq (l : V × V) (x v c : Spins V) :
    link l v = link l x ↔ link l (change c v) = link l (change c x) := by
  rw [link_change, link_change]
  cases link l v <;> cases link l x <;> cases link l c <;> decide

lemma change_both (edge : E → V × V) (x c : Spins V) (z : Tape E A) :
    tapeChange edge x z = tapeChange edge (change c x) (tapeChange edge c z) := by
  funext e
  change ((z e).1, (z e).2 ^^ link (edge e) x) =
    ((z e).1, ((z e).2 ^^ link (edge e) c) ^^ link (edge e) (change c x))
  rw [link_change]
  cases (z e).2 <;> cases link (edge e) x <;> cases link (edge e) c <;> rfl

def experiment (edge : E → V × V) (noise : Tape E A → ℝ) (x : Spins V) (z : Tape E A) :=
  noise (tapeChange edge x z)

lemma microscopic_symmetry (l : V × V) (edge : E → V × V)
    (noise : Tape E A → ℝ) (w : ℝ) :
    Covariant (fun _ => w) (experiment edge noise) (link l) := by
  intro x x'
  let c : Spins V := fun v => x v ^^ x' v
  have he : change c x = x' := by
    funext v
    change (x v ^^ (x v ^^ x' v)) = x' v
    cases x v <;> cases x' v <;> rfl
  refine ⟨change c, tapeChange edge c, he, fun _ => rfl, ?_, ?_⟩
  · intro v
    simpa only [he] using link_eq l x v c
  · intro v z
    exact congrArg noise (change_both edge v c z)

variable [Fintype V] [Fintype E] [Fintype A] [DecidableEq V] [DecidableEq E]
def prior (V : Type) [Fintype V] [DecidableEq V] (_ : Spins V) : ℝ := (Fintype.card (Spins V) : ℝ)⁻¹

/-- One arbitrary finite network, any number of readers, any assigned
edges per reader with repeated edges permitted as separate measurements.
The complete upper bound uses only microscopic laws and response constraints. -/
theorem network_agreement (l : V × V) (edge : I → E → V × V)
    (noise : I → Tape E A → ℝ)
    (hn : ∀ i z, 0 ≤ noise i z) (h1 : ∀ i, ∑ z, noise i z = 1)
    (g : Spins V → (I → Tape E A) → ℝ) (f : I → Bool → Tape E A → ℝ)
    (hg : ∀ x y, g x y ≤ 1)
    (hlocal : ∀ i x y, g x y ≤ f i (link l x) (y i))
    (hf : ∀ i y, f i true y + f i false y = 0) :
    score (prior V) g (fun i => experiment (edge i) (noise i)) ≤
    ∏ i, bias (prior V) (experiment (edge i) (noise i)) (link l) := by
  apply binary_agreement (prior V) (fun i => experiment (edge i) (noise i)) (link l)
      (fun _ => by unfold prior; positivity) _ _
      (fun i x z => hn i _) (fun i => microscopic_symmetry l (edge i) (noise i) _)
      g f hg hlocal hf
  · simp [prior]
  · intro i x
    calc
      _ = ∑ z, noise i z := Fintype.sum_equiv (tapeChange (edge i) x) _ _ (fun _ => rfl)
      _ = 1 := h1 i

end Emergence.Records
