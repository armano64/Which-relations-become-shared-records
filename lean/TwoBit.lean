import CertTwo
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp

/-!
Bound for the two-fold binary symmetric channel game. The chosen
normalization uses a sum over the four secret values, not their mean.
A strategy is relaxed to its array of vectors. Within each question
these form orthogonal decompositions of a common unit vector. Cross
inner products are the conditional joint response probabilities.
-/

noncomputable section
namespace Emergence.TwoBit
open Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def mat (m : ZM) : M := fun i j => m i j
def liftK (k : ZK) : K := fun d => mat (k d)

lemma spec_z (k : ZK) (s : Q) : mat (dotZ k s) = spec (liftK k) s := by
  ext i j
  simp [mat, dotZ, spec, sign, liftK, Fin.sum_univ_four]

lemma kernel_minus (r s : Q) (x : Q → H) (hx : s ≠ 0 → ∑ i, x i = 0) :
    0 ≤ qf (mat (row r) - spec (liftK (kernelZ r)) s) x := by
  let v : M := mat (row r) - spec (liftK (kernelZ r)) s
  have heq : qf v x = qf (mat (minusZ r s)) x := by
    by_cases hs : s = 0
    · have e : v = mat (minusZ r s) := by
        dsimp [v]
        rw [← spec_z]
        ext i j
        simp [mat, minusZ, hs]
      rw [e]
    · have e : reduced v = mat (minusZ r s) := by
        dsimp [v]
        rw [← spec_z]
        ext i j
        simp [mat, reduced, minusZ, hs, kill]
      rw [← e, zero_sum _ _ (hx hs)]
  change 0 ≤ qf v x
  rw [heq]
  have e : mat (minusZ r s) =
      (fun i j => (coeffR r s:ℝ) * direction s i * direction s j) := by
    ext i j
    simp [mat, minus_z]
  rw [e]
  exact outer_nonneg (fun i => direction s i) _ x
    (by exact_mod_cast (coefs_z r s).2.2.2.2)

lemma kernel_plus (r s : Q) (x : Q → H) (hx : ∑ i, x i = 0) :
    0 ≤ qf (mat (row r) + spec (liftK (kernelZ r)) s) x := by
  have e : reduced (mat (row r) + spec (liftK (kernelZ r)) s) = mat (plusZ r s) := by
    rw [← spec_z]
    ext i j
    simp [reduced, mat, plusZ, kill]
  rw [← zero_sum _ x hx, e]
  have e' : mat (plusZ r s) = (fun i j =>
      2*(A r:ℝ) * one i * one j + (coeffM r s:ℝ) * both i * both j +
      (coeffN r s:ℝ) * diff i * diff j + 2*(E r:ℝ) * last i * last j) := by
    ext i j
    simp [mat, plus_z]
  rw [e', qf_add, qf_add, qf_add]
  obtain ⟨ha,he,hm,hn,_⟩ := coefs_z r s
  apply add_nonneg
  · apply add_nonneg
    · apply add_nonneg
      · exact outer_nonneg (fun i => one i) _ x (by positivity)
      · exact outer_nonneg (fun i => both i) _ x (by exact_mod_cast hm)
    · exact outer_nonneg (fun i => diff i) _ x (by exact_mod_cast hn)
  · exact outer_nonneg (fun i => last i) _ x (by positivity)

structure Strategy (ψ : H) (a b : V H) : Prop where
  left : ArrayLaw a ψ
  right : ArrayLaw b ψ
  joint : ∀ u v i j, 0 ≤ ⟪a u i,b v j⟫_ℝ

theorem generator (r : Q) (ψ : H) (a b : V H) (hs : Strategy ψ a b) :
    bil (liftK (reward r)) a b ≤ 4 * cost r := by
  have he (d i j) : liftK (reward r) d i j ≤ liftK (kernelZ r) d i j := by
    simp only [liftK,mat]
    exact_mod_cast reward_le r d i j
  have hsym (d i j) : liftK (kernelZ r) d i j = liftK (kernelZ r) d j i :=
    congrArg Int.cast (symm_z r d i j)
  have hdiag (i) : mat (row r) i i = (cost r:ℝ) := congrArg Int.cast (diag_z r i)
  exact (monotone_score _ _ he a b hs.joint).trans
      (joint_upper _ _ _ hdiag hsym ψ a b hs.left hs.right (kernel_minus r) (kernel_plus r))

def mix (v : Q → ℝ) : K := fun d i j => ∑ r, v r * (reward r d i j : ℝ)

lemma mix_value (v : Q → ℝ) (a b : V H) :
    bil (mix v) a b = ∑ r, v r * bil (liftK (reward r)) a b := by
  simp only [bil, mix, liftK, mat, Fin.sum_univ_four (fun r => v r * _), add_mul,
    sum_add_distrib, mul_assoc, ← mul_sum]

lemma mix_upper (v : Q → ℝ) (hv : ∀ r, 0 ≤ v r)
    (ψ : H) (a b : V H) (hs : Strategy ψ a b) :
    bil (mix v) a b ≤ ∑ r, v r * (4 * cost r) := by
  rw [mix_value]
  exact sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (generator r ψ a b hs) (hv r))



/-- Relative outputs i and j agree as absolute guesses exactly when their
sum equals the difference of the two questions. -/
def scaled (t : ℝ) : K := fun d i j =>
  if add i j = d then t^(wt i + wt j) else 0

def coeffs (t u : ℝ) : Q → ℝ :=
  ![(u+t^2-1/2)/2, (1/2-u)/2, t^3/2, (1-2*t^2-4*t^3)/2]

lemma v2 {α : Type} (a b c d : α) : (![a,b,c,d] : Q → α) 2 = c := rfl
lemma v3 {α : Type} (a b c d : α) : (![a,b,c,d] : Q → α) 3 = d := rfl

lemma row_weights (t u : ℝ) (n : ℕ) (hn : n ≤ 4) :
    (∑ r, coeffs t u r * (wtPair r n:ℝ)) =
      if n = 0 then 1 else if n = 1 then u else if n = 2 then t^2 else
      if n = 3 then t^3 else 1 - 2*t^2 - 4*t^3 := by
  rw [Fin.sum_univ_four]
  interval_cases n <;> norm_num [coeffs, wtPair, A, B, C, D, E, v2, v3] <;> ring

lemma reward_weights (t u : ℝ) (hu : t ≤ u)
    (htop : 2*t^2 + 4*t^3 + t^4 ≤ 1) (d i j : Q) :
    scaled t d i j ≤ mix (coeffs t u) d i j := by
  have h (v : Q) : wt v ≤ 2 := by revert v; decide
  have hw : wt i + wt j ≤ 4 := Nat.add_le_add (h i) (h j)
  unfold scaled mix reward
  by_cases e : add i j = d
  · simp only [if_pos e, row_weights t u _ hw]
    generalize wt i + wt j = n at *
    interval_cases n <;> norm_num <;> linarith
  · simp [e]

lemma cost_weights (t u : ℝ) :
    (∑ r, coeffs t u r * (4 * (cost r:ℝ))) = 2 + 4*u + 4*t^2 := by
  norm_num [Fin.sum_univ_four, coeffs, cost, A, excess, v2, v3]
  ring

/-- Exact bound valid on the middle piece and by increasing the
linear coefficient also in the low-noise regime. -/
theorem low_middle (t u : ℝ) (ht : 0 ≤ t) (hu : t ≤ u) (hu' : u ≤ 1/2)
    (hc : 1/2 ≤ u + t^2) (htop : 2*t^2 + 4*t^3 + t^4 ≤ 1)
    (ψ : H) (a b : V H) (hs : Strategy ψ a b) :
    bil (scaled t) a b ≤ 2 + 4*u + 4*t^2 := by
  have hv : ∀ r, 0 ≤ coeffs t u r := by
    intro r
    fin_cases r <;> norm_num [coeffs] <;> nlinarith [sq_nonneg (t^2), pow_nonneg ht 3]
  rw [← cost_weights]
  exact (monotone_score _ _ (reward_weights t u hu htop) a b hs.joint).trans
    (mix_upper _ hv ψ a b hs)

theorem first_piece (t : ℝ) (ht : 0 ≤ t) (hu : t+t^2 ≤ 1/2)
    (ψ : H) (a b : V H) (hs : Strategy ψ a b) : bil (scaled t) a b ≤ 4 := by
  have h : t ≤ 2/5 := by nlinarith
  have htop : 2*t^2 + 4*t^3 + t^4 ≤ 1 := by
    linarith [pow_le_pow_left₀ ht h 2, pow_le_pow_left₀ ht h 3, pow_le_pow_left₀ ht h 4]
  have hb := low_middle t (1/2-t^2) ht (by linarith) (by nlinarith)
    (by linarith) htop ψ a b hs
  linarith

theorem second_piece (t : ℝ) (ht : 0 ≤ t) (hu : 1/2 ≤ t+t^2)
    (htop : 2*t^2+4*t^3+t^4 ≤ 1) (ψ : H) (a b : V H) (hs : Strategy ψ a b) :
    bil (scaled t) a b ≤ 1 + (1+2*t)^2 := by
  have h : t ≤ 1/2 := by
    by_contra! hh
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hh.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hh.le 3,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hh.le 4]
  linarith [low_middle t t ht le_rfl h hu htop ψ a b hs]

end Emergence.TwoBit
