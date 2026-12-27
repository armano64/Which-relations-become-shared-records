import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Finite numerical certificate for the one-snapshot and three-snapshot
comparison. The mathematical reduction to the erasure recursion, the
availability probabilities and the union bound is in the paper.
-/
noncomputable section
namespace Emergence.Turnover

def next (x : ℝ) : ℝ := 1 - (1 - x^2)^2

def reveal : ℕ → ℝ
  | 0 => 3 / 5
  | n+1 => next (reveal n)

lemma step {j : ℕ} {a b : ℝ}
    (ha : 0 ≤ reveal j ∧ reveal j ≤ a) (hu : a ≤ 1) (hb : next a ≤ b) :
    0 ≤ reveal (j+1) ∧ reveal (j+1) ≤ b := by
  rw [reveal]
  obtain ⟨hl, hr⟩ := ha
  have hA : (reveal j)^2 ≤ a^2 := by gcongr
  have hB : a^2 ≤ (1:ℝ)^2 := by
    have : 0 ≤ a := hl.trans hr
    gcongr
  constructor
  · unfold next
    have h1 : 0 ≤ 1 - (reveal j)^2 := by linarith
    have h2 : 1 - (reveal j)^2 ≤ 1 := by nlinarith
    nlinarith
  · apply le_trans _ hb
    unfold next
    have h1 : 0 ≤ 1 - a^2 := by linarith
    have h2 : 1 - a^2 ≤ 1 - (reveal j)^2 := by linarith
    nlinarith

theorem single_snapshot : reveal 13 / 2 < (5:ℝ) / 10^18 := by
  have h0 : 0 ≤ reveal 0 ∧ reveal 0 ≤ 3/5 := by norm_num [reveal]
  have h1 := step (b := 59040/100000) h0 (by norm_num) (by norm_num [next])
  have h2 := step (b := 57565/100000) h1 (by norm_num) (by norm_num [next])
  have h3 := step (b := 55294/100000) h2 (by norm_num) (by norm_num [next])
  have h4 := step (b := 51801/100000) h3 (by norm_num) (by norm_num [next])
  have h5 := step (b := 46467/100000) h4 (by norm_num) (by norm_num [next])
  have h6 := step (b := 38522/100000) h5 (by norm_num) (by norm_num [next])
  have h7 := step (b := 27477/100000) h6 (by norm_num) (by norm_num [next])
  have h8 := step (b := 15/100) h7 (by norm_num) (by norm_num [next])
  have h9 := step (b := (3/10)^2/2) h8 (by norm_num) (by norm_num [next])
  have h10 := step (b := (3/10)^4/2) h9 (by norm_num) (by norm_num [next])
  have h11 := step (b := (3/10)^8/2) h10 (by norm_num) (by norm_num [next])
  have h12 := step (b := (3/10)^16/2) h11 (by norm_num) (by norm_num [next])
  have h13 := step (b := (3/10)^32/2) h12 (by norm_num) (by norm_num [next])
  have hu : reveal 13 ≤ (3/10)^32/2 := h13.2
  linarith only [hu]

def avail (k : ℕ) : ℝ :=
  let v : ℝ := 3/5 * (1-(2/5)^k)
  1 - (1 - (1 - (1-v)^2)^2)^2

def overlap : ℝ :=
  1 - avail 3 + Real.sqrt (1 - (499/500)^4) * (avail 2 - avail 1) +
    Real.sqrt (1 - (499/500)^8) * (avail 3 - avail 2)

theorem block_certificate : overlap < 151/1000 := by
  have a : Real.sqrt (1 - (499/500)^4) ≤ 90/1000 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have b : Real.sqrt (1 - (499/500)^8) ≤ 127/1000 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hab : 0 ≤ avail 2 - avail 1 := by norm_num [avail]
  have hbc : 0 ≤ avail 3 - avail 2 := by norm_num [avail]
  unfold overlap
  apply lt_of_le_of_lt (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right a hab)) (mul_le_mul_of_nonneg_right b hbc))
  norm_num [avail]


def overlapTwo : ℝ :=
  1 - avail 2 + Real.sqrt (1 - (499/500)^4) * (avail 2 - avail 1)

theorem two_block_certificate : overlapTwo < 208/1000 := by
  have a : Real.sqrt (1 - (499/500)^4) ≤ 90/1000 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hab : 0 ≤ avail 2 - avail 1 := by norm_num [avail]
  unfold overlapTwo
  apply lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right a hab))
  norm_num [avail]

/-- Pointwise refinement for an erasure or any other binary experiment. -/
theorem series_majorant {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    Real.sqrt (1 - (1-x^2)*(1-y^2)) ≤ 1 - (1-x)*(1-y) := by
  have h : 0 ≤ 2*x*y*(1-x)*(1-y) := by
    have h1 : 0 ≤ 1-x := by linarith
    have h2 : 0 ≤ 1-y := by linarith
    positivity
  apply Real.sqrt_le_iff.mpr
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx') hy]
  · nlinarith only [h]

def quad (x : ℝ) := (2*x - x^2)^2

lemma lift_step {z : ℕ → ℝ} (h : ∀ n, z (n+1) ≤ quad (z n))
    (hn : ∀ n, 0 ≤ z n) {n : ℕ} {a b : ℝ}
    (ha : z n ≤ a) (hb : a ≤ 1) (hc : quad a ≤ b) : z (n+1) ≤ b := by
  apply (h n).trans
  apply le_trans _ hc
  have h1 : 0 ≤ z n := hn n
  have h2 : 0 ≤ 2 * z n - z n^2 := by nlinarith
  have h3 : 2 * z n - z n^2 ≤ 2 * a - a^2 := by nlinarith
  unfold quad
  gcongr

theorem two_snapshots (z : ℕ → ℝ) (hn : ∀ n, 0 ≤ z n)
    (h0 : z 0 ≤ overlapTwo) (h : ∀ n, z (n+1) ≤ quad (z n)) :
    2 * 32^2 * z 6 / 2 < (1:ℝ)/10^7 := by
  have a0 := h0.trans two_block_certificate.le
  have a1 := lift_step h hn (b := 694661/5000000) a0 (by norm_num) (by norm_num [quad])
  have a2 := lift_step h hn (b := 1671361/25000000) a1 (by norm_num) (by norm_num [quad])
  have a3 := lift_step h hn (b := 835141/50000000) a2 (by norm_num) (by norm_num [quad])
  have a4 := lift_step h hn (b := 34293/31250000) a3 (by norm_num) (by norm_num [quad])
  have a5 := lift_step h hn (b := 1202913/250000000000) a4 (by norm_num) (by norm_num [quad])
  have a6 := lift_step h hn (b := 4630377/50000000000000000) a5 (by norm_num) (by norm_num [quad])
  linarith only [a6]

theorem three_snapshots (z : ℕ → ℝ) (hn : ∀ n, 0 ≤ z n)
    (h0 : z 0 ≤ overlap) (h : ∀ n, z (n+1) ≤ quad (z n)) :
    3 * 32^2 * z 6 / 2 < (6:ℝ)/10^15 := by
  have a0 := h0.trans block_certificate.le
  have a1 := lift_step h hn (b := 7795209/100000000) a0 (by norm_num) (by norm_num [quad])
  have a2 := lift_step h hn (b := 2244833/100000000) a1 (by norm_num) (by norm_num [quad])
  have a3 := lift_step h hn (b := 394143/200000000) a2 (by norm_num) (by norm_num [quad])
  have a4 := lift_step h hn (b := 387607/25000000000) a3 (by norm_num) (by norm_num [quad])
  have a5 := lift_step h hn (b := 9615159/10000000000000000) a4 (by norm_num) (by norm_num [quad])
  have a6 := lift_step h hn (b := 924513/250000000000000000000000) a5 (by norm_num) (by norm_num [quad])
  linarith only [a6]

end Emergence.Turnover
