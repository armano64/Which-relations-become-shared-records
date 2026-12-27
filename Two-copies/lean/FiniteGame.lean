import Probability
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
An explicit reduction from finite-dimensional complex density matrices and
arbitrary local POVMs to the entangled value bound. The Hilbert space is
the space of complex matrices, with the real part of the Hilbert-Schmidt
inner product. The state vector is the nonnegative square root of the density.
No hypothesis about rank, purity, conditional outputs or symmetry of the two
measurements is imposed.
-/

noncomputable section
namespace Emergence.TwoBit
open scoped MatrixOrder ComplexOrder Kronecker InnerProductSpace
open Matrix Finset
set_option maxHeartbeats 1200000

abbrev Mat (n : Type) := Matrix n n ℂ
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

structure State (n : Type) [Fintype n] where
  rho : Mat n
  positive : rho.PosSemidef
  mass : rho.trace = 1

/-- E u x is the effect for *absolute* answer x when the input is u. -/
structure POVM (n : Type) [Fintype n] [DecidableEq n] where
  E : Q → Q → Mat n
  positive : ∀ u x, (E u x).PosSemidef
  total : ∀ u, ∑ x, E u x = 1

/-- Joint probability of returning (x,x) conditional on (u,v). -/
def diagonalBorn (r : State (m × n)) (A : POVM m) (B : POVM n)
    (u v x : Q) : ℝ :=
  (trace (r.rho * (A.E u x ⊗ₖ B.E v x))).re

section HS
local instance hsNorm : NormedAddCommGroup (Mat n) :=
  (PosDef.one (n := n) (R := ℂ)).matrixNormedAddCommGroup
local instance hsComplex : InnerProductSpace ℂ (Mat n) :=
  (PosDef.one (n := n) (R := ℂ)).matrixInnerProductSpace
local instance hsReal : InnerProductSpace ℝ (Mat n) :=
  InnerProductSpace.complexToReal

lemma hsProduct (X Y : Mat n) : ⟪X,Y⟫_ℝ = (trace (Y * Xᴴ)).re := by
  change (trace (Y * (1 : Mat n) * Xᴴ)).re = _
  rw [mul_one]

lemma rootHermitian (X : Mat n) : (CFC.sqrt X)ᴴ = CFC.sqrt X :=
  (CFC.sqrt_nonneg X).posSemidef.isHermitian.eq

lemma unitState (r : State n) :
    ⟪CFC.sqrt r.rho,CFC.sqrt r.rho⟫_ℝ = 1 := by
  rw [hsProduct, rootHermitian, CFC.sqrt_mul_sqrt_self _ r.positive.nonneg,
    r.mass, Complex.one_re]

def leftAction (T : Mat n) : Mat n →ₗ[ℝ] Mat n where
  toFun X := T * X
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

lemma hsSymm (T : Mat n) (h : Tᴴ = T) (X Y : Mat n) :
    ⟪leftAction T X, Y⟫_ℝ = ⟪X, leftAction T Y⟫_ℝ := by
  rw [hsProduct, hsProduct]
  change (trace (Y * (T * X)ᴴ)).re = (trace (T * Y * Xᴴ)).re
  rw [conjTranspose_mul, h, ← Matrix.mul_assoc, trace_mul_cycle]

def roots (S : Q → Q → Mat n) (hS : ∀ u i, (S u i)ᴴ = S u i)
    (h : ∀ u, ∑ i, S u i * S u i = 1) : Measurement (Mat n) where
  root u i := leftAction (S u i)
  symm u i := hsSymm _ (hS u i)
  complete u X := by
    change (∑ i, S u i * (S u i * X)) = X
    simp_rw [← Matrix.mul_assoc]
    rw [← Finset.sum_mul, h, one_mul]

lemma reindexPOVM (A : POVM n) (u : Q) : (∑ i, A.E u (add u i)) = 1 :=
  (Fintype.sum_equiv (flip u) (fun i => A.E u (add u i)) (A.E u)
      (fun _ => rfl)).trans (A.total u)

def Alice (A : POVM m) (n : Type) [Fintype n] [DecidableEq n] :
    Measurement (Mat (m × n)) :=
  roots (fun u i => CFC.sqrt (A.E u (add u i)) ⊗ₖ (1 : Mat n))
    (by intros; rw [conjTranspose_kronecker, rootHermitian, conjTranspose_one])
    (by
      intro u
      simp_rw [← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self _ (A.positive _ _).nonneg,
        one_mul]
      have s := reindexPOVM A u
      rw [Fin.sum_univ_four] at s ⊢
      rw [← add_kronecker, ← add_kronecker, ← add_kronecker, s, one_kronecker_one])

def Bob (m : Type) [Fintype m] [DecidableEq m] (B : POVM n) :
    Measurement (Mat (m × n)) :=
  roots (fun v j => (1 : Mat m) ⊗ₖ CFC.sqrt (B.E v (add v j)))
    (by intros; rw [conjTranspose_kronecker, rootHermitian, conjTranspose_one])
    (by
      intro v
      simp_rw [← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self _ (B.positive _ _).nonneg,
        one_mul]
      have s := reindexPOVM B v
      rw [Fin.sum_univ_four] at s ⊢
      rw [← kronecker_add, ← kronecker_add, ← kronecker_add, s, one_kronecker_one])

lemma separate (A : POVM m) (B : POVM n) : LocalPair (Alice A n) (Bob m B) := by
  intro u v i j X
  let R := CFC.sqrt (A.E u (add u i))
  let S := CFC.sqrt (B.E v (add v j))
  change (R ⊗ₖ (1 : Mat n)) * (((1 : Mat m) ⊗ₖ S) * X) =
      ((1 : Mat m) ⊗ₖ S) * ((R ⊗ₖ (1 : Mat n)) * X)
  simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, one_mul, mul_one]

lemma aliceEffect (A : POVM m) (u i : Q) (X : Mat (m × n)) :
    effect (Alice A n) u i X = (A.E u (add u i) ⊗ₖ (1 : Mat n)) * X := by
  let R := CFC.sqrt (A.E u (add u i)) ⊗ₖ (1 : Mat n)
  change R * (R * X) = _
  unfold R
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, one_mul,
    CFC.sqrt_mul_sqrt_self _ (A.positive _ _).nonneg]

lemma bobEffect (B : POVM n) (v j : Q) (X : Mat (m × n)) :
    effect (Bob m B) v j X = ((1 : Mat m) ⊗ₖ B.E v (add v j)) * X := by
  let S := (1 : Mat m) ⊗ₖ CFC.sqrt (B.E v (add v j))
  change S * (S * X) = _
  unfold S
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, one_mul,
    CFC.sqrt_mul_sqrt_self _ (B.positive _ _).nonneg]

lemma traceReduction (r : State (m × n)) (A : POVM m) (B : POVM n) (u v x : Q) :
    born (Alice A n) (Bob m B) (CFC.sqrt r.rho) u v (add u x) (add v x) =
      diagonalBorn r A B u v x := by
  rw [← born_inner _ _ (separate A B), aliceEffect, bobEffect, invol, invol, hsProduct,
    conjTranspose_mul, rootHermitian, conjTranspose_kronecker, (A.positive u x).isHermitian.eq,
    conjTranspose_one, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt r.rho),
    CFC.sqrt_mul_sqrt_self _ r.positive.nonneg]
  unfold diagonalBorn
  rw [trace_mul_comm, Matrix.mul_assoc, ← mul_kronecker_mul, mul_one, one_mul]

lemma tensorUpper (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (r : State (m × n)) (A : POVM m) (B : POVM n) :
    win p (diagonalBorn r A B) ≤ optimum p := by
  have h : 0 < 1-p := by linarith
  obtain ⟨f,hf,upper⟩ := optimal_measurement (H := Mat (m × n)) (p/(1-p))
    (div_nonneg hp h.le) ((div_le_one h).mpr (by linarith))
  have bound := upper (Alice A n) (Bob m B) (separate A B) _ (unitState r)
  rw [hf, formula_equiv p hp', prob_equiv p hp'] at bound
  simp only [traceReduction] at bound
  exact bound
end HS

/-- Deterministic responses are legal POVMs in every positive dimension. -/
def deterministic (n : Type) [Fintype n] [DecidableEq n] (f : Q → Q) : POVM n where
  E u x := if f u = x then 1 else 0
  positive _ _ := by split; exact PosSemidef.one; exact PosSemidef.zero
  total _ := by simp

lemma embeds (r : State (m × n)) (f g : Q → Q) :
    diagonalBorn r (deterministic m f) (deterministic n g) = agreed f g := by
  funext u v x
  by_cases h : f u = x <;> by_cases k : g v = x <;>
    simp [diagonalBorn, deterministic, agreed, h, k, r.mass]

def trivialState : State (Unit × Unit) where
  rho := 1
  positive := PosSemidef.one
  mass := by simp

/-- For each bit-flip probability there is one deterministic rule with
the advertised value. It beats or ties every pair of classical rules and
all finite-dimensional complex strategies. It can itself be played in
local dimension one. -/
theorem conjecture_4_4 (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    ∃ f : Q → Q,
      win p (agreed f f) = optimum p ∧
      (∀ g h : Q → Q, win p (agreed g h) ≤ win p (agreed f f)) ∧
      (∀ {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j],
        ∀ (r : State (i × j)) (A : POVM i) (B : POVM j),
          win p (diagonalBorn r A B) ≤ win p (agreed f f)) ∧
      (∃ (r : State (Unit × Unit)) (A B : POVM Unit),
        win p (diagonalBorn r A B) = optimum p) := by
  have h : 0 < 1-p := by linarith
  obtain ⟨f,hf,_⟩ := optimal_measurement (H := ℝ) (p/(1-p))
    (div_nonneg hp h.le) ((div_le_one h).mpr (by linarith))
  rw [classical_equiv p hp', formula_equiv p hp'] at hf
  refine ⟨f,hf,?_,?_,?_⟩
  · intro g k
    rw [hf, ← embeds trivialState g k]
    exact tensorUpper p hp hp' _ _ _
  · intro i j _ _ _ _ r A B
    rw [hf]
    exact tensorUpper p hp hp' r A B
  · refine ⟨trivialState,deterministic Unit f,deterministic Unit f,?_⟩
    rw [embeds, hf]

end Emergence.TwoBit
