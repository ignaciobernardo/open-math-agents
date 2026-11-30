import OMAStatements.S_arxiv_2005_03128
import Mathlib

open Polynomial
open OMA.S_arxiv_2005_03128

namespace OMA.P_arxiv_2005_03128

lemma dM_monomial (a c : ℤ) (n : ℕ) :
    dM a (C c * X ^ n) = C (c * ((n : ℤ) + a)) * X ^ (n + 1) := by
  unfold dM d
  rw [derivative_C_mul_X_pow]
  rcases n with _ | n
  · simp; ring
  · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, map_mul, map_add, map_natCast,
      map_one]
    ring

lemma iter_eq (a : ℤ) (ℓ k : ℕ) :
    (dM a)^[k] (X ^ ℓ) = C ((ascPochhammer ℤ k).eval ((ℓ : ℤ) + a)) * X ^ (ℓ + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, dM_monomial, ascPochhammer_succ_eval]
    congr 2
    push_cast; ring

lemma coeff_eq (a : ℤ) (ℓ k : ℕ) :
    (ascPochhammer ℤ k).eval ((ℓ : ℤ) + a)
      = (k.factorial : ℤ) * Ring.choose ((ℓ : ℤ) + k + a - 1) k := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose ((ℓ : ℤ) + k + a - 1) k
  rw [← eval_eq_smeval, descPochhammer_eval_eq_ascPochhammer, nsmul_eq_mul] at h1
  rw [← h1]
  congr 1
  ring

end OMA.P_arxiv_2005_03128

open OMA.P_arxiv_2005_03128

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_03128.main := by
  intro a ℓ k
  rw [iter_eq, coeff_eq]
