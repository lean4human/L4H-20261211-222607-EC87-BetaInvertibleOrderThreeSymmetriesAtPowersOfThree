import Mathlib

namespace EC87
open Matrix

variable {R : Type*} [CommRing R]
abbrev M2 (R : Type*) := Matrix (Fin 2) (Fin 2) R
abbrev M4 (R : Type*) := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R

def J : M2 R := !![0, 1; -1, 0]
def T (g : M2 R) : M4 R := fromBlocks (-g) (-(g * J)) (-(J * g)) 0

theorem J_sq : (J : M2 R) * J = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

theorem J_det : (J : M2 R).det = 1 := by
  simp [J, Matrix.det_fin_two]

theorem T_sq (g : M2 R) : T g * T g = fromBlocks 0 (g ^ 2 * J) (J * g ^ 2) (J * g ^ 2 * J) := by
  simp only [T, fromBlocks_multiply, neg_mul_neg, mul_zero, zero_mul, add_zero, pow_two]
  rw [show (g * J) * (J * g) = -(g * g) by rw [mul_assoc, ← mul_assoc J J g, J_sq, neg_mul, one_mul, mul_neg]]
  rw [add_neg_cancel]
  simp only [mul_assoc]

theorem T_cube (g : M2 R) (h : g ^ 3 = 1) : T g ^ 3 = 1 := by
  rw [pow_succ, pow_two, T_sq, T, fromBlocks_multiply]
  simp only [zero_mul, mul_zero, add_zero, mul_neg]
  have h' : g ^ 2 * g = 1 := by simpa [pow_succ] using h
  have hh : (g ^ 2 * J) * (J * g) = -1 := by
    rw [mul_assoc, ← mul_assoc J J g, J_sq, neg_mul, one_mul, mul_neg, h']
  rw [hh, neg_neg]
  have hleft : (J * g ^ 2) * g = J := by rw [mul_assoc, h', mul_one]
  rw [hleft]
  have hright : (J * g ^ 2 * J) * (J * g) = -J := by
    rw [mul_assoc, ← mul_assoc J J g, J_sq, neg_mul, one_mul, mul_neg, hleft]
  rw [hright, neg_neg, neg_add_cancel]
  rw [← mul_assoc (J * g ^ 2) g J, hleft, J_sq, neg_neg]
  simp [fromBlocks_one]

theorem T_preserves (g : M2 R) (h : g.det = 1) (v : Fin 2 ⊕ Fin 2 → R) :
    (T g *ᵥ v) (Sum.inl 0) * (T g *ᵥ v) (Sum.inr 0) +
    (T g *ᵥ v) (Sum.inl 1) * (T g *ᵥ v) (Sum.inr 1) =
    v (Sum.inl 0) * v (Sum.inr 0) + v (Sum.inl 1) * v (Sum.inr 1) := by
  simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.vecMul, J]
  rw [Matrix.det_fin_two] at h
  linear_combination (v (Sum.inl 0) * v (Sum.inr 0) + v (Sum.inl 1) * v (Sum.inr 1)) * h

theorem T_units (g : M2 R) (h : g.det = 1) :
    IsUnit (T g).toBlocks₁₂.det ∧ IsUnit ((T g)^2).toBlocks₁₂.det := by
  constructor
  · have hneg (M : M2 R) : (-M).det = M.det := by
      simp [Matrix.det_fin_two]
    simp [T, hneg, Matrix.det_mul, h, J_det]
  · rw [pow_two, T_sq]
    simp [Matrix.det_mul, h, J_det, pow_two]

theorem T_ne_one [Nontrivial R] (g : M2 R) : T g ≠ 1 := by
  intro h
  have h' := congrArg (fun M : M4 R => M (Sum.inr 0) (Sum.inr 0)) h
  simp [T] at h'

end EC87
