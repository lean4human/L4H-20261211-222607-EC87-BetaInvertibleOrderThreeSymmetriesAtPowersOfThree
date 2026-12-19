import PolarForm

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

theorem skew_form (X : M2 R) (h : X + Xᵀ = 0) (h2 : IsUnit (2:R)) :
    X = X 0 1 • J := by
  have hh (i j : Fin 2) : X i j + X j i = 0 := congrArg (fun M : M2 R => M i j) h
  have hd (i : Fin 2) : X i i = 0 := by
    apply h2.mul_left_cancel
    simpa [two_mul] using hh i i
  have hf : X 1 0 = -X 0 1 := by linear_combination hh 0 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, hd, hf]

theorem normalized_form (A B C : M2 R) (hb : IsUnit B.det) (h2 : IsUnit (2:R))
    (ortho : (fromBlocks A B C 0)ᵀ * K * (fromBlocks A B C 0) = K)
    (cube : (fromBlocks A B C 0)^3 = 1) :
    A^3 = -1 ∧ A.det = 1 ∧ ∃ s : R, IsUnit s ∧ B = s • (A * J) := by
  have hi := orthogonal_inverse (fromBlocks A B C 0) ortho cube
  have ht := orthogonal_transpose (fromBlocks A B C 0) ortho cube
  simp [K, pow_two, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj] at hi ortho ht
  obtain ⟨hAA, hAB, hCA, hCB⟩ := hi
  have hBC : Bᵀ * C = 1 := by tauto
  have hskew : B*Aᵀ + A*Bᵀ = 0 := by tauto
  have hA : A^3 = -1 := by
    have e : A*A = -(B*C) := eq_neg_of_add_eq_zero_left hAA
    rw [pow_succ', pow_two, e, mul_neg, ← mul_assoc, hAB, hBC]
  have hdetA : A.det = 1 := by
    have e := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_transpose] at e
    exact hb.mul_right_cancel (by simpa using e)
  have hS : A^2*B + (A^2*B)ᵀ = 0 := by
    have e : A^2*B = A*Bᵀ := by rw [pow_two, mul_assoc, hAB]
    rw [e, transpose_mul, transpose_transpose]
    simpa [add_comm] using hskew
  have hform := skew_form _ hS h2
  let s := -(A^2*B) 0 1
  have hB : B = s • (A*J) := by
    have e := congrArg (A * ·) hform
    rw [← mul_assoc, ← pow_succ', hA, neg_mul, one_mul, Matrix.mul_smul] at e
    dsimp [s]
    rw [neg_smul, ← e, neg_neg]
  have hs : IsUnit s := by
    rw [hB, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hdetA, J_det, one_mul, mul_one] at hb
    exact isUnit_of_mul_isUnit_left (by simpa [pow_two] using hb : IsUnit (s*s))
  exact ⟨hA,hdetA,s,hs,hB⟩

end EC87
