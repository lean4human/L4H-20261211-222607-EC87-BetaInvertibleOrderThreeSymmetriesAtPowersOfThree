import MatrixIdentities

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]
abbrev Idx := Fin 2 ⊕ Fin 2

def q (v : Idx → R) : R := v (.inl 0) * v (.inr 0) + v (.inl 1) * v (.inr 1)
def preserves (T : M4 R) : Prop := ∀ v, q (T *ᵥ v) = q v

def K : M4 R := fromBlocks 0 1 1 0

theorem polar (v w : Idx → R) : v ⬝ᵥ (K *ᵥ w) = q (v+w) - q v - q w := by
  simp [q, K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem preserves_orthogonal (A : M4 R) (h : preserves A) : Aᵀ * K * A = K := by
  ext i j
  have hh (v w : Idx → R) : v ⬝ᵥ ((Aᵀ * K * A) *ᵥ w) = v ⬝ᵥ (K *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm,
      polar, polar, ← mulVec_add, h, h, h]
  have e := hh (Pi.single i 1) (Pi.single j 1)
  simpa only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply] using e

theorem K_sq : (K : M4 R)*K=1 := by
  simp [K, fromBlocks_multiply, fromBlocks_one]

theorem preserves_of_orthogonal (A : M4 R) (h : Aᵀ * K * A=K) (h2 : IsUnit (2:R)) : preserves A := by
  intro v
  have hh : A *ᵥ v ⬝ᵥ (K *ᵥ (A *ᵥ v)) = v ⬝ᵥ (K *ᵥ v) := by
    calc
      _ = v ⬝ᵥ (Aᵀ *ᵥ (K *ᵥ (A *ᵥ v))) := by
        rw [dotProduct_transpose_mulVec, dotProduct_comm]
      _ = v ⬝ᵥ ((Aᵀ * K * A) *ᵥ v) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = _ := by rw [h]
  rw [polar, polar] at hh
  have hq (w : Idx → R) : q (w+w)-q w-q w=2*q w := by simp [q]; ring
  rw [hq,hq] at hh
  exact h2.mul_left_cancel hh

end EC87

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

theorem orthogonal_inverse (A : M4 R) (h : Aᵀ * K * A = K) (hc : A ^ 3 = 1) :
    A ^ 2 = K * Aᵀ * K := by
  have hleft : (K * Aᵀ * K) * A = 1 := by
    rw [mul_assoc (K * Aᵀ), mul_assoc K Aᵀ, ← mul_assoc Aᵀ K A, h, K_sq]
  calc
    A ^ 2 = (K * Aᵀ * K) * A * A ^ 2 := by rw [hleft, one_mul]
    _ = K * Aᵀ * K := by rw [mul_assoc, ← pow_succ', hc, mul_one]

theorem orthogonal_transpose (A : M4 R) (h : Aᵀ * K * A = K) (hc : A ^ 3 = 1) :
    A * K * Aᵀ = K := by
  have hh := orthogonal_inverse A h hc
  have hh' : A * (K * Aᵀ * K) = 1 := by rw [← hh, ← pow_succ', hc]
  calc
    A * K * Aᵀ = (A * (K * Aᵀ * K)) * K := by
      simp only [mul_assoc, K_sq, mul_one]
    _ = K := by rw [hh', one_mul]

end EC87
