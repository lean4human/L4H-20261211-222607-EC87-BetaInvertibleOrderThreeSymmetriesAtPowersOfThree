import Normalized

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

def shear (X : M2 R) : M4 R := fromBlocks 1 0 X 1

theorem shear_inv (X : M2 R) : shear X * shear (-X) = 1 := by
  simp [shear, fromBlocks_multiply, fromBlocks_one]

theorem shear_orthogonal (X : M2 R) (h : X + Xᵀ = 0) :
    (shear X)ᵀ * K * shear X = K := by
  simp [shear, K, fromBlocks_multiply, fromBlocks_transpose, add_comm, h]

theorem eliminate_lower_right (A B C D : M2 R) (hb : IsUnit B.det)
    (h : preserves (fromBlocks A B C D)) (h2 : IsUnit (2:R)) :
    ∃ X : M2 R, preserves (shear X) ∧ IsUnit (shear X).det ∧
      (shear X * fromBlocks A B C D * shear (-X)).toBlocks₂₂ = 0 ∧
      (shear X * fromBlocks A B C D * shear (-X)).toBlocks₁₂ = B := by
  have ho := preserves_orthogonal _ h
  have hd : Bᵀ*D + Dᵀ*B = 0 := by
    simp [K, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_inj] at ho
    simpa [add_comm] using ho.2.2.2
  let X := -(D*B⁻¹)
  have hleft : Bᵀ⁻¹ * Bᵀ = 1 := nonsing_inv_mul _ (by simpa using hb)
  have hright : B * B⁻¹ = 1 := mul_nonsing_inv _ hb
  have hs' : D*B⁻¹ + Bᵀ⁻¹*Dᵀ = 0 := by
    calc
      _ = Bᵀ⁻¹*(Bᵀ*D + Dᵀ*B)*B⁻¹ := by
        rw [Matrix.mul_add, Matrix.add_mul, ← mul_assoc Bᵀ⁻¹ Bᵀ, hleft, one_mul,
          ← mul_assoc Bᵀ⁻¹ Dᵀ, mul_assoc (Bᵀ⁻¹*Dᵀ), hright, mul_one]
      _ = 0 := by rw [hd, mul_zero, zero_mul]
  have hx : X+Xᵀ=0 := by
    dsimp [X]
    rw [transpose_mul, transpose_nonsing_inv, ← neg_add, hs', neg_zero]
  refine ⟨X, preserves_of_orthogonal _ (shear_orthogonal X hx) h2,
    isUnit_det_of_right_inverse (shear_inv X), ?_, ?_⟩
  · simp [shear, fromBlocks_multiply, X, mul_assoc, nonsing_inv_mul _ hb]
  · simp [shear, fromBlocks_multiply]

end EC87

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

theorem shear_cubes (X : M2 R) (T : M4 R) (h : T^3=1) :
    (shear X*T*shear (-X))^3=1 := by
  have h1 := shear_inv (-X)
  rw [neg_neg] at h1
  rw [pow_succ, pow_two]
  calc
    _ = shear X * (T*T*T) * shear (-X) := by
      simp only [mul_assoc]
      rw [← mul_assoc (shear (-X)), h1, one_mul]
      rw [← mul_assoc (shear (-X)), h1, one_mul]
    _ = 1 := by rw [← pow_two, ← pow_succ, h, mul_one, shear_inv]

theorem preserves_mul (U V : M4 R) (hu : preserves U) (hv : preserves V) : preserves (U*V) := by
  intro v
  rw [← mulVec_mulVec, hu, hv]

theorem preserves_shear_neg (X : M2 R) (h : preserves (shear X)) : preserves (shear (-X)) := by
  intro v
  have e := h (shear (-X) *ᵥ v)
  rw [mulVec_mulVec, shear_inv, one_mulVec] at e
  exact e.symm

end EC87
