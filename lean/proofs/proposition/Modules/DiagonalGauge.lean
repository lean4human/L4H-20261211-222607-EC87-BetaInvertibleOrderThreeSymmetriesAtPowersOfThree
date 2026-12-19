import Shear

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

noncomputable def diagonalGauge (U : M2 R) : M4 R := fromBlocks U 0 0 Uᵀ⁻¹

theorem diagonalGauge_orthogonal (U : M2 R) (hu : IsUnit U.det) :
    (diagonalGauge U)ᵀ * K * diagonalGauge U = K := by
  have ht : IsUnit Uᵀ.det := by simpa using hu
  simp [diagonalGauge, K, fromBlocks_transpose, fromBlocks_multiply,
    transpose_nonsing_inv, mul_nonsing_inv _ ht, nonsing_inv_mul _ hu]

theorem diagonalGauge_inv (U : M2 R) (hu : IsUnit U.det) :
    diagonalGauge U * fromBlocks U⁻¹ 0 0 Uᵀ = 1 := by
  have ht : IsUnit Uᵀ.det := by simpa using hu
  simp [diagonalGauge, fromBlocks_multiply, fromBlocks_one,
    mul_nonsing_inv _ hu, nonsing_inv_mul _ ht]

theorem U_J_Ut (U : M2 R) : U * J * Uᵀ = U.det • J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem scale_normalized (A B C : M2 R) (s : R) (hs : IsUnit s) (hB : B = s • (A*J))
    (hA : A^3 = -1) (hdet : A.det=1) (hCB : Bᵀ*C=1) :
    ∃ U g : M2 R, IsUnit U.det ∧ g.det=1 ∧ g^3=1 ∧
      diagonalGauge U * fromBlocks A B C 0 = T g * diagonalGauge U := by
  let u := hs.unit
  let U : M2 R := !![↑u⁻¹,0;0,1]
  have hU : U.det = ↑u⁻¹ := by simp [U, Matrix.det_fin_two]
  have hu : IsUnit U.det := hU ▸ (by exact (u⁻¹).isUnit)
  have ht : IsUnit Uᵀ.det := by simpa using hu
  have hu' : U⁻¹ * U = 1 := nonsing_inv_mul _ hu
  have hu'' : U * U⁻¹ = 1 := mul_nonsing_inv _ hu
  let A' := U*A*U⁻¹
  let g := -A'
  have hA' : A'*U = U*A := by simp [A', mul_assoc, hu']
  have hdet' : A'.det=1 := by
    dsimp [A']
    rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_one, mul_comm, det_nonsing_inv_mul_det _ hu]
  have hgdet : g.det=1 := by
    have hn (M : M2 R) : (-M).det=M.det := by simp [Matrix.det_fin_two]
    dsimp [g]
    rw [hn, hdet']
  have hApow : A'^3 = -1 := by
    rw [pow_succ, pow_two]
    calc
      _ = U*(A*A*A)*U⁻¹ := by
        dsimp [A']
        simp only [mul_assoc]
        rw [← mul_assoc U⁻¹ U, hu', one_mul, ← mul_assoc U⁻¹ U, hu', one_mul]
      _ = _ := by rw [← pow_two, ← pow_succ, hA, mul_neg, mul_one, neg_mul, hu'']
  have hgcube : g^3=1 := by dsimp [g]; rw [neg_pow, hApow]; simp [pow_succ]
  have htop : U*B*Uᵀ=A'*J := by
    rw [hB, Matrix.mul_smul, Matrix.smul_mul]
    have e : U*(A*J)*Uᵀ=A'*(U*J*Uᵀ) := by rw [← mul_assoc U A J, ← hA']; simp only [mul_assoc]
    rw [e,U_J_Ut,Matrix.mul_smul,smul_smul,hU]
    have he : s * (↑u⁻¹ : R)=1 := by change (↑u : R)*↑u⁻¹=1; simp
    rw [he,one_smul]
  have htop' : U*B=(A'*J)*Uᵀ⁻¹ := by
    rw [← htop, mul_assoc (U*B), mul_nonsing_inv _ ht, mul_one]
  have hbot : Uᵀ⁻¹*C= (J*A')*U := by
    have hBunit : IsUnit B.det := by
      rw [hB, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,hdet,J_det,mul_one,mul_one]
      exact hs.pow _
    have hB' : (U*B*Uᵀ)ᵀ*(Uᵀ⁻¹*C*U⁻¹)=1 := by
      rw [transpose_mul, transpose_mul, transpose_transpose]
      simp only [mul_assoc, ← mul_assoc Uᵀ Uᵀ⁻¹, mul_nonsing_inv _ ht, one_mul]
      rw [← mul_assoc Bᵀ C, hCB, one_mul, hu'']
    rw [htop] at hB'
    have hcross : (A'*J)ᵀ*(J*A')=1 := by
      have e : (A'*J)ᵀ*(J*A')=A'.det • (1 : M2 R) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail] <;> ring
      rw [e,hdet',one_smul]
    have hunit : IsUnit (A'*J)ᵀ.det := by simp [Matrix.det_mul,hdet',J_det]
    have ee : Uᵀ⁻¹*C*U⁻¹=J*A' := by
      have e := congrArg (fun W : M2 R => ((A'*J)ᵀ)⁻¹ * W) (hB'.trans hcross.symm)
      simpa only [← mul_assoc, nonsing_inv_mul _ hunit, one_mul] using e
    rw [← ee, mul_assoc,hu',mul_one]
  refine ⟨U,g,hu,hgdet,hgcube,?_⟩
  simp [diagonalGauge,T,g,fromBlocks_multiply,hA',htop',hbot]

end EC87

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

theorem reduce_to_SL2 (M : M4 R) (hb : IsUnit M.toBlocks₁₂.det)
    (h : preserves M) (hc : M^3=1) (h2 : IsUnit (2:R)) :
    ∃ P : M4 R, ∃ g : M2 R, IsUnit P.det ∧ preserves P ∧ P.toBlocks₁₂=0 ∧
      g.det=1 ∧ g^3=1 ∧ P*M=T g*P := by
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let C := M.toBlocks₂₁
  let D := M.toBlocks₂₂
  have hm : fromBlocks A B C D = M := fromBlocks_toBlocks M
  obtain ⟨X,hX,hXu,h22,h12⟩ := eliminate_lower_right A B C D hb (hm.symm ▸ h) h2
  rw [hm] at h22 h12
  let N := shear X*M*shear (-X)
  let A' := N.toBlocks₁₁
  let C' := N.toBlocks₂₁
  have hN : fromBlocks A' B C' 0 = N := by
    dsimp [A', C']
    rw [← h12, ← h22]
    exact fromBlocks_toBlocks N
  have hNp : preserves N := preserves_mul _ _ (preserves_mul _ _ hX h) (preserves_shear_neg X hX)
  have hNc : N^3=1 := shear_cubes X M hc
  have hNo := preserves_orthogonal N hNp
  rw [← hN] at hNo hNc
  obtain ⟨hA,hdet,s,hs,hB⟩ := normalized_form A' B C' hb h2 hNo hNc
  have hcross : Bᵀ*C'=1 := by
    simp [K, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_inj] at hNo
    tauto
  obtain ⟨U,g,hu,hgd,hgc,he⟩ := scale_normalized A' B C' s hs hB hA hdet hcross
  rw [hN] at he
  let P := diagonalGauge U * shear X
  refine ⟨P,g,?_,?_,?_,hgd,hgc,?_⟩
  · dsimp [P]
    rw [Matrix.det_mul]
    exact (isUnit_det_of_right_inverse (diagonalGauge_inv U hu)).mul hXu
  · exact preserves_mul _ _ (preserves_of_orthogonal _ (diagonalGauge_orthogonal U hu) h2) hX
  · simp [P, diagonalGauge, shear, fromBlocks_multiply]
  · have e := congrArg (· * shear X) he
    have hinv := shear_inv (-X)
    rw [neg_neg] at hinv
    dsimp [N] at e
    simp only [mul_assoc, hinv, mul_one] at e
    simpa only [P, mul_assoc] using e

end EC87

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

theorem J_Ut_inv (U : M2 R) (hu : IsUnit U.det) :
    U*J = U.det • (J*Uᵀ⁻¹) := by
  have ht : IsUnit Uᵀ.det := by simpa using hu
  have e := congrArg (· * Uᵀ⁻¹) (U_J_Ut U)
  simpa only [Matrix.smul_mul, mul_assoc (U*J), mul_nonsing_inv _ ht, mul_one] using e

theorem parabolic_blocks (P : M4 R) (hp : preserves P) (hz : P.toBlocks₁₂=0) :
    ∃ U F : M2 R, IsUnit U.det ∧ P = fromBlocks U 0 F Uᵀ⁻¹ := by
  let U := P.toBlocks₁₁
  let F := P.toBlocks₂₁
  let W := P.toBlocks₂₂
  have ep : fromBlocks U 0 F W = P := by
    rw [← hz]
    exact fromBlocks_toBlocks P
  have h := preserves_orthogonal P hp
  rw [← ep] at h
  simp [K, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj] at h
  have hw : Uᵀ * W = 1 := by tauto
  have hu : IsUnit Uᵀ.det := isUnit_det_of_right_inverse hw
  have e := congrArg (Uᵀ⁻¹ * ·) hw
  refine ⟨U,F,by simpa using hu,?_⟩
  have he : W = Uᵀ⁻¹ := by simpa only [← mul_assoc, nonsing_inv_mul _ hu, one_mul, mul_one] using e
  rw [← he, ep]

end EC87
