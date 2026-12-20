import DiagonalGauge

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

theorem direct_conjugation (g h : M2 R) (hg : g.det=1) (hh : h.det=1) (P : M4 R)
    (hp : preserves P) (hz : P.toBlocks₁₂=0) (he : P*T g=T h*P) :
    ∃ U : M2 R, U.det=1 ∧ U*g=h*U := by
  obtain ⟨U,F,hu,eP⟩ := parabolic_blocks P hp hz
  rw [eP] at he
  simp [T, fromBlocks_multiply, fromBlocks_inj] at he
  have hf : F=0 := by
    have hu' : IsUnit (g*J).det := by simp [Matrix.det_mul,hg,J_det]
    have e := congrArg (· * (g*J)⁻¹) he.2.2.2
    simpa [mul_assoc, mul_nonsing_inv _ hu'] using e
  have hleft : U*g=h*U := by simpa [hf] using he.1
  have htop : U*(g*J)=(h*J)*Uᵀ⁻¹ := by simpa using he.2.1
  have heq : h*(U*J)=h*(J*Uᵀ⁻¹) := by
    rw [← mul_assoc, ← hleft, mul_assoc, htop, mul_assoc]
  have hunit : IsUnit h.det := hh ▸ isUnit_one
  have eh := congrArg (h⁻¹ * ·) heq
  have eJ : U*J=J*Uᵀ⁻¹ := by simpa only [← mul_assoc, nonsing_inv_mul _ hunit, one_mul] using eh
  have e := congrArg (· * Uᵀ) eJ
  have ht : IsUnit Uᵀ.det := by simpa using hu
  have es : U.det • (J : M2 R)=J := by
    rw [U_J_Ut] at e
    simpa only [mul_assoc, nonsing_inv_mul _ ht, mul_one] using e
  have ed := congrArg (fun M : M2 R => M 0 1) es
  exact ⟨U,by simpa [J] using ed,hleft⟩

end EC87

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

theorem inverse_conjugation (g h : M2 R) (hg : g.det=1) (hh : h.det=1) (P : M4 R)
    (hp : preserves P) (hz : P.toBlocks₁₂=0) (he : P*(T g)^2=T h*P) :
    ∃ U : M2 R, U.det = -1 ∧ U*g^2=h*U := by
  obtain ⟨U,F,hu,eP⟩ := parabolic_blocks P hp hz
  rw [eP, pow_two, T_sq] at he
  simp [T, fromBlocks_multiply, fromBlocks_inj] at he
  have hB : IsUnit (g^2*J).det := by simp [Matrix.det_mul, pow_two, hg,J_det]
  have hF : F = -(Uᵀ⁻¹*J) := by
    have ef : (F+Uᵀ⁻¹*J)*(g^2*J)=0 := by
      rw [Matrix.add_mul]
      simpa only [mul_assoc] using he.2.2.2
    have ef' := congrArg (· * (g^2*J)⁻¹) ef
    have e : F+Uᵀ⁻¹*J=0 := by simpa [mul_assoc,mul_nonsing_inv _ hB] using ef'
    exact eq_neg_of_add_eq_zero_left e
  have ht : U*(g^2*J)=-(h*J*Uᵀ⁻¹) := by simpa using he.2.1
  have hunit : IsUnit h.det := hh ▸ isUnit_one
  have e0 : h * (U+J*F)=0 := by
    rw [Matrix.mul_add, ← mul_assoc]
    have e := congrArg Neg.neg he.1.symm
    simpa [neg_add, add_comm] using e
  have ez : U+J*F=0 := by
    have e := congrArg (h⁻¹ * ·) e0
    simpa only [← mul_assoc, nonsing_inv_mul _ hunit, one_mul, mul_zero] using e
  have eJ : U*J=-(J*Uᵀ⁻¹) := by
    have e : U=-(J*F) := eq_neg_of_add_eq_zero_left ez
    have er := congrArg (· * J) e
    rw [hF,mul_neg,neg_neg,mul_assoc J,mul_assoc Uᵀ⁻¹,J_sq,mul_neg,mul_one,mul_neg] at er
    exact er
  have eTop : (U*g^2)*J=(h*U)*J := by
    rw [mul_assoc U, ht, mul_assoc h U J, eJ, mul_neg, ← mul_assoc]
  have hleft : U*g^2=h*U := by
    have e := congrArg (· * J) eTop
    simpa only [mul_assoc, J_sq, mul_neg, mul_one, neg_inj] using e
  have htu : IsUnit Uᵀ.det := by simpa using hu
  have e := congrArg (· * Uᵀ) eJ
  rw [U_J_Ut] at e
  have ee : U.det • (J : M2 R) = -J := by
    simpa only [neg_mul, mul_assoc, nonsing_inv_mul _ htu, mul_one] using e
  have ed := congrArg (fun M : M2 R => M 0 1) ee
  exact ⟨U,by simpa [J] using ed,hleft⟩

end EC87

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

theorem direct_witness (g h U : M2 R) (hu : U.det=1) (he : U*g=h*U) :
    diagonalGauge U*T g=T h*diagonalGauge U := by
  have hj : U*J=J*Uᵀ⁻¹ := by rw [J_Ut_inv U (hu ▸ isUnit_one),hu,one_smul]
  have ht : U*(g*J)=(h*J)*Uᵀ⁻¹ := by rw [← mul_assoc,he,mul_assoc,hj,← mul_assoc]
  have hj' : Uᵀ⁻¹*J=J*U := by
    have e := congrArg (fun W : M2 R => J*W*J) hj
    simp only [mul_assoc, ← mul_assoc J J, J_sq, neg_mul, one_mul, mul_neg, neg_inj] at e
    simpa only [mul_one] using e.symm
  have hb : Uᵀ⁻¹*(J*g)=(J*h)*U := by
    rw [← mul_assoc, hj', mul_assoc, he, ← mul_assoc]
  simp [diagonalGauge,T,fromBlocks_multiply,he,ht,hb]

end EC87
