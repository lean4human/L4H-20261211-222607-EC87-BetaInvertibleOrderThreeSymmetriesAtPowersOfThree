import Representatives

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

def allowed (P : M4 R) : Prop := IsUnit P.det ∧ preserves P ∧ P.toBlocks₁₂=0

def equiv (A B : M4 R) : Prop := ∃ P : M4 R, allowed P ∧ (P*A=B*P ∨ P*A^2=B*P)

theorem allowed_mul (P Q : M4 R) (hp : allowed P) (hq : allowed Q) : allowed (P*Q) := by
  refine ⟨by rw [Matrix.det_mul]; exact hp.1.mul hq.1, preserves_mul _ _ hp.2.1 hq.2.1,?_⟩
  rw [← fromBlocks_toBlocks P,← fromBlocks_toBlocks Q,fromBlocks_multiply]
  simp [hp.2.2,hq.2.2]

theorem allowed_inv (P : M4 R) (hp : allowed P) : allowed P⁻¹ := by
  refine ⟨isUnit_nonsing_inv_det _ hp.1, ?_, ?_⟩
  · intro v
    have e := hp.2.1 (P⁻¹ *ᵥ v)
    rw [mulVec_mulVec,mul_nonsing_inv _ hp.1,one_mulVec] at e
    exact e.symm
  · obtain ⟨U,F,hu,h⟩ := parabolic_blocks P hp.2.1 hp.2.2
    have ht : IsUnit Uᵀ.det := by simpa using hu
    let Q : M4 R := fromBlocks U⁻¹ 0 (-(Uᵀ*F*U⁻¹)) Uᵀ
    have hq : Q*P=1 := by
      rw [h]
      simp [Q,fromBlocks_multiply,fromBlocks_one,nonsing_inv_mul _ hu,mul_nonsing_inv _ ht,mul_assoc]
    have e := congrArg (· * P⁻¹) hq
    have eq : Q=P⁻¹ := by simpa only [mul_assoc,mul_nonsing_inv _ hp.1,mul_one,one_mul] using e
    rw [← eq]
    simp [Q]

theorem equiv_direct_symm (A B P : M4 R) (hp : allowed P) (h : P*A=B*P) : P⁻¹*B=A*P⁻¹ := by
  have e := congrArg (fun M : M4 R => P⁻¹*M*P⁻¹) h
  have el : P⁻¹*(P*A)*P⁻¹=A*P⁻¹ := by rw [←mul_assoc P⁻¹ P,nonsing_inv_mul _ hp.1,one_mul]
  have er : P⁻¹*(B*P)*P⁻¹=P⁻¹*B := by rw [←mul_assoc P⁻¹ B,mul_assoc (P⁻¹*B),mul_nonsing_inv _ hp.1,mul_one]
  exact er.symm.trans (e.symm.trans el)


theorem equiv_transport (A B C P Q : M4 R) (hp : allowed P) (hq : allowed Q)
    (h : P*B=C*P) (e : Q*A=B*Q ∨ Q*A^2=B*Q) : equiv A C := by
  refine ⟨P*Q,allowed_mul P Q hp hq,?_⟩
  rcases e with e|e
  · left; rw [mul_assoc,e,←mul_assoc,h,mul_assoc]
  · right; rw [mul_assoc,e,←mul_assoc,h,mul_assoc]

theorem diagonal_allowed (U : M2 R) (hu : IsUnit U.det) (h2 : IsUnit (2:R)) : allowed (diagonalGauge U) :=
  ⟨isUnit_det_of_right_inverse (diagonalGauge_inv U hu),preserves_of_orthogonal _ (diagonalGauge_orthogonal U hu) h2,by simp [diagonalGauge]⟩

end EC87

namespace EC87
open Matrix

theorem classify (r : ℕ) (M : M4 (ZMod (3^(r+1)))) (hb : IsUnit M.toBlocks₁₂.det) (hp : preserves M) (hc : M^3=1) :
    ∃ i : Fin 7, (i.val < 3 ∨ 0 < r) ∧ equiv (T (rep r i)) M ∧
      ∀ j : Fin 7, (j.val < 3 ∨ 0 < r) → equiv (T (rep r j)) M → j=i := by
  have h2 := modThree_two r
  obtain ⟨P,g,hpu,hpp,hpz,hgd,hgc,hpM⟩ := reduce_to_SL2 M hb hp hc h2
  obtain ⟨i,hi,U,hu,he⟩ := rep_coverage r g hgd hgc
  have haP : allowed P := ⟨hpu,hpp,hpz⟩
  have haU : allowed (diagonalGauge U) := diagonal_allowed U (hu ▸ isUnit_one) h2
  have hUi : diagonalGauge U*T (rep r i)=T g*diagonalGauge U := direct_witness _ _ U hu he.symm
  have hMi := equiv_direct_symm M (T g) P haP hpM
  let Q := P⁻¹ * diagonalGauge U
  have haQ : allowed Q := allowed_mul _ _ (allowed_inv _ haP) haU
  have hQ : Q*T (rep r i)=M*Q := by
    dsimp [Q]
    rw [mul_assoc,hUi,←mul_assoc,hMi,mul_assoc]
  refine ⟨i,hi,⟨Q,haQ,Or.inl hQ⟩,?_⟩
  intro j hj hjM
  obtain ⟨V,hV,heV⟩ := hjM
  obtain ⟨W,hW,heW⟩ := equiv_transport (T (rep r j)) M (T (rep r i)) Q⁻¹ V (allowed_inv _ haQ) hV
    (equiv_direct_symm _ _ Q haQ hQ) heV
  have hdj := (rep_det_cube r j hj).1
  have hdi := (rep_det_cube r i hi).1
  rcases heW with h|h
  · obtain ⟨A,ha,e⟩ := direct_conjugation _ _ hdj hdi W hW.2.1 hW.2.2 h
    exact rep_unique r j i hj hi A (Or.inl ⟨ha,e⟩)
  · obtain ⟨A,ha,e⟩ := inverse_conjugation _ _ hdj hdi W hW.2.1 hW.2.2 h
    exact rep_unique r j i hj hi A (Or.inr ⟨ha,e⟩)

end EC87
