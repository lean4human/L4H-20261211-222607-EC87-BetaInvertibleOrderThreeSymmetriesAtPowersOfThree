import Filtration

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

def nearRep (i : Fin 5) : M2 R :=
  match i.val with
  | 0 => 0
  | 1 => !![0,1;0,0]
  | 2 => !![0,-1;0,0]
  | 3 => !![1,0;0,-1]
  | _ => J

theorem finite_trace_classes : ∀ X : M2 (ZMod 3), X.trace=0 →
    ∃ i : Fin 5, ∃ U : M2 (ZMod 3), U.det=1 ∧ X*U=U*nearRep i := by
  intro X
  have e : X = !![X 0 0,X 0 1; X 1 0,X 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [e]
  generalize X 0 0 = a
  generalize X 0 1 = b
  generalize X 1 0 = c
  generalize X 1 1 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

theorem finite_trace_unique_direct : ∀ i j : Fin 5, ∀ U : M2 (ZMod 3),
    U.det=1 → U*nearRep i=nearRep j*U → i=j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem finite_trace_unique_inverse : ∀ i j : Fin 5, ∀ U : M2 (ZMod 3),
    U.det=-1 → U*(-nearRep i)=nearRep j*U → i=j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem lift_SL2 (r : ℕ) (U : M2 (ZMod 3)) (hu : U.det=1) :
    ∃ V : M2 (ZMod (3^(r+1))), V.det=1 ∧ redMatrix r V=U := by
  have hs : Function.Surjective (modThree r) := ZMod.castHom_surjective _
  choose W0 hw using fun i j => hs (U i j)
  let W : M2 (ZMod (3^(r+1))) := W0
  have hW : redMatrix r W=U := by ext i j; exact hw i j
  have hd : modThree r W.det=1 := by
    rw [RingHom.map_det]
    change (redMatrix r W).det=1
    rw [hW,hu]
  obtain ⟨b,hb⟩ := square_root_of_modThree_one r W.det hd
  have hbu : IsUnit b := isUnit_of_mul_isUnit_left (hb ▸ unit_of_modThree_ne_zero r W.det (hd.symm ▸ one_ne_zero))
  let u := hbu.unit
  let t : ZMod (3^(r+1)) := ↑u⁻¹
  have ht : t*b=1 := by change (↑u⁻¹ : ZMod (3^(r+1)))*↑u=1; simp
  have htm : modThree r t ≠ 0 := ((u⁻¹).isUnit.map (modThree r)).ne_zero
  have htc : modThree r t=1 ∨ modThree r t=-1 := by
    have h : ∀ x : ZMod 3, x≠0 → x=1 ∨ x=-1 := by decide
    exact h _ htm
  have hd' : (t•W).det=1 := by
    rw [Matrix.det_smul,Fintype.card_fin,pow_two,←hb]
    linear_combination (t*b+1)*ht
  rcases htc with h | h
  · refine ⟨t•W,hd',?_⟩
    ext i j
    change modThree r (t*W i j)=U i j
    rw [map_mul,h,hw,one_mul]
  · refine ⟨-(t•W),?_,?_⟩
    · have hneg (M : M2 (ZMod (3^(r+1)))) : (-M).det=M.det := by simp [Matrix.det_fin_two]
      rw [hneg, hd']
    · ext i j
      change modThree r (-(t*W i j))=U i j
      rw [map_neg,map_mul,h,hw,neg_mul,one_mul,neg_neg]

end EC87

namespace EC87
open Matrix

theorem annihilate_of_modThree_zero (r : ℕ) (a : ZMod (3^(r+1))) (h : modThree r a=0) :
    (3:ZMod (3^(r+1)))^r*a=0 := by
  obtain ⟨b,hb⟩ := (modThree_zero_iff r a).mp h
  have hz : (3:ZMod (3^(r+1)))^(r+1)=0 := ZMod.natCast_pow_eq_zero_of_le 3 (le_refl _)
  rw [hb,← mul_assoc]
  exact congrArg (· * b) ((pow_succ (3:ZMod (3^(r+1))) r).symm.trans hz) |>.trans (zero_mul b)

theorem near_representative (r : ℕ) (hr : 1 ≤ r) (g : M2 (ZMod (3^(r+1))))
    (hd : g.det=1) (hc : g^3=1) (hz : redMatrix r g=1) :
    ∃ i : Fin 5, ∃ U : M2 (ZMod (3^(r+1))), U.det=1 ∧
      g*U=U*(1+(3:ZMod (3^(r+1)))^r•nearRep i) := by
  obtain ⟨X,hX⟩ := near_identity_filtration r g hc hz
  have ht := near_trace_zero r hr X (hX ▸ hd)
  obtain ⟨i,V,hV,he⟩ := finite_trace_classes (redMatrix r X) ht
  obtain ⟨U,hU,hUV⟩ := lift_SL2 r V hV
  have hi : redMatrix r (nearRep i : M2 (ZMod (3^(r+1)))) = nearRep i := by
    fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [redMatrix,nearRep,J]
  have he' : redMatrix r (X*U-U*nearRep i)=0 := by
    change (modThree r).mapMatrix (X*U-U*nearRep i)=0
    rw [map_sub,map_mul,map_mul]
    change redMatrix r X * redMatrix r U - redMatrix r U * redMatrix r (nearRep i)=0
    rw [hUV,hi,he,sub_self]
  have he'' : (3:ZMod (3^(r+1)))^r • (X*U-U*nearRep i)=0 := by
    ext j k
    exact annihilate_of_modThree_zero r _ (congrArg (fun M : M2 (ZMod 3) => M j k) he')
  refine ⟨i,U,hU,?_⟩
  rw [hX,Matrix.add_mul,Matrix.mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul]
  rw [smul_sub,sub_eq_zero] at he''
  rw [he'']

end EC87

namespace EC87
open Matrix

theorem near_square (r : ℕ) (hr : 1 ≤ r) (X : M2 (ZMod (3^(r+1)))) :
    (1+(3:ZMod (3^(r+1)))^r • X)^2=1+(2*(3:ZMod (3^(r+1)))^r)•X := by
  let a : ZMod (3^(r+1)) := 3^r
  have ha : a*a=0 := high_pow_zero r hr
  change (1+a•X)^2=1+(2*a)•X
  rw [pow_two]
  simp only [Matrix.add_mul, Matrix.mul_add, one_mul,mul_one, Matrix.mul_smul, Matrix.smul_mul]
  rw [smul_add,smul_smul,ha,zero_smul,add_zero]
  module

theorem near_cube (r : ℕ) (hr : 1 ≤ r) (X : M2 (ZMod (3^(r+1)))) :
    (1+(3:ZMod (3^(r+1)))^r • X)^3=1 := by
  let a : ZMod (3^(r+1)) := 3^r
  have ha : a*a=0 := high_pow_zero r hr
  have h3 : 3*a=0 := by
    exact (mul_comm _ _).trans ((pow_succ _ r).symm.trans (ZMod.natCast_pow_eq_zero_of_le 3 (le_refl (r+1))))
  change (1+a•X)^3=1
  have hz : a^3=0 := calc
    _ = (a*a)*a := by noncomm_ring
    _ = 0 := by rw [ha,zero_mul]
  rw [cube_expansion,h3,zero_smul,zero_mul,zero_smul,add_zero,add_zero,hz,zero_smul,add_zero]

theorem near_square_neg (r : ℕ) (hr : 1 ≤ r) (X : M2 (ZMod (3^(r+1)))) :
    (1+(3:ZMod (3^(r+1)))^r • X)^2=1-(3:ZMod (3^(r+1)))^r•X := by
  rw [near_square r hr]
  have h3 : 3*(3:ZMod (3^(r+1)))^r=0 := by
    exact (mul_comm _ _).trans ((pow_succ _ r).symm.trans (ZMod.natCast_pow_eq_zero_of_le 3 (le_refl (r+1))))
  have h2 : 2*(3:ZMod (3^(r+1)))^r=-(3:ZMod (3^(r+1)))^r := by linear_combination h3
  rw [h2,neg_smul,sub_eq_add_neg]

variable {R : Type*} [CommRing R]

theorem nearRep_trace (i : Fin 5) : (nearRep i : M2 R).trace=0 := by
  fin_cases i <;> simp [nearRep, J, Matrix.trace_fin_two]

end EC87

namespace EC87
open Matrix

theorem nearRep_red (r : ℕ) (i : Fin 5) : redMatrix r (nearRep i : M2 (ZMod (3^(r+1)))) = nearRep i := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [redMatrix,nearRep,J]

theorem near_unique (r : ℕ) (hr : 1 ≤ r) (i j : Fin 5)
    (U : M2 (ZMod (3^(r+1)))) (h : U.det=1 ∧ U*(1+(3:ZMod (3^(r+1)))^r•nearRep i)=(1+(3:ZMod (3^(r+1)))^r•nearRep j)*U ∨
      U.det=-1 ∧ U*(1+(3:ZMod (3^(r+1)))^r•nearRep i)^2=(1+(3:ZMod (3^(r+1)))^r•nearRep j)*U) : i=j := by
  let f := modThree r
  let a : ZMod (3^(r+1)) := 3^r
  let V := redMatrix r U
  have aux (X Y : M2 (ZMod (3^(r+1)))) (h : a•X=a•Y) : redMatrix r X = redMatrix r Y := by
    have hz : a•(X-Y)=0 := by rw [smul_sub,h,sub_self]
    ext k l
    have e := pow_annihilator r r (le_refl r) _ (congrArg (fun M : M2 (ZMod (3^(r+1))) => M k l) hz)
    change f (X k l - Y k l)=0 at e
    rw [map_sub,sub_eq_zero] at e
    exact e
  rcases h with ⟨hd,he⟩ | ⟨hd,he⟩
  · have hd' : V.det=1 := by change (f.mapMatrix U).det=1; rw [←RingHom.map_det,hd,map_one]
    simp only [Matrix.mul_add,Matrix.add_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,add_right_inj] at he
    have e := aux _ _ he
    change f.mapMatrix (U*nearRep i)=f.mapMatrix (nearRep j*U) at e
    rw [map_mul,map_mul] at e
    change V*redMatrix r (nearRep i)=redMatrix r (nearRep j)*V at e
    rw [nearRep_red,nearRep_red] at e
    exact finite_trace_unique_direct i j V hd' e
  · have hd' : V.det=-1 := by change (f.mapMatrix U).det=-1; rw [←RingHom.map_det,hd,map_neg,map_one]
    rw [near_square_neg r hr,sub_eq_add_neg,← smul_neg] at he
    simp only [Matrix.mul_add,Matrix.add_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,add_right_inj] at he
    have e := aux _ _ he
    change f.mapMatrix (U*(-nearRep i))=f.mapMatrix (nearRep j*U) at e
    rw [map_mul,map_mul,map_neg] at e
    change V*(-redMatrix r (nearRep i))=redMatrix r (nearRep j)*V at e
    rw [nearRep_red,nearRep_red] at e
    exact finite_trace_unique_inverse i j V hd' e

end EC87
