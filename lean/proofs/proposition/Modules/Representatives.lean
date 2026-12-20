import NearClasses

namespace EC87
open Matrix

def indexNear (i : Fin 7) : Fin 5 := ⟨if i.val=0 then 0 else i.val-2, by have := i.isLt; split <;> omega⟩
def cyclicIndex (i : Fin 7) : Prop := i.val=1 ∨ i.val=2
instance (i : Fin 7) : Decidable (cyclicIndex i) := inferInstanceAs (Decidable (_ ∨ _))

def rep (r : ℕ) (i : Fin 7) : M2 (ZMod (3^(r+1))) :=
  if i.val=1 then companion else if i.val=2 then H*companion*H else
    1+(3:ZMod (3^(r+1)))^r•nearRep (indexNear i)

theorem rep_zero (r : ℕ) : rep r 0=1 := by simp [rep,indexNear,nearRep]
theorem rep_one (r : ℕ) : rep r 1=companion := by simp [rep]
theorem rep_two (r : ℕ) : rep r 2=H*companion*H := by simp [rep]
theorem rep_near (r : ℕ) (i : Fin 7) (hi : ¬cyclicIndex i) : rep r i=1+(3:ZMod (3^(r+1)))^r•nearRep (indexNear i) := by
  simp [rep,cyclicIndex] at hi ⊢
  simp [hi.1,hi.2]

theorem conjugate_companion_cube {R : Type*} [CommRing R] : (H*companion*H : M2 R)^3=1 := by
  rw [pow_succ,pow_two]
  have e := H_sq (R:=R)
  simp only [mul_assoc, ←mul_assoc H H, e, one_mul]
  have h : (companion : M2 R)*(companion*companion)=1 := by rw [←pow_two,←pow_succ',companion_cube]
  rw [←mul_assoc companion companion H,←mul_assoc companion (companion*companion) H,h,one_mul]
  exact H_sq

theorem rep_det_cube (r : ℕ) (i : Fin 7) (hi : i.val < 3 ∨ 0 < r) : (rep r i).det=1 ∧ (rep r i)^3=1 := by
  rcases eq_or_ne i 0 with rfl | h0
  · simp [rep_zero]
  rcases eq_or_ne i 1 with rfl | h1
  · exact ⟨by rw [rep_one,companion_det],by rw [rep_one,companion_cube]⟩
  rcases eq_or_ne i 2 with rfl | h2
  · exact ⟨by rw [rep_two,Matrix.det_mul,Matrix.det_mul,H_det,companion_det]; simp, by rw [rep_two,conjugate_companion_cube]⟩
  have hpos : 1 ≤ r := by
    have h0' : i.val≠0 := fun h => h0 (Fin.ext h)
    have h1' : i.val≠1 := fun h => h1 (Fin.ext h)
    have h2' : i.val≠2 := fun h => h2 (Fin.ext h)
    omega
  have hn : ¬cyclicIndex i := by
    rintro (h|h)
    · exact h1 (Fin.ext h)
    · exact h2 (Fin.ext h)
  rw [rep_near r i hn]
  exact ⟨by rw [near_det r hpos,nearRep_trace,mul_zero,add_zero],near_cube r hpos _⟩

theorem rep_coverage (r : ℕ) (g : M2 (ZMod (3^(r+1)))) (hd : g.det=1) (hc : g^3=1) :
    ∃ i : Fin 7, (i.val < 3 ∨ 0 < r) ∧ ∃ U : M2 (ZMod (3^(r+1))), U.det=1 ∧ g*U=U*rep r i := by
  by_cases he : redMatrix r g=1
  · cases r with
    | zero =>
      have h : g=1 := by
        ext i j
        have e := congrArg (fun M : M2 (ZMod 3) => M i j) he
        change (ZMod.castHom (dvd_refl 3) (ZMod 3)) (g i j)=_ at e
        simpa [ZMod.castHom_self] using e
      exact ⟨0,Or.inl (by decide),1,by simp [h,rep_zero]⟩
    | succ r =>
      obtain ⟨i,U,hu,h⟩ := near_representative (r+1) (by omega) g hd hc he
      let j : Fin 7 := ⟨if i.val=0 then 0 else i.val+2,by have := i.isLt; split <;> omega⟩
      have hj : ¬cyclicIndex j := by dsimp [j,cyclicIndex]; split <;> omega
      have hj' : indexNear j=i := by apply Fin.ext; dsimp [indexNear,j]; split <;> split <;> omega
      refine ⟨j,Or.inr (by omega),U,hu,?_⟩
      rw [rep_near _ _ hj,hj']
      exact h
  · obtain ⟨U,hu,h|h⟩ := cyclic_representative r g hd hc he
    · exact ⟨1,Or.inl (by decide),U,hu,by rwa [rep_one]⟩
    · exact ⟨2,Or.inl (by decide),U,hu,by rwa [rep_two]⟩

end EC87

namespace EC87
open Matrix

def residueRep (i : Fin 7) : M2 (ZMod 3) := if i.val=1 then companion else if i.val=2 then H*companion*H else 1

theorem rep_reduce (r : ℕ) (i : Fin 7) (hi : i.val < 3 ∨ 0 < r) : redMatrix r (rep r i)=residueRep i := by
  have hzero : redMatrix r (1 : M2 (ZMod (3^(r+1)))) = 1 := map_one (modThree r).mapMatrix
  rcases eq_or_ne i 0 with rfl | h0
  · simpa [rep_zero,residueRep] using hzero
  rcases eq_or_ne i 1 with rfl | h1
  · rw [rep_one]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [redMatrix,residueRep,companion]
  rcases eq_or_ne i 2 with rfl | h2
  · rw [rep_two]
    change (modThree r).mapMatrix (H*companion*H)=residueRep 2
    rw [map_mul,map_mul]
    have hH : (modThree r).mapMatrix H=H := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [H]
    have hC : (modThree r).mapMatrix companion=companion := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [companion]
    rw [hH,hC]
    rfl
  have h0' : i.val≠0 := fun h => h0 (Fin.ext h)
  have h1' : i.val≠1 := fun h => h1 (Fin.ext h)
  have h2' : i.val≠2 := fun h => h2 (Fin.ext h)
  have hr : r≠0 := by omega
  have hc : ¬cyclicIndex i := fun h=>h.elim h1' h2'
  rw [rep_near r i hc]
  have h3 : modThree r 3=0 := (map_natCast (modThree r) 3).trans (by decide)
  ext j k
  change modThree r ((1 : M2 (ZMod (3^(r+1)))) j k + (3:ZMod (3^(r+1)))^r * nearRep (indexNear i) j k) = residueRep i j k
  rw [map_add,map_mul,map_pow,h3,zero_pow hr,zero_mul,add_zero]
  change redMatrix r 1 j k = _
  rw [hzero]
  simp [residueRep,h1',h2']

theorem residue_distinct_direct : ∀ i j : Fin 7, ∀ U : M2 (ZMod 3), U.det=1 →
    U*residueRep i=residueRep j*U → (cyclicIndex i ∨ cyclicIndex j) → i=j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem residue_distinct_inverse : ∀ i j : Fin 7, ∀ U : M2 (ZMod 3), U.det=-1 →
    U*(residueRep i)^2=residueRep j*U → (cyclicIndex i ∨ cyclicIndex j) → i=j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem rep_unique (r : ℕ) (i j : Fin 7) (hi : i.val < 3 ∨ 0 < r) (hj : j.val < 3 ∨ 0 < r)
    (U : M2 (ZMod (3^(r+1)))) (h : U.det=1 ∧ U*rep r i=rep r j*U ∨ U.det=-1 ∧ U*(rep r i)^2=rep r j*U) : i=j := by
  by_cases hcyc : cyclicIndex i ∨ cyclicIndex j
  · let V := redMatrix r U
    let f := modThree r
    rcases h with ⟨hd,he⟩ | ⟨hd,he⟩
    · have hdet : V.det=1 := by change (f.mapMatrix U).det=1; rw [←RingHom.map_det,hd,map_one]
      have e := congrArg f.mapMatrix he
      rw [map_mul,map_mul] at e
      change V*redMatrix r (rep r i)=redMatrix r (rep r j)*V at e
      rw [rep_reduce r i hi,rep_reduce r j hj] at e
      exact residue_distinct_direct i j V hdet e hcyc
    · have hdet : V.det=-1 := by change (f.mapMatrix U).det=-1; rw [←RingHom.map_det,hd,map_neg,map_one]
      have e := congrArg f.mapMatrix he
      rw [map_mul,map_mul,map_pow] at e
      change V*(redMatrix r (rep r i))^2=redMatrix r (rep r j)*V at e
      rw [rep_reduce r i hi,rep_reduce r j hj] at e
      exact residue_distinct_inverse i j V hdet e hcyc
  · have hni : ¬cyclicIndex i := fun h=>hcyc (Or.inl h)
    have hnj : ¬cyclicIndex j := fun h=>hcyc (Or.inr h)
    by_cases hr : 1 ≤ r
    · rw [rep_near r i hni,rep_near r j hnj] at h
      have e := near_unique r hr (indexNear i) (indexNear j) U h
      fin_cases i <;> fin_cases j <;> first | contradiction | exact rfl
    · have e : r=0 := by omega
      have hi0 : i.val=0 := by simp [cyclicIndex] at hni; omega
      have hj0 : j.val=0 := by simp [cyclicIndex] at hnj; omega
      exact Fin.ext (hi0.trans hj0.symm)

end EC87
