import Cyclic

namespace EC87
open Matrix

def modThree (r : ℕ) : ZMod (3^(r+1)) →+* ZMod 3 :=
  ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero r)) _

theorem unit_of_modThree_ne_zero (r : ℕ) (a : ZMod (3^(r+1))) (h : modThree r a ≠ 0) : IsUnit a := by
  have : IsLocalHom (modThree r) := ZMod.isLocalHom_castHom_pow (Nat.succ_ne_zero r)
  exact IsLocalHom.map_nonunit a (isUnit_iff_ne_zero.mpr h)

theorem modThree_two (r : ℕ) : IsUnit (2 : ZMod (3^(r+1))) := by
  apply unit_of_modThree_ne_zero
  rw [map_ofNat]
  decide

theorem square_root_of_modThree_one (r : ℕ) (a : ZMod (3^(r+1))) (h : modThree r a=1) :
    ∃ b : ZMod (3^(r+1)), b*b=a := by
  have : NeZero (3^(r+1)) := ⟨by positivity⟩
  have hu : IsUnit a := unit_of_modThree_ne_zero r a (h.symm ▸ one_ne_zero)
  let u := hu.unit
  have hcard : u ^ Fintype.card (ZMod (3^(r+1)))ˣ = 1 := pow_card_eq_one
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)] at hcard
  norm_num at hcard
  have e : a^(3^r*2)=1 := by
    exact congrArg Units.val hcard
  let b := a^(3^r)
  have hb : b*b=1 := by rw [← pow_two, ← pow_mul, e]
  have hbmod : modThree r b=1 := by simp [b,h]
  have hplus : IsUnit (b+1) := by
    apply unit_of_modThree_ne_zero r
    rw [map_add,hbmod,map_one]
    decide
  have hz : (b-1)*(b+1)=0 := by linear_combination hb
  have hbon : b=1 := by
    apply sub_eq_zero.mp
    apply hplus.mul_right_cancel
    simpa using hz
  have hodd : Odd (3^r) := Odd.pow (by decide : Odd (3:ℕ))
  obtain ⟨k,hk⟩ := hodd
  refine ⟨a^(k+1),?_⟩
  rw [← pow_add]
  calc
    _ = a^(3^r+1) := congrArg (fun n : ℕ => a^n) (by omega)
    _ = b*a := pow_succ _ _
    _ = a := by rw [hbon,one_mul]

end EC87

namespace EC87
open Matrix

def redMatrix (r : ℕ) (g : M2 (ZMod (3^(r+1)))) : M2 (ZMod 3) := g.map (modThree r)

theorem cyclic_vector_modThree (r : ℕ) (g : M2 (ZMod (3^(r+1))))
    (hd : g.det=1) (hc : g^3=1) (hn : redMatrix r g ≠ 1) :
    ∃ v : Fin 2 → ZMod (3^(r+1)), IsUnit (cyclicBasis g v).det := by
  let f := modThree r
  let h := redMatrix r g
  have hdet : h.det=1 := by
    change (f.mapMatrix g).det=1
    rw [← RingHom.map_det,hd,map_one]
  have hpow : h^3=1 := by
    change (f.mapMatrix g)^3=1
    rw [← map_pow,hc,map_one]
  have hfinite : ∀ M : M2 (ZMod 3), M.det=1 → M^3=1 → M≠1 →
    ∃ v : Fin 2 → ZMod 3, (cyclicBasis M v).det ≠ 0 := by decide
  obtain ⟨w,hw⟩ := hfinite h hdet hpow hn
  have hs : Function.Surjective f := ZMod.castHom_surjective _
  choose v hv using fun i => hs (w i)
  refine ⟨v,unit_of_modThree_ne_zero r _ ?_⟩
  have he : f.mapMatrix (cyclicBasis g v)=cyclicBasis h w := by
    ext i j
    fin_cases j
    · simpa [cyclicBasis] using hv i
    · simp [cyclicBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv, h, redMatrix, f]
  change f (cyclicBasis g v).det ≠ 0
  rw [RingHom.map_det,he]
  exact hw

end EC87

namespace EC87
open Matrix

variable {R : Type*} [CommRing R]

def H : M2 R := !![-1,0;0,1]

theorem H_sq : (H : M2 R)*H=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H,Matrix.mul_apply,Fin.sum_univ_two]

theorem H_det : (H : M2 R).det = -1 := by simp [H,Matrix.det_fin_two]

theorem cyclic_representative (r : ℕ) (g : M2 (ZMod (3^(r+1))))
    (hd : g.det=1) (hc : g^3=1) (hn : redMatrix r g≠1) :
    ∃ U : M2 (ZMod (3^(r+1))), U.det=1 ∧
      (g*U=U*companion ∨ g*U=U*(H*companion*H)) := by
  obtain ⟨v,hv⟩ := cyclic_vector_modThree r g hd hc hn
  let V := cyclicBasis g v
  have he : g*V=V*companion := cyclic_conjugate g hd hc v hv
  let d := V.det
  let u := hv.unit
  let e : ZMod (3^(r+1)) := ↑u⁻¹
  have hde : d*e=1 := by change (↑u : ZMod (3^(r+1)))*↑u⁻¹=1; simp
  have hunit : IsUnit e := (u⁻¹).isUnit
  have hmod : modThree r e≠0 := (hunit.map (modThree r)).ne_zero
  have hcases : modThree r e=1 ∨ modThree r e=-1 := by
    have hh : ∀ a : ZMod 3, a≠0 → a=1 ∨ a=-1 := by decide
    exact hh _ hmod
  rcases hcases with h | h
  · obtain ⟨b,hb⟩ := square_root_of_modThree_one r e h
    refine ⟨b • V,?_,Or.inl ?_⟩
    · rw [Matrix.det_smul,Fintype.card_fin,pow_two,hb]
      exact (mul_comm e d).trans hde
    · rw [Matrix.mul_smul,Matrix.smul_mul,he]
  · have h' : modThree r (-e)=1 := by rw [map_neg,h,neg_neg]
    obtain ⟨b,hb⟩ := square_root_of_modThree_one r (-e) h'
    refine ⟨b • (V*H),?_,Or.inr ?_⟩
    · rw [Matrix.det_smul,Fintype.card_fin,pow_two,hb,Matrix.det_mul,H_det,mul_neg,mul_one,neg_mul,mul_neg,neg_neg]
      exact (mul_comm e d).trans hde
    · rw [Matrix.mul_smul,Matrix.smul_mul,← mul_assoc,he]
      simp only [mul_assoc, ← mul_assoc H H, H_sq, one_mul]

end EC87

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

theorem companion_det : (companion : M2 R).det = 1 := by simp [companion,Matrix.det_fin_two]

theorem companion_cube : (companion : M2 R)^3=1 := by
  rw [pow_succ,pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companion, Matrix.mul_apply,Fin.sum_univ_two]

theorem centralizer_companion_mod3 : ∀ U : M2 (ZMod 3), U.det=1 →
    U*companion ≠ (H*companion*H)*U := by decide

theorem inverse_companion_mod3 : ∀ U : M2 (ZMod 3), U.det=-1 →
    U*(companion^2) ≠ (H*companion*H)*U := by decide

end EC87
