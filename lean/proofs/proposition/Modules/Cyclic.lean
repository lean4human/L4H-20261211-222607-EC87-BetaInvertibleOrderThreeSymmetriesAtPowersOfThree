import Equivalence

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

def cyclicBasis (g : M2 R) (v : Fin 2 → R) : M2 R := fun i j => ![v i, (g *ᵥ v) i] j

def companion : M2 R := !![0,-1;1,-1]

theorem cayley_two (g : M2 R) (hd : g.det=1) :
    g*g = g.trace • g - 1 := by
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    first | linear_combination -hd | ring

theorem cyclic_conjugate (g : M2 R) (hd : g.det=1) (hc : g^3=1)
    (v : Fin 2 → R) (hv : IsUnit (cyclicBasis g v).det) :
    g * cyclicBasis g v = cyclicBasis g v * companion := by
  let V := cyclicBasis g v
  let t := g.trace
  have hCH : g*g=t • g-1 := cayley_two g hd
  have hrel : (t*t-1) • g -(t+1) • (1 : M2 R)=0 := by
    have h : g*(g*g)=1 := by rw [← pow_two, ← pow_succ', hc]
    rw [hCH, Matrix.mul_sub, Matrix.mul_smul, hCH, mul_one, smul_sub, smul_smul] at h
    rw [sub_smul, one_smul, add_smul, one_smul]
    abel_nf at h ⊢
    simpa only [one_smul, neg_one_smul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using (sub_eq_zero.mpr h)
  have hrelv := congrArg (· *ᵥ v) hrel
  have hz (i : Fin 2) : (t*t-1)*(g*ᵥv) i - (t+1)*v i = 0 := by
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, zero_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hrelv i
  have hx : V *ᵥ ![-(t+1),t*t-1] = 0 := by
    ext i
    simp [V, cyclicBasis, Matrix.mulVec, Fin.sum_univ_two, dotProduct]
    have e := hz i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e
    linear_combination e
  have hy := congrArg (V⁻¹ *ᵥ ·) hx
  rw [mulVec_mulVec, nonsing_inv_mul _ hv, one_mulVec, mulVec_zero] at hy
  have ht : t+1=0 := by
    have e := congrFun hy 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply, neg_eq_zero] at e
    exact e
  have hneg : t = -1 := eq_neg_of_add_eq_zero_left ht
  have hg2 : (g*g)*ᵥv = -(g*ᵥv)-v := by
    rw [hCH,hneg,Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,neg_one_smul]
  change g*V=V*companion
  ext i j
  fin_cases j
  · simp [V, cyclicBasis, companion, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have e := congrFun hg2 i
    rw [← mulVec_mulVec] at e
    fin_cases i <;> simp [V, cyclicBasis, companion, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] at e ⊢ <;> linear_combination e

end EC87
