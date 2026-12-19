import ModThree

namespace EC87
open Matrix

theorem modThree_zero_iff (r : ℕ) (a : ZMod (3^(r+1))) : modThree r a=0 ↔ ∃ b, a=3*b := by
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective a
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨b,hb⟩ := h
    exact ⟨(b : ZMod (3^(r+1))), by rw [hb,Nat.cast_mul]; norm_num⟩
  · rintro ⟨b,rfl⟩
    rw [map_mul,show modThree r 3=0 by exact (map_natCast (modThree r) 3).trans (by decide),zero_mul]

theorem pow_annihilator (r s : ℕ) (hs : s ≤ r) (a : ZMod (3^(r+1)))
    (ha : (3:ZMod (3^(r+1)))^s*a=0) : modThree r a=0 := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective a
  have hcast : ((3^s*n : ℕ) : ZMod (3^(r+1)))=0 := by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using ha
  rw [ZMod.natCast_eq_zero_iff] at hcast
  have hh : 3^(r+1)=3^s*3^(r+1-s) := by rw [← pow_add]; congr 1; omega
  rw [hh] at hcast
  have hd : 3^(r+1-s) ∣ n := (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 3^s) hcast)
  have h3 : 3 ∣ 3^(r+1-s) := dvd_pow_self 3 (by omega)
  rw [map_natCast,ZMod.natCast_eq_zero_iff]
  exact h3.trans hd

theorem red_zero_iff (r : ℕ) (X : M2 (ZMod (3^(r+1)))) : redMatrix r X=0 ↔ ∃ Y : M2 (ZMod (3^(r+1))), X=(3:ZMod (3^(r+1))) • Y := by
  constructor
  · intro h
    have ha (i j : Fin 2) : ∃ b, X i j=3*b := by
      apply (modThree_zero_iff r _).mp
      exact congrArg (fun M : M2 (ZMod 3) => M i j) h
    choose Y hy using ha
    exact ⟨Y, by ext i j; exact hy i j⟩
  · rintro ⟨Y,rfl⟩
    ext i j
    change modThree r (3*Y i j)=0
    rw [map_mul,show modThree r 3=0 by exact (map_natCast (modThree r) 3).trans (by decide),zero_mul]

end EC87

namespace EC87
open Matrix
variable {R : Type*} [CommRing R]

theorem cube_expansion (a : R) (X : M2 R) :
    (1+a•X)^3 = 1 + (3*a)•X + (3*a*a)•(X*X) + (a^3)•(X*X*X) := by
  simp only [pow_succ, pow_zero, one_mul, Matrix.add_mul, Matrix.mul_add,
    mul_one, Matrix.smul_mul, Matrix.mul_smul]
  module

theorem near_identity_step (r s : ℕ) (hs : 1 ≤ s) (hsr : s < r)
    (X : M2 (ZMod (3^(r+1)))) (hc : (1+(3:ZMod (3^(r+1)))^s • X)^3=1) :
    redMatrix r X=0 := by
  let a : ZMod (3^(r+1)) := 3
  have h1 : a^(s+1)=3*a^s := by exact (pow_succ a s).trans (mul_comm _ _)
  have h3 : (a^s)^3=a^(s+1)*a^(2*s-1) := by
    rw [←pow_mul, ←pow_add]
    congr 1
    omega
  have he := hc
  change (1+a^s•X)^3=1 at he
  rw [cube_expansion,←h1,h3,← smul_smul,← smul_smul] at he
  have hz : a^(s+1) • (X+a^s•(X*X)+a^(2*s-1)•(X*X*X))=0 := by
    rw [smul_add,smul_add]
    have h := congrArg (fun M : M2 (ZMod (3^(r+1))) => M-1) he
    abel_nf at h ⊢
    exact h
  have hre : redMatrix r (X+a^s•(X*X)+a^(2*s-1)•(X*X*X))=0 := by
    ext i j
    exact pow_annihilator r (s+1) (by omega) _ (congrArg (fun M : M2 (ZMod (3^(r+1))) => M i j) hz)
  have ha : modThree r a=0 := (map_natCast (modThree r) 3).trans (by decide)
  ext i j
  have e := congrArg (fun M : M2 (ZMod 3) => M i j) hre
  change modThree r (X i j + a^s*(X*X) i j + a^(2*s-1)*(X*X*X) i j)=0 at e
  simpa [redMatrix,map_add,map_mul,map_pow,ha,zero_pow (by omega : s≠0),zero_pow (by omega : 2*s-1≠0)] using e

end EC87

namespace EC87
open Matrix

theorem near_identity_filtration (r : ℕ) (g : M2 (ZMod (3^(r+1))))
    (hc : g^3=1) (hred : redMatrix r g=1) :
    ∃ X : M2 (ZMod (3^(r+1))), g=1+(3:ZMod (3^(r+1)))^r•X := by
  have hzero : redMatrix r (g-1)=0 := by
    change (modThree r).mapMatrix (g-1)=0
    rw [map_sub]
    change redMatrix r g-(modThree r).mapMatrix 1=0
    rw [hred,map_one,sub_self]
  obtain ⟨Y,hY⟩ := (red_zero_iff r (g-1)).mp hzero
  have hinit : g=1+(3:ZMod (3^(r+1)))^1•Y := by rw [pow_one,←hY]; abel
  have hgen (s : ℕ) (hs : s < r) (hpos : 1 ≤ s)
      (h : ∃ X : M2 (ZMod (3^(r+1))), g=1+(3:ZMod (3^(r+1)))^s•X) :
      ∃ X : M2 (ZMod (3^(r+1))), g=1+(3:ZMod (3^(r+1)))^(s+1)•X := by
    obtain ⟨X,hX⟩ := h
    have hz := near_identity_step r s hpos hs X (hX ▸ hc)
    obtain ⟨W,hW⟩ := (red_zero_iff r X).mp hz
    refine ⟨W,?_⟩
    rw [hX,hW,smul_smul]
    congr 1
    exact congrArg (· • W) (pow_succ (3:ZMod (3^(r+1))) s).symm
  cases r with
  | zero => exact ⟨g-1,by simp⟩
  | succ r =>
    have e : ∀ s : ℕ, s ≤ r → ∃ X : M2 (ZMod (3^(r+1+1))), g=1+(3:ZMod (3^(r+1+1)))^(s+1)•X := by
      intro s
      induction s with
      | zero => intro _; exact ⟨Y,hinit⟩
      | succ s ih => intro h; exact hgen (s+1) (by omega) (by omega) (ih (by omega))
    exact e r (le_refl r)

end EC87

namespace EC87
open Matrix

theorem high_pow_zero (r : ℕ) (hr : 1 ≤ r) : (3 : ZMod (3^(r+1)))^r * 3^r=0 := by
  have h : ((3:ZMod (3^(r+1)))^(r+1))=0 := ZMod.natCast_pow_eq_zero_of_le 3 (le_refl (r+1))
  calc
    _ = (3:ZMod (3^(r+1)))^(r+r) := (pow_add _ _ _).symm
    _ = (3:ZMod (3^(r+1)))^((r+1)+(r-1)) := congrArg (fun x : ℕ => (3:ZMod (3^(r+1)))^x) (by omega)
    _ = 0 := by
      exact (pow_add (3:ZMod (3^(r+1))) (r+1) (r-1)).trans (by rw [h,zero_mul])

theorem near_det (r : ℕ) (hr : 1 ≤ r) (X : M2 (ZMod (3^(r+1)))) :
    (1+(3:ZMod (3^(r+1)))^r • X).det=1+(3:ZMod (3^(r+1)))^r*X.trace := by
  let a : ZMod (3^(r+1)) := 3^r
  have ha : a*a=0 := high_pow_zero r hr
  change (1+a•X).det=1+a*X.trace
  simp [Matrix.det_fin_two,Matrix.trace_fin_two]
  linear_combination (X 0 0*X 1 1-X 0 1*X 1 0)*ha

theorem near_trace_zero (r : ℕ) (hr : 1 ≤ r) (X : M2 (ZMod (3^(r+1))))
    (hd : (1+(3:ZMod (3^(r+1)))^r • X).det=1) : (redMatrix r X).trace=0 := by
  rw [near_det r hr, add_eq_left] at hd
  have h := pow_annihilator r r (le_refl _) _ hd
  change ((modThree r).mapMatrix X).trace=0
  simpa [Matrix.trace_fin_two, map_add] using h

end EC87
