import Target
import Transport

open EC87
open Matrix hiding J

theorem wishpool_solution : wishpool_target_prop := by
  intro r hr
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  let n := if s+1=1 then 3 else 7
  let R := ZMod (3^(s+1))
  have hn : n ≤ 7 := by dsimp [n]; split <;> omega
  let idx (i : Fin n) : Fin 7 := Fin.castLE hn i
  have hidx (i : Fin n) : (idx i).val < 3 ∨ 0 < s := by
    have h := i.isLt
    by_cases hs : s=0
    · left; simpa [n,hs,idx] using h
    · right; omega
  let gRep (i : Fin n) : M2 R := match i.val with
        | 0 => 1
        | 1 => companion
        | 2 => H*companion*H
        | 3 => 1+((3^(s+1-1):ℕ):R)•!![0,1;0,0]
        | 4 => 1+((3^(s+1-1):ℕ):R)•!![0,-1;0,0]
        | 5 => 1+((3^(s+1-1):ℕ):R)•!![1,0;0,-1]
        | 6 => 1+((3^(s+1-1):ℕ):R)•EC87.J
        | _ => 1
  have hrep (i : Fin n) : gRep i = rep s (idx i) := by
    have h := (idx i).isLt
    generalize he : i.val = k
    have hk : k < 7 := by simpa [idx,he] using h
    interval_cases k <;> simp [gRep,rep,idx,he,indexNear,nearRep,R,Nat.cast_pow]
  let gen (M : M4 R) : Prop := M^3=1 ∧ M≠1 ∧ EC87.preserves M ∧ IsUnit M.toBlocks₁₂.det ∧ IsUnit (M^2).toBlocks₁₂.det
  let eqv (A B : M4 R) : Prop := ∃ P : M4 R, IsUnit P.det ∧ EC87.preserves P ∧ P.toBlocks₁₂=0 ∧ (P*A=B*P ∨ P*A^2=B*P)
  have hEq (A B : M4 R) : eqv A B ↔ EC87.equiv A B := by simp only [eqv,EC87.equiv,allowed,and_assoc]
  change (∀ i : Fin n, gen (EC87.T (gRep i))) ∧ (∀ M : M4 R, gen M → ∃! i : Fin n, eqv (EC87.T (gRep i)) M)
  constructor
  · intro i
    rw [hrep i]
    have hd := rep_det_cube s (idx i) (hidx i)
    have hu := T_units _ hd.1
    have : NeZero (3^(s+1)) := ⟨by positivity⟩
    exact ⟨T_cube _ hd.2,T_ne_one _,T_preserves _ hd.1,hu.1,hu.2⟩
  · intro M hM
    obtain ⟨i,hi,he,hu⟩ := classify s M hM.2.2.2.1 hM.2.2.1 hM.1
    have hin : i.val < n := by dsimp [n]; split <;> omega
    let j : Fin n := ⟨i.val,hin⟩
    have hji : idx j=i := Fin.ext rfl
    refine ⟨j,?_,?_⟩
    · change eqv (EC87.T (gRep j)) M
      rw [hEq]
      rw [hrep j,hji]
      exact he
    · intro k hk
      change eqv (EC87.T (gRep k)) M at hk
      rw [hEq] at hk
      rw [hrep k] at hk
      have e := hu (idx k) (hidx k) hk
      exact Fin.ext (by simpa [idx,j] using congrArg Fin.val e)

#print axioms wishpool_solution
