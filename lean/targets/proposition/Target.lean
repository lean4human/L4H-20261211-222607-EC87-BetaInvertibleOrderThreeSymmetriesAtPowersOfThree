import Mathlib

def wishpool_target_prop : Prop :=
  ∀ r : ℕ, 0 < r →
    let R := ZMod (3 ^ r)
    let I := Fin 2 ⊕ Fin 2
    let q (v : I → R) : R :=
      v (Sum.inl 0) * v (Sum.inr 0) + v (Sum.inl 1) * v (Sum.inr 1)
    let preserves (T : Matrix I I R) : Prop :=
      ∀ v, q (Matrix.mulVec T v) = q v
    let generator (T : Matrix I I R) : Prop :=
      T ^ 3 = 1 ∧ T ≠ 1 ∧ preserves T ∧
        IsUnit (T.toBlocks₁₂.det) ∧ IsUnit ((T ^ 2).toBlocks₁₂.det)
    let equivalent (T U : Matrix I I R) : Prop :=
      ∃ P : Matrix I I R, IsUnit P.det ∧ preserves P ∧ P.toBlocks₁₂ = 0 ∧
        (P * T = U * P ∨ P * T ^ 2 = U * P)
    let J : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]
    let C : Matrix (Fin 2) (Fin 2) R := !![0, -1; 1, -1]
    let H : Matrix (Fin 2) (Fin 2) R := !![-1, 0; 0, 1]
    let nearIdentity (X : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
      1 + ((3 ^ (r - 1) : ℕ) : R) • X
    let count : ℕ := if r = 1 then 3 else 7
    let representative (i : Fin count) : Matrix I I R :=
      let g : Matrix (Fin 2) (Fin 2) R :=
        match i.val with
        | 0 => 1
        | 1 => C
        | 2 => H * C * H
        | 3 => nearIdentity !![0, 1; 0, 0]
        | 4 => nearIdentity !![0, -1; 0, 0]
        | 5 => nearIdentity !![1, 0; 0, -1]
        | 6 => nearIdentity J
        | _ => 1
      Matrix.fromBlocks (-g) (-(g * J)) (-(J * g)) 0
    (∀ i, generator (representative i)) ∧
      (∀ T, generator T → ∃! i : Fin count, equivalent (representative i) T)
