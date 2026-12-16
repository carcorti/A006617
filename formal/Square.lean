import A006617
set_option autoImplicit false
namespace Rect

/-- Drop column O, the first column of the cyclic witness. -/
def square : Mat (Fin 17) (Fin 17) := fun i j => witness17 i j.succ

theorem squareOK : weightOf square = 102 ∧ Avoid square (List.finRange 17) := by
  unfold Avoid
  decide +kernel

theorem squareBound (M : Mat (Fin 17) (Fin 17)) (av : Avoid M (List.finRange 17)) :
    weightOf M ≤ 102 := by
  let L := List.finRange 17
  have nd : L.Nodup := List.nodup_finRange _
  have m : N L = 17 := by decide
  change W M L L ≤ 102
  apply Classical.byContradiction
  intro bad
  have lo : ∀ i ∈ L, 6 ≤ R M L i := by
    intro i hi
    have u := upper16 av (nd.erase i) nd (by rw [dropN hi,m]; decide) m
    have := dropW M L nd hi
    change W M (L.erase i) L ≤ 97 at u
    omega
  have d : ∀ j ∈ L, D M L j ≤ 6 := by
    intro j hj
    have u := cap av nd nd hj lo (.inl m)
    change D M L j ≤ N L - 11 at u
    omega
  have u := bound L (D M L) 6 d
  rw [weight,m] at u
  omega

theorem square17 : threshold 17 17 103 :=
  least (by decide) squareOK.1 squareOK.2 squareBound

#print axioms square17
end Rect
