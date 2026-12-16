import Base
set_option autoImplicit false
namespace Rect
variable {α β : Type} [DecidableEq α] {M : Mat α β} {L : List α} {C : List β}

private theorem shortLine (t y : Int) (hy : 5 ≤ y ∧ y ≤ 6) :
    36*t - 12*(6-y) - 6*(t*y) ≤ Q t := by
  have := tangent t 3
  have := tangent t 0
  rcases show y=5 ∨ y=6 by omega with rfl|rfl <;> omega

private theorem clash (k b : Int) (hk : k ≤ 15)
    (h : (b=9 ∧ 3 ≤ k) ∨ (b=12 ∧ 6 ≤ k))
    (e : 42*k - 12*b ≤ 2*k*(k-1)) : False := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · have := Int.mul_nonneg (show 0 ≤ k-3 by omega) (show 0 ≤ 15-k by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ k-6 by omega) (show 0 ≤ 15-k by omega)
    grind

theorem fifteen (av : Avoid M C) (nd : L.Nodup) (m : N L = 15)
    (n : N C = 17 ∨ N C = 18) : W M L C ≤ 3*N C + 41 := by
  apply Classical.byContradiction
  intro bad
  have u := pairs av nd
  rw [m] at u
  have line := fun j (_ : j ∈ C) => tangent (D M L j) 5
  have d : ∀ j ∈ C, 5 ≤ D M L j ∧ D M L j ≤ 6 := by
    intro j hj
    apply sharp
    apply Int.le_of_eq
    symm
    apply tight line _ j hj
    simp only [sub,mul,const,weight]
    omega
  have hi : ∀ i ∈ L, R M C i ≤ 7 := by
    intro i hi
    have e : ∀ j ∈ C, 5 * a M i j ≤ D M L j * a M i j := by
      intro j hj
      have := d j hj
      rcases bit M i j with h|h <;> rw [h] <;> simp <;> omega
    have h := mono e
    rw [mul] at h
    change 5 * R M C i ≤ _ at h
    have z := inside av nd hi
    rw [m] at z
    omega
  let p := heavy M C
  have w := heavies M L C hi
  have t := dotBound av nd p
  have q := pairs av (L := L.filter p) (List.filter_sublist.nodup nd)
  have f := mono (l:=C) (fun j hj => shortLine (D M (L.filter p) j) _ (d j hj))
  simp only [sub,mul,const,weight] at f
  rw [m] at t
  have less : N (L.filter p) ≤ 15 := by
    have := List.length_filter_le p L
    unfold N at *; omega
  apply clash (N (L.filter p)) (6*N C - W M L C) less
  · have z := basic av nd
    rw [m] at z
    unfold p at *
    omega
  · unfold p at *
    omega
end Rect
