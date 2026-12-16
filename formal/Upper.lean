import Seven
set_option autoImplicit false
namespace Rect
variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {M : Mat α β} {L : List α} {C : List β}

theorem six (av : Avoid M C) (nd : L.Nodup) (nc : C.Nodup) (n : N C = 18)
    (total : (N L = 16 ∧ W M L C = 101) ∨ (N L = 17 ∧ W M L C = 106))
    (lo : ∀ i ∈ L, 6 ≤ R M C i) : ∀ j ∈ C, D M L j ≤ 6 := by
  intro j hj
  have := cap av nd nc hj lo (.inr n)
  have ne : D M L j ≠ 7 := excludeSeven av nd nc hj n (total:=total) (lo:=lo)
  omega

omit [DecidableEq β] in
theorem margin (av : Avoid M C) (nd : L.Nodup) (h : ∀ j ∈ C, D M L j ≤ 6)
    (i : α) (hi : i ∈ L) :
    5*R M C i ≤ 2*(N L-1) + 6*N C - W M L C := by
  have u := rowMargin M C i (D M L) 6 h
  rw [weight] at u
  have := inside av nd hi
  omega

/-- A linear combination of shortfall, heavy incidences and ordered pairs. -/
private theorem shortfall (t d : Int) (ht : 0 ≤ t) (hd : t ≤ d) (hu : d ≤ 6) :
    20*t + 9*d ≤ 56 + 3*(t*d) + Q t := by
  have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 := by omega
  unfold Q
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem upper16x18 (av : Avoid M C) (nd : L.Nodup) (nc : C.Nodup)
    (m : N L = 16) (n : N C = 18) : W M L C ≤ 100 := by
  apply Classical.byContradiction
  intro bad
  have del : ∀ i ∈ L, W M L C - 95 ≤ R M C i := by
    intro i hi
    have u := fifteen av (nd.erase i) (by rw [dropN hi,m]; decide) (.inr n)
    have := dropW M C nd hi
    omega
  have w : W M L C = 101 := by
    have u := floorSum L (R M C) _ del
    change N L * _ ≤ W M L C at u
    rw [m] at u; omega
  have lo : ∀ i ∈ L, 6 ≤ R M C i := fun i hi => by have := del i hi; omega
  have d := six av nd nc n (.inl ⟨m,w⟩) lo
  have hi : ∀ i ∈ L, R M C i ≤ 7 := by
    intro i hi; have := margin av nd d i hi; omega
  let H := L.filter (heavy M C)
  have k : N H = 5 := by unfold H; rw [exactHeavy M L C lo hi,w,m]; decide
  have wh : W M H C = N H * 7 := (heavies M L C hi).1
  have q := pairs av (L:=H) (List.filter_sublist.nodup nd)
  have z := dotBound av nd (heavy M C)
  change S C (fun j => D M H j * D M L j) ≤ W M H C + N H * _ at z
  have f := mono (l:=C) (fun j hj => shortfall _ _ (posD M H j)
    (filtD M L (heavy M C) j) (d j hj))
  simp only [add,mul,const,weight,wh,k,n,w] at f
  rw [k] at q
  rw [wh,k,m] at z
  omega

theorem upper17 (av : Avoid M C) (nd : L.Nodup) (nc : C.Nodup)
    (m : N L = 17) (n : N C = 18) : W M L C ≤ 105 := by
  apply Classical.byContradiction
  intro bad
  have del : ∀ i ∈ L, W M L C - 100 ≤ R M C i := by
    intro i hi
    have u := upper16x18 av (nd.erase i) nc (by rw [dropN hi,m]; decide) n
    have := dropW M C nd hi
    omega
  have w : W M L C = 106 := by
    have u := floorSum L (R M C) _ del
    change N L * _ ≤ W M L C at u
    rw [m] at u; omega
  have lo : ∀ i ∈ L, 6 ≤ R M C i := fun i hi => by have := del i hi; omega
  have d := six av nd nc n (.inr ⟨m,w⟩) lo
  have u : W M L C ≤ N L * 6 := bound _ _ _ (by
    intro i hi; have := margin av nd d i hi; omega)
  omega

theorem upper16 (av : Avoid M C) (nd : L.Nodup) (nc : C.Nodup)
    (m : N L = 16) (n : N C = 17) : W M L C ≤ 97 := by
  apply Classical.byContradiction
  intro bad
  have lo : ∀ i ∈ L, 6 ≤ R M C i := by
    intro i hi
    have u := fifteen av (nd.erase i) (by rw [dropN hi,m]; decide) (.inl n)
    have := dropW M C nd hi
    omega
  have d : ∀ j ∈ C, D M L j ≤ 6 := by
    intro j hj; have := cap av nd nc hj lo (.inl n); omega
  have u : W M L C ≤ N L * 6 := bound _ _ _ (by
    intro i hi; have := margin av nd d i hi; omega)
  omega
end Rect
