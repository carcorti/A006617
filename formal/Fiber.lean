import Fifteen
set_option autoImplicit false
namespace Rect
variable {α β : Type} {M : Mat α β} {L : List α} {C : List β}
def through (M : Mat α β) (c : β) (i : α) := M i c
def yes (M : Mat α β) (L : List α) (c : β) := L.filter (through M c)
def no (M : Mat α β) (L : List α) (c : β) := L.filter (fun i => !(through M c i))

theorem sizeYes (M : Mat α β) (L : List α) (c : β) :
    N (yes M L c) = D M L c := by
  have := filt L (through M c) (fun _ => 1)
  simp only [const,Int.mul_one] at this
  exact this

theorem sizeNo (M : Mat α β) (L : List α) (c : β) :
    N (no M L c) = N L - D M L c := by
  have h := splitN L (through M c)
  change N L = N (yes M L c) + N (no M L c) at h
  rw [sizeYes] at h; omega

theorem yesD (M : Mat α β) (L : List α) (c : β) :
    D M (yes M L c) c = N (yes M L c) := by
  rw [sizeYes]; unfold D yes; rw [filt]; congr 1; funext i; cases h : M i c <;> simp [through,a,h]

theorem noD (M : Mat α β) (L : List α) (c : β) : D M (no M L c) c = 0 := by
  unfold D no; rw [filt]
  have e : (fun i => if !through M c i then a M i c else 0) = fun _ => (0:Int) := by
    funext i; simp [a,through]
  rw [e,const,Int.mul_zero]

theorem yesSub (M : Mat α β) (L : List α) (c : β) : yes M L c ⊆ L :=
  List.filter_sublist.subset

theorem noSub (M : Mat α β) (L : List α) (c : β) : no M L c ⊆ L :=
  List.filter_sublist.subset

variable [DecidableEq β] {c : β}
def mark (c j : β) : Int := if j = c then 1 else 0

theorem markSum (nd : C.Nodup) (hc : c ∈ C) : S C (mark c) = 1 := by
  rw [single nd hc]
  have e : S (C.erase c) (mark c) = 0 := by
    have z : ∀ j ∈ C.erase c, mark c j = 0 := by
      intro j hj; simp [mark,(nd.mem_erase_iff.mp hj).1]
    have l := bound _ _ 0 (fun j hj => Int.le_of_eq (z j hj))
    have u := floorSum _ _ 0 (fun j hj => Int.le_of_eq (z j hj).symm)
    omega
  simp [e,mark]

variable [DecidableEq α]

omit [DecidableEq α] in
theorem fiberLine
    (all : D M L c = N L) (j : β) :
    4*D M L j - 6 + (Q (N L) - 4*N L + 6)*mark c j ≤ Q (D M L j) := by
  by_cases e : j = c
  · rw [e,all]; simp [mark]; omega
  · simp [mark,e]; have := tangent (D M L j) 2; omega

theorem cap (av : Avoid M C) (nd : L.Nodup) (nc : C.Nodup) (hc : c ∈ C)
    (lo : ∀ i ∈ L, 6 ≤ R M C i)
    (n : N C = 17 ∨ N C = 18) : D M L c ≤ N C - 11 := by
  apply Classical.byContradiction
  intro bad
  let T := (yes M L c).take (C.length - 10)
  have size : N T = N C - 10 := by
    rw [← sizeYes] at bad
    unfold T N at *; rw [List.length_take]; omega
  have dt : T.Nodup := (List.take_sublist _ _).nodup (List.filter_sublist.nodup nd)
  have subT : T ⊆ yes M L c := (List.take_sublist _ _).subset
  have all : D M T c = N T := by
    have eq : ∀ i ∈ T, a M i c = 1 := by
      intro i hi
      have h : M i c = true := (List.mem_filter.mp (subT hi)).2
      simp [a,h]
    have l := bound _ _ 1 (fun i hi => Int.le_of_eq (eq i hi))
    have u := floorSum _ _ 1 (fun i hi => Int.le_of_eq (eq i hi).symm)
    unfold D; omega
  have low : N T * 6 ≤ W M T C :=
    floorSum T _ 6 fun i hi => lo i (yesSub M L c (subT hi))
  have u := pairs av dt
  have h := mono (l:=C) (fun j _ => fiberLine all j)
  simp only [add,sub,mul,const,weight,markSum nc hc] at h
  rcases n with n|n <;> rw [size,n] at u h low <;> unfold Q at h u <;> omega

omit [DecidableEq α] [DecidableEq β] in
theorem exactHeavy (M : Mat α β) (L : List α) (C : List β)
    (lo : ∀ i ∈ L, 6 ≤ R M C i) (hi : ∀ i ∈ L, R M C i ≤ 7) :
    N (L.filter (heavy M C)) = W M L C - 6*N L := by
  let p := heavy M C
  have w := (heavies M L C hi).1
  have z : N (L.filter (fun i => !(p i))) * 6 ≤ W M (L.filter (fun i => !(p i))) C :=
    floorSum _ _ _ (fun i hi => lo i (List.mem_filter.mp hi).1)
  have := splitW M L C p
  have := splitN L p
  have := (heavies M L C hi).2
  unfold p at *
  omega

omit [DecidableEq α] in
theorem corrected (M : Mat α β) (C : List β) (i : α) (f : β → Int)
    (c : β) (h : a M i c = 0) :
    S C (fun j => (f j + 4*mark c j) * a M i j) =
    S C (fun j => f j * a M i j) := by
  congr 1; funext j
  by_cases e : j=c
  · simp [e,h]
  · simp [mark,e]

private theorem outLine (t y : Int) (h : y=3 ∨ y=4) :
    10*t - 2*(t*y) + 4*y - 18 ≤ Q t := by
  have := tangent t 1
  have := tangent t 2
  rcases h with rfl|rfl <;> omega

/-- Ten rows missing one specified column cannot have weight 64. -/
theorem ten (av : Avoid M C) (nd : L.Nodup) (nc : C.Nodup) (hc : c ∈ C)
    (m : N L = 10) (n : N C = 18) (lo : ∀ i ∈ L, 6 ≤ R M C i)
    (absent : ∀ i ∈ L, a M i c = 0) (zero : D M L c = 0)
    (w : W M L C = 64) : False := by
  have u := pairs av nd
  rw [m] at u
  have line : ∀ j ∈ C, 6*D M L j - 12 + 12*mark c j ≤ Q (D M L j) := by
    intro j _
    by_cases e : j=c
    · simp [e,zero,mark,Q]
    · simp [mark,e]; have := tangent (D M L j) 3; omega
  have d : ∀ j ∈ C, j ≠ c → D M L j = 3 ∨ D M L j = 4 := by
    intro j hj ne
    have e := tight line (by
      simp only [add,sub,mul,const,weight,markSum nc hc,n,w]; omega) j hj
    simp [mark,ne] at e
    have := sharp (D M L j) 3 (by omega)
    omega
  have hi : ∀ i ∈ L, R M C i ≤ 7 := by
    intro i hi
    have h := rowMargin M C i (fun j => D M L j + 4*mark c j) 4 (by
      intro j hj
      by_cases e : j=c
      · simp [e,zero,mark]
      · simp [mark,e]; have := d j hj e; omega)
    rw [corrected M C i (D M L) c (absent i hi), add, mul, weight, markSum nc hc,n,w] at h
    have z := inside av nd hi
    rw [m] at z
    omega
  let H := L.filter (heavy M C)
  have k : N H = 4 := by unfold H; rw [exactHeavy M L C lo hi,w,m]; decide
  have t := dotBound av nd (heavy M C)
  have q := pairs av (L:=H) (List.filter_sublist.nodup nd)
  have hw : W M H C = N H * 7 := (heavies M L C hi).1
  have line2 : ∀ j ∈ C, 10*D M H j - 2*(D M H j*D M L j) + 4*D M L j - 18 +
      18*mark c j ≤ Q (D M H j) := by
    intro j hj
    by_cases e : j=c
    · have h := filtD M L (heavy M C) c
      have b := posD M H c
      have z : D M H c = 0 := by unfold H at *; omega
      simp [e,z,zero,mark,Q]
    · simp [mark,e]; exact outLine _ _ (d j hj e)
  have f := mono line2
  simp only [add,sub,mul,const,weight,markSum nc hc,hw,k,n,w] at f
  rw [k] at q
  change S C (fun j => D M H j * D M L j) ≤ W M H C + N H * _ at t
  rw [hw,k,m] at t
  omega
end Rect
