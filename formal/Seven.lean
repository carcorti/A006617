import Fiber
set_option autoImplicit false
namespace Rect
variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {M : Mat α β} {L : List α} {C : List β} {c : β}

theorem seven (av : Avoid M C) (nd : L.Nodup) (nc : C.Nodup) (hc : c ∈ C)
    (n : N C = 18) (size : D M L c = 7)
    (total : (N L = 16 ∧ W M L C = 101) ∨ (N L = 17 ∧ W M L C = 106))
    (lo : ∀ i ∈ L, 6 ≤ R M C i) :
    W M (yes M L c) C = 43 ∧
    ∀ j ∈ C, j ≠ c → D M (yes M L c) j = 2 ∨ D M (yes M L c) j = 3 := by
  let A := yes M L c
  let B := no M L c
  have na : N A = 7 := (sizeYes M L c).trans size
  have nb : N B = N L - 7 := by unfold B; rw [sizeNo,size]
  have da : A.Nodup := List.filter_sublist.nodup nd
  have db : B.Nodup := List.filter_sublist.nodup nd
  have wa : N A * 6 ≤ W M A C := floorSum _ _ _ (fun i h => lo i (yesSub M L c h))
  have sw : W M L C = W M A C + W M B C := splitW M L C _
  have qa := pairs av da
  have qb := pairs av db
  rw [na] at qa wa
  have line : ∀ j ∈ C, 4*D M A j - 6 + 20*mark c j ≤ Q (D M A j) := by
    intro j _
    have h := fiberLine (yesD M L c) j
    change 4*D M A j - 6 + (Q (N A) - 4*N A + 6)*mark c j ≤ _ at h
    rw [na,show Q 7 - 4*7 + 6 = 20 by decide] at h
    exact h
  have f := mono line
  simp only [add,sub,mul,const,weight,markSum nc hc,n] at f
  have w : W M A C = 43 := by
    by_cases h : W M A C = 42
    · have z : D M B c = 0 := noD _ _ _
      rcases total with ⟨m,w⟩|⟨m,w⟩
      · have g := mono (l:=C) (f:=fun j => 6*D M B j - 12 + 12*mark c j)
          (g:=fun j => Q (D M B j)) (by
            intro j _
            by_cases e : j=c
            · simp [e,z,mark,Q]
            · simp [mark,e]; have := tangent (D M B j) 3; omega)
        simp only [add,sub,mul,const,weight,markSum nc hc,n] at g
        rw [nb,m] at qb; omega
      · exfalso
        apply ten av db nc hc (by omega) n (fun i h => lo i (noSub M L c h)) _ z (by omega)
        intro i hi
        have h : M i c = false := by simpa [through] using (List.mem_filter.mp hi).2
        simp [a,h]
    · omega
  refine ⟨w, ?_⟩
  intro j hj ne
  have e := tight line (by
    simp only [add,sub,mul,const,weight,markSum nc hc,n,w]; omega) j hj
  simp [mark,ne] at e
  have h := sharp (D M A j) 2 (by omega)
  change D M A j = 2 ∨ D M A j = 3
  omega

omit [DecidableEq α] [DecidableEq β] in
theorem excess (M : Mat α β) (L : List α) (C : List β) (j : β)
    (lo : ∀ i ∈ L, 6 ≤ R M C i) (hi : ∀ i ∈ L, R M C i ≤ 7) :
    D M (L.filter (heavy M C)) j = W M (yes M L j) C - 6*D M L j := by
  rw [← sizeYes M L j, ← exactHeavy M _ C (fun i h => lo i (yesSub M L j h))
    (fun i h => hi i (yesSub M L j h))]
  rw [← sizeYes]
  unfold yes
  simp only [List.filter_filter]
  congr 2
  funext i; simp [Bool.and_comm]

/-- A saturated seven-row fibre controls every row. At weight seven
the inequality is tight, so the row misses both triple columns. -/
theorem fibreRows (av : Avoid M C) (nd : L.Nodup) (nc : C.Nodup) (hc : c ∈ C)
    (size : D M L c = 7)
    (shape : ∀ j ∈ C, j ≠ c → D M (yes M L c) j = 2 ∨ D M (yes M L c) j = 3)
    {i : α} (hi : i ∈ L) :
    R M C i ≤ 7 ∧ (R M C i = 7 → ∀ j ∈ C, D M (yes M L c) j = 3 → a M i j = 0) := by
  let A := yes M L c
  have na : N A = 7 := (sizeYes M L c).trans size
  have z : D M A c = 7 := (yesD M L c).trans na
  have line : ∀ j ∈ C, 2*a M i j + (5*a M i c)*mark c j ≤ D M A j*a M i j := by
    intro j hj
    by_cases e : j=c
    · simp [e,z,mark]; omega
    · simp [mark,e]
      rcases shape j hj e with h|h <;> change D M A j = _ at h <;> rw [h] <;>
        have := bit M i j <;> omega
  have f := mono line
  rw [add,mul,mul,markSum nc hc] at f
  change 2*R M C i + _ ≤ _ at f
  have u : S C (fun j => D M A j * a M i j) ≤ 14 + (R M C i - 2)*a M i c := by
    cases e : M i c
    · have h : i ∉ A := by simp [A,yes,through,e]
      have t := outside av h
      rw [na] at t; simpa [a,e] using t
    · have h : i ∈ A := by simp [A,yes,through,e,hi]
      have t := inside (L:=A) av (List.filter_sublist.nodup nd) h
      rw [na] at t
      rw [show a M i c = 1 by simp [a,e],Int.mul_one]; omega
  constructor
  · rcases bit M i c with e|e <;> rw [e] at f u <;> simp only [Int.mul_one,Int.mul_zero] at u <;> omega
  intro r j hj h
  change D M A j = 3 at h
  have ne : j ≠ c := by rintro rfl; omega
  have t := tight line (by
    rw [add,mul,mul,markSum nc hc]
    change _ ≤ 2 * R M C i + _
    rw [r] at u ⊢
    omega) j hj
  simp [mark,ne,h] at t; omega

omit [DecidableEq α] [DecidableEq β] in
theorem zeroTriple (M : Mat α β) (L : List α) (C : List β) (j : β)
    (h : ∀ i ∈ L, R M C i ≤ 7 ∧ (R M C i = 7 → a M i j = 0)) :
    D M (L.filter (heavy M C)) j = 0 := by
  have u := bound (L.filter (heavy M C)) (fun i => a M i j) 0 (by
    intro i hi
    obtain ⟨hl,hh⟩ := List.mem_filter.mp hi
    simp [heavy] at hh
    obtain ⟨le,miss⟩ := h i hl
    exact Int.le_of_eq (miss (by omega)))
  have := posD M (L.filter (heavy M C)) j
  unfold D at *; omega

private theorem signedLine (t d b : Int) (ht : 0 ≤ t ∧ t ≤ 2)
    (hd : d ≤ 7) (hs : d = 7 → t = 1) (hb : b = 0 ∨ (b = 1 ∧ t = 0)) :
    7*t + 2*d + 2*b ≤ t*d + 14 := by
  rcases show t=0 ∨ t=1 ∨ t=2 by omega with rfl|rfl|rfl <;> omega

theorem excludeSeven (av : Avoid M C) (nd : L.Nodup) (nc : C.Nodup) (hc : c ∈ C)
    (n : N C = 18) (size : D M L c = 7)
    (total : (N L = 16 ∧ W M L C = 101) ∨ (N L = 17 ∧ W M L C = 106))
    (lo : ∀ i ∈ L, 6 ≤ R M C i) : False := by
  let A := yes M L c
  let H := L.filter (heavy M C)
  let b := fun j => D M A j - 2 - 5*mark c j
  obtain ⟨wa,shape⟩ := seven av nd nc hc n size total lo
  have row := fun i hi => fibreRows av nd nc hc size shape (i:=i) hi
  have hi := fun i hi => (row i hi).1
  have k : N H = W M L C - 6*N L := exactHeavy M L C lo hi
  have wh : W M H C = N H * 7 := (heavies M L C hi).1
  have q := pairs av (L:=H) (List.filter_sublist.nodup nd)
  have sb : S C b = 2 := by
    unfold b A
    rw [sub,sub,mul,weight,wa,const,n,markSum nc hc]; decide
  have hb : ∀ j ∈ C, b j = 0 ∨ (b j = 1 ∧ D M H j = 0) := by
    intro j hj
    by_cases e : j=c
    · left; unfold b A; rw [e,yesD,sizeYes,size]; simp [mark]
    · rcases shape j hj e with h|h
      · left; simp [b,A,h,mark,e]
      · right
        exact ⟨by simp [b,A,h,mark,e], zeroTriple M L C j (fun i hi =>
          ⟨(row i hi).1,fun r => (row i hi).2 r j hj h⟩)⟩
  rcases total with ⟨m,w⟩|⟨m,w⟩
  · have line : ∀ j ∈ C, 4*D M H j - 6 + 6*b j ≤ Q (D M H j) := by
      intro j hj
      rcases hb j hj with h|⟨h,z⟩
      · have := tangent (D M H j) 2; omega
      · rw [h,z]; decide
    have t := mono line
    rw [add,sub,mul,const,mul,weight,wh,sb,n,k,w,m] at t
    rw [k,w,m] at q; omega
  · have line : ∀ j ∈ C, 2*D M H j - 2 + 2*b j ≤ Q (D M H j) := by
      intro j hj
      rcases hb j hj with h|⟨h,z⟩
      · have := tangent (D M H j) 1; omega
      · rw [h,z]; decide
    have t : ∀ j ∈ C, 0 ≤ D M H j ∧ D M H j ≤ 2 := by
      intro j hj
      refine ⟨posD _ _ _,?_⟩
      have e := tight line (by
        rw [add,sub,mul,const,mul,weight,wh,sb,n,k,w,m]
        rw [k,w,m] at q; omega) j hj
      rcases hb j hj with h|⟨_,z⟩
      · have := tangent (D M H j) 2; omega
      · omega
    have cap7 : ∀ j ∈ C, D M L j ≤ 7 := by
      intro j hj; have := cap av nd nc hj lo (.inr n); omega
    have one : ∀ j ∈ C, D M L j = 7 → D M H j = 1 := by
      intro j hj h
      have z := (seven av nd nc hj n h (.inr ⟨m,w⟩) lo).1
      unfold H; rw [excess M L C j lo hi,z,h]; decide
    have f := mono (l:=C) (fun j hj => signedLine _ _ _ (t j hj) (cap7 j hj) (one j hj) (hb j hj))
    rw [add,add,mul,mul,mul,add,const,weight,weight,sb,n,wh,k,w,m] at f
    have u := dotBound av nd (heavy M C)
    change S C (fun j => D M H j * D M L j) ≤ W M H C + N H * _ at u
    rw [wh,k,w,m] at u; omega
end Rect
