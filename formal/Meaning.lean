import Witness
set_option autoImplicit false
namespace Rect
variable {α β : Type}

theorem sameSum {l : List α} {f g : α → Int} (e : ∀ i ∈ l, f i = g i) :
    S l f = S l g := by
  apply Int.le_antisymm
  · exact mono fun i hi => Int.le_of_eq (e i hi)
  · exact mono fun i hi => Int.le_of_eq (e i hi).symm

theorem hit {l : List α} {f : α → Int} (h : 0 < S l f) : ∃ i ∈ l, 0 < f i := by
  apply Classical.byContradiction
  intro bad
  have u := bound l f 0 (fun i hi => Int.le_of_not_gt (fun e => bad ⟨i,hi,e⟩))
  omega

theorem triple [DecidableEq α] {l : List α} (d : l.Nodup) {f : α → Int}
    (bitf : ∀ i, f i = 0 ∨ f i = 1) :
    2 < S l f ↔ ∃ x ∈ l, ∃ y ∈ l, ∃ z ∈ l,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ f x = 1 ∧ f y = 1 ∧ f z = 1 := by
  constructor
  · intro h
    obtain ⟨x,hx,px⟩ := hit (show 0 < S l f by omega)
    rw [single d hx] at h
    have := bitf x
    obtain ⟨y,hy,py⟩ := hit (show 0 < S (l.erase x) f by omega)
    rw [single (d.erase x) hy] at h
    have := bitf y
    obtain ⟨z,hz,pz⟩ := hit (show 0 < S ((l.erase x).erase y) f by omega)
    have := bitf z
    obtain ⟨yx,hy⟩ := d.mem_erase_iff.mp hy
    obtain ⟨zy,hz⟩ := (d.erase x).mem_erase_iff.mp hz
    obtain ⟨zx,hz⟩ := d.mem_erase_iff.mp hz
    exact ⟨x,hx,y,hy,z,hz,Ne.symm yx,Ne.symm zx,Ne.symm zy,by omega,by omega,by omega⟩
  · rintro ⟨x,hx,y,hy,z,hz,xy,xz,yz,fx,fy,fz⟩
    have hy' := d.mem_erase_iff.mpr ⟨Ne.symm xy,hy⟩
    have hz' := (d.erase x).mem_erase_iff.mpr
      ⟨Ne.symm yz,d.mem_erase_iff.mpr ⟨Ne.symm xz,hz⟩⟩
    rw [single d hx,single (d.erase x) hy',single ((d.erase x).erase y) hz']
    have := floorSum (((l.erase x).erase y).erase z) f 0 (fun i _ => by have := bitf i; omega)
    omega

variable {m n : Nat} {M : Mat (Fin m) (Fin n)}

def rectangle (M : Mat (Fin m) (Fin n)) : Prop :=
  ∃ i k, i ≠ k ∧ ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    M i x = true ∧ M i y = true ∧ M i z = true ∧
    M k x = true ∧ M k y = true ∧ M k z = true

theorem meaning (M : Mat (Fin m) (Fin n)) :
    Avoid M (List.finRange n) ↔ ¬ rectangle M := by
  have test (i k : Fin m) : 2 < meet M (List.finRange n) i k ↔
      ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      M i x = true ∧ M i y = true ∧ M i z = true ∧
      M k x = true ∧ M k y = true ∧ M k z = true := by
    unfold meet
    rw [triple (List.nodup_finRange n) (by
      intro j; rcases bit M i j with h|h <;> rcases bit M k j with g|g <;> simp [h,g])]
    have e (j : Fin n) : a M i j * a M k j = 1 ↔ M i j = true ∧ M k j = true := by
      unfold a; cases M i j <;> cases M k j <;> decide
    simp only [List.mem_finRange, true_and, e, and_assoc, and_left_comm, and_comm]
  constructor
  · rintro av ⟨i,k,ne,h⟩
    have := (test i k).mpr h
    have := av i k ne
    omega
  · intro h i k ne
    exact Int.le_of_not_gt (fun t => h ⟨i,k,ne,(test i k).mp t⟩)

/-- Erase one incidence, retaining every avoidance constraint. -/
theorem eraseOne (av : ¬ rectangle M) (h : 0 < weightOf M) :
    ∃ B : Mat (Fin m) (Fin n), ¬ rectangle B ∧ weightOf B = weightOf M - 1 := by
  obtain ⟨i,hi,ri⟩ := hit (l:=List.finRange m) (f:=R M (List.finRange n)) h
  obtain ⟨j,hj,b⟩ := hit (l:=List.finRange n) (f:=a M i) ri
  let B : Mat (Fin m) (Fin n) := fun r c => if r=i ∧ c=j then false else M r c
  have subB (r c) (u : B r c = true) : M r c = true := by
    unfold B at u; split at u <;> simp_all only [Bool.false_eq_true]
  refine ⟨B, ?_, ?_⟩
  · rintro ⟨r,s,rs,x,y,z,xy,xz,yz,u,v,w,p,q,t⟩
    exact av ⟨r,s,rs,x,y,z,xy,xz,yz,subB _ _ u,subB _ _ v,subB _ _ w,
      subB _ _ p,subB _ _ q,subB _ _ t⟩
  · have dm := List.nodup_finRange m
    have dn := List.nodup_finRange n
    have rest : W B ((List.finRange m).erase i) (List.finRange n) =
        W M ((List.finRange m).erase i) (List.finRange n) := by
      apply sameSum
      intro r hr
      have ne := (dm.mem_erase_iff.mp hr).1
      unfold R; apply sameSum; intro c _; simp [a,B,ne]
    have tail : S ((List.finRange n).erase j) (a B i) =
        S ((List.finRange n).erase j) (a M i) := by
      apply sameSum
      intro c hc
      simp [a,B,(dn.mem_erase_iff.mp hc).1]
    unfold weightOf
    rw [dropW B _ dm hi,dropW M _ dm hi,rest]
    unfold R
    rw [single dn hj (a B i),single dn hj (a M i),tail]
    have e : a B i j = 0 := by simp [a,B]
    have := bit M i j
    omega

/-- Least exact number of ones forcing a rectangle. -/
def forces (m n : Nat) (k : Int) :=
  ∀ M : Mat (Fin m) (Fin n), weightOf M = k → rectangle M

def threshold (m n : Nat) (k : Int) :=
  0 ≤ k ∧ forces m n k ∧ ∀ s : Int, 0 ≤ s → s < k → ¬ forces m n s

theorem least {w : Int} (hw : 0 ≤ w) (lower : weightOf M = w)
    (ok : Avoid M (List.finRange n))
    (upper : ∀ B : Mat (Fin m) (Fin n), Avoid B (List.finRange n) → weightOf B ≤ w) :
    threshold m n (w+1) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro B h
    apply Classical.byContradiction
    intro bad
    have := upper B ((meaning B).mpr bad)
    omega
  · intro s hs lt
    have down (d : Nat) (hd : (d:Int) ≤ w) :
        ∃ B : Mat (Fin m) (Fin n), ¬ rectangle B ∧ weightOf B = w-d := by
      induction d with
      | zero => exact ⟨M,(meaning M).mp ok, by omega⟩
      | succ d ih =>
        obtain ⟨B,hB,e⟩ := ih (by omega)
        obtain ⟨T,hT,f⟩ := eraseOne hB (by omega)
        exact ⟨T,hT,by omega⟩
    obtain ⟨B,hB,e⟩ := down (w-s).toNat (by omega)
    exact fun h => hB (h B (by omega))
end Rect
