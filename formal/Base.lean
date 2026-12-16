import Std
set_option autoImplicit false
namespace Rect
variable {α β : Type}

def S (l : List α) (f : α → Int) : Int := (l.map f).sum
def N (l : List α) : Int := l.length

@[simp] theorem nil (f : α → Int) : S [] f = 0 := rfl
@[simp] theorem cons (x : α) (l : List α) (f : α → Int) :
    S (x::l) f = f x + S l f := by simp [S]
theorem add (l : List α) (f g : α → Int) :
    S l (fun i => f i + g i) = S l f + S l g := by
  induction l <;> simp_all <;> omega
theorem sub (l : List α) (f g : α → Int) :
    S l (fun i => f i - g i) = S l f - S l g := by
  induction l <;> simp_all <;> omega
theorem mul (l : List α) (a : Int) (f : α → Int) :
    S l (fun i => a * f i) = a * S l f := by
  induction l <;> simp_all [Int.mul_add]
theorem const (l : List α) (a : Int) : S l (fun _ => a) = N l * a := by
  induction l <;> simp_all [N, Int.add_mul, Int.add_comm]
theorem swap (l : List α) (k : List β) (f : α → β → Int) :
    S l (fun i => S k (f i)) = S k (fun j => S l (fun i => f i j)) := by
  induction l <;> simp_all [add,const]

theorem mono {l : List α} {f g : α → Int} (h : ∀ i ∈ l, f i ≤ g i) :
    S l f ≤ S l g := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [cons]
    exact Int.add_le_add h.1 (ih h.2)

theorem tight {l : List α} {f g : α → Int} (h : ∀ i ∈ l, f i ≤ g i)
    (e : S l g ≤ S l f) : ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.mem_cons, forall_eq_or_imp, cons] at *
    have := mono h.2
    have := h.1
    exact ⟨by omega, ih h.2 (by omega)⟩

theorem single [DecidableEq α] {l : List α} {i : α} (d : l.Nodup) (hi : i ∈ l)
    (f : α → Int) : S l f = f i + S (l.erase i) f := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    by_cases h : a = i
    · subst a; simp
    rw [List.erase_cons_tail (by simp [h]), cons, cons,
      ih (List.nodup_cons.mp d).2 (by simpa [Ne.symm h] using hi)]
    omega

theorem filt (l : List α) (p : α → Bool) (f : α → Int) :
    S (l.filter p) f = S l (fun i => if p i then f i else 0) := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h,ih]

theorem splitSum (l : List α) (p : α → Bool) (f : α → Int) :
    S l f = S (l.filter p) f + S (l.filter (fun i => !(p i))) f := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h,ih] <;> omega

def Q (x : Int) := x*(x-1)
theorem tangent (x p : Int) : 2*p*x - p*(p+1) ≤ Q x := by
  unfold Q
  by_cases h : x ≤ p
  · have := Int.mul_nonneg (show 0 ≤ p-x by omega) (show 0 ≤ p+1-x by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ x-p by omega) (show 0 ≤ x-p-1 by omega)
    grind

theorem sharp (x p : Int) (h : Q x ≤ 2*p*x - p*(p+1)) :
    p ≤ x ∧ x ≤ p+1 := by
  have := tangent x (p-1)
  have := tangent x (p+1)
  grind

abbrev Mat (α : Type) (β : Type) := α → β → Bool
def a (M : Mat α β) (i : α) (j : β) : Int := if M i j then 1 else 0
def R (M : Mat α β) (C : List β) (i : α) := S C (a M i)
def D (M : Mat α β) (L : List α) (j : β) := S L (fun i => a M i j)
def W (M : Mat α β) (L : List α) (C : List β) := S L (R M C)
def meet (M : Mat α β) (C : List β) (i k : α) := S C (fun j => a M i j * a M k j)
def Avoid (M : Mat α β) (C : List β) := ∀ i k, i ≠ k → meet M C i k ≤ 2

variable {M : Mat α β} {L : List α} {C : List β}

theorem weight (M : Mat α β) (L : List α) (C : List β) : S C (D M L) = W M L C :=
  (swap L C (a M)).symm

theorem cross (M : Mat α β) (L : List α) (C : List β) (f : β → Int) :
    S C (fun j => D M L j * f j) = S L (fun i => S C (fun j => f j * a M i j)) := by
  rw [swap L C (fun i j => f j * a M i j)]
  simp only [mul, D]; simp only [Int.mul_comm (f _)]

theorem rowCross (M : Mat α β) (L : List α) (C : List β) (i : α) :
    S C (fun j => D M L j * a M i j) = S L (meet M C i) := by
  unfold meet
  rw [swap L C (fun k j => a M i j * a M k j)]
  simp only [mul, D]; simp only [Int.mul_comm (a M i _)]

theorem bound (l : List α) (f : α → Int) (v : Int) (h : ∀ i ∈ l, f i ≤ v) :
    S l f ≤ N l * v := by rw [← const]; exact mono h

theorem floorSum (l : List α) (f : α → Int) (v : Int) (h : ∀ i ∈ l, v ≤ f i) :
    N l * v ≤ S l f := by rw [← const]; exact mono h

theorem outside (av : Avoid M C) {i : α} (hi : i ∉ L) :
    S C (fun j => D M L j * a M i j) ≤ N L * 2 := by
  rw [rowCross]
  exact bound _ _ _ fun k hk => av i k (by rintro rfl; contradiction)

variable [DecidableEq α]
theorem inside (av : Avoid M C) (nd : L.Nodup) {i : α} (hi : i ∈ L) :
    S C (fun j => D M L j * a M i j) ≤ R M C i + (N L - 1)*2 := by
  rw [rowCross, single nd hi]
  have e : meet M C i i = R M C i := by
    have sq : (fun j => a M i j * a M i j) = a M i := by
      funext j; unfold a; split <;> decide
    unfold meet R; rw [sq]
  have t := outside (L := L.erase i) av (i := i) nd.not_mem_erase
  rw [rowCross, N, List.length_erase_of_mem hi] at t
  rw [e,N]
  have : 0 < L.length := List.length_pos_of_mem hi
  omega

theorem pairs (av : Avoid M C) (nd : L.Nodup) :
    S C (fun j => Q (D M L j)) ≤ 2 * N L * (N L - 1) := by
  have h := mono (l:=L) (f:=fun i => S C (fun j => D M L j * a M i j))
    (g:=fun i => R M C i + (N L - 1)*2) (fun _ hi => inside av nd hi)
  rw [← cross, add, const] at h
  change _ ≤ W M L C + _ at h
  rw [← weight] at h
  have e : ∀ x, Q x = x*x-x := by unfold Q; intro; grind
  simp only [e, sub]
  grind

theorem dropN {i : α} (hi : i ∈ L) : N (L.erase i) = N L - 1 := by
  have := List.length_pos_of_mem hi
  simp only [N, List.length_erase_of_mem hi]; omega

theorem dropW (M : Mat α β) (C : List β) (nd : L.Nodup) {i : α} (hi : i ∈ L) :
    W M L C = R M C i + W M (L.erase i) C := single nd hi _

omit [DecidableEq α] in
theorem posD (M : Mat α β) (L : List α) (j : β) : 0 ≤ D M L j := by
  have h := floorSum L (fun i => a M i j) 0 (by intros; unfold a; split <;> decide)
  simpa [D] using h

omit [DecidableEq α] in
theorem filtD (M : Mat α β) (L : List α) (p : α → Bool) (j : β) :
    D M (L.filter p) j ≤ D M L j := by
  unfold D; rw [filt]; apply mono; intros; unfold a; split <;> split <;> decide

omit [DecidableEq α] in
theorem splitW (M : Mat α β) (L : List α) (C : List β) (p : α → Bool) :
    W M L C = W M (L.filter p) C + W M (L.filter (fun i => !(p i))) C :=
  splitSum L p _

omit [DecidableEq α] in
theorem splitN (L : List α) (p : α → Bool) :
    N L = N (L.filter p) + N (L.filter (fun i => !(p i))) := by
  simpa only [const, Int.mul_one] using splitSum L p (fun _ => 1)

def heavy (M : Mat α β) (C : List β) (i : α) := decide (R M C i ≥ 7)
omit [DecidableEq α] in
theorem heavies (M : Mat α β) (L : List α) (C : List β)
    (hi : ∀ i ∈ L, R M C i ≤ 7) :
    W M (L.filter (heavy M C)) C = N (L.filter (heavy M C)) * 7 ∧
    W M L C ≤ N L * 6 + N (L.filter (heavy M C)) := by
  let p := heavy M C
  have u := bound (L.filter p) (R M C) 7 (fun i h => hi i (List.mem_filter.mp h).1)
  have v := floorSum (L.filter p) (R M C) 7 (by
    intro i h; simpa [p,heavy] using (List.mem_filter.mp h).2)
  have w := bound (L.filter (fun i => !(p i))) (R M C) 6 (by
    intro i h; have := (List.mem_filter.mp h).2; simp [p,heavy] at this; omega)
  change W M (L.filter p) C = _ ∧ W M L C ≤ _ + N (L.filter p)
  rw [splitW M L C p,splitN L p]
  unfold W
  exact ⟨Int.le_antisymm u v, by omega⟩

omit [DecidableEq α] in
theorem sumLe {l : List α} {f g : α → Int} (h : ∀ i ∈ l, f i ≤ g i) :
    S l f ≤ S l g := mono h

theorem basic (av : Avoid M C) (nd : L.Nodup) :
    10*W M L C - N C*30 ≤ 2*N L*(N L-1) := by
  have h := mono (l:=C) (fun j _ => tangent (D M L j) 5)
  simp only [sub, mul, const, weight] at h
  have := pairs av nd
  omega

omit [DecidableEq α] in
theorem bit (M : Mat α β) (i : α) (j : β) : a M i j = 0 ∨ a M i j = 1 := by
  unfold a; split <;> simp

omit [DecidableEq α] in
theorem rowMargin (M : Mat α β) (C : List β) (i : α) (f : β → Int) (b : Int)
    (h : ∀ j ∈ C, f j ≤ b) :
    b * R M C i - (N C*b - S C f) ≤ S C (fun j => f j * a M i j) := by
  have hh : ∀ j ∈ C, b * a M i j - (b - f j) ≤ f j * a M i j := by
    intro j hj
    have := h j hj
    rcases bit M i j with e|e <;> rw [e] <;> simp <;> omega
  have := mono hh
  simpa only [sub,mul,const,R] using this

theorem dotBound (av : Avoid M C) (nd : L.Nodup) (p : α → Bool) :
    S C (fun j => D M (L.filter p) j * D M L j) ≤
    W M (L.filter p) C + N (L.filter p) * ((N L-1)*2) := by
  rw [cross, W, ← const, ← add]
  exact mono fun _ h => inside av nd (List.mem_filter.mp h).1

end Rect
