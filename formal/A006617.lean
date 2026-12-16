import Meaning
set_option autoImplicit false
namespace Rect

def maximum (m n : Nat) (w : Int) :=
  (∃ M : Mat (Fin m) (Fin n), weightOf M = w ∧ ¬ rectangle M) ∧
  ∀ M : Mat (Fin m) (Fin n), ¬ rectangle M → weightOf M ≤ w

theorem bound15x18 (M : Mat (Fin 15) (Fin 18)) (h : ¬ rectangle M) :
    weightOf M ≤ 95 :=
  fifteen ((meaning M).mpr h) (List.nodup_finRange _) (by decide) (.inr (by decide))

theorem bound16x18 (M : Mat (Fin 16) (Fin 18)) (h : ¬ rectangle M) :
    weightOf M ≤ 100 :=
  upper16x18 ((meaning M).mpr h) (List.nodup_finRange _) (List.nodup_finRange _)
    (by decide) (by decide)

theorem max17 : maximum 17 18 105 :=
  ⟨⟨witness17, valid17.1, (meaning _).mp valid17.2⟩,
    fun M h => upper17 ((meaning M).mpr h) (List.nodup_finRange _) (List.nodup_finRange _)
      (by decide) (by decide)⟩

theorem term17 : threshold 17 18 106 :=
  least (by decide) valid17.1 valid17.2 (fun B h => max17.2 B ((meaning B).mp h))

theorem bound15x17 (M : Mat (Fin 15) (Fin 17)) (h : ¬ rectangle M) :
    weightOf M ≤ 92 :=
  fifteen ((meaning M).mpr h) (List.nodup_finRange _) (by decide) (.inl (by decide))

theorem max16 : maximum 16 17 97 :=
  ⟨⟨witness16, valid16.1, (meaning _).mp valid16.2⟩,
    fun M h => upper16 ((meaning M).mpr h) (List.nodup_finRange _) (List.nodup_finRange _)
      (by decide) (by decide)⟩

theorem term16 : threshold 16 17 98 :=
  least (by decide) valid16.1 valid16.2 (fun B h => max16.2 B ((meaning B).mp h))

#print axioms meaning
#print axioms least
#print axioms bound15x18
#print axioms bound16x18
#print axioms valid17
#print axioms max17
#print axioms term17
#print axioms bound15x17
#print axioms valid16
#print axioms max16
#print axioms term16
end Rect
