module

public import NagataHigman

@[expose] public section
namespace NagataHigman

theorem square_sub_three (F : Type*) [Field F] [CharZero F] (n : ℕ) (hn : 3 ≤ n) :
    nhIndex F n ≤ n^2 - 3 ∧ firstLettersProd F (n^2 - 3) ∈ TIdeal F n :=
  ⟨nhIndex_le_square_sub_three F n hn, firstLettersProd_square_sub_three F n hn⟩

end NagataHigman
