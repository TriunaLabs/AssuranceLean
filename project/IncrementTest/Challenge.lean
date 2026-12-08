import IncrementTest.Reference

-- Comparator checks this definition's interface. The solution supplies the
-- value projection of the certified implementation and must prove its behavior.
def incrementValue (n : Nat) : Nat := n + 1

theorem incrementCorrect : IncrementStatement incrementValue := fun _ => rfl
