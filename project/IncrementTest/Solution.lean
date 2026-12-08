import IncrementTest.Example
import IncrementTest.Reference

assurance_theorem incrementCorrect : IncrementStatement incrementValue
  proof (fun n => (incVerified.sound n True.intro).1)
