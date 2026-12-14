import MathResearch.Insertion.Fast
import MathResearch.Insertion.Examples
import MathResearch.Insertion.Pairs
open MathResearch.Nesting Word Intervals
/-! Execute the verified interval algorithm. Expected values in order are 1, 2, 4, 9, 17, 17.
The proof of correctness and of the sample indices is independent of these evaluations. -/
#eval fastIndex (pairs 2)
#eval fastIndex ((pairs 2).augment (breakPairs (by decide)))
#eval fastIndex five
#eval fastIndex eleven
#eval fastIndex witness
#eval fastIndex (witness.augment ⟨4,22,by decide,by decide⟩)
