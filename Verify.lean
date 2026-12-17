/-
  Quick check of all results.

    lake env lean Verify.lean

  Each `example` checks that the proof proves the statement in `Paper/Statements.lean`.
  Each `#print axioms` must report exactly `[propext, Classical.choice, Quot.sound]`.
  The same list of results is in `results.txt`, which `check.sh` reads.
-/
import Paper
open Paper

example : Theorem1a := theorem1a
example : Theorem1b := theorem1b
example : Theorem1_dstar := theorem1_dstar
example : Theorem2a := theorem2a
example : Theorem2b_given_LLT := theorem2b_given_LLT
example : Proposition1 := proposition1
example : Proposition2 := proposition2
example : Proposition3_given_BE := proposition3_given_BE
example : Corollary3_given_BE := corollary3_given_BE

#print axioms theorem1a
#print axioms theorem1b
#print axioms theorem1_dstar
#print axioms theorem2a
#print axioms theorem2b_given_LLT
#print axioms proposition1
#print axioms proposition2
#print axioms proposition3_given_BE
#print axioms corollary3_given_BE
