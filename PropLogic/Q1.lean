-----------------------------------------------------------------------
-- **Q1 SOLUTION**
--
/- **Q1a: Find a satisfying environment for the proposition Q1a**
   * In the #eval line below, replace each occurence of X *
   * with true or false *
-/

variable (p q r s : Prop)

abbrev X := true

abbrev Q1a := (p → (q ∨ r)) → (¬ p ∧ q ∧ ¬ r)

#eval Q1a (p:=false) (q:=false) (r:=false)
#eval Q1a (p:=false) (q:=false) (r:=true)
#eval Q1a (p:=false) (q:=true) (r:=false)
#eval Q1a (p:=false) (q:=true) (r:=true)
#eval Q1a (p:=true) (q:=false) (r:=false)
#eval Q1a (p:=true) (q:=false) (r:=true)
#eval Q1a (p:=true) (q:=true) (r:=false)
#eval Q1a (p:=true) (q:=true) (r:=true)

/- **Q1b: Find a counterexample for the proposition Q1b**
   * In the #eval line below, replace each occurence of X *
   * with true or false *
-/

abbrev Q1b := p ∧ ¬ q ∧ ¬ r ∧ s → ¬ p ∨ q ∨ r ∨ ¬ s

#eval Q1b (p:=true) (q:=false) (r:=false) (s:=true)


/- **Q1c: How many counterexamples are there for the proposition Q1b?**

   * In the definition of Q1c, replace Y with a number. *
   * For full marks, you must justify your answer in the comment below *
-/

abbrev Y := -1

abbrev Q1c := 1

/-
  *  Write your justification here *
   (p ∧ ¬ q ∧ ¬ r ∧ s) → (¬ p ∨ q ∨ r ∨ ¬ s) must evaluate to false, this means that:
     - p ∧ ¬ q ∧ ¬ r ∧ s must evaluate to true
        - p must be true
        - q must be false
        - r must be false
        - s must be true
     - ¬ p ∨ q ∨ r ∨ ¬ s must evaluate to false
        - this is the same situation as the lhs of →
   all variables have only possible value, therefore there is only one counterexample
-/
