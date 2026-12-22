import Target
import Mathlib.SetTheory.Cardinal.Finite

namespace ThompsonCombing

variable {S : Set ThompsonF} {Q : Type*}

/-- Distinct words representing the same element that occur in accepted words. -/
def acceptedFactors (D : DFA S Q) (g : ThompsonF) :=
  { w : List S // valueOfWord S w = g ∧ ∃ a b : List S, a ++ w ++ b ∈ D.accepts }

private theorem value_append (a b : List S) :
    valueOfWord S (a ++ b) = valueOfWord S a * valueOfWord S b := by
  simp [valueOfWord, List.prod_append]

/-- A unique representative language recognized by a finite DFA admits at most the square
of the number of states as distinct accepted factors for any fixed group element. -/
theorem acceptedFactors_finite_bound (D : DFA S Q) [Finite Q] (g : ThompsonF)
    (unique : ∀ a ∈ D.accepts, ∀ b ∈ D.accepts, valueOfWord S a = valueOfWord S b → a = b) :
    Finite (acceptedFactors D g) ∧ Nat.card (acceptedFactors D g) ≤ Nat.card Q ^ 2 := by
  classical
  have context (w : acceptedFactors D g) : ∃ a b : List S, a ++ w.val ++ b ∈ D.accepts :=
    w.property.2
  choose before after accepts using context
  let code (w : acceptedFactors D g) : Q × Q :=
    (D.eval (before w), D.evalFrom (D.eval (before w)) w.val)
  have injective : Function.Injective code := by
    intro u v eq
    apply Subtype.ext
    have entry : D.eval (before u) = D.eval (before v) := congrArg Prod.fst eq
    have exit : D.evalFrom (D.eval (before u)) u.val =
        D.evalFrom (D.eval (before v)) v.val := congrArg Prod.snd eq
    rw [← entry] at exit
    have newAccepts : before u ++ v.val ++ after u ∈ D.accepts := by
      have old := accepts u
      simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at old ⊢
      change D.evalFrom (D.evalFrom (D.eval (before u)) v.val) (after u) ∈ D.accept
      rwa [← exit]
    have same : valueOfWord S (before u ++ u.val ++ after u) =
        valueOfWord S (before u ++ v.val ++ after u) := by
      simp only [value_append, u.property.1, v.property.1]
    exact List.append_cancel_left (List.append_cancel_right
      (unique _ (accepts u) _ newAccepts same))
  refine ⟨Finite.of_injective code injective, ?_⟩
  rw [pow_two, ← Nat.card_prod]
  exact Nat.card_le_card_of_injective code injective


/-- For prefixes the starting state is fixed, so only the exit state is needed. -/
theorem acceptedPrefixes_finite_bound (D : DFA S Q) [Finite Q] (g : ThompsonF)
    (unique : ∀ a ∈ D.accepts, ∀ b ∈ D.accepts, valueOfWord S a = valueOfWord S b → a = b) :
    let prefixes := { w : List S // valueOfWord S w = g ∧ ∃ b : List S, w ++ b ∈ D.accepts }
    Finite prefixes ∧ Nat.card prefixes ≤ Nat.card Q := by
  classical
  dsimp only
  let prefixes := { w : List S // valueOfWord S w = g ∧ ∃ b : List S, w ++ b ∈ D.accepts }
  let code (w : prefixes) := D.eval w.val
  have injective : Function.Injective code := by
    intro u v states
    apply Subtype.ext
    obtain ⟨tail, accepted⟩ := u.property.2
    have other : v.val ++ tail ∈ D.accepts := by
      simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at accepted ⊢
      change D.evalFrom (code v) tail ∈ D.accept
      rwa [← states]
    exact List.append_cancel_right (unique _ accepted _ other
      (by rw [value_append, value_append, u.property.1, v.property.1]))
  exact ⟨Finite.of_injective code injective, Nat.card_le_card_of_injective code injective⟩

/-- For suffixes the entry state suffices, since each witness ends at an accepting state. -/
theorem acceptedSuffixes_finite_bound (D : DFA S Q) [Finite Q] (g : ThompsonF)
    (unique : ∀ a ∈ D.accepts, ∀ b ∈ D.accepts, valueOfWord S a = valueOfWord S b → a = b) :
    let suffixes := { w : List S // valueOfWord S w = g ∧ ∃ a : List S, a ++ w ∈ D.accepts }
    Finite suffixes ∧ Nat.card suffixes ≤ Nat.card Q := by
  classical
  dsimp only
  let suffixes := { w : List S // valueOfWord S w = g ∧ ∃ a : List S, a ++ w ∈ D.accepts }
  have existsStart (w : suffixes) : ∃ a : List S, a ++ w.val ∈ D.accepts := w.property.2
  choose before accepts using existsStart
  let code (w : suffixes) := D.eval (before w)
  have injective : Function.Injective code := by
    intro u v states
    apply Subtype.ext
    have other : before u ++ v.val ∈ D.accepts := by
      have accepted := accepts v
      simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at accepted ⊢
      change D.evalFrom (code u) v.val ∈ D.accept
      rwa [states]
    exact List.append_cancel_left (unique _ (accepts u) _ other
      (by rw [value_append, value_append, u.property.1, v.property.1]))
  exact ⟨Finite.of_injective code injective, Nat.card_le_card_of_injective code injective⟩

end ThompsonCombing

#print axioms ThompsonCombing.acceptedFactors_finite_bound

#print axioms ThompsonCombing.acceptedPrefixes_finite_bound
#print axioms ThompsonCombing.acceptedSuffixes_finite_bound
