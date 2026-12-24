import Std

/-!
Pointwise coverage for integral prices in arbitrary order.

Q is a predicate on window starts. A nonempty finite query can be encoded
by its membership predicate, with the finite domain built into Q. The
lemmas need only the indicated reports and do not assume that an arbitrary
predicate has a maximum. Arrays are raw sums unless explicitly repriced.
-/
namespace Charge

abbrev Starts := Nat → Prop
abbrev ArrayZ := Nat → Int

/-- The report contains both the earliest winning start j and its value v. -/
structure Report (Q : Starts) (s : ArrayZ) (j : Nat) (v : Int) : Prop where
  mem : Q j
  value : s j = v
  best : ∀ t, Q t → s t < v ∨ (s t = v ∧ j ≤ t)

/-- Value coverage permits an extra price unit only at a later start. -/
def C (Q : Starts) (c : ArrayZ) (i : Nat) : Prop :=
  Q i ∧ ∀ t, Q t → (t < i → c t ≤ c i) ∧ (i < t → c t ≤ c i + 1)

/-- For a fixed batch recovering the earliest winner, i must have top price. -/
def D (Q : Starts) (c : ArrayZ) (i : Nat) : Prop :=
  Q i ∧ ∀ t, Q t → c t ≤ c i

variable {Q U : Starts} {s c f g : ArrayZ} {i j : Nat} {v V h : Int}

/-- The repriced report dominates the adjusted value at each C-covered start. -/
theorem dominates (rep : Report Q s j v) (cv : C Q c i) :
    s i - c i ≤ v - c j := by
  have raw := rep.best i cv.1
  have bounds := cv.2 j rep.mem
  by_cases eq : j = i
  · subst j
    omega
  omega

/-- U is the whole domain. If Q covers the first adjusted winner in D,
its raw report recovers that winner and, after repricing, the optimum. -/
theorem recovers (sub : ∀ t, Q t → U t) (rep : Report Q s j v)
    (opt : Report U (fun t => s t - c t) i V) (cv : D Q c i) :
    j = i ∧ v - c j = V := by
  have raw := rep.best i cv.1
  have price := cv.2 j rep.mem
  have net := opt.best j (sub j rep.mem)
  have val : s i - c i = V := opt.value
  have eq := rep.value
  change s j - c j < V ∨ (s j - c j = V ∧ i ≤ j) at net
  omega

/-- Increasing only i changes a given report exactly when i wins afterwards.
The equivalence compares the entire reply, including its numeric value. -/
theorem unchanged_iff (rep : Report Q f j v) (inc : f i < g i)
    (same : ∀ t, t ≠ i → g t = f t) :
    Report Q g j v ↔ ¬ Report Q g i (g i) := by
  constructor
  · intro new win
    have a := new.best i win.mem
    have b := win.best j new.mem
    have eq : j = i := by
      have := new.value
      omega
    subst j
    have := new.value
    have := rep.value
    omega
  · intro blocked
    have slack : Q i → g i < v ∨ (g i = v ∧ j ≤ i) := by
      intro hi
      by_cases low : g i < v
      · exact Or.inl low
      by_cases tie : g i = v ∧ j ≤ i
      · exact Or.inr tie
      exfalso
      apply blocked
      refine ⟨hi, rfl, ?_⟩
      intro t ht
      by_cases eq : t = i
      · subst t
        exact Or.inr ⟨rfl, Nat.le_refl _⟩
      rw [same t eq]
      have := rep.best t ht
      omega
    have ne : j ≠ i := by
      intro eq
      subst j
      have := slack rep.mem
      have := rep.value
      omega
    refine ⟨rep.mem, (same j ne).trans rep.value, ?_⟩
    intro t ht
    by_cases eq : t = i
    · subst t
      exact slack ht
    rw [same t eq]
    exact rep.best t ht

/-- Raw sums with a flat adjusted baseline and with a unit raise at i. -/
def flat (c : ArrayZ) (h : Int) (t : Nat) := c t + h
def raised (c : ArrayZ) (h : Int) (i t : Nat) :=
  c t + h + if t = i then 1 else 0

/-- Raw sums with adjusted values stepping up strictly after i or at i. -/
def afterStep (c : ArrayZ) (h : Int) (i t : Nat) :=
  c t + h + if i < t then 1 else 0
def fromStep (c : ArrayZ) (h : Int) (i t : Nat) :=
  c t + h + if i ≤ t then 1 else 0

theorem wins_raised_iff :
    Report Q (raised c h i) i (raised c h i i) ↔ C Q c i := by
  constructor
  · intro r
    refine ⟨r.mem, ?_⟩
    intro t ht
    have b := r.best t ht
    by_cases eq : t = i
    · subst t
      omega
    simp only [raised, if_neg eq, ite_true] at b
    omega
  · intro cv
    refine ⟨cv.1, rfl, ?_⟩
    intro t ht
    by_cases eq : t = i
    · subst t
      exact Or.inr ⟨rfl, Nat.le_refl _⟩
    have bounds := cv.2 t ht
    simp only [raised, if_neg eq, ite_true]
    omega

theorem wins_fromStep_iff :
    Report Q (fromStep c h i) i (fromStep c h i i) ↔ D Q c i := by
  constructor
  · intro r
    refine ⟨r.mem, ?_⟩
    intro t ht
    have b := r.best t ht
    simp only [fromStep, if_pos (Nat.le_refl i)] at b
    split at b <;> omega
  · intro cv
    refine ⟨cv.1, rfl, ?_⟩
    intro t ht
    have bound := cv.2 t ht
    simp only [fromStep, if_pos (Nat.le_refl i)]
    split <;> omega

/-- A flat-baseline report survives the unit raise iff i is outside C. -/
theorem flat_unchanged_iff (rep : Report Q (flat c h) j v) :
    Report Q (raised c h i) j v ↔ ¬ C Q c i := by
  rw [← wins_raised_iff (h := h)]
  apply unchanged_iff rep
  · simp [flat, raised]
    omega
  · intro t ne
    simp [flat, raised, ne]

/-- A report on the strict step survives moving its boundary to i iff
i is outside D. The two raw arrays differ only at i. -/
theorem step_unchanged_iff (rep : Report Q (afterStep c h i) j v) :
    Report Q (fromStep c h i) j v ↔ ¬ D Q c i := by
  rw [← wins_fromStep_iff (h := h)]
  apply unchanged_iff rep
  · simp [afterStep, fromStep]
    omega
  · intro t ne
    have eq : i ≤ t ↔ i < t := by omega
    simp [afterStep, fromStep, eq]

#print axioms dominates
#print axioms recovers
#print axioms unchanged_iff
#print axioms wins_raised_iff
#print axioms wins_fromStep_iff
#print axioms flat_unchanged_iff
#print axioms step_unchanged_iff
end Charge
