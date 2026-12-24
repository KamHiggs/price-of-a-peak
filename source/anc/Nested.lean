import Std

/- The nested family at the level of window totals. A nonempty query may
select any subset of the n indices. Its report, and the desired output,
are both (maximum, earliest maximizing index). -/
namespace Nested

abbrev Data := Nat → Int
abbrev Report := Int × Nat

structure Query (n : Nat) where
  keep : Nat → Prop
  bounded : ∀ i, keep i → i < n
  nonempty : ∃ i, keep i

def Wins (s : Data) (p : Nat → Prop) (r : Report) : Prop :=
  p r.2 ∧ s r.2 = r.1 ∧ ∀ j, p j → s j ≤ r.1 ∧ (s j = r.1 → r.2 ≤ j)

variable {n m i : Nat} {s : Data} {p : Nat → Prop} {r t : Report} {H : Int}

theorem unique (a : Wins s p r) (b : Wins s p t) : r = t := by
  have u := a.2.2 _ b.1
  have v := b.2.2 _ a.1
  have ar := a.2.1
  have bt := b.2.1
  apply Prod.ext <;> omega

theorem existsReport (q : Query n) (x : Data) : ∃ r, Wins x q.keep r := by
  obtain ⟨k,hk⟩ := q.nonempty
  have aux (d : Nat) : ∃ a, q.keep a ∧ ∀ j, q.keep j → j < d →
      x j ≤ x a ∧ (x j = x a → a ≤ j) := by
    induction d with
    | zero => exact ⟨k,hk,by intros; omega⟩
    | succ d ih =>
      obtain ⟨a,ha,h⟩ := ih
      by_cases up : q.keep d ∧ (x a < x d ∨ (x a = x d ∧ d < a))
      · refine ⟨d,up.1,?_⟩
        intro j hj lt
        by_cases eq : j = d
        · subst j; simp
        · have g := h j hj (by omega)
          omega
      · refine ⟨a,ha,?_⟩
        intro j hj lt
        by_cases eq : j = d
        · subst j
          have := mt (And.intro hj) up
          omega
        · exact h j hj (by omega)
  obtain ⟨a,ha,h⟩ := aux n
  exact ⟨(x a,a),ha,rfl,fun j hj => h j hj (q.bounded j hj)⟩

-- A continuation may depend on the exact report and on all earlier choices.
-- No uniform depth bound is required, but all branches are well-founded.
inductive Tree (n : Nat) where
  | done (out : Report)
  | ask (q : Query n) (next : Report → Tree n)

inductive Run (x : Data) : Tree n → List Report → Report → Prop where
  | done (out) : Run x (.done out) [] out
  | ask {q : Query n} {ans next tail out} :
      Wins x q.keep ans → Run x (next ans) tail out →
      Run x (.ask q next) (ans :: tail) out

theorem terminates (a : Tree n) (x : Data) : ∃ hist out, Run x a hist out := by
  induction a with
  | done out => exact ⟨[],out,.done out⟩
  | ask q next ih =>
    obtain ⟨ans,h⟩ := existsReport q x
    obtain ⟨tail,out,run⟩ := ih ans
    exact ⟨ans::tail,out,.ask h run⟩

def cost (m i : Nat) : Int :=
  if i < m then 4 * ((m : Int) - 1 - i) else 1 + 4 * ((i : Int) - m)

def net (m : Nat) (H : Int) (i : Nat) : Int := if i < m then H else H + 1
def bump (y : Data) (i j : Nat) : Int := y j + if j = i then 1 else 0
def raw (m : Nat) (y : Data) (j : Nat) : Int := cost m j + y j

theorem separated (m : Nat) (H : Int) {a b : Nat} (ne : a ≠ b) :
    raw m (net m H) a + 2 ≤ raw m (net m H) b ∨
    raw m (net m H) b + 2 ≤ raw m (net m H) a := by
  unfold raw cost net
  grind

theorem baseline (hm : 0 < m) (H : Int) :
    Wins (net m H) (fun j => j < 2*m) (H+1,m) := by
  simp only [Wins,net,if_neg (Nat.lt_irrefl m)]
  refine ⟨by omega,True.intro,?_⟩
  intro j _
  split <;> omega

-- On the left a lift creates an earlier tie. On the right it wins strictly.
theorem raised (hi : i < 2*m) (H : Int) :
    Wins (bump (net m H) i) (fun j => j < 2*m) (net m H i + 1,i) := by
  refine ⟨hi,by simp [bump],?_⟩
  intro j _
  simp only [bump,net]
  grind

theorem changed (hi : i < 2*m) (H : Int) :
    ¬ Wins (bump (net m H) i) (fun j => j < 2*m) (H+1,m) := by
  intro h
  have e := unique h (raised hi H)
  simp only [Prod.mk.injEq,net] at e
  split at e <;> omega

theorem blind (miss : r.2 ≠ i) (w : Wins (raw m (net m H)) p r) :
    Wins (raw m (bump (net m H) i)) p r := by
  refine ⟨w.1,?_,?_⟩
  · simpa [raw,bump,miss] using w.2.1
  · intro j hj
    have g := w.2.2 j hj
    by_cases eq : j = i
    · subst j
      have gap := separated m H miss
      have top := w.2.1
      simp only [raw,bump] at *
      omega
    · simpa [raw,bump,eq] using g

theorem reportStable (w : Wins (raw m (net m H)) p r) :
    Wins (raw m (bump (net m H) i)) p r ↔ r.2 ≠ i := by
  refine ⟨?_,fun miss => blind miss w⟩
  intro w' eq
  have old := w.2.1
  have new := w'.2.1
  simp [raw,bump,eq] at old new
  omega

variable {a : Tree (2*m)} {hist : List Report}

theorem replay (run : Run (raw m (net m H)) a hist r)
    (miss : i ∉ hist.map Prod.snd) :
    Run (raw m (bump (net m H) i)) a hist r := by
  induction run with
  | done => exact .done _
  | ask w _ ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    exact .ask (blind (Ne.symm miss.1) w) (ih miss.2)

theorem count (xs : List Nat) (all : ∀ j, j < n → j ∈ xs) : n ≤ xs.length := by
  induction n generalizing xs with
  | zero => omega
  | succ k ih =>
    have hk := all k (by omega)
    have shorter := ih (xs.erase k) (fun j hj =>
      (List.mem_erase_of_ne (Nat.ne_of_lt hj)).mpr (all j (by omega)))
    rw [List.length_erase_of_mem hk] at shorter
    have pos := List.length_pos_of_mem hk
    omega

def Correct (a : Tree (2*m)) (y : Data) : Prop :=
  ∀ hist out, Run (raw m y) a hist out → Wins y (fun j => j < 2*m) out

-- Correctness is only required on the baseline and the 2m alternatives.
-- Every index must occur as a reported winner, even for adaptive queries.
theorem everyWinner (hm : 0 < m) (base : Correct a (net m H))
    (alts : ∀ j, j < 2*m → Correct a (bump (net m H) j))
    (run : Run (raw m (net m H)) a hist r) :
    r = (H+1,m) ∧ (∀ j, j < 2*m → j ∈ hist.map Prod.snd) ∧ 2*m ≤ hist.length := by
  have eq := unique (base hist r run) (baseline hm H)
  subst r
  have all : ∀ j, j < 2*m → j ∈ hist.map Prod.snd := by
    intro j hj
    apply Classical.byContradiction
    intro miss
    exact changed hj H (alts j hj _ _ (replay run miss))
  exact ⟨rfl,all,by simpa using count _ all⟩

theorem adaptiveLower (hm : 0 < m) (base : Correct a (net m H))
    (alts : ∀ j, j < 2*m → Correct a (bump (net m H) j)) :
    ∃ hist, Run (raw m (net m H)) a hist (H+1,m) ∧ 2*m ≤ hist.length := by
  obtain ⟨hist,out,run⟩ := terminates a (raw m (net m H))
  obtain ⟨rfl,_,bound⟩ := everyWinner hm base alts run
  exact ⟨hist,run,bound⟩

#print axioms unique
#print axioms existsReport
#print axioms terminates
#print axioms separated
#print axioms baseline
#print axioms raised
#print axioms changed
#print axioms blind
#print axioms reportStable
#print axioms replay
#print axioms count
#print axioms everyWinner
#print axioms adaptiveLower
end Nested
