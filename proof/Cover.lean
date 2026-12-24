import Sharp
/- Problem-specific certificates. Costs and hidden samples are integer multiples
of a common unit. The adversary uses half units (double all costs first).
The index convention here and in Sharp is window START. -/
namespace Cover
open Sharp
abbrev Slots := Nat → Prop
def alive (L : Nat) (Q : Slots) (i : Nat) := ∀ t, i ≤ t → t < i+L → Q t
def covers (L n : Nat) (c : Data) (Q : Slots) (i : Nat) :=
  i<n ∧ alive L Q i ∧ ∀ r, r<n → alive L Q r → c r ≤ c i
def replyAt (L n : Nat) (s : Data) (Q : Slots) (i : Nat) :=
  i<n ∧ alive L Q i ∧ ∀ j, j<n → alive L Q j →
      s j < s i ∨ (s j = s i ∧ i ≤ j)

variable {L n i j r : Nat} {Q : Slots} {s c : Data}
-- Subtract a block's charge from its raw peak. This is a lower bound.
-- With a covered winner it exactly recovers the score and the earliest ID.
theorem lowerTerm (cv : covers L n c Q i) (rep : replyAt L n s Q j) :
    s j - c i ≤ s j - c j := by
  have := cv.2.2 j rep.1 rep.2.1
  omega
theorem recoverWinner (cv : covers L n c Q i) (rep : replyAt L n s Q j)
    (best : ∀ t, t<n → s t - c t < s i - c i ∨
          (s t - c t = s i - c i ∧ i ≤ t)) : j=i := by
  have a := lowerTerm cv rep
  have b := rep.2.2 i cv.1 cv.2.1
  have d := best j rep.1
  omega

-- A block color can allow exactly its spans and forbid every gap.
-- Each span [a,b] allows slots [a,b+L). Distinct spans leave a gap.
structure Block where
  a : Nat
  b : Nat
def unionQ (L : Nat) (family : Block → Prop) (t : Nat) :=
  ∃ u, family u ∧ u.a ≤ t ∧ t < u.b + L
theorem blockCover {family : Block → Prop} {u : Block} (pos : 0<L)
    (gap : ∀ v w, family v → family w → v = w ∨ v.b+L < w.a ∨ w.b+L < v.a)
    (ceiling : ∀ v, family v → ∀ t, t<n → v.a≤t → t≤v.b → c t ≤ c i)
    (fu : family u) (ii : i<n) (lo : u.a≤i) (hi : i≤u.b) :
    covers L n c (unionQ L family) i := by
  refine ⟨ii, fun t h g => ⟨u,fu,by omega,by omega⟩,?_⟩
  intro t ht a
  obtain ⟨v,fv,left,right⟩ := a t (by omega) (by omega)
  apply ceiling v fv t ht left
  by_cases h : t ≤ v.b
  · exact h
  obtain ⟨w,fw,wl,wr⟩ := a (v.b+L) (by omega) (by omega)
  have e := gap v w fv fw
  rcases e with e|e|e
  · subst w;omega
  · omega
  · omega

def conflict (L n : Nat) (c : Data) (i j : Nat) :=
  c i ≠ c j ∨ (i≤j ∧ j≤i+L ∧ ∃ t, t<n ∧ i≤t ∧ t≤j ∧ c i < c t)
theorem incompatible (bad : conflict L n c i j) (a : covers L n c Q i)
    (b : covers L n c Q j) : False := by
  have h := a.2.2 j b.1 b.2.1
  have g := b.2.2 i a.1 a.2.1
  rcases bad with ne|⟨ij,jl,t,ht,l,u,gap⟩
  · omega
  have ok : alive L Q t := by
    intro x hx k
    by_cases f : x<i+L
    · exact a.2.1 x (by omega) f
    · exact b.2.1 x (by omega) (by omega)
  have := a.2.2 t ht ok
  omega

-- Cardinality of any list of mutually incompatible request witnesses.
theorem calls (rows : List Nat) (qs : List Slots)
    (anti : rows.Pairwise (conflict L n c))
    (all : ∀ x ∈ rows, ∃ q ∈ qs, covers L n c q x) : rows.length ≤ qs.length := by
  classical
  induction rows generalizing qs with
  | nil => simp
  | cons y ys ih =>
    rw [List.pairwise_cons] at anti
    obtain ⟨q,hq,cv⟩ := all y (by simp)
    have hc : ∀ x ∈ ys, ∃ b ∈ qs.erase q, covers L n c b x := by
      intro x hx
      obtain ⟨b,hb,bx⟩ := all x (by simp [hx])
      have ne : b ≠ q := by
        intro h;subst b
        exact incompatible (anti.1 x hx) cv bx
      exact ⟨b,(List.mem_erase_of_ne ne).mpr hb,bx⟩
    have h := ih (qs.erase q) anti.2 hc
    rw [List.length_erase_of_mem hq] at h
    have p : qs.length>0 := by cases qs <;> simp_all
    simp;omega

-- A physically possible adversarial trace for arbitrary fixed per-slot cuts.
def source (d : Data) (p : Data) (t : Nat) := 1 + 2 * d t + inc p t
def cost (L : Nat) (d : Data) (j : Nat) := total d j L
def score (L : Nat) (d p : Data) (j : Nat) := total (source d p) j L
theorem energy (L : Nat) (d p : Data) (j : Nat) :
    score L d p j = (L:Int)+2*cost L d j + (p (j+L)-p j) := by
  unfold score cost
  induction L with
  | zero => simp [total]
  | succ w ih =>
    simp only [total,ih]
    unfold source inc
    simp only [Nat.add_assoc]
    omega

theorem missed {d : Data} (pos : 0<L) (ii : i<n) (nonneg : ∀ t, 0≤d t)
    (miss : ¬covers L n (cost L d) Q i)
    (rep : replyAt L n (score L d zero) Q j) :
    (∀ t, 2*d t ≤ source d (potential L i) t ∧ 2*d t ≤ source d zero t) ∧
    replyAt L n (score L d (potential L i)) Q j ∧
    score L d (potential L i) j = score L d zero j ∧
    (∀ z, score L d zero z - 2*cost L d z = L) ∧
    score L d (potential L i) i - 2*cost L d i = (L:Int)+1 := by
  have z (a : Nat) : score L d zero a = (L:Int)+2*cost L d a := by
    rw [energy];simp [zero]
  have p (a : Nat) : score L d (potential L i) a =
      score L d zero a + (if a=i then 1 else 0) := by
    rw [energy,z,isolated L i a pos]
  have h : alive L Q i → cost L d i < cost L d j := by
    intro a
    apply Classical.byContradiction; intro no
    apply miss
    refine ⟨ii,a,?_⟩
    intro r hr ar
    have g := rep.2.2 r hr ar
    rw [z r,z j] at g
    omega
  have ne : j ≠ i := by
    intro e;subst j
    have g := h rep.2.1
    omega
  refine ⟨?_,⟨rep.1,rep.2.1,?_⟩,?_,?_,?_⟩
  · intro t;have := nonneg t
    unfold source inc potential zero;grind
  · intro l hl al
    rw [p l,p j,if_neg ne]
    have g := rep.2.2 l hl al
    by_cases e : l=i
    · subst l;have := h al
      rw [z i,z j];simp;omega
    · rw [if_neg e];omega
  · rw [p,if_neg ne];omega
  · intro t;rw [z];omega
  · rw [p,z];simp;omega
#print axioms blockCover
#print axioms recoverWinner
#print axioms lowerTerm
#print axioms calls
#print axioms missed
end Cover
