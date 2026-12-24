import Adaptive

/- A companion for the manuscript. Works with the unmodified v0.1.0
   Adaptive.Run, including empty queries. c is the rolling deduction vector.
   The proof assumes a list of separated levels, not its construction.
   The realize lemma handles the physical lift separately. -/
namespace Levels
open Sharp Cover Adaptive

def base (p h j : Int) : Int := j + h + if p ≤ j then 1 else 0
def alt (p h a j : Int) : Int := base p h j + if j = a then (if a = p then -1 else 1) else 0
def sees (p j a : Int) : Prop := j=a ∨ (j=a+1 ∧ a≠p ∧ j≠p)
def separated (p : Int) (A : List Int) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a≠b → a=p ∨ b=p ∨ a+1<b ∨ b+1<a

variable {p h a b j : Int} {A : List Int} {c : Data} {L n : Nat} {q : Slots}

theorem unique (sep : separated p A) (ha : a ∈ A) (hb : b ∈ A)
    (sa : sees p j a) (sb : sees p j b) : a=b := by
  by_cases eq : a=b
  · exact eq
  have := sep a ha b hb eq
  unfold sees at sa sb
  omega

theorem hidden (miss : ¬ sees p j a) (orig : base p h b ≤ base p h j) :
    alt p h a j = base p h j ∧
    (alt p h a b < alt p h a j ∨
     (alt p h a b = alt p h a j ∧ base p h b = base p h j)) := by
  unfold sees at miss
  have e : alt p h a j = base p h j := by simp [alt,show j≠a by omega]
  refine ⟨e,?_⟩
  rw [e]
  by_cases eq : b=a
  · subst b
    left
    unfold alt
    rw [if_pos rfl]
    unfold base at *
    split <;> split <;> split <;> omega
  simp only [alt,if_neg eq,Int.add_zero]
  omega

theorem keep {i : Nat} {v : Int} (r : valid L n (base p h ∘ c) q (some (i,v)))
    (miss : ¬ sees p (c i) a) : valid L n (alt p h a ∘ c) q (some (i,v)) := by
  change replyAt L n _ q i ∧ (base p h (c i))=v at r
  refine ⟨⟨r.1.1,r.1.2.1,?_⟩,?_⟩
  · intro t tn live
    have before := r.1.2.2 t tn live
    simp only [Function.comp_apply] at before ⊢
    have after := (hidden (b:=c t) (h:=h) miss (by omega)).2
    omega
  · exact (hidden (b:=c i) (h:=h) miss (Int.le_refl _)).1.trans r.2

theorem charge {tree : Tree} {qs : List Slots} {v : Int}
    (sep : separated p A) (run : Run L n (base p h ∘ c) tree qs v) :
    ∃ tags : List Int, tags.length ≤ qs.length ∧
      ∀ a ∈ A, a ∉ tags → Run L n (alt p h a ∘ c) tree qs v := by
  induction run with
  | done => exact ⟨[],Nat.le_refl _,fun _ _ _ => .done _⟩
  | @ask Q reply f tail res r _ ih =>
    obtain ⟨xs,len,ok⟩ := ih
    cases reply with
    | none => exact ⟨xs,by simp;omega,fun a ha mis => .ask (y:=none) r (ok a ha mis)⟩
    | some u =>
      obtain ⟨i,w⟩ := u
      by_cases found : ∃ b ∈ A, sees p (c i) b
      · obtain ⟨b,hb,sb⟩ := found
        refine ⟨b::xs,by simpa using len,?_⟩
        intro a ha mis
        simp only [List.mem_cons,not_or] at mis
        exact .ask (keep r (fun sa => mis.1 (unique sep ha hb sa sb))) (ok a ha mis.2)
      · exact ⟨xs,by simp;omega,fun a ha mis =>
          .ask (keep r (fun sa => found ⟨a,ha,sa⟩)) (ok a ha mis)⟩

theorem count {xs ys : List Int} (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hx := sub a (by simp)
    rw [List.nodup_cons] at nd
    have small := ih nd.2 (ys:=ys.erase a) (by
      intro x mem
      have ne : x≠a := by grind
      exact (List.mem_erase_of_ne ne).mpr (sub x (by simp [mem])))
    rw [List.length_erase_of_mem hx] at small
    have hy : ys.length>0 := by cases ys <;> simp_all
    simp
    omega

def Target (n : Nat) (c s : Data) (i : Nat) (H : Int) : Prop :=
  i<n ∧ s i-c i=H ∧ ∀ j, j<n → s j-c j < H ∨ (s j-c j=H ∧ i≤j)
def Pivot (c : Data) (p : Int) (i n : Nat) :=
  i<n ∧ c i=p ∧ ∀ j, j<n → (j<i ↔ c j<p)

theorem separates {i : Nat} (pivot : Pivot c p i n)
    (occurs : ∃ t, t<n ∧ c t=a) :
    Target n c (base p h ∘ c) i (h+1) ∧ ¬Target n c (alt p h a ∘ c) i (h+1) := by
  obtain ⟨t,tn,eq⟩ := occurs
  obtain ⟨ii,ci,order⟩ := pivot
  constructor
  · refine ⟨ii,?_,?_⟩
    · simp [ci,base]; omega
    intro j jn
    have := order j jn
    simp only [Function.comp_apply,base]
    split <;> omega
  · intro assumeT
    have v := assumeT.2.1
    have w := assumeT.2.2 t tn
    simp only [Function.comp_apply,alt,base,eq,ci,ite_true] at v w
    have := order t tn
    by_cases same : a=p
    · subst a; simp at v; omega
    · simp only [if_neg same] at w
      split at w <;> omega

theorem pivotLower {i : Nat} {tree : Tree} {qs : List Slots} {v : Int}
    (pivot : Pivot c p i n) (sep : separated p A) (nd : A.Nodup)
    (present : ∀ a ∈ A, ∃ t, t<n ∧ c t=a)
    (run : Run L n (base p h ∘ c) tree qs v)
    (exactness : ∀ s, (s=base p h ∘ c ∨ ∃ a ∈ A, s=alt p h a ∘ c) →
      ∀ hist w, Run L n s tree hist w → (w=1 ↔ Target n c s i (h+1))) :
    A.length ≤ qs.length := by
  obtain ⟨tags,len,ok⟩ := charge sep run
  refine Nat.le_trans (count (ys:=tags) nd ?_) len
  intro a ha
  apply Classical.byContradiction
  intro missing
  have diff := separates (h:=h) pivot (present a ha)
  have y := (exactness _ (.inl rfl) _ _ run).mpr diff.1
  exact diff.2 ((exactness _ (.inr ⟨a,ha,rfl⟩) _ _ (ok a ha missing)).mp y)

theorem valueLower {tree : Tree} {qs : List Slots} {v : Int}
    (above : ∀ j, j<n → c j<p) (sep : separated p A) (nd : A.Nodup)
    (present : ∀ a ∈ A, ∃ t, t<n ∧ c t=a)
    (run : Run L n (base p h ∘ c) tree qs v)
    (exactness : ∀ s, (s=base p h ∘ c ∨ ∃ a ∈ A, s=alt p h a ∘ c) →
      ∀ hist w, Run L n s tree hist w → (w=1 ↔ ∀ j, j<n → s j-c j≤h)) :
    A.length ≤ qs.length := by
  obtain ⟨tags,len,ok⟩ := charge sep run
  refine Nat.le_trans (count (ys:=tags) nd ?_) len
  intro a ha
  apply Classical.byContradiction
  intro missing
  have y := (exactness _ (.inl rfl) _ _ run).mpr (by
    intro j hj
    simp [base,show ¬p≤c j by have := above j hj;omega];omega)
  obtain ⟨t,ht,eq⟩ := present a ha
  have bad := (exactness _ (.inr ⟨a,ha,rfl⟩) _ _ (ok a ha missing)).mp y t ht
  have := above t ht
  simp only [Function.comp_apply,alt,base,eq,ite_true] at bad
  simp only [if_neg (show ¬p≤a by omega),if_neg (show a≠p by omega)] at bad
  omega

#print axioms hidden
#print axioms charge
#print axioms pivotLower
#print axioms valueLower
end Levels

namespace Levels
open Sharp Cover Adaptive
variable {n L : Nat} {h : Int} {c : Data}

-- Each level has an earliest maximum. If upper wins the raw comparison,
-- reporting its adjusted value is safe. One lower-level probe resolves a tie.
theorem adjacent (lo hi v : Int) :
    (hi ≤ lo → max (lo-v) (hi-(v+1))=lo-v ∧ hi-(v+1)<lo-v) ∧
    (lo < hi → max (lo-v) (hi-(v+1))=hi-(v+1) ∧
      (lo-v=hi-(v+1) ↔ hi=lo+1)) := by omega

def Top (c : Data) (L n : Nat) (q : Slots) (a : Int) : Prop :=
  (∃ i, i<n ∧ alive L q i ∧ c i=a) ∧
  ∀ t, t<n → alive L q t → c t≤a

noncomputable def topTag (c : Data) (L n : Nat) (q : Slots) : Int := by
  classical
  exact if e : ∃ u, Top c L n q u then Classical.choose e else 0

theorem topUnique {a : Int} {q : Slots} (e : Top c L n q a) : topTag c L n q=a := by
  have ex : ∃ u, Top c L n q u := ⟨a,e⟩
  unfold topTag
  rw [dif_pos ex]
  have b := Classical.choose_spec ex
  obtain ⟨i,hi,aliveI,eq⟩ := e.1
  obtain ⟨j,hj,aliveJ,eq'⟩ := b.1
  have := b.2 i hi aliveI
  have := e.2 j hj aliveJ
  omega

theorem fixedLower {A : List Int} {qs : List Slots}
    (nd : A.Nodup) (pivot : ∀ a ∈ A, ∃ i, Pivot c a i n)
    (sound : ∀ a ∈ A, (∀ q ∈ qs, ∀ y, valid L n (base a h ∘ c) q y →
      valid L n (alt a h a ∘ c) q y) → ∀ i, Target n c (base a h ∘ c) i (h+1) →
       Target n c (alt a h a ∘ c) i (h+1)) : A.length ≤ qs.length := by
  suffices A.length ≤ (qs.map (topTag c L n)).length by simpa using this
  apply count nd
  intro a ha
  obtain ⟨i,pi⟩ := pivot a ha
  have diff := separates (a:=a) (h:=h) pi ⟨i,pi.1,pi.2.1⟩
  apply Classical.byContradiction
  intro mis
  refine diff.2 (sound a ha ?_ i diff.1)
  intro q mem y rep
  cases y with
  | none => exact rep
  | some y =>
    obtain ⟨j,v⟩ := y
    refine keep rep ?_
    intro visible
    have eq : c j=a := by unfold sees at visible;omega
    change replyAt L n _ q j ∧ _ at rep
    apply mis
    refine List.mem_map.mpr ⟨q,mem,topUnique ⟨⟨j,rep.1.1,rep.1.2.1,eq⟩,?_⟩⟩
    intro t tn live
    have le := rep.1.2.2 t tn live
    simp only [Function.comp_apply,base,eq,if_pos (Int.le_refl a)] at le
    split at le <;> omega

-- Counting the independent set on either side of a chosen pivot.
theorem pivotCount (r : Nat) (two : 2≤r) :
    (if r%2=0 then 0 else 1) + 1 +
    ((r-(if r%2=0 then 1 else 2)+1)/2) = (r+1)/2+1 := by split <;> omega
theorem tailCount (r : Nat) (pos : 1≤r) :
    (r-1+1)/2 + 1 = (r+1)/2 + (if r%2=0 then 1 else 0) := by split <;> omega
#print axioms adjacent
#print axioms fixedLower
#print axioms pivotCount
#print axioms tailCount

-- Realization. Allocate the downward variation to the first L slots by residue.
-- A step at k changes only the stream congruent to k modulo L.
def loss (u : Data) : Nat → Int
  | 0 => 0
  | k+1 => loss u k + max 0 (u k - u (k+1))

theorem shift (x : Data) (i w : Nat) :
    total x (i+1) w = total x i w + x (i+w) - x i := by
  induction w with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih,total]
    rw [show i+1+k=i+(k+1) by omega]
    omega

-- Adding v to the residue of j adds v exactly once in the first window.
theorem firstWindow (d x : Data) (j : Nat) (v : Int) (pos : 0<L)
    (eq : ∀ t, t<L → x t = d t + if t%L=j%L then v else 0) :
    total x 0 L = total d 0 L + v := by
  have part : ∀ k, k≤L →
      total x 0 k = total d 0 k + if j%L<k then v else 0 := by
    intro k
    induction k with
    | zero => simp [total]
    | succ k ih =>
      intro le
      rw [total,total,ih (by omega),Nat.zero_add,eq k (by omega),
          Nat.mod_eq_of_lt (show k<L by omega)]
      split <;> split <;> split <;> omega
  simpa [Nat.mod_lt j pos] using part L (Nat.le_refl _)

-- Each residue stream gets the size of a fall up through k, or the
-- size of a rise after k. Both contributions are nonnegative.
def funded (u d : Data) (L : Nat) : Nat → Data
  | 0 => d
  | k+1 => fun t => funded u d L k t +
      (if t%L=k%L then max 0 (u k - u (k+1)) else 0) +
      potential L k t * (u (k+1) - u k)

theorem fundedBound (u d : Data) (L k t : Nat) : d t ≤ funded u d L k t := by
  induction k with
  | zero => simp [funded]
  | succ k ih =>
    simp only [funded]
    unfold potential
    split <;> split <;> simp only [Int.zero_mul,Int.one_mul] <;> omega

theorem fundedStart (u d : Data) (pos : 0<L) (k : Nat) :
    total (funded u d L k) 0 L = total d 0 L + loss u k := by
  induction k with
  | zero => simp [funded,loss]
  | succ k ih =>
    rw [loss,← Int.add_assoc,← ih]
    apply firstWindow _ _ k _ pos
    intro t lt
    have e : potential L k t = 0 := by
      unfold potential
      rw [Nat.mod_eq_of_lt lt]
      have := Nat.mod_le k L
      split <;> omega
    simp only [funded,e,Int.zero_mul,Int.add_zero]

theorem fundedStep (u d : Data) (pos : 0<L) (k i : Nat) :
    funded u d L k (i+L) - funded u d L k i =
      d (i+L) - d i + if i<k then u (i+1) - u i else 0 := by
  induction k with
  | zero => simp [funded]
  | succ k ih =>
    simp only [funded,Nat.add_mod_right]
    have delta := congrArg (fun a : Int => a * (u (k+1) - u k)) (isolated L k i pos)
    by_cases eq : i=k
    · subst i
      simp [Int.sub_mul] at delta
      split <;> omega
    · simp only [Int.sub_mul,if_neg eq,Int.zero_mul] at delta
      split at ih <;> split <;> omega

theorem realize (u d : Data) (pos : 0<L) (budget : loss u (n-1) ≤ h + u 0) :
    ∃ x : Data, (∀ t, d t ≤ x t) ∧
      ∀ i, i<n → total x i L = total d i L + h + u i := by
  let extra := h + u 0 - loss u (n-1)
  let seed : Data := fun t => d t + if t%L=0%L then extra else 0
  refine ⟨funded u seed L (n-1),?_,?_⟩
  · intro t
    apply Int.le_trans _ (fundedBound u seed L (n-1) t)
    dsimp only [seed,extra]
    split <;> omega
  intro i
  induction i with
  | zero =>
    intro _
    rw [fundedStart u seed pos,firstWindow d seed 0 extra pos (fun _ _ => rfl)]
    unfold extra
    omega
  | succ i ih =>
    intro len
    have delta := fundedStep u seed pos (n-1) i
    rw [if_pos (show i<n-1 by omega)] at delta
    have e : seed (i+L) - seed i = d (i+L) - d i := by
      dsimp only [seed]
      rw [Nat.add_mod_right]
      omega
    rw [e] at delta
    rw [shift,shift,ih (by omega)]
    omega

#print axioms realize

-- Alternative oracle. Suppose the transcript of the flat trace determines the
-- adjusted value against each single-level raise. Even a supplied LATEST
-- start needs k queries. A numeric-only algorithm may ignore that start.
def lastWins (L n : Nat) (s : Data) (Q : Slots) (i : Nat) :=
  i<n ∧ alive L Q i ∧ ∀ j, j<n → alive L Q j →
      s j < s i ∨ (s j = s i ∧ j ≤ i)
def flat (c : Data) (h : Int) (i : Nat) := c i + h
def raised (c : Data) (h a : Int) (i : Nat) :=
  flat c h i + if c i = a then 1 else 0

theorem latestLower {A : List Int} {qs : List Slots}
    (mon : ∀ i j, i≤j → j<n → c i≤c j)
    (nd : A.Nodup) (present : ∀ a ∈ A, ∃ i, i<n ∧ c i=a)
    (determines : ∀ a ∈ A, (∀ Q ∈ qs, ∀ i, lastWins L n (flat c h) Q i →
      lastWins L n (raised c h a) Q i ∧ raised c h a i = flat c h i) →
      ∀ t, t<n → raised c h a t - c t ≤ h) : A.length ≤ qs.length := by
  suffices A.length ≤ (qs.map (topTag c L n)).length by simpa using this
  apply count nd
  intro a ha
  obtain ⟨t,tn,ta⟩ := present a ha
  apply Classical.byContradiction
  intro miss
  have same : ∀ Q ∈ qs, ∀ i, lastWins L n (flat c h) Q i →
      lastWins L n (raised c h a) Q i ∧ raised c h a i = flat c h i := by
    intro Q mem i rep
    have tag : topTag c L n Q=c i := by
      refine topUnique ⟨⟨i,rep.1,rep.2.1,rfl⟩,?_⟩
      intro j jn aliveJ
      have w := rep.2.2 j jn aliveJ
      unfold flat at w
      omega
    have ne : c i≠a := by
      intro eq
      exact miss (List.mem_map.mpr ⟨Q,mem,tag.trans eq⟩)
    have orig : raised c h a i = flat c h i := by simp [raised,ne]
    refine ⟨⟨rep.1,rep.2.1,?_⟩,orig⟩
    intro j jn aliveJ
    rw [orig]
    have w := rep.2.2 j jn aliveJ
    by_cases eq : c j=a
    · have back := mon i j
      unfold raised
      rw [if_pos eq]
      unfold flat at *
      by_cases left : i≤j
      · have := back left jn
        omega
      omega
    simpa [raised,eq] using w
  have bad := determines a ha same t tn
  simp [raised,flat,ta] at bad
  <;> omega

#print axioms latestLower
end Levels
