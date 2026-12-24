import Grid
import Capacity

/- A total, two-stage decision program. It knows only the window length,
   the number of pairs, and replies. The hidden sums occur in the correctness
   predicate and never in the program. Output order here is (start, value). -/
namespace Protocol
open Sharp Cover Adaptive Grid

inductive Program where
  | stop (j : Nat) (height : Int)
  | ask (q : Slots) (next : Output → Program)

-- Total correctness: a legal query, at least one possible reply, and the
-- required postcondition on EVERY valid continuation. Count actual calls.
def Checks (L n : Nat) (x : Data) :
    Program → (Nat → Nat → Int → Prop) → Prop
  | .stop i v, post => post 0 i v
  | .ask q f, post => Capacity.Legal 1 q ∧ (∃ y, valid L n x q y) ∧
      ∀ y, valid L n x q y → Checks L n x (f y) (fun k => post (k+1))

def span (L a b : Nat) : Slots := fun t => a ≤ t ∧ t < b+L

structure Pick where
  p : Nat
  j : Nat
  h : Int

def readPair (L p : Nat) (next : Pick → Program) : Program :=
  .ask (span L (2*p) (2*p+1)) (fun
    | some (j,v) => next ⟨p,j,v-(j:Int)⟩
    | none => .stop 0 0)

-- First k+1 pairs. The first-round queries never depend on a reply.
def scan (L : Nat) : Nat → (Pick → Program) → Program
  | 0, next => readPair L 0 next
  | k+1, next => scan L k (fun a => readPair L (k+1) (fun b =>
      if a.h < b.h then next b else next a))

def finish (L : Nat) (a : Pick) : Program :=
  if a.j = 2*a.p then .stop a.j a.h
  else .ask (span L (2*a.p) (2*a.p)) (fun
    | some (_,v) => .stop (recover a.p a.h v) a.h
    | none => .stop 0 0)

def Peak (n : Nat) (x : Data) (j : Nat) (v : Int) : Prop :=
  j<n ∧ x j - (j:Int) = v ∧ ∀ i, i<n → x i - (i:Int) ≤ v ∧
    (x i - (i:Int) = v → j≤i)

variable {L n p k m : Nat} {x : Data}

theorem legal (pos : 0<L) (a b : Nat) : Capacity.Legal 1 (span L a b) := by
  refine ⟨[⟨a,b+L-1⟩],by simp,?_⟩
  intro t
  simp [span]
  omega

def Honest (x : Data) (p : Nat) (a : Pick) :=
  a.p = p ∧ a.h = pairPeak x p ∧
  (a.j = 2*p ∨ a.j = 2*p+1) ∧ x a.j - (a.j:Int) = a.h

theorem read_ok (pos : 0<L) (room : 2*p+1<n) (next : Pick → Program)
    (post : Nat → Nat → Int → Prop)
    (cont : ∀ a, Honest x p a → Checks L n x (next a) (fun k => post (k+1))) :
    Checks L n x (readPair L p next) post := by
  have live : ∀ i, alive L (span L (2*p) (2*p+1)) i ↔ 2*p ≤ i ∧ i ≤ 2*p+1 :=
    interval pos _ _
  refine ⟨legal pos _ _,?_,?_⟩
  · by_cases e : x (2*p+1) ≤ x (2*p)
    · refine ⟨some (2*p,x (2*p)),⟨by omega,(live _).mpr (by omega),?_⟩,rfl⟩
      intro i _ s
      have h := (live i).mp s
      rcases (show i=2*p ∨ i=2*p+1 by omega) with rfl|rfl <;> omega
    · refine ⟨some (2*p+1,x (2*p+1)),⟨room,(live _).mpr (by omega),?_⟩,rfl⟩
      intro i _ s
      have h := (live i).mp s
      rcases (show i=2*p ∨ i=2*p+1 by omega) with rfl|rfl <;> omega
  · rintro (_|⟨j,v⟩) ans
    · exact False.elim (ans ⟨2*p+1,room,(live _).mpr (by omega)⟩)
    change replyAt _ _ _ _ j ∧ x j = v at ans
    have h := (live j).mp ans.1.2.1
    have a := ans.1.2.2 (2*p) (by omega) ((live _).mpr (by omega))
    have b := ans.1.2.2 (2*p+1) room ((live _).mpr (by omega))
    have e := ans.2
    apply cont
    refine ⟨rfl,Eq.symm (fromReport x p v j ?_),by dsimp only;omega,by dsimp only;omega⟩
    · rcases (show j=2*p ∨ j=2*p+1 by omega) with rfl|rfl <;> omega

def Best (x : Data) (k : Nat) (a : Pick) :=
  Honest x a.p a ∧ a.p ≤ k ∧
  (∀ i, i≤k → pairPeak x i ≤ a.h) ∧ (∀ i, i<a.p → pairPeak x i < a.h)

theorem scan_ok (pos : 0<L) (room : 2*k+1<n) (next : Pick → Program)
    (post : Nat → Nat → Int → Prop)
    (cont : ∀ a, Best x k a → Checks L n x (next a) (fun t => post (t+(k+1)))) :
    Checks L n x (scan L k next) post := by
  induction k generalizing next post with
  | zero =>
    refine read_ok pos room next post ?_
    intro a h
    apply cont
    obtain ⟨e,eq,hj⟩ := h
    refine ⟨by rw [e];exact ⟨e,eq,hj⟩,by omega,?_,by intro i hi;omega⟩
    intro i hi
    rw [show i=0 by omega,eq]
    exact Int.le_refl _
  | succ k ih =>
    rw [scan]
    apply ih (by omega)
    intro a ha
    apply read_ok pos room
    intro b hb
    obtain ⟨g,bd,mx,early⟩ := ha
    obtain ⟨e,eq,hj⟩ := hb
    have plus : (fun t : Nat => post (t+1+(k+1))) = (fun t => post (t+(k+1+1))) := by
      funext t; rw [show t+1+(k+1)=t+(k+1+1) by omega]
    rw [plus]
    split
    · rename_i gt
      apply cont
      refine ⟨by rw [e];exact ⟨e,eq,hj⟩,by omega,?_,?_⟩
      · intro i hi
        by_cases last : i=k+1
        · rw [last,eq];exact Int.le_refl _
        have := mx i (by omega);omega
      · intro i hi
        have := mx i (by omega);omega
    · apply cont
      refine ⟨g,by omega,?_,early⟩
      intro i hi
      by_cases last : i=k+1
      · rw [last];omega
      exact mx i (by omega)

-- If only the height is needed, there is no second round.
theorem height_only (pos : 0<L) (many : 0<m) (x : Data) :
    Checks L (2*m) x (scan L (m-1) (fun a => .stop a.j a.h))
      (fun calls j h => calls=m ∧ j<2*m ∧ x j-(j:Int)=h ∧
        ∀ i, i<2*m → x i-(i:Int) ≤ h) := by
  apply scan_ok pos (by omega)
  intro a h
  obtain ⟨ok,bd,mx,_⟩ := h
  simp only [Checks]
  have out : ∀ i, i<2*m → x i-(i:Int) ≤ a.h := by
    intro i hi
    have g := mx (i/2) (by omega)
    unfold pairPeak at g
    rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with e|e <;>
      have := congrArg x e <;> omega
  exact ⟨by omega,by have := ok.2.2.1;omega,ok.2.2.2,out⟩

theorem exact (pos : 0<L) (many : 0<m) (x : Data) :
    Checks L (2*m) x (scan L (m-1) (finish L))
      (fun calls j h => (calls=m ∨ calls=m+1) ∧ Peak (2*m) x j h) := by
  apply scan_ok pos (by omega)
  intro a best
  obtain ⟨ok,bd,mx,early⟩ := best
  have eq := ok.2.1
  have done : Peak (2*m) x (recover a.p a.h (x (2*a.p))) a.h := by
    rw [eq]
    apply upper x _ (by omega)
    · intro i h
      rw [←eq]
      exact mx i (by omega)
    · rw [←eq];exact early
  unfold finish
  split
  · rename_i e
    have f := ok.2.2.2
    have r : recover a.p a.h (x (2*a.p)) = a.j := by
      rw [e] at f ⊢
      unfold recover
      split <;> omega
    rw [r] at done
    exact ⟨Or.inl (by omega),done⟩
  · have geom : ∀ i, alive L (span L (2*a.p) (2*a.p)) i ↔ 2*a.p≤i ∧ i≤2*a.p :=
      interval pos _ _
    have orig := (geom (2*a.p)).mpr (by omega)
    refine ⟨legal pos _ _,?_,?_⟩
    · refine ⟨some (2*a.p,x (2*a.p)),⟨by omega,orig,?_⟩,rfl⟩
      intro i _ live
      have := (geom i).mp live
      rw [show i=2*a.p by omega]
      exact Or.inr ⟨rfl,Nat.le_refl _⟩
    · rintro (_|⟨j,v⟩) ans
      · exact False.elim (ans ⟨2*a.p,by omega,orig⟩)
      change replyAt _ _ _ _ j ∧ x j = v at ans
      have := (geom j).mp ans.1.2.1
      have e := ans.2
      rw [show j=2*a.p by omega] at e
      subst v
      exact ⟨Or.inr (by omega),done⟩

-- Remove only the lower-at-zero alternative. Each positive tag remains
-- indispensable even when the question is simply "does the peak exceed L?"
theorem height_lower {a : Tree} {qs : List Slots} {v : Int} (pos : 0<L)
    (exec : Run L (2*m) (Grid.base L) a qs v)
    (correct : ∀ x, Phys (step L) L x → ∀ hist w,
      Run L (2*m) x a hist w → (w=0 ↔ ∀ i, i<2*m → x i-(i:Int) ≤ (L:Int))) :
    m ≤ qs.length := by
  obtain ⟨tags,len,keep⟩ := transcript exec
  have sub : ∀ k ∈ List.range (m+1), k ∈ 0::tags := by
    intro k hk
    by_cases z : k=0
    · simp [z]
    have le := List.mem_range.mp hk
    obtain ⟨bx,alt⟩ := realize pos (step L) (rampCost pos) k
    have zero := (correct _ bx qs v exec).mpr (by intro t _;unfold Grid.base;omega)
    apply List.mem_cons_of_mem
    apply Classical.byContradiction
    intro missing
    have b := (correct _ alt qs v (keep k missing)).mp zero (2*k-1) (by omega)
    rw [other,if_neg (by omega),if_pos (by omega)] at b
    unfold Grid.base at b
    omega
  have g := card List.nodup_range sub
  simp only [List.length_range,List.length_cons] at g
  omega

-- Same physical schedule, in half units. Even the peak alone needs n.
theorem half_lower {a : Tree} {qs : List Slots} (pos : 0<L)
    (flat : Run L n (score L (step L) zero) a qs L)
    (sound : ∀ i, i<n → ∀ hist v, Run L n (score L (step L) (potential L i)) a hist v →
        score L (step L) (potential L i) i - 2*cost L (step L) i ≤ v) :
    n ≤ qs.length := by
  have cover := necessary (d:=step L) pos (fun t => Int.natCast_nonneg (t/L)) flat sound
  have sub : ∀ i ∈ List.range n, i ∈ qs.map (lastTag L n) := by
    intro i hi
    obtain ⟨q,inQ,ok⟩ := cover i (List.mem_range.mp hi)
    refine List.mem_map.mpr ⟨q,inQ,tag ⟨ok.1,ok.2.1,?_⟩⟩
    intro t lt live
    have b := ok.2.2 t lt live
    rw [rampCost pos,rampCost pos] at b
    omega
  simpa using card List.nodup_range sub

-- Project the two-field result into any integer observation. This is the
-- same tree type used by the lower bound. Reachability rules out empty runs.
def observe (code : Nat → Int → Int) : Program → Tree
  | .stop i h => .done (code i h)
  | .ask q f => .ask q (fun y => observe code (f y))

theorem bridge (P : Program) (post : Nat → Nat → Int → Prop)
    (ok : Checks L n x P post) (code : Nat → Int → Int) :
    (∃ qs v, Run L n x (observe code P) qs v) ∧
    ∀ qs v, Run L n x (observe code P) qs v →
      (∀ q ∈ qs, Capacity.Legal 1 q) ∧ ∃ j h, post qs.length j h ∧ v=code j h := by
  induction P generalizing post with
  | stop j h =>
    rw [observe]
    refine ⟨⟨[],_,.done _⟩,?_⟩
    intro qs v r
    cases r
    exact ⟨by simp, j,h,ok,rfl⟩
  | ask q f ih =>
    rw [observe]
    rw [Checks] at ok
    obtain ⟨leg,⟨ans,validAns⟩,all⟩ := ok
    obtain ⟨qs,v,r⟩ := (ih ans _ (all ans validAns)).1
    refine ⟨⟨q::qs,v,.ask validAns r⟩,?_⟩
    intro hist out run
    cases run with
    | @ask _ y _ tail _ a b =>
      obtain ⟨legalTail,j,h,endOk,val⟩ := (ih y _ (all y a)).2 _ _ b
      refine ⟨?_,j,h,endOk,val⟩
      intro u mem
      rcases List.mem_cons.mp mem with e|e
      · rw [e];exact leg
      · exact legalTail u e

-- On arbitrary replies (even malformed ones), the remaining batch may
-- terminate early on none. All nonempty replies force the SAME prefix.
def Prefix : List Slots → Program → Prop
  | [], _ => True
  | _::_, .stop _ _ => False
  | q::tail, .ask r f => q=r ∧ ∀ j v, Prefix tail (f (some (j,v)))

def batch (L : Nat) : Nat → List Slots
  | 0 => [span L 0 1]
  | k+1 => batch L k ++ [span L (2*(k+1)) (2*(k+1)+1)]

theorem batch_length (L k : Nat) : (batch L k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [batch,ih]

theorem scan_prefix (L k : Nat) (next : Pick → Program) (tail : List Slots)
    (rest : ∀ a, Prefix tail (next a)) :
    Prefix (batch L k ++ tail) (scan L k next) := by
  induction k generalizing next tail with
  | zero =>
    simp only [batch,List.cons_append,List.nil_append,scan,readPair,Prefix]
    exact ⟨trivial,fun _ _ => rest _⟩
  | succ k ih =>
    rw [batch,List.append_assoc,scan]
    apply ih
    intro a
    simp only [List.cons_append,List.nil_append,readPair,Prefix]
    refine ⟨trivial,?_⟩
    intro j v
    split <;> exact rest _

theorem fixed_batch (L k : Nat) (next : Pick → Program) :
    Prefix (batch L k) (scan L k next) ∧ (batch L k).length=k+1 := by
  exact ⟨by simpa using scan_prefix L k next [] (by intro a;trivial),batch_length L k⟩

#print axioms fixed_batch
#print axioms bridge
#print axioms half_lower
#print axioms scan_ok
#print axioms exact
#print axioms height_only
#print axioms height_lower
end Protocol
