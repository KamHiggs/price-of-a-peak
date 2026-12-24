import Adaptive
/- Unit-grid boundary. Any L, 2m windows, window reduction i at i.
   One contiguous query for each adjacent pair, and a singleton to
   disambiguate the winning pair. Arbitrary masks allowed for the lower bound. -/
namespace Grid
open Adaptive Cover Sharp

def base (H : Int) (t : Nat) : Int := (t:Int)+H
def other (H : Int) (k t : Nat) : Int :=
  if k=0 ∧ t=0 then H-1 else if t+1=2*k then base H t+1 else base H t

def same (H : Int) (m : Nat) (x : Data) : Prop :=
  x 0 = H ∧ ∀ t, t < 2*m → x t - (t:Int) ≤ H

def trace (d p : Data) (i : Nat) := d i + 1 + inc p i

theorem sumTrace (d p : Data) (i L : Nat) :
    total (trace d p) i L = cost L d i + (L:Int) + (p (i+L)-p i) := by
  unfold cost
  induction L with
  | zero => simp [total]
  | succ w ih =>
    rw [total, ih, total]
    unfold trace inc
    simp only [Nat.add_assoc]
    omega

def Phys (d : Data) (L : Nat) (s : Data) :=
  ∃ x : Data, (∀ t, d t ≤ x t) ∧ ∀ t, total x t L = s t

theorem realize {L : Nat} (pos : 0<L) (d : Data)
    (ramp : ∀ i, cost L d i = (i:Int)) (k : Nat) :
    Phys d L (base L) ∧ Phys d L (other L k) := by
  constructor
  · refine ⟨trace d zero,by intro t; simp [trace,inc,zero];omega,?_⟩
    intro i
    rw [sumTrace,ramp]
    simp [zero,base]
  by_cases z : k=0
  · subst k
    refine ⟨trace d (fun t => -potential L 0 t),?_,?_⟩
    · intro t
      unfold trace inc potential
      dsimp only
      split <;> (try split) <;> omega
    intro i
    rw [sumTrace,ramp]
    have e := isolated L 0 i pos
    unfold other base
    split <;> (try split) <;> (try split at e) <;> (try split) <;> omega
  · refine ⟨trace d (potential L (2*k-1)),?_,?_⟩
    · intro t
      unfold trace inc potential
      split <;> (try split) <;> omega
    intro i
    rw [sumTrace,ramp,isolated _ _ _ pos]
    unfold other base
    split <;> (try split) <;> (try split) <;> omega


variable {L : Nat}
theorem differs {m k : Nat} (positive : 0<m) (le : k≤m) :
    same L m (base L) ∧ ¬same L m (other L k) := by
  refine ⟨⟨by simp [base],by intro t _; unfold base; omega⟩,?_⟩
  intro h
  by_cases z : k=0
  · have := h.1
    simp [other,z] at this <;> omega
  have r := h.2 (2*k-1) (by omega)
  rw [other,if_neg (by omega),if_pos (by omega)] at r
  unfold base at r
  omega

variable {m k j : Nat} {q : Slots}
theorem unchanged (r : replyAt L (2*m) (base L) q j) (miss : (j+1)/2 ≠ k) :
    replyAt L (2*m) (other L k) q j ∧ other L k j = base L j := by
  have eq : other L k j = base L j := by
    rw [other,if_neg (by omega),if_neg (by omega)]
  refine ⟨⟨r.1,r.2.1,?_⟩,eq⟩
  intro t h live
  have g := r.2.2 t h live
  rw [eq]
  unfold base at g
  unfold other base
  split <;> (try split) <;> omega

theorem transcript {a : Tree} {qs : List Slots} {v : Int}
    (exec : Run L (2*m) (base L) a qs v) :
    ∃ tags : List Nat, tags.length = qs.length ∧
      ∀ k, k ∉ tags → Run L (2*m) (other L k) a qs v := by
  induction exec with
  | done => exact ⟨[],rfl,fun _ _ => .done _⟩
  | @ask q y f tail res h _ ih =>
    obtain ⟨tags,len,keep⟩ := ih
    cases y with
    | none =>
      refine ⟨0::tags,by simp [len],fun k miss => .ask (y:=none) h ?_⟩
      exact keep k (fun hk => miss (List.mem_cons_of_mem _ hk))
    | some p =>
      obtain ⟨j,w⟩ := p
      change replyAt L (2*m) (base L) q j ∧ base L j = w at h
      refine ⟨(j+1)/2::tags,by simp [len],?_⟩
      intro k miss
      simp only [List.mem_cons,not_or] at miss
      obtain ⟨ok,eq⟩ := unchanged h.1 (Ne.symm miss.1)
      exact Run.ask (y:=some (j,w)) ⟨ok,eq.trans h.2⟩ (keep k miss.2)

-- Even just detecting whether the answer equals (L,0) needs m+1 reports.
theorem lower {a : Tree} {qs : List Slots} {v : Int} (positive : 0<m)
    (pos : 0<L) (d : Data) (ramp : ∀ i, cost L d i = (i:Int))
    (exec : Run L (2*m) (base L) a qs v)
    (correct : ∀ x, Phys d L x → ∀ hist w,
      Run L (2*m) x a hist w → (w=0 ↔ same L m x)) :
    m+1 ≤ qs.length := by
  obtain ⟨tags,len,keep⟩ := transcript exec
  have sub : ∀ k ∈ List.range (m+1), k ∈ tags := by
    intro k hk
    obtain ⟨yes,no⟩ := differs (L:=L) positive (k:=k) (by have := List.mem_range.mp hk;omega)
    obtain ⟨bx,alt⟩ := realize pos d ramp k
    have zero := (correct _ bx qs v exec).mpr yes
    apply Classical.byContradiction
    intro missing
    exact no ((correct _ alt qs v (keep k missing)).mp zero)
  have g := card List.nodup_range sub
  simpa [len] using g

-- A pair's adjusted peak value can be read directly from the raw reply.
def pairPeak (x : Data) (p : Nat) : Int :=
  max (x (2*p) - (2*p:Int)) (x (2*p+1) - (2*p+1:Int))

theorem fromReport (x : Data) (p : Nat) (M j : Int)
    (reply : (x (2*p+1) ≤ x (2*p) ∧ M=x (2*p) ∧ j=2*p) ∨
      (x (2*p) < x (2*p+1) ∧ M=x (2*p+1) ∧ j=2*p+1)) :
    pairPeak x p = M-j := by
  unfold pairPeak
  omega

def recover (p : Nat) (height first : Int) : Nat :=
  if first - 2*(p:Int) = height then 2*p else 2*p+1

theorem upper (x : Data) (p : Nat) (inside : p<m)
    (best : ∀ r, r<m → pairPeak x r ≤ pairPeak x p)
    (early : ∀ r, r<p → pairPeak x r < pairPeak x p) :
    let j := recover p (pairPeak x p) (x (2*p))
    j<2*m ∧ x j - (j:Int) = pairPeak x p ∧
      ∀ i, i<2*m → x i - (i:Int) ≤ pairPeak x p ∧
        (x i - (i:Int) = pairPeak x p → j ≤ i) := by
  have fact : ∀ i, i<2*m → x i - (i:Int) ≤ pairPeak x p ∧
        (x i - (i:Int) = pairPeak x p → 2*p ≤ i) := by
    intro i hi
    have g := best (i/2) (by omega)
    have e : i/2 < p → pairPeak x (i/2) < pairPeak x p := early _
    have h : x i - (i:Int) ≤ pairPeak x (i/2) := by
      unfold pairPeak
      rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with a|a <;>
        have u := congrArg x a <;> omega
    omega
  dsimp only [recover]
  split
  · exact ⟨by omega,by omega,fact⟩
  rename_i ne
  refine ⟨by omega,?_,?_⟩
  · unfold pairPeak at *
    omega
  intro i hi
  have w := fact i hi
  refine ⟨w.1,?_⟩
  intro e
  have g := w.2 e
  by_cases a : i=2*p
  · subst i;omega
  omega

-- A concrete family of reductions, for every window length L.
def step (L t : Nat) : Int := (t / L : Nat)

theorem roll (d : Data) (i L : Nat) :
    total d (i+1) L + d i = total d i L + d (i+L) := by
  induction L with
  | zero => simp [total]
  | succ w ih =>
    simp only [total]
    have e : i+1+w = i+(w+1) := by omega
    rw [e]
    omega

theorem rampCost {L : Nat} (pos : 0<L) (i : Nat) : cost L (step L) i = (i:Int) := by
  unfold cost
  induction i with
  | zero =>
    suffices h : ∀ w, w≤L → total (step L) 0 w = 0 from h L (Nat.le_refl _)
    intro w
    induction w with
    | zero => simp [total]
    | succ t ih =>
      intro h
      rw [total,ih (by omega)]
      simp [step,Nat.div_eq_of_lt (show t<L by omega)]
  | succ t ih =>
    have h := roll (step L) t L
    rw [ih] at h
    have e : step L (t+L) = step L t + 1 := by
      simp [step,Nat.add_div_right t pos]
    rw [e] at h
    omega

theorem interval {L : Nat} (pos : 0<L) (a b t : Nat) :
    alive L (fun s => a ≤ s ∧ s < b+L) t ↔ a≤t ∧ t≤b := by
  constructor
  · intro h
    have left := h t (by omega) (by omega)
    have right := h (t+L-1) (by omega) (by omega)
    omega
  · intro ht i hi endi
    omega

#print axioms interval
#print axioms rampCost
#print axioms realize
#print axioms differs
#print axioms lower
#print axioms fromReport
#print axioms upper
-- Fixed batches on the SAME integer grid. A step in adjusted energy
-- starting at i versus i+1 changes the goal but only one raw sum.
def stair (L i t : Nat) : Int := (((t-i)/L : Nat) : Int)
def history (L i t : Nat) : Int := base L t + if i≤t then 1 else 0

theorem physicalStep {L : Nat} (pos : 0<L) (d : Data)
    (ramp : ∀ i, cost L d i = (i:Int)) (i : Nat) :
    Phys d L (history L i) := by
  refine ⟨trace d (stair L i),?_,?_⟩
  · intro t
    have mono := Nat.div_le_div_right (c:=L) (show t-i≤t+1-i by omega)
    unfold trace inc stair
    omega
  intro t
  rw [sumTrace,ramp]
  unfold history base stair
  split
  · rename_i h
    rw [show t+L-i=t-i+L by omega,Nat.add_div_right (t-i) pos]
    omega
  · rw [Nat.div_eq_of_lt (show t+L-i<L by omega),Nat.div_eq_of_lt (show t-i<L by omega)]
    omega

def Last (L n : Nat) (q : Slots) (i : Nat) : Prop :=
  i<n ∧ alive L q i ∧ ∀ t, t<n → alive L q t → t≤i

noncomputable def lastTag (L n : Nat) (q : Slots) : Nat := by
  classical
  exact if e : ∃ i, Last L n q i then Classical.choose e else n

theorem tag {n i : Nat} (w : Last L n q i) : lastTag L n q = i := by
  have e : ∃ r, Last L n q r := ⟨i,w⟩
  unfold lastTag
  rw [dif_pos e]
  have u := Classical.choose_spec e
  exact Nat.le_antisymm (w.2.2 _ u.1 u.2.1) (u.2.2 i w.1 w.2.1)

theorem strictRise {a b i : Nat} (lt : a<b) :
    history L i a < history L i b := by
  unfold history base
  split <;> split <;> omega

theorem unchangedStep {n i : Nat} (miss : lastTag L n q ≠ i)
    (y : Output) (rep : valid L n (history L i) q y) :
    valid L n (history L (i+1)) q y := by
  cases y with
  | none => exact rep
  | some p =>
    obtain ⟨u,v⟩ := p
    change replyAt L n (history L i) q u ∧ history L i u=v at rep
    have last : Last L n q u := by
      refine ⟨rep.1.1,rep.1.2.1,?_⟩
      intro t ht aliveT
      have g := rep.1.2.2 t ht aliveT
      apply Classical.byContradiction;intro h
      have := strictRise (L:=L) (i:=i) (show u<t by omega)
      omega
    have ne : u≠i := by rw [←tag last];exact miss
    refine ⟨⟨last.1,last.2.1,?_⟩,?_⟩
    · intro t ht live
      have g := last.2.2 t ht live
      rcases (show t=u ∨ t<u by omega) with h|h
      · subst t; exact Or.inr ⟨rfl,Nat.le_refl _⟩
      exact Or.inl (strictRise h)
    · rw [←rep.2]
      unfold history
      split <;> split <;> omega

-- A correct decoder must preserve the predicate "the adjusted maximum
-- is L+1, first attained at i" when its transcript is unchanged.
def firstAt (L n : Nat) (x : Data) (i : Nat) : Prop :=
  i<n ∧ x i - (i:Int) = (L:Int)+1 ∧
    ∀ j, j<n → x j - (j:Int) < (L:Int)+1 ∨
      (x j - (j:Int) = (L:Int)+1 ∧ i≤j)

theorem fixedLower {n : Nat} (pos : 0<L) (d : Data)
    (ramp : ∀ i, cost L d i = (i:Int)) (qs : List Slots)
    (exactness : ∀ x y, Phys d L x → Phys d L y →
       (∀ probe ∈ qs, ∀ a, valid L n x probe a → valid L n y probe a) →
       ∀ i, firstAt L n x i → firstAt L n y i) : n ≤ qs.length := by
  have sub : ∀ i ∈ List.range n, i ∈ qs.map (lastTag L n) := by
    intro i hi
    apply Classical.byContradiction
    intro miss
    have before : firstAt L n (history L i) i := by
      refine ⟨List.mem_range.mp hi,?_,?_⟩
      · unfold history base;rw [if_pos (Nat.le_refl _)];omega
      intro j _
      unfold history base
      split <;> omega
    have after := exactness _ _ (physicalStep pos d ramp i) (physicalStep pos d ramp (i+1))
      (fun probe mem => unchangedStep (fun eq => miss (List.mem_map.mpr ⟨probe,mem,eq⟩)))
      i before
    have bad := after.2.1
    unfold history base at bad
    split at bad <;> omega
  simpa using card List.nodup_range sub

#print axioms fixedLower
#print axioms physicalStep
end Grid
