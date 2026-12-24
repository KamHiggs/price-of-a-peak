import Known
/- A report is the union of at most B raw-slot ranges and has a single
   answer. Ranges may touch or overlap. Legality allows empty ranges. -/
namespace Capacity
open Cover Depth Sharp Adaptive

def Legal (B : Nat) (q : Slots) :=
  ∃ runs : List Block, runs.length ≤ B ∧
    ∀ t, q t ↔ ∃ r ∈ runs, r.a ≤ t ∧ t ≤ r.b

variable {L B n p k : Nat} {c d : Data} {q : Slots}
def charge (B : Nat) (z : Layer L n c) :=
  max (width z) ((z.bs.length + B - 1) / B)
def budget (B : Nat) (zs : List (Layer L n c)) :=
  (zs.map (charge B)).sum

theorem quota (z : Layer L n c) (bp : 0<B) :
    z.bs.length ≤ charge B z * B := by
  have e := (Nat.div_lt_iff_lt_mul bp (x:=z.bs.length+B-1) (y:=charge B z+1)).mp
  have a : (z.bs.length+B-1)/B < charge B z+1 := by unfold charge;omega
  specialize e a
  rw [Nat.add_mul,Nat.one_mul] at e
  omega

def atPos (bs : List Block) (i : Nat) := if h : i<bs.length then bs[i] else ⟨0,0⟩
theorem entry {bs : List Block} {i : Nat} (hi : i<bs.length) :
    atPos bs i ∈ bs := by simp [atPos,hi]
theorem ordered (z : Layer L n c) {i j : Nat} (ij : i<j) (hj : j<z.bs.length) :
    Ordered (atPos z.bs i) (atPos z.bs j) := by
  have hi : i<z.bs.length := by omega
  simpa [atPos,hi,hj] using (List.pairwise_iff_getElem.mp z.ord i j hi hj ij).1

-- Proper intervals. If positions i..j meet at the start of j, all
-- j-i+1 blocks count towards the depth.
theorem apart (z : Layer L n c) {i j : Nat} (ij : i<j) (hj : j<z.bs.length)
    (far : i+width z ≤ j) : (atPos z.bs i).b+L < (atPos z.bs j).a := by
  apply Classical.byContradiction
  intro no
  let xs := List.range' i (j+1-i)
  let x := (atPos z.bs j).a
  let f := fun k => (atPos z.bs k).a
  have bounds : ∀ k ∈ xs, i≤k ∧ k≤j := by
    intro k mem
    obtain ⟨u,hu,eq⟩ := List.mem_range'.mp mem
    omega
  have unique : (xs.map f).Nodup := by
    change (xs.map f).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    have nd : xs.Nodup := List.nodup_range'
    apply List.Pairwise.imp_of_mem _ nd
    intro u v hu hv ne
    have a := bounds u hu
    have b := bounds v hv
    unfold f
    rcases Nat.lt_or_gt_of_ne ne with e|e
    · have g := ordered z e (by omega);unfold Ordered at g;omega
    · have g := ordered z e (by omega);unfold Ordered at g;omega
  have cnt : (xs.map f).length ≤ ((depthRows z.bs L x).map Block.a).length := by
    apply Sharp.card unique
    intro l hl
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    have b := bounds u hu
    refine List.mem_map.mpr ⟨atPos z.bs u,inDepth.mpr ⟨entry (by omega),?_,?_⟩,rfl⟩
    · unfold x
      by_cases e : u=j
      · subst u;omega
      · have g := ordered z (i:=u) (j:=j) (by omega) hj
        unfold Ordered at g;omega
    · unfold x
      by_cases e : u=i
      · subst u;omega
      · have g := ordered z (i:=i) (j:=u) (by omega) (by omega)
        unfold Ordered at g;omega
  simp only [List.length_map,xs,List.length_range'] at cnt
  have h : (depthRows z.bs L x).length ≤ width z := z.bound x
  omega

def batch (bs : List Block) (B m r : Nat) : List Block :=
  (((List.range B).map (fun u => r+u*m)).filter (fun i => decide (i<bs.length))).map (atPos bs)
theorem member {bs : List Block} {m r : Nat} {b : Block} :
    b ∈ batch bs B m r ↔ ∃ u, u<B ∧ r+u*m<bs.length ∧ atPos bs (r+u*m)=b := by
  simp [batch]

  constructor
  · rintro ⟨_,⟨⟨u,hu,rfl⟩,w⟩,e⟩
    exact ⟨u,hu,w,e⟩
  · rintro ⟨u,hu,w,e⟩
    exact ⟨_,⟨⟨u,hu,rfl⟩,w⟩,e⟩

def ask (L : Nat) (bs : List Block) := unionQ L (· ∈ bs)
theorem allowed (pos : 0<L) (bs : List Block) (cap : bs.length ≤ B) :
    Legal B (ask L bs) := by
  refine ⟨bs.map (fun t => ⟨t.a,t.b+L-1⟩),by simpa,?_⟩
  intro t
  change (∃ b ∈ bs, b.a≤t ∧ t<b.b+L) ↔ _
  constructor
  · rintro ⟨b,mem,o,k⟩
    exact ⟨⟨b.a,b.b+L-1⟩,List.mem_map.mpr ⟨b,mem,rfl⟩,o,by dsimp;omega⟩
  · rintro ⟨b,mem,o,k⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    exact ⟨u,hu,o,by dsimp at k;omega⟩

theorem upper (z : Layer L n c) (bp : 0<B) (pos : 0<L) :
    ∃ qs : List Slots, qs.length = charge B z ∧ (∀ q ∈ qs, Legal B q) ∧
      ∀ i, i<n → c i=z.v → ∃ q ∈ qs, covers L n c q i := by
  let m := charge B z
  let grp := batch z.bs B m
  let probe := fun r => ask L (grp r)
  refine ⟨(List.range m).map probe,by simp [m],?_,?_⟩
  · intro q hq
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hq
    apply allowed pos
    simp only [grp,batch,List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (by simp)
  intro i hi e
  obtain ⟨a,ma,lo,high⟩ := z.spans i hi e
  obtain ⟨idx,hidx,ei⟩ := List.mem_iff_getElem.mp ma
  have bound : z.bs.length ≤ B*m := by rw [Nat.mul_comm];exact quota z bp
  have pm : 0<m := Nat.pos_of_ne_zero (by intro eq;rw [eq,Nat.mul_zero] at bound;omega)
  let r := idx%m
  have yes : a ∈ grp r := by
    have u := (Nat.div_lt_iff_lt_mul pm (x:=idx) (y:=B)).mpr (by omega)
    have eq : r+idx/m*m=idx := by rw [Nat.mul_comm];exact Nat.mod_add_div _ _
    refine member.mpr ⟨idx/m,u,by omega,?_⟩
    rw [eq];simpa [atPos,hidx]
  refine ⟨probe r,List.mem_map.mpr ⟨r,List.mem_range.mpr (Nat.mod_lt idx pm),rfl⟩,?_⟩
  apply blockCover (family:=fun b => b∈grp r) pos _ _ yes hi lo high
  · intro u v hu hv
    obtain ⟨w,_,hw,rfl⟩ := member.mp hu
    obtain ⟨y,_,hy,rfl⟩ := member.mp hv
    have wm : width z ≤ m := Nat.le_max_left _ _
    rcases Nat.lt_trichotomy w y with lt|eq|gt
    · have k := Nat.mul_le_mul_right m lt
      change (w+1)*m ≤ y*m at k
      rw [Nat.add_mul,Nat.one_mul] at k
      exact Or.inr (Or.inl (apart z (by omega) hy (by omega)))
    · subst w; exact Or.inl rfl
    · have k := Nat.mul_le_mul_right m gt
      change (y+1)*m ≤ w*m at k
      rw [Nat.add_mul,Nat.one_mul] at k
      exact Or.inr (Or.inr (apart z (by omega) hw (by omega)))
  · intro v hv j _ ll rr
    obtain ⟨_,_,w,rfl⟩ := member.mp hv
    rw [e]
    exact (z.ok _ (entry w)).2.2.2.2 j ll rr


-- An incompatibility counts at most one selected block per raw run.
def ticket (q : Slots) (r b : Block) := r.a ≤ b.a ∧ b.a ≤ r.b ∧
    ∀ t, r.a≤t → t≤r.b → q t

theorem noShared (z : Layer L n c) {a b r : Block} (ma : a ∈ z.bs)
    (ab : splitBy c z.v a b) (ca : covers L n c q a.a)
    (cb : covers L n c q b.a) (u : ticket q r a) (w : ticket q r b) : False := by
  obtain ⟨o,t,lt,gt,k⟩ := ab
  unfold Ordered at o
  have aliveT : alive L q t := by
    intro x l h
    by_cases p : x<b.a
    · exact u.2.2 x (by have := u.1;omega) (by have := w.2.1;omega)
    · exact cb.2.1 x (by omega) (by omega)
  have g := ca.2.2 t (by have := cb.1;omega) aliveT
  rw [(z.ok a ma).2.2.1] at g
  omega

theorem injection {α β : Type} {xs : List α} (rel : α → β → Prop)
    (sep : xs.Pairwise (fun x y => ∀ r, rel x r → rel y r → False))
    (rs : List β) (h : ∀ x ∈ xs, ∃ r ∈ rs, rel x r) : xs.length ≤ rs.length := by
  classical
  induction xs generalizing rs with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at sep
    obtain ⟨r,mem,hx⟩ := h x (by simp)
    have s := ih sep.2 (rs.erase r) (by
      intro y my
      obtain ⟨b,mb,byr⟩ := h y (by simp [my])
      have ne : b≠r := by intro e;subst b;exact sep.1 y my r hx byr
      exact ⟨b,(List.mem_erase_of_ne ne).mpr mb,byr⟩)
    rw [List.length_erase_of_mem mem] at s
    have p : 0<rs.length := by cases rs <;> simp_all
    simp;omega

theorem blockCount (z : Layer L n c) (pos : 0<L) (qs : List Slots)
    (leg : ∀ q ∈ qs, Legal B q)
    (cv : ∀ i, i<n → c i=z.v → ∃ q ∈ qs, covers L n c q i) :
    z.bs.length ≤ qs.length * B := by
  classical
  let runlist := fun q => if h : Legal B q then Classical.choose h else []
  let rs := fun q => (runlist q).map (fun r => (q,r))
  let rel := fun b (p : Slots × Block) => covers L n c p.1 b.a ∧ ticket p.1 p.2 b
  have sep : z.bs.Pairwise (fun a b => ∀ p, rel a p → rel b p → False) := by
    apply List.Pairwise.imp_of_mem _ z.ord
    intro a b ma _ ab p u w
    exact noShared z ma ab u.1 w.1 u.2 w.2
  have bound : ∀ bs : List Slots, (bs.flatMap rs).length ≤ bs.length * B := by
    intro bs
    induction bs with
    | nil => simp
    | cons q bs ih =>
      have small : (runlist q).length ≤ B := by
        unfold runlist
        split
        · rename_i h; exact (Classical.choose_spec h).1
        · simp
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      have e : (rs q).length = (runlist q).length := by simp [rs]
      omega
  apply Nat.le_trans _ (bound qs)
  apply injection rel sep
  intro b mb
  obtain ⟨lo,endb,e,_⟩ := z.ok b mb
  obtain ⟨q,mq,hq⟩ := cv b.a (by omega) e
  have h := leg q mq
  have f : ∀ t, q t ↔ ∃ r ∈ runlist q, r.a≤t ∧ t≤r.b := by
    simp only [runlist,dif_pos h];exact (Classical.choose_spec h).2
  obtain ⟨r,mr,o⟩ := (f b.a).mp (hq.2.1 b.a (by omega) (by omega))
  exact ⟨(q,r),List.mem_flatMap.mpr ⟨q,mq,List.mem_map.mpr ⟨r,mr,rfl⟩⟩,
    hq,o.1,o.2,fun t a d => (f t).mpr ⟨r,mr,a,d⟩⟩


theorem lowerLevel (z : Layer L n c) (pos : 0<L) (bp : 0<B)
    (qs : List Slots) (leg : ∀ q ∈ qs, Legal B q)
    (cv : ∀ i, i<n → c i=z.v → ∃ q ∈ qs, covers L n c q i) :
    charge B z ≤ qs.length := by
  have a := blockCount z pos qs leg cv
  have d := obstruction (L:=L) z.ok z.ord z.x
  have h := calls _ qs d.1 (fun i m => cv i (d.2 i m).1 (d.2 i m).2)
  rw [List.length_map] at h
  apply Nat.max_le.mpr
  refine ⟨h,?_⟩
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul bp,Nat.succ_mul]
  omega

theorem lower (zs : List (Layer L n c)) (uniq : (prices zs).Nodup)
    (pos : 0<L) (bp : 0<B) (qs : List Slots) (leg : ∀ q ∈ qs, Legal B q)
    (cv : ∀ i, i<n → c i ∈ prices zs → ∃ q ∈ qs, covers L n c q i) :
    budget B zs ≤ qs.length := by
  classical
  induction zs generalizing qs with
  | nil => simp [budget]
  | cons z tail ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp uniq
    let hit := fun q => decide (∃ i, covers L n c q i ∧ c i=z.v)
    have n1 := lowerLevel z pos bp (qs.filter hit)
      (fun q h => leg q (List.mem_filter.mp h).1) (by
        intro i ii e
        obtain ⟨q,m,h⟩ := cv i ii (by simp [prices,e])
        exact ⟨q,List.mem_filter.mpr ⟨m,decide_eq_true ⟨i,h,e⟩⟩,h⟩)
    have n2 := ih nd (qs.filter (fun q => !hit q))
      (fun q h => leg q (List.mem_filter.mp h).1) (by
        intro i ii mem
        obtain ⟨q,m,h⟩ := cv i ii (List.mem_cons_of_mem _ mem)
        have no : ¬∃ j, covers L n c q j ∧ c j=z.v := by
          rintro ⟨j,hj,eq⟩
          have a := h.2.2 j hj.1 hj.2.1
          have b := hj.2.2 i h.1 h.2.1
          have bad : c i=z.v := by omega
          exact out (bad ▸ mem)
        exact ⟨q,List.mem_filter.mpr ⟨m,by simp [hit,no]⟩,h⟩)
    have count : ∀ t : List Slots, (t.filter hit).length +
        (t.filter (fun q => !hit q)).length=t.length := by
      intro t
      induction t with
      | nil => rfl
      | cons q t h =>
        cases e : hit q <;> simp [e] <;> omega
    exact Nat.le_trans (Nat.add_le_add n1 n2) (Nat.le_of_eq (count qs))

theorem build (zs : List (Layer L n c)) (pos : 0<L) (bp : 0<B) :
    ∃ qs : List Slots, qs.length = budget B zs ∧ (∀ q ∈ qs, Legal B q) ∧
      ∀ i, i<n → c i ∈ prices zs → ∃ q ∈ qs, covers L n c q i := by
  induction zs with
  | nil => exact ⟨[],rfl,by simp,by simp [prices]⟩
  | cons z tail ih =>
    obtain ⟨a,ha,la,ca⟩ := upper z bp pos
    obtain ⟨b,hb,lb,cb⟩ := ih
    refine ⟨a++b,by rw [List.length_append,ha,hb];rfl,?_,?_⟩
    · intro q hq
      exact (List.mem_append.mp hq).elim (la q) (lb q)
    intro i hi m
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨q,h,e⟩ := ca i hi eq
      exact ⟨q,List.mem_append_left _ h,e⟩
    · obtain ⟨q,h,e⟩ := cb i hi m
      exact ⟨q,List.mem_append_right _ h,e⟩


-- Lower assumptions here apply just to the flat and lifted inputs.
-- Every exact strategy obeys them, even if it returns the value only.
theorem optimal (pos : 0<L) (bp : 0<B) (nonneg : ∀ t, 0≤d t)
    (zs : List (Layer L n (cost L d))) (uniq : (prices zs).Nodup)
    (all : ∀ i, i<n → cost L d i ∈ prices zs)
    {a : Tree} {qs : List Slots} (flat : Run L n (score L d zero) a qs L)
    (leg : ∀ q ∈ qs, Legal B q)
    (sound : ∀ i, i<n → ∀ hist v, Run L n (score L d (potential L i)) a hist v →
        score L d (potential L i) i - 2*cost L d i ≤ v) :
    budget B zs ≤ qs.length ∧
    (∃ fixed : List Slots, fixed.length = budget B zs ∧ (∀ q ∈ fixed, Legal B q) ∧
      ∀ i, i<n → ∃ q ∈ fixed, covers L n (cost L d) q i) := by
  obtain ⟨f,h,l,g⟩ := build zs pos bp
  exact ⟨lower zs uniq pos bp qs leg (fun i hi _ => necessary pos nonneg flat sound i hi),
    f,h,l,fun i hi => g i hi (all i hi)⟩

open Known
theorem optimalAfter {j : Nat} (pos : 0<L) (bp : 0<B) (jj : j<n)
    (algo : Int → Tree) (sol : solves L n j d algo)
    (legal : ∀ x, Eligible L n d x → replyAt L n (sums L x) full j →
      ∀ qs v, Run L n (sums L x) (algo (sums L x j)) qs v → ∀ q ∈ qs, Legal B q)
    (zs : List (Layer L n (cost L d))) (uniq : (prices zs).Nodup)
    (lowers : ∀ v ∈ prices zs, v < cost L d j)
    (all : ∀ i, i<n → cost L d i < cost L d j → cost L d i ∈ prices zs) :
    (∃ fixed : List Slots, fixed.length = budget B zs ∧ (∀ q ∈ fixed, Legal B q) ∧
      ∀ i, i<n → cost L d i < cost L d j → ∃ q ∈ fixed, covers L n (cost L d) q i) ∧
    (∃ x qs v, Eligible L n d x ∧ replyAt L n (sums L x) full j ∧
      Run L n (sums L x) (algo (sums L x j)) qs v ∧ budget B zs ≤ qs.length) := by
  obtain ⟨qs0,hq,lq,cv⟩ := build zs pos bp
  refine ⟨⟨qs0,hq,lq,fun t ht lt => cv t ht (all t ht lt)⟩,?_⟩
  obtain ⟨b,x,hx,h,lifts⟩ := realize pos (shape (cost L d) j) d n
  have r : replyAt L n (sums L x) full j := by
    refine ⟨jj,fun _ _ _ => trivial,?_⟩
    intro t ht _
    rw [h t ht,h j jj]
    unfold shape
    by_cases e : t=j
    · subst t;exact Or.inr ⟨rfl,Nat.le_refl _⟩
    · left;rw [if_neg e,if_pos rfl];omega
  obtain ⟨qs,v,run⟩ := (sol x hx r).1
  refine ⟨x,qs,v,hx,r,run,?_⟩
  obtain ⟨t,ht,eq⟩ := ((sol x hx r).2 qs v run).2
  rw [h t ht] at eq
  have ceil : v ≤ b+1 := by unfold shape at eq;split at eq <;> omega
  apply lower zs uniq pos bp qs (legal x hx r qs v run)
  intro i ii mem
  apply Classical.byContradiction; intro no
  have low := lowers _ mem
  obtain ⟨y,hy,lift⟩ := lifts i
  have miss : ¬covers L n (cost L d) full i := by
    intro bad; have := bad.2.2 j jj r.2.1;omega
  obtain ⟨r',val'⟩ := same h ii low miss r
  have yid : sums L y = shift (sums L x) i := funext lift
  have ry : replyAt L n (sums L y) full j := yid.symm ▸ r'
  have sameId : sums L y j = sums L x j := (lift j).trans val'
  have replay : Run L n (sums L y) (algo (sums L y j)) qs v := by
    rw [sameId]
    exact replayShift lift h ii low run (fun q hq' e => no ⟨q,hq',e⟩)
  have o := ((sol y hy ry).2 qs v replay).1 i ii
  rw [lift i] at o
  unfold shift at o
  rw [h i ii, if_pos rfl] at o
  unfold shape at o
  split at o <;> omega


-- A strict upper bound permits early stopping without changing tie order.
theorem prune {s : Data} {j i : Nat} {v win : Int}
    (start : replyAt L n s full j) (hi : i<n) (h : v ≤ c i)
    (stop : s j - v < win) : s i - c i < win := by
  have g := start.2.2 i hi (fun _ _ _ => trivial)
  omega

#print axioms upper
#print axioms lower
#print axioms optimal
#print axioms optimalAfter
#print axioms prune
end Capacity
