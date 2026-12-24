import Cover
/- Price levels can be certified separately. Blocks are given in start order.
The first and last positions have that price, no position inside costs more,
and successive blocks have a higher price somewhere between them. -/
namespace Depth
open Cover
open Sharp
variable {L n w : Nat} {bs : List Block} {c : Data} {v : Int}
def depthRows (bs : List Block) (L x : Nat) :=
  bs.filter (fun b => decide (b.a ≤ x ∧ x ≤ b.b+L))
theorem inDepth {b : Block} {x : Nat} :
    b ∈ depthRows bs L x ↔ b ∈ bs ∧ b.a≤x ∧ x≤b.b+L := by
  simp [depthRows]
def Ordered (u z : Block) := u.a ≤ u.b ∧ u.b < z.a ∧ z.a ≤ z.b
def Spaced (L : Nat) (f : Block → Nat) (u z : Block) :=
  f u = f z → u.b+L < z.a
-- Greedy coloring, removing the interval with earliest right endpoint.
theorem color (ok : ∀ b ∈ bs, b.a≤b.b) (ord : bs.Pairwise Ordered)
    (bound : ∀ x, (depthRows bs L x).length ≤ w) :
    ∃ f : Block → Nat, (∀ b ∈ bs, f b < w) ∧ bs.Pairwise (Spaced L f) := by
  classical
  induction bs with
  | nil => exact ⟨fun _ => 0, by simp,by simp⟩
  | cons b tail ih =>
    rw [List.pairwise_cons] at ord
    have ht : ∀ x, (depthRows tail L x).length ≤ w := by
      intro x
      have := bound x
      unfold depthRows at *
      rw [List.filter_cons] at this
      split at this <;> simp_all only [List.length_cons] <;> omega
    obtain ⟨f,hf,hp⟩ := ih (fun u hu => ok u (by simp [hu])) ord.2 ht
    let x := b.b+L
    have le := ok b (by simp)
    have near : (depthRows tail L x).length < w := by
      have t := bound x
      have g : b.a ≤ x ∧ x ≤ b.b+L := by unfold x; omega
      simp [depthRows,g] at t
      simp [depthRows]; omega
    have av : ∃ r, r<w ∧ r ∉ (depthRows tail L x).map f := by
      apply Classical.byContradiction; intro none
      have sub : ∀ r ∈ List.range w, r ∈ (depthRows tail L x).map f := by
        intro r hr;rw [List.mem_range] at hr;grind
      have bad := Sharp.card List.nodup_range sub
      rw [List.length_range,List.length_map] at bad
      omega
    obtain ⟨r,lt,free⟩ := av
    let g := fun z => if z=b then r else f z
    have gb : g b=r := by simp [g]
    have gt (u) (hu : u ∈ tail) : g u=f u := by
      have t := ord.1 u hu
      have ne : u≠b := by intro e;subst u;unfold Ordered at t;omega
      simp [g,ne]
    refine ⟨g,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with eq|h
      · rw [eq,gb];exact lt
      · rw [gt u h];exact hf u h
    · rw [List.pairwise_cons]
      constructor
      · intro z hz same
        rw [gb,gt z hz] at same
        have t := ord.1 z hz
        unfold Ordered at t
        apply Classical.byContradiction; intro no
        apply free
        exact List.mem_map.mpr ⟨z,inDepth.mpr ⟨hz,by unfold x;omega⟩,same.symm⟩
      · apply List.Pairwise.imp_of_mem _ hp
        intro a z ha hz h
        unfold Spaced;rw [gt a ha,gt z hz];exact h

def good (n : Nat) (c : Data) (v : Int) (u : Block) :=
  u.a ≤ u.b ∧ u.b < n ∧ c u.a = v ∧ c u.b = v ∧
  ∀ j, u.a≤j → j≤u.b → c j ≤ v
def splitBy (c : Data) (v : Int) (u z : Block) :=
  Ordered u z ∧ ∃ t, u.b<t ∧ t<z.a ∧ v<c t
def pick (x : Nat) (u : Block) := if x ≤ u.b then u.a else u.b
theorem obstruction (ok : ∀ b ∈ bs, good n c v b) (ord : bs.Pairwise (splitBy c v))
    (x : Nat) :
    let rows := (depthRows bs L x).map (pick x)
    rows.Pairwise (conflict L n c) ∧ ∀ j ∈ rows, j<n ∧ c j = v := by
  constructor
  · rw [List.pairwise_map]
    have h : (depthRows bs L x).Pairwise (splitBy c v) := List.Pairwise.filter _ ord
    apply List.Pairwise.imp_of_mem _ h
    intro a b ha hb ab
    obtain ⟨ma,aa,al⟩ := inDepth.mp ha
    obtain ⟨mb,ba,bl⟩ := inDepth.mp hb
    obtain ⟨o,t,ta,tb,vc⟩ := ab
    have g := ok a ma
    have f := ok b mb
    unfold Ordered at o
    unfold good at g f
    right
    refine ⟨?_,?_,t,?_,?_,?_,?_⟩ <;> unfold pick at * <;> grind
  · intro j hj
    obtain ⟨b,hb,e⟩ := List.mem_map.mp hj
    have f := ok b (inDepth.mp hb).1
    unfold good at f
    unfold pick at e
    grind
#print axioms color
#print axioms obstruction

structure Layer (L n : Nat) (c : Data) where
  v : Int
  bs : List Block
  ok : ∀ b ∈ bs, good n c v b
  ord : bs.Pairwise (splitBy c v)
  spans : ∀ i, i<n → c i=v → ∃ b ∈ bs, b.a≤i ∧ i≤b.b
  x : Nat
  bound : ∀ y, (depthRows bs L y).length ≤ (depthRows bs L x).length

def width (z : Layer L n c) := (depthRows z.bs L z.x).length
theorem upper (pos : 0<L) (z : Layer L n c) :
    ∃ qs : List Slots, qs.length = width z ∧
    ∀ i, i<n → c i=z.v → ∃ q ∈ qs, covers L n c q i := by
  obtain ⟨f,hf,hp⟩ := color (fun b hb => (z.ok b hb).1)
    (z.ord.imp (fun h => h.1)) z.bound
  let fam := fun r b => b ∈ z.bs ∧ f b = r
  let probe := fun r => unionQ L (fam r)
  refine ⟨(List.range (width z)).map probe, by simp,?_⟩
  intro i ii eq
  obtain ⟨b,hb,lo,hi⟩ := z.spans i ii eq
  refine ⟨probe (f b),List.mem_map.mpr ⟨f b,List.mem_range.mpr (hf b hb),rfl⟩,?_⟩
  unfold probe
  apply blockCover (u:=b) pos _ _ ⟨hb,rfl⟩ ii lo hi
  · intro a d ha hd
    have either : ∀ l : List Block, l.Pairwise (Spaced L f) → a ∈ l → d ∈ l →
        a=d ∨ Spaced L f a d ∨ Spaced L f d a := by
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
        rw [List.pairwise_cons]
        intro h ma md
        rcases List.mem_cons.mp ma with ea|ta <;> rcases List.mem_cons.mp md with ed|td
        · exact Or.inl (ea.trans ed.symm)
        · subst a;exact Or.inr (Or.inl (h.1 _ td))
        · subst d;exact Or.inr (Or.inr (h.1 _ ta))
        · exact ih h.2 ta td
    have fe := ha.2.trans hd.2.symm
    rcases either z.bs hp ha.1 hd.1 with e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl (e fe))
    · exact Or.inr (Or.inr (e fe.symm))
  · intro a ha j _ ll rr
    rw [eq]
    exact (z.ok a ha.1).2.2.2.2 j ll rr

def prices (zs : List (Layer L n c)) := zs.map Layer.v
def fee (zs : List (Layer L n c)) := (zs.map width).sum
theorem matching (pos : 0<L) (zs : List (Layer L n c)) (uniq : (prices zs).Nodup) :
    ∃ (qs : List Slots) (rows : List Nat), qs.length = fee zs ∧ rows.length = fee zs ∧
      rows.Pairwise (conflict L n c) ∧
      (∀ i ∈ rows, i<n ∧ c i ∈ prices zs) ∧
      ∀ i, i<n → c i ∈ prices zs → ∃ q ∈ qs, covers L n c q i := by
  induction zs with
  | nil => exact ⟨[],[],by simp [fee],by simp [fee],by simp,by simp,by simp [prices]⟩
  | cons z tail ih =>
    have eq : prices (z::tail) = z.v :: prices tail := rfl
    rw [eq,List.nodup_cons] at uniq
    obtain ⟨qs,rs,hq,hr,hp,hm,hc⟩ := ih uniq.2
    obtain ⟨p,plen,pc⟩ := upper pos z
    let a := (depthRows z.bs L z.x).map (pick z.x)
    have ob := obstruction (L:=L) z.ok z.ord z.x
    have len : a.length=width z := by simp [a,width]
    have e : fee (z::tail) = width z + fee tail := by simp [fee]
    refine ⟨p++qs,a++rs,by simp [e,plen,hq],by simp [e,len,hr],?_,?_,?_⟩
    · rw [List.pairwise_append]
      refine ⟨ob.1,hp,?_⟩
      intro i hi j hj
      left;intro bad
      have g := (hm j hj).2
      rw [←bad,(ob.2 i hi).2] at g
      exact uniq.1 g
    · intro i hi;rw [eq]
      rcases List.mem_append.mp hi with u|u
      · exact ⟨(ob.2 i u).1,List.mem_cons.mpr (Or.inl (ob.2 i u).2)⟩
      · exact ⟨(hm i u).1,List.mem_cons.mpr (Or.inr (hm i u).2)⟩
    · intro i ii ci;rw [eq] at ci
      rcases List.mem_cons.mp ci with t|t
      · obtain ⟨q,h,r⟩ := pc i ii t
        exact ⟨q,List.mem_append.mpr (Or.inl h),r⟩
      · obtain ⟨q,h,r⟩ := hc i ii t
        exact ⟨q,List.mem_append.mpr (Or.inr h),r⟩

theorem minimum (pos : 0<L) (zs : List (Layer L n c)) (uniq : (prices zs).Nodup)
    (all : ∀ i, i<n → c i ∈ prices zs) :
    (∃ qs : List Slots, qs.length = fee zs ∧ ∀ i, i<n → ∃ q ∈ qs, covers L n c q i) ∧
    (∀ qs : List Slots, (∀ i, i<n → ∃ q ∈ qs, covers L n c q i) → fee zs ≤ qs.length) := by
  obtain ⟨qs,rows,hq,hr,hp,hm,hc⟩ := matching pos zs uniq
  refine ⟨⟨qs,hq,fun i hi => hc i hi (all i hi)⟩,?_⟩
  intro alt ok
  rw [←hr]
  exact calls rows alt hp (fun i hi => ok i (hm i hi).1)
#print axioms minimum
end Depth
