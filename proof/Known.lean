import Adaptive
/- If the ordinary peak and its earliest start have already been disclosed,
only strictly lower charge levels than the reported start need new probes.
The hard input depends on the initial ID. The initial value is allowed to
vary with the data, but agrees exactly on both indistinguishable inputs. -/
namespace Known
open Adaptive Cover Depth Sharp
def full : Slots := fun _ => True
theorem fit {L : Nat} (pos : 0<L) (u : Data) (n : Nat) :
    ∃ p : Data, ∀ i, i<n → p (i+L) - p i = u i := by
  induction n with
  | zero => exact ⟨zero,by omega⟩
  | succ n ih =>
    obtain ⟨p,h⟩ := ih
    let e := u n - (p (n+L) - p n)
    refine ⟨fun t => p t + e * potential L n t,?_⟩
    intro i hi
    have d : p (i+L) + e * potential L n (i+L) - (p i + e * potential L n i) =
        p (i+L) - p i + e * (potential L n (i+L) - potential L n i) := by
      rw [Int.mul_sub];omega
    rw [d, isolated L n i pos]
    by_cases a : i=n
    · subst i; simp [e];omega
    · rw [if_neg a,Int.mul_zero]; have := h i (by omega);omega
theorem buffer (p d : Data) (n : Nat) :
    ∃ b : Int, ∀ t, t<n → 4*d t + 2 ≤ b + inc p t := by
  induction n with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max b (4*d n + 2 - inc p n),?_⟩
    intro t ht
    by_cases a : t=n
    · subst t; omega
    · have := h t (by omega);omega

def raw (b : Int) (p : Data) (t : Nat) := b + inc p t
def sums (L : Nat) (x : Data) (j : Nat) := total x j L
theorem expanded (b : Int) (p : Data) (j L : Nat) :
    sums L (raw b p) j = (L:Int)*b + (p (j+L)-p j) := by
  unfold sums
  induction L with
  | zero => simp [total]
  | succ L ih =>
    rw [total,ih]; simp only [raw,inc,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,Nat.add_assoc]
    omega

variable {j i L n : Nat} {s c d : Data}
def Eligible (L n : Nat) (d x : Data) := ∀ t, t<n+L-1 → 4*d t ≤ x t
def shift (s : Data) (i t : Nat) := s t + if t=i then 2 else 0
theorem realize (pos : 0<L) (u d : Data) (n : Nat) :
    ∃ b : Int, ∃ s : Data, Eligible L n d s ∧
      (∀ t, t<n → sums L s t = b + u t) ∧
      ∀ i, ∃ y : Data, Eligible L n d y ∧
        ∀ t, sums L y t = shift (sums L s) i t := by
  obtain ⟨p,h⟩ := fit pos u n
  obtain ⟨b,r⟩ := buffer p d (n+L-1)
  refine ⟨(L:Int)*b,raw b p,?_,?_,?_⟩
  · intro t ht;unfold raw; have := r t ht;omega
  · intro t ht;rw [expanded,h t ht]
  · intro i
    refine ⟨raw b (fun t => p t + 2*potential L i t),?_,?_⟩
    · intro t ht
      have := r t ht
      unfold raw inc potential at *
      grind
    · intro t
      unfold shift
      rw [expanded,expanded]
      have := isolated L i t pos
      split <;> split at * <;> omega

def shape (c : Data) (j t : Nat) := 4 * min (c t) (c j) + if t=j then 1 else 0
theorem dominate (r : replyAt L n s full j)
    (w : replyAt L n (fun t => s t - 4*c t) full i) (ne : i ≠ j) :
    c i < c j := by
  have a := r.2.2 i w.1 (fun _ _ _ => trivial)
  have b := w.2.2 j r.1 (fun _ _ _ => trivial)
  dsimp at b;omega


variable {b v : Int} {a : Tree} {qs : List Slots} {q : Slots}
theorem same (h : ∀ t, t<n → s t = b + shape c j t)
    (ii : i<n) (low : c i < c j) (miss : ¬covers L n c q i)
    (r : replyAt L n s q k) : replyAt L n (shift s i) q k ∧ shift s i k = s k := by
  have below : alive L q i → s i + 2 < s k := by
    intro yes
    have ex : ∃ t, t<n ∧ alive L q t ∧ c t > c i := by
      apply Classical.byContradiction;intro no
      exact miss ⟨ii,yes,fun t ht ok => Int.le_of_not_gt (fun gt => no ⟨t,ht,ok,gt⟩)⟩
    obtain ⟨t,ht,ok,gt⟩ := ex
    have a := r.2.2 t ht ok
    rw [h t ht] at a
    rw [h i ii]
    unfold shape at *
    have ne : i≠j := by intro e;subst i;omega
    grind
  have ne : k≠i := by
    intro e;subst k;have := below r.2.1;omega
  have eq : shift s i k = s k := by simp [shift,ne]
  refine ⟨⟨r.1,r.2.1,?_⟩,eq⟩
  intro t ht atq
  rw [eq]
  by_cases e : t=i
  · subst t;left;simpa [shift] using below atq
  · simpa [shift,e] using r.2.2 t ht atq

theorem replayShift {y : Data} (hy : ∀ t, y t = shift s i t)
    (h : ∀ t, t<n → s t = b + shape c j t)
    (ii : i<n) (low : c i < c j)
    (run : Run L n s a qs v) (miss : ∀ q ∈ qs, ¬covers L n c q i) :
    Run L n y a qs v := by
  have eq : y = shift s i := funext hy
  subst y
  induction run with
  | done => exact .done _
  | @ask q z f tail res reply _ ih =>
    have ok : valid L n (shift s i) q z := by
      cases z with
      | none => exact reply
      | some p =>
        rcases p with ⟨k,w⟩
        change replyAt L n s q k ∧ s k = w at reply
        have e := same h ii low (miss q (by simp)) reply.1
        exact ⟨e.1,e.2.trans reply.2⟩
    exact Run.ask ok (ih (fun r hr => miss r (by simp [hr])))


-- The continuation may use both parts of the ordinary response.
-- The lower bound only requires correctness of the adjusted peak value.
def solves (L n j : Nat) (d : Data) (algo : Int → Tree) :=
  ∀ x, Eligible L n d x → replyAt L n (sums L x) full j →
    (∃ qs v, Run L n (sums L x) (algo (sums L x j)) qs v) ∧
    ∀ qs v, Run L n (sums L x) (algo (sums L x j)) qs v →
      (∀ t, t<n → sums L x t - 4*cost L d t ≤ v) ∧
      (∃ t, t<n ∧ sums L x t - 4*cost L d t = v)

theorem extra (pos : 0<L) (jj : j<n) (algo : Int → Tree)
    (sol : solves L n j d algo)
    (zs : List (Layer L n (cost L d))) (uniq : (prices zs).Nodup)
    (lower : ∀ v ∈ prices zs, v < cost L d j)
    (all : ∀ i, i<n → cost L d i < cost L d j → cost L d i ∈ prices zs) :
    (∃ fixed : List Slots, fixed.length = fee zs ∧
      ∀ i, i<n → cost L d i < cost L d j → ∃ q ∈ fixed, covers L n (cost L d) q i) ∧
    (∃ x qs v, Eligible L n d x ∧ replyAt L n (sums L x) full j ∧
      Run L n (sums L x) (algo (sums L x j)) qs v ∧ fee zs ≤ qs.length) := by
  obtain ⟨qs0,rows,hq,hr,pair,validRows,cv⟩ := matching pos zs uniq
  refine ⟨⟨qs0,hq,fun t ht lt => cv t ht (all t ht lt)⟩,?_⟩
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
  rw [←hr]
  apply calls rows qs pair
  intro i hi
  apply Classical.byContradiction; intro no
  obtain ⟨ii,mem⟩ := validRows i hi
  have low := lower _ mem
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

#print axioms realize
#print axioms dominate
#print axioms extra
end Known
