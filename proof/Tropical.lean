import Std
/- Integer fixed-point max-plus scores. An earlier row wins exact ties.
   Time indices are natural numbers. Windows are indexed by their final
   slot. Only full windows need be marked valid by the caller. -/
namespace Tropical
abbrev Mask := Nat → Prop
abbrev Price := Nat → Int
open Classical

def First (s : Price) (i j : Nat) := s j < s i ∨ (s i = s j ∧ i ≤ j)
def Wins (valid : Mask) (s : Price) (i : Nat) :=
  valid i ∧ ∀ j, valid j → First s i j
def sub (D : List Nat) (A B : Mask) := ∀ t ∈ D, A t → B t
noncomputable def bill (d : Price) (A : Mask) : List Nat → Int
  | [] => 0
  | t::ts => (if A t then d t else 0) + bill d A ts

variable {D : List Nat} {A B : Mask} {d s : Price} {V : Mask} {M : Nat → Mask} {i j : Nat}
theorem mono (pos : ∀ t ∈ D, 0 ≤ d t) (inc : sub D A B) :
    bill d A D ≤ bill d B D := by
  induction D with
  | nil => simp [bill]
  | cons t ds ih =>
    have z := pos t (by simp)
    have h := inc t (by simp)
    have e := ih (fun v hv => pos v (by simp [hv])) (fun v hv => inc v (by simp [hv]))
    simp only [bill]
    split <;> split <;> grind

noncomputable def net (s : Price) (M : Nat → Mask) (d : Price) (D : List Nat) : Price :=
  fun i => s i - bill d (M i) D
def survives (V : Mask) (M : Nat → Mask) (D : List Nat) (a : Mask) : Mask :=
  fun i => V i ∧ sub D (M i) a

theorem project (pos : ∀ t ∈ D, 0 ≤ d t) (w : Wins V (net s M d D) i)
    (same : ∀ t ∈ D, M i t ↔ A t) :
    Wins (survives V M D A) s i := by
  refine ⟨⟨w.1,fun t ht => (same t ht).mp⟩,?_⟩
  intro j hj
  have b := mono (A:=M j) (B:=M i) pos
    (fun t ht u => (same t ht).mpr (hj.2 t ht u))
  have h := w.2 j hj.1
  unfold First net at *
  omega

theorem termBound (pos : ∀ t ∈ D, 0 ≤ d t) (jok : survives V M D A j)
    (w : Wins V (net s M d D) i) :
    s j - bill d A D ≤ net s M d D i := by
  have m := mono pos jok.2
  have h := w.2 j jok.1
  unfold First net at *
  omega

noncomputable def penalty (a : Mask) (b : Int) : Price := fun t => if a t then 0 else b

theorem penaltyBound (D : List Nat) (a row : Mask) (b : Int) (hb : 0 ≤ b) :
    (sub D row a ∧ bill (penalty a b) row D = 0) ∨
    (¬sub D row a ∧ b ≤ bill (penalty a b) row D) := by
  induction D with
  | nil => simp [bill,sub]
  | cons t ds ih =>
    have eq : sub (t::ds) row a ↔ (row t → a t) ∧ sub ds row a := by
      simp [sub]
    rw [eq,bill]
    unfold penalty at *
    split <;> simp_all <;> grind

theorem realize {b : Int} (hb : 0 ≤ b) (gap : ∀ j, V j → s j - s i < b)
    (w : Wins (survives V M D A) s i) :
    Wins V (net s M (penalty A b) D) i := by
  refine ⟨w.1.1,?_⟩
  intro j hj
  have u := w.1.2
  have hi := penaltyBound D A (M i) b hb
  have hj' := penaltyBound D A (M j) b hb
  have h := fun a => w.2 j ⟨hj,a⟩
  have g := gap j hj
  unfold First net at *
  grind

def roll (L i t : Nat) := t ≤ i ∧ i < t + L
def events (L : Nat) (ds : List Nat) := ds ++ ds.map (· + L)
theorem size (L : Nat) (ds : List Nat) : (events L ds).length = 2 * ds.length := by
  simp [events]; omega

theorem latest (xs : List Nat) (P : Nat → Prop) (existsP : ∃ x ∈ xs, P x) :
    ∃ x ∈ xs, P x ∧ ∀ y ∈ xs, P y → y ≤ x := by
  induction xs with
  | nil => simp at existsP
  | cons a rest ih =>
    by_cases h : ∃ x ∈ rest, P x
    · obtain ⟨x,hx,px,top⟩ := ih h
      by_cases ha : P a ∧ x ≤ a
      · exact ⟨a,by simp,ha.1,by simp; intro y hy py; exact Nat.le_trans (top y hy py) ha.2⟩
      · exact ⟨x,by simp [hx],px,by simp; grind⟩
    · simp at h existsP
      exact ⟨a,by simp,by grind,by simp;grind⟩

theorem representative (L i : Nat) (nonempty : D ≠ []) :
    ∃ e ∈ events L D, ∀ t ∈ D, roll L i t ↔ roll L e t := by
  have enter : ∀ t ∈ D, t ∈ events L D := fun t ht => by simp [events,ht]
  have leave : ∀ t ∈ D, t + L ∈ events L D := fun t ht => by simp [events,ht]
  by_cases h : ∃ e ∈ events L D, e ≤ i
  · obtain ⟨e,he,hi,top⟩ := latest (events L D) (· ≤ i) h
    refine ⟨e,he,?_⟩
    intro t ht
    have l := top t (enter t ht)
    have r := top (t+L) (leave t ht)
    unfold roll; omega
  · have ex : ∃ e ∈ events L D, True := by
      cases D with
      | nil => contradiction
      | cons a ds => exact ⟨a, by simp [events], trivial⟩
    obtain ⟨e,he,_,top⟩ := latest _ _ ex
    refine ⟨e,he,?_⟩
    intro t ht
    have l : ¬t ≤ i := fun le => h ⟨t,enter t ht,le⟩
    have r := top (t+L) (leave t ht) trivial
    unfold roll; omega

theorem recover {L : Nat} (ne : D ≠ [])
    (pos : ∀ t ∈ D, 0 ≤ d t) (w : Wins V (net s (roll L) d D) i) :
    ∃ e ∈ events L D, Wins (survives V (roll L) D (roll L e)) s i ∧
      s i - bill d (roll L e) D = net s (roll L) d D i := by
  obtain ⟨e,he,same⟩ := representative L i ne
  refine ⟨e,he,project pos w same,?_⟩
  have a := mono (A:=roll L i) (B:=roll L e) pos (fun t ht => (same t ht).mp)
  have b := mono (A:=roll L e) (B:=roll L i) pos (fun t ht => (same t ht).mpr)
  unfold net;omega

#print axioms project
#print axioms realize
#print axioms termBound
#print axioms size
#print axioms recover

-- Reverse direction. Two increases at the two endpoints force any full
-- window, even one that was never a contender before.
def raised (s : Price) (L i : Nat) (m : Int) (j : Nat) :=
  s j + (if i+1-L ≤ j ∧ j < i+1-L+L then m else 0) +
        (if i ≤ j ∧ j < i+L then m else 0)
theorem upward {L : Nat} (long : 2 ≤ L) (full : L ≤ i+1) (ok : V i)
    (m : Int) (positive : 0<m) (gap : ∀ j, V j → s j - s i < m) :
    Wins V (raised s L i m) i := by
  refine ⟨ok,?_⟩
  intro j hj
  have h := gap j hj
  by_cases e : j=i
  · subst j;exact Or.inr ⟨rfl,Nat.le_refl _⟩
  · left;unfold raised;grind
#print axioms upward
end Tropical
