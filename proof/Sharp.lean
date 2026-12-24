import Std
/- Hard family for the peak-only interface. A query may keep ANY subset of
windows. The trace records which rows won the queries, plus any empty results.
An unreported row can be raised without changing any answer. -/
namespace Sharp
abbrev Data := Nat → Int
def total (f : Data) (i : Nat) : Nat → Int
  | 0 => 0
  | w+1 => total f i w + f (i+w)
def inc (p : Data) (t : Nat) := p (t+1) - p t
theorem telescopes (f : Data) (i w : Nat) : total (inc f) i w = f (i+w) - f i := by
  induction w with
  | zero => simp [total]
  | succ w ih => rw [total,ih]; unfold inc;simp only [Nat.add_assoc];omega

def adj (k : Nat) (z : Nat) : Int :=
  if z ≤ k then 0 else if z ≤ 2*k then 4*((z:Int)-k)-2 else 4*(k:Int)-2
def cut (k : Nat) (t : Nat) : Int :=
  if t=k then 2 else if k<t ∧ t<2*k then 4 else 0
theorem pulses (k : Nat) (hk : 0 < k) (t : Nat) : inc (adj k) t = cut k t := by
  unfold inc adj cut
  grind
def potential (k i t : Nat) : Int :=
  if i<t ∧ t%k=i%k then 1 else 0

theorem isolated (k i j : Nat) (hk : 0 < k) :
    potential k i (j+k) - potential k i j = if j=i then 1 else 0 := by
  unfold potential
  rw [Nat.add_mod_right]
  have h : j<i → i<j+k → j%k≠i%k := by
    intro hj hi he
    have x := Nat.mod_add_div j k
    have y := Nat.mod_add_div i k
    by_cases g : j/k < i/k
    · have b := Nat.mul_le_mul_left k g
      rw [Nat.mul_succ] at b
      omega
    · have b := Nat.mul_le_mul_left k (Nat.le_of_not_gt g)
      omega
  grind

-- Define raw samples as consecutive differences of cumulative energy.
def raw (k : Nat) (r : Data) := inc (fun t => (t:Int) + adj k t + r t)
def zero : Data := fun _ => 0
def before (k : Nat) (r : Data) (j : Nat) := total (raw k r) j k
def after (k : Nat) (r : Data) (j : Nat) := total (fun t => raw k r t - cut k t) j k
def delta (i j : Nat) : Int := if j=i then 1 else 0

theorem physical (k : Nat) (hk : 0 < k) (i t : Nat) :
    0 ≤ cut k t ∧ cut k t ≤ raw k zero t ∧ cut k t ≤ raw k (potential k i) t := by
  have h := pulses k hk t
  have a : 0 ≤ cut k t := by unfold cut;grind
  unfold raw inc zero potential at *; simp only [Int.natCast_add,Int.natCast_one]
  grind
theorem base (k j : Nat) : before k zero j = (k:Int) + (adj k (j+k)-adj k j) := by
  unfold before raw; rw [telescopes];simp [zero];omega
theorem liftOne (k : Nat) (hk : 0 < k) (i j : Nat) :
    before k (potential k i) j = before k zero j + delta i j := by
  rw [base]; unfold before raw delta; rw [telescopes]
  have h := isolated k i j hk
  omega
theorem paid (k : Nat) (hk : 0 < k) (r : Data) (j : Nat) :
    after k r j = (k:Int) + (r (j+k)-r j) := by
  have e : (fun t => raw k r t - cut k t) = inc (fun t => (t:Int) + r t) := by
    funext t
    rw [← pulses k hk t]
    unfold raw inc; simp only [Int.natCast_add,Int.natCast_one]
    omega
  unfold after;rw [e,telescopes];omega
theorem separated {k i j : Nat} (hi : i<2*k) (hj : j<2*k) (ne : i≠j) :
    before k zero i + 2 ≤ before k zero j ∨ before k zero j + 2 ≤ before k zero i := by
  rw [base,base];unfold adj;grind

-- A returned row must be feasible and beat every other feasible row.
def reply (scores : Data) (allowed : Nat → Prop) (j : Nat) (v : Int) :=
  allowed j ∧ scores j = v ∧ ∀ l, allowed l → l≠j → scores l < v
theorem blind {k i j : Nat} {allowed : Nat → Prop} {v : Int}
    (hk : 0<k) (_hi : i<2*k) (valid : ∀ a, allowed a → a<2*k)
    (miss : j≠i) (h : reply (before k zero) allowed j v) :
    reply (before k (potential k i)) allowed j v := by
  refine ⟨h.1,?_,?_⟩
  · rw [liftOne k hk];simp [delta,miss,h.2.1]
  · intro l hl ne
    rw [liftOne k hk]
    have far := separated (valid l hl) (valid j h.1) ne
    have a := h.2.2 l hl ne
    have b := h.2.1
    unfold delta;split <;> omega

theorem card {xs ys : List Nat} (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have h := sub a (by simp)
    rw [List.nodup_cons] at nd
    have hh : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x hx
      have ne : x ≠ a := by grind
      exact (List.mem_erase_of_ne ne).mpr (sub x (by simp [hx]))
    have small := ih nd.2 hh
    rw [List.length_erase_of_mem h] at small
    have p : ys.length > 0 := by cases ys <;> simp_all
    simp;omega

-- Every trace shorter than 2k has a second physically feasible input with
-- identical replies, yet a different post-reduction peak. Empty queries
-- have data-independent replies and need not be included in the list.
theorem indistinguishable {k : Nat} (hk : 0<k) (seen : List Nat)
    (short : seen.length < 2*k) :
    ∃ i, i<2*k ∧
      (∀ t, 0 ≤ cut k t ∧ cut k t ≤ raw k zero t ∧ cut k t ≤ raw k (potential k i) t) ∧
      (∀ j ∈ seen, ∀ allowed v, (∀ l, allowed l → l<2*k) →
        reply (before k zero) allowed j v → reply (before k (potential k i)) allowed j v) ∧
      (∀ j, after k zero j = (k:Int)) ∧
      after k (potential k i) i = (k:Int)+1 ∧
      (∀ j, after k (potential k i) j ≤ (k:Int)+1) := by
  have ex : ∃ i, i<2*k ∧ i∉seen := by
    apply Classical.byContradiction; intro h
    have sub : ∀ x ∈ List.range (2*k), x ∈ seen := by
      intro x hx;rw [List.mem_range] at hx;grind
    have h' := card List.nodup_range sub
    rw [List.length_range] at h';omega
  obtain ⟨i,hi,miss⟩ := ex
  refine ⟨i,hi,physical k hk i,?_,?_,?_,?_⟩
  · intro j hj allowed v val res
    exact blind hk hi val (by grind) res
  · intro j;rw [paid k hk];simp [zero]
  · rw [paid k hk,isolated k i i hk];simp
  · intro j;rw [paid k hk,isolated k i j hk];split <;> omega
#print axioms indistinguishable
end Sharp
