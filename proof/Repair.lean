import Capacity
/- Free access to an arbitrary fixed inventory of old reports.
The new budget is worst-case over replies, before their values are known.
Break ties in the charge vector by giving missing starts the odd rank.
Only these odd levels need new probes. -/
namespace Repair
open Sharp Cover Depth Adaptive Capacity
variable {L n B : Nat} {c d : Data} {old : List Slots} {q : Slots} {i : Nat}

def Seen (L n : Nat) (c : Data) (old : List Slots) (i : Nat) :=
  ∃ q ∈ old, covers L n c q i

noncomputable def rank (L n : Nat) (c : Data) (old : List Slots) : Data := by
  classical
  exact fun i => 2 * c i + if Seen L n c old i then 0 else 1

theorem preserve (miss : ¬Seen L n c old i) :
    covers L n (rank L n c old) q i ↔ covers L n c q i := by
  classical
  unfold covers rank
  rw [if_neg miss]
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,?_⟩
    intro j hj alivej
    have g := h j hj alivej
    split at g <;> omega
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,?_⟩
    intro j hj alivej
    have g := h j hj alivej
    split <;> omega

-- Supplying exactly the missing levels is a certificate obligation.
def Complete (zs : List (Layer L n (rank L n c old))) :=
  ∀ i, i<n → (rank L n c old i ∈ prices zs ↔ ¬Seen L n c old i)

theorem odd (j : Nat) (missing : ¬Seen L n c old j)
    (eq : rank L n c old i = rank L n c old j) : ¬Seen L n c old i := by
  classical
  intro seen
  unfold rank at eq
  rw [if_pos seen,if_neg missing] at eq
  omega

theorem augment (pos : 0<L) (bp : 0<B)
    (zs : List (Layer L n (rank L n c old))) (all : Complete zs) :
    ∃ patch : List Slots, patch.length = budget B zs ∧ (∀ q ∈ patch, Legal B q) ∧
      ∀ i, i<n → Seen L n c (old ++ patch) i := by
  obtain ⟨qs,len,leg,cv⟩ := build zs pos bp
  refine ⟨qs,len,leg,?_⟩
  intro t ht
  by_cases known : Seen L n c old t
  · obtain ⟨r,mem,h⟩ := known
    exact ⟨r,List.mem_append_left _ mem,h⟩
  obtain ⟨r,mem,h⟩ := cv t ht ((all t ht).mpr known)
  exact ⟨r,List.mem_append_right _ mem,(preserve known).mp h⟩

theorem minimum (pos : 0<L) (bp : 0<B) (nonneg : ∀ t, 0≤d t)
    (zs : List (Layer L n (rank L n (cost L d) old))) (uniq : (prices zs).Nodup)
    (all : Complete zs) {a : Tree} {extra : List Slots}
    (flat : Run L n (score L d zero) a (old ++ extra) L)
    (leg : ∀ q ∈ extra, Legal B q)
    (sound : ∀ i, i<n → ∀ hist v, Run L n (score L d (potential L i)) a hist v →
        score L d (potential L i) i - 2*cost L d i ≤ v) :
    budget B zs ≤ extra.length := by
  apply lower zs uniq pos bp extra leg
  intro t ht member
  have miss := (all t ht).mp member
  obtain ⟨r,mem,h⟩ := necessary pos nonneg flat sound t ht
  rcases List.mem_append.mp mem with prior|now
  · exact False.elim (miss ⟨r,prior,h⟩)
  exact ⟨r,now,(preserve miss).mpr h⟩

#print axioms preserve
#print axioms odd
#print axioms augment
#print axioms minimum
-- Once actual replies arrive, an upper bound can justify dropping
-- individual windows. The earlier index wins when adjusted sums tie.
theorem eliminate {s : Data} {j k : Nat}
    (r : replyAt L n s q j) (hi : i<n) (live : alive L q i)
    (test : s j - c i < s k - c k ∨
      (s j - c i = s k - c k ∧ (k ≤ i ∨ i < j))) :
    s i - c i < s k - c k ∨ (s i - c i = s k - c k ∧ k ≤ i) := by
  have h := r.2.2 i hi live
  omega

-- If the new charges preserve weak order, every previously
-- sufficient inventory remains sufficient without new reports.
theorem coarsen {e : Data}
    (mono : ∀ t u, t<n → u<n → c t ≤ c u → e t ≤ e u)
    (h : Seen L n c old i) : Seen L n e old i := by
  obtain ⟨probe,mem,ok,yes,top⟩ := h
  exact ⟨probe,mem,ok,yes,fun t ht aliveT => mono t i ht ok (top t ht aliveT)⟩

#print axioms eliminate
#print axioms coarsen
end Repair
