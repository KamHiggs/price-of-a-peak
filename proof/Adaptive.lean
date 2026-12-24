import Depth

/- The oracle returns value and earliest index, or none. Adaptive choice can
depend on the entire history through the continuation. Every algorithm
correct on all feasible inputs must in particular be correct on the flat
input and on every single-window lift of the flat input. -/
namespace Adaptive
open Cover Sharp Depth
abbrev Output := Option (Nat × Int)
inductive Tree where
  | done (v : Int)
  | ask (q : Slots) (next : Output → Tree)

def valid (L n : Nat) (s : Data) (q : Slots) : Output → Prop
  | none => ¬∃ j, j<n ∧ alive L q j
  | some (j,v) => replyAt L n s q j ∧ s j = v

inductive Run (L n : Nat) (s : Data) : Tree → List Slots → Int → Prop where
  | done (v) : Run L n s (.done v) [] v
  | ask {q y f qs v} : valid L n s q y → Run L n s (f y) qs v →
        Run L n s (.ask q f) (q::qs) v

variable {L n i : Nat} {d : Data} {a : Tree} {qs : List Slots} {v : Int}

theorem replay (pos : 0<L) (ii : i<n) (nonneg : ∀ t, 0≤d t)
    (h : Run L n (score L d zero) a qs v)
    (no : ∀ q ∈ qs, ¬covers L n (cost L d) q i) :
    Run L n (score L d (potential L i)) a qs v := by
  induction h with
  | done => exact .done _
  | @ask q y f tail res reply _ ih =>
    have ok : valid L n (score L d (potential L i)) q y := by
      cases y with
      | none => exact reply
      | some p =>
        rcases p with ⟨j,w⟩
        change replyAt L n (score L d zero) q j ∧ _ at reply
        have e := missed pos ii nonneg (no q (by simp)) reply.1
        exact ⟨e.2.1,e.2.2.1.trans reply.2⟩
    exact Run.ask ok (ih (fun r hr => no r (by simp [hr])))

-- An exact output bounds every feasible adjusted score. The baseline
-- returns L since every adjusted window is identically L.
theorem necessary (pos : 0<L) (nonneg : ∀ t, 0≤d t)
    (flat : Run L n (score L d zero) a qs L)
    (sound : ∀ i, i<n → ∀ hist v, Run L n (score L d (potential L i)) a hist v →
        score L d (potential L i) i - 2*cost L d i ≤ v) :
    ∀ i, i<n → ∃ q ∈ qs, covers L n (cost L d) q i := by
  intro i ii
  apply Classical.byContradiction;intro missing
  have no : ∀ q ∈ qs, ¬covers L n (cost L d) q i :=
    fun q h e => missing ⟨q,h,e⟩
  have bad := sound i ii qs _ (replay pos ii nonneg flat no)
  rw [energy,isolated L i i pos,if_pos rfl] at bad
  omega

theorem optimalCalls (pos : 0<L) (nonneg : ∀ t, 0≤d t)
    (zs : List (Layer L n (cost L d))) (uniq : (prices zs).Nodup)
    (all : ∀ i, i<n → cost L d i ∈ prices zs)
    (flat : Run L n (score L d zero) a qs L)
    (sound : ∀ i, i<n → ∀ hist v, Run L n (score L d (potential L i)) a hist v →
        score L d (potential L i) i - 2*cost L d i ≤ v) :
    fee zs ≤ qs.length ∧
    (∃ fixed : List Slots, fixed.length = fee zs ∧
         ∀ i, i<n → ∃ q ∈ fixed, covers L n (cost L d) q i) := by
  have b := minimum pos zs uniq all
  exact ⟨b.2 qs (necessary pos nonneg flat sound),b.1⟩

#print axioms replay
#print axioms optimalCalls
end Adaptive
