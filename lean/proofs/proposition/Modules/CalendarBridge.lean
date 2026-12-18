import Target
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

namespace YuWeightedBurning

theorem activeBy_mono_round {V : Type*} {G : SimpleGraph V} {w : V → ℕ} {S : Calendar V}
    {r r' : ℕ} {v : V} (h : ActiveBy G w S r v) (hle : r ≤ r') :
    ActiveBy G w S r' v := by
  cases h with
  | source hs hr => exact .source hs (hr.trans hle)
  | transmit ha he hr => exact .transmit ha he (hr.trans hle)

theorem activeBy_mono_calendar {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {S S' : Calendar V} (incl : ∀ t v, S t = some v → S' t = some v)
    {r : ℕ} {v : V} (h : ActiveBy G w S r v) : ActiveBy G w S' r v := by
  induction h with
  | source hs hr => exact .source (incl _ _ hs) hr
  | transmit _ he hr ih => exact .transmit ih he hr

/-- Discard any selection already activated before its round in the original calendar. -/
noncomputable def legalize {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (S : Calendar V) :
    Calendar V := by
  classical
  exact fun t => (S t).filter (fun v => decide (¬ ActiveBy G w S t v))

theorem legalize_spec {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (S : Calendar V)
    (t : ℕ) (v : V) :
    legalize G w S t = some v ↔ S t = some v ∧ ¬ ActiveBy G w S t v := by
  classical
  change (S t).filter (fun v => decide (¬ ActiveBy G w S t v)) = some v ↔ _
  cases S t with
  | none => simp [Option.filter]
  | some x =>
    by_cases hx : x = v
    · subst x
      simp [Option.filter]
    · simp [Option.filter, hx]

theorem legal_legalize {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (S : Calendar V) :
    Legal G w (legalize G w S) := by
  intro t v select active
  have noEarly := ((legalize_spec G w S t v).mp select).2
  exact noEarly (activeBy_mono_calendar (fun r u h => ((legalize_spec G w S r u).mp h).1) active)

theorem activeBy_legalize {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (positive : ∀ v, 0 < w v) (S : Calendar V) (r : ℕ) (v : V)
    (h : ActiveBy G w S r v) : ActiveBy G w (legalize G w S) r v := by
  induction r using Nat.strong_induction_on generalizing v with
  | h r ih =>
    cases h with
    | source hs hr =>
      rename_i t
      by_cases early : ActiveBy G w S t v
      · exact activeBy_mono_round (ih t (by omega) v early) (by omega)
      · exact .source ((legalize_spec G w S t v).mpr ⟨hs, early⟩) hr
    | transmit ha edge hr =>
      rename_i t u
      exact .transmit (ih t (by have := positive u; omega) u ha) edge hr

theorem walk_budget_completes {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (S : Calendar V) (W : ℕ) (bounded : ∀ v, w v ≤ W)
    {u v : V} (p : G.Walk u v) {r : ℕ}
    (active : ActiveBy G w S r u) : ActiveBy G w S (r + p.length * W) v := by
  induction p generalizing r with
  | nil => simpa using active
  | @cons u u' v edge p ih =>
    have next : ActiveBy G w S (r + W) u' :=
      .transmit active edge (Nat.add_le_add_left (bounded u) r)
    simpa only [SimpleGraph.Walk.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_right_comm,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih next

/-- A covering sequence of graph-distance balls can be turned into a legal calendar
for any positive weights bounded above by the same uniform delay. -/
theorem legal_calendar_of_dist_cover {V : Type*} (G : SimpleGraph V) (connected : G.Connected)
    (w : V → ℕ) (positive : ∀ v, 0 < w v) (W B : ℕ)
    (bounded : ∀ v, w v ≤ W) (centers : Fin B → V)
    (covers : ∀ v, ∃ i : Fin B, (G.dist (centers i) v) * W ≤ B - 1 - i.val) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S B := by
  let S : Calendar V := fun t => if h : t < B then some (centers ⟨t, h⟩) else none
  refine ⟨legalize G w S, legal_legalize G w S, fun v => ?_⟩
  obtain ⟨i, hi⟩ := covers v
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist (centers i) v
  have active : ActiveBy G w S (i.val + 1) (centers i) :=
    .source (by simp [S, i.isLt]) le_rfl
  have reach := walk_budget_completes G w S W bounded p active
  rw [hp] at reach
  exact activeBy_legalize G w positive S B v
    (activeBy_mono_round reach (by have := i.isLt; omega))

end YuWeightedBurning
