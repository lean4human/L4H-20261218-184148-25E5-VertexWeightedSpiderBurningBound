import CalendarBridge
import VertexWeightedSpiderBurning
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

namespace YuWeightedBurning

open SimpleGraph
open scoped BigOperators

noncomputable section

variable {V : Type} {T : SimpleGraph V}

private def rootPath (tree : T.IsTree) (hub v : V) : T.Walk hub v :=
  Classical.choose (tree.connected.exists_path_of_dist hub v)

private theorem rootPath_isPath (tree : T.IsTree) (hub v : V) :
    (rootPath tree hub v).IsPath :=
  (Classical.choose_spec (tree.connected.exists_path_of_dist hub v)).1

private theorem rootPath_length (tree : T.IsTree) (hub v : V) :
    (rootPath tree hub v).length = T.dist hub v :=
  (Classical.choose_spec (tree.connected.exists_path_of_dist hub v)).2

private theorem tree_path_length (tree : T.IsTree) {u v : V}
    (p : T.Walk u v) (isPath : p.IsPath) : p.length = T.dist u v := by
  have eq : p = rootPath tree u v := congrArg Subtype.val
    ((tree.isAcyclic.subsingleton_path u v).elim ⟨p, isPath⟩
      ⟨rootPath tree u v, rootPath_isPath tree u v⟩)
  exact eq ▸ rootPath_length tree u v

private theorem path_position_depth (tree : T.IsTree) {h v : V}
    {p : T.Walk h v} (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) :
    T.dist h (p.getVert i) = i := by
  rw [← tree_path_length tree (p.take i) (hp.take i), Walk.take_length, inf_eq_left.mpr hi]

private theorem three_neighbors [Finite V] {v x y z : V}
    (hx : T.Adj v x) (hy : T.Adj v y) (hz : T.Adj v z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ (T.neighborSet v).ncard := by
  have ncard : ({x,y,z} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair hyz]
  rw [← ncard]
  exact Set.ncard_le_ncard (by
    intro u hu
    rcases (show u = x ∨ u = y ∨ u = z by simpa using hu) with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz)

private theorem same_arm_prefix [Finite V] (tree : T.IsTree) (hub : V)
    (low : ∀ v, v ≠ hub → (T.neighborSet v).ncard < 3)
    {x y : V} {p : T.Walk hub x} {q : T.Walk hub y} (hp : p.IsPath) (hq : q.IsPath)
    (first : p.getVert 1 = q.getVert 1) (i : ℕ) (ip : i ≤ p.length) (iq : i ≤ q.length) :
    p.getVert i = q.getVert i := by
  induction i using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp
    rcases n with _ | n
    · exact first
    have vEq := ih (n+1) (by omega) (by omega) (by omega)
    have parentEq := ih n (by omega) (by omega) (by omega)
    have rootNe : p.getVert (n+1) ≠ hub := by
      intro eq
      have depth := path_position_depth tree hp (i := n+1) (by omega)
      rw [eq, dist_self] at depth
      omega
    have a₀ : T.Adj (p.getVert (n+1)) (p.getVert n) := (p.adj_getVert_succ (by omega)).symm
    have a₁ : T.Adj (p.getVert (n+1)) (p.getVert (n+2)) := p.adj_getVert_succ (by omega)
    have a₂ : T.Adj (p.getVert (n+1)) (q.getVert (n+2)) :=
      vEq.symm ▸ q.adj_getVert_succ (by omega)
    have ne₁ : p.getVert n ≠ p.getVert (n+2) := fun eq =>
      (show n ≠ n+2 by omega) (hp.getVert_injOn (by exact Nat.le_of_lt (by omega))
        (by exact ip) eq)
    have ne₂ : p.getVert n ≠ q.getVert (n+2) := fun eq =>
      (show n ≠ n+2 by omega) (hq.getVert_injOn (by exact Nat.le_of_lt (by omega))
        (by exact iq) (parentEq.symm.trans eq))
    by_contra he
    exact (Nat.not_le_of_lt (low _ rootNe)) (three_neighbors a₀ a₁ a₂ ne₁ ne₂ he)

private theorem rootPath_prefix (tree : T.IsTree) {hub v : V}
    {p : T.Walk hub v} (hp : p.IsPath) (i : ℕ) :
    rootPath tree hub (p.getVert i) = p.take i :=
  congrArg Subtype.val
    ((tree.isAcyclic.subsingleton_path hub (p.getVert i)).elim
      ⟨_, rootPath_isPath tree hub (p.getVert i)⟩ ⟨_, hp.take i⟩)

private theorem depth_pos (tree : T.IsTree) {hub v : V} (hne : v ≠ hub) :
    0 < T.dist hub v := Nat.pos_of_ne_zero fun he =>
  hne ((tree.connected.dist_eq_zero_iff.mp he).symm)

private def armSet (tree : T.IsTree) (hub a : V) : Set V :=
  {v | 0 < T.dist hub v ∧ (rootPath tree hub v).getVert 1 = a}

private theorem armSet_first_adj (tree : T.IsTree) {hub a v : V} (hv : v ∈ armSet tree hub a) :
    T.Adj hub a := by
  have len := rootPath_length tree hub v
  have edge := (rootPath tree hub v).adj_getVert_succ (i := 0) (by have := hv.1; omega)
  simpa only [Walk.getVert_zero, Nat.zero_add, hv.2] using edge

private theorem armSet_root (tree : T.IsTree) {hub a : V} (edge : T.Adj hub a) :
    a ∈ armSet tree hub a := by
  have distOne := dist_eq_one_iff_adj.mpr edge
  refine ⟨by omega, ?_⟩
  have len := rootPath_length tree hub a
  exact (rootPath tree hub a).getVert_of_length_le (by omega)

private theorem armSet_prefix (tree : T.IsTree) {hub a v : V}
    (hv : v ∈ armSet tree hub a) {i : ℕ} (ip : 0 < i) (ilen : i ≤ T.dist hub v) :
    (rootPath tree hub v).getVert i ∈ armSet tree hub a := by
  let p := rootPath tree hub v
  have len : p.length = T.dist hub v := rootPath_length tree hub v
  have hlen : i ≤ (rootPath tree hub v).length := by rwa [rootPath_length]
  refine ⟨?_, ?_⟩
  · change 0 < T.dist hub (p.getVert i)
    rw [path_position_depth tree (rootPath_isPath tree hub v) hlen]
    exact ip
  · change (rootPath tree hub (p.getVert i)).getVert 1 = a
    rw [rootPath_prefix tree (rootPath_isPath tree hub v), Walk.take_getVert,
      inf_eq_right.mpr ip]
    exact hv.2

private theorem armSet_depth_injective [Finite V] (tree : T.IsTree) (hub a : V)
    (low : ∀ v, v ≠ hub → (T.neighborSet v).ncard < 3) :
    Set.InjOn (T.dist hub) (armSet tree hub a) := by
  intro x hx y hy same
  let p := rootPath tree hub x
  let q := rootPath tree hub y
  have lp : p.length = T.dist hub x := rootPath_length tree hub x
  have lq : q.length = T.dist hub y := rootPath_length tree hub y
  have lengths : p.length = q.length := lp.trans (same.trans lq.symm)
  have eq := same_arm_prefix tree hub low (p := p) (q := q) (rootPath_isPath tree hub x)
    (rootPath_isPath tree hub y) (hx.2.trans hy.2.symm) p.length le_rfl lengths.le
  have ep : p.getVert p.length = x := p.getVert_length
  have eq' : q.getVert p.length = y := q.getVert_of_length_le lengths.ge
  exact ep.symm.trans (eq.trans eq')

private theorem exists_arm_endpoint [Finite V] (tree : T.IsTree) {hub a : V}
    (edge : T.Adj hub a) :
    ∃ v ∈ armSet tree hub a, ∀ x ∈ armSet tree hub a, T.dist hub x ≤ T.dist hub v := by
  classical
  let S := (Set.toFinite (armSet tree hub a)).toFinset
  have aS : a ∈ S := (Set.Finite.mem_toFinset _).mpr (armSet_root tree edge)
  obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_sup S ⟨a, aS⟩ (T.dist hub)
  refine ⟨v, (Set.Finite.mem_toFinset _).mp hv, fun x hx => ?_⟩
  rw [← he]
  exact Finset.le_sup (f := T.dist hub) ((Set.Finite.mem_toFinset _).mpr hx)

private theorem arm_positions_dist_le (tree : T.IsTree) {hub tip : V}
    (i j : ℕ) :
    T.dist ((rootPath tree hub tip).getVert i) ((rootPath tree hub tip).getVert j) ≤
      if i ≤ j then j - i else i - j := by
  let p := rootPath tree hub tip
  by_cases h : i ≤ j
  · rw [ite_eq_left h]
    let segment := (p.drop i).take (j - i)
    have endEq : (p.drop i).getVert (j - i) = p.getVert j := by
      rw [Walk.drop_getVert, Nat.add_sub_of_le h]
    have le := dist_le (segment.copy rfl endEq)
    rw [Walk.length_copy, Walk.take_length] at le
    exact le.trans inf_le_left
  · rw [ite_eq_right h, SimpleGraph.dist_comm]
    let segment := (p.drop j).take (i - j)
    have endEq : (p.drop j).getVert (i - j) = p.getVert i := by
      rw [Walk.drop_getVert, Nat.add_sub_of_le (le_of_not_ge h)]
    have le := dist_le (segment.copy rfl endEq)
    rw [Walk.length_copy, Walk.take_length] at le
    exact le.trans inf_le_left

private theorem min_position_distance_le (x y L : ℕ) (hy : y ≤ L) :
    (if min x L ≤ y then y - min x L else min x L - y) ≤
      (if x ≤ y then y - x else x - y) := by
  by_cases hx : x ≤ L
  · simp [min_eq_left hx]
  · have hL : L ≤ x := le_of_not_ge hx
    have hxy : ¬x ≤ y := fun he => hx (he.trans hy)
    rw [min_eq_right hL, ite_eq_right hxy]
    split <;> omega

private def ArmModel (legs : List ℕ) := {v : VertexWeightedSpiderBurning.SpiderVertex //
  VertexWeightedSpiderBurning.inSpider legs v}

private def armIndexEquiv (legs : List ℕ) :
    ArmModel legs ≃ Option (Σ j : Fin legs.length, Fin legs[j]) where
  toFun x := match x with
    | ⟨.center, _⟩ => none
    | ⟨.leg j p, h⟩ =>
      let hj := Classical.choose h
      let hp := Classical.choose_spec h
      some ⟨⟨j, hj⟩, ⟨p - 1, show p - 1 < legs[j]'hj by omega⟩⟩
  invFun
    | none => ⟨.center, trivial⟩
    | some ⟨j, p⟩ => ⟨.leg j (p.val+1), ⟨j.isLt, by omega, p.isLt⟩⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | center => rfl
    | leg j p =>
      apply Subtype.ext
      change VertexWeightedSpiderBurning.SpiderVertex.leg j (p-1+1) = .leg j p
      congr 1
      exact Nat.sub_add_cancel (Classical.choose_spec hx).1
  right_inv x := by
    cases x with
    | none => rfl
    | some v =>
      obtain ⟨⟨j, hj⟩, ⟨p, hp⟩⟩ := v
      congr 1

private theorem armModel_card (legs : List ℕ) :
    Nat.card (ArmModel legs) = VertexWeightedSpiderBurning.spiderOrder legs := by
  classical
  rw [Nat.card_congr (armIndexEquiv legs), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_sigma, VertexWeightedSpiderBurning.spiderOrder]
  simp only [Fintype.card_fin]
  rw [add_comm]
  congr 1
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem

private def modelVertex (hub : V) (tip : ℕ → V) (tree : T.IsTree) :
    VertexWeightedSpiderBurning.SpiderVertex → V
  | .center => hub
  | .leg j p => (rootPath tree hub (tip j)).getVert
      (min p (T.dist hub (tip j)))

private theorem modelVertex_dist_le (tree : T.IsTree) (hub : V) (tip : ℕ → V)
    (x y : VertexWeightedSpiderBurning.SpiderVertex)
    (hy : ∀ j p, y = .leg j p → p ≤ T.dist hub (tip j)) :
    T.dist (modelVertex hub tip tree x) (modelVertex hub tip tree y) ≤
      VertexWeightedSpiderBurning.spiderDist x y := by
  have depth (j p : ℕ) :
      T.dist hub (modelVertex hub tip tree (.leg j p)) = min p (T.dist hub (tip j)) := by
    apply path_position_depth tree (rootPath_isPath tree hub (tip j))
    rw [rootPath_length]
    exact min_le_right _ _
  cases x with
  | center =>
    cases y with
    | center => simp [modelVertex, VertexWeightedSpiderBurning.spiderDist]
    | leg j p => exact (depth j p).le.trans (min_le_left _ _)
  | leg j p =>
    cases y with
    | center =>
      rw [SimpleGraph.dist_comm]
      exact (depth j p).le.trans (min_le_left _ _)
    | leg k q =>
      have qle := hy k q rfl
      by_cases eq : j = k
      · subst k
        simp only [modelVertex, VertexWeightedSpiderBurning.spiderDist, ite_true,
          min_eq_left qle]
        exact (arm_positions_dist_le tree (min p (T.dist hub (tip j))) q).trans
          (min_position_distance_le p q _ qle)
      · simp only [VertexWeightedSpiderBurning.spiderDist, ite_eq_right eq]
        have tr := (tree.connected.dist_triangle (u := modelVertex hub tip tree (.leg j p))
          (v := hub) (w := modelVertex hub tip tree (.leg k q)))
        rw [SimpleGraph.dist_comm (u := modelVertex hub tip tree (.leg j p)) (v := hub),
          depth j p, depth k q] at tr
        exact tr.trans (Nat.add_le_add (min_le_left _ _) (min_le_left _ _))

private theorem exists_spider_model [Fintype V] (tree : T.IsTree) (hub : V)
    (low : ∀ v, v ≠ hub → (T.neighborSet v).ncard < 3) :
    ∃ (legs : List ℕ) (f : VertexWeightedSpiderBurning.SpiderVertex → V),
      VertexWeightedSpiderBurning.spiderOrder legs = Fintype.card V ∧
      Function.Surjective (fun x : ArmModel legs => f x.val) ∧
      ∀ x (y : ArmModel legs), T.dist (f x) (f y.val) ≤
        VertexWeightedSpiderBurning.spiderDist x y.val := by
  classical
  let H := T.neighborSet hub
  let : Fintype H := Fintype.ofFinite H
  let e := (Fintype.equivFin H).symm
  choose far farMem farMax using fun j => exists_arm_endpoint (T := T) tree
    (hub := hub) (a := (e j).val) (e j).property
  let L (j : Fin (Fintype.card H)) := T.dist hub (far j)
  let legs := List.ofFn L
  let tip (j : ℕ) := if hj : j < Fintype.card H then far ⟨j, hj⟩ else hub
  let f := modelVertex hub tip tree
  have len : legs.length = Fintype.card H := List.length_ofFn
  have lookup (j : ℕ) (hj : j < legs.length) : legs[j] = T.dist hub (tip j) := by
    have hj' : j < Fintype.card H := len ▸ hj
    rw [show tip j = far ⟨j, hj'⟩ by exact dite_eq_left hj']
    simp only [legs, List.getElem_ofFn, L]
  have tipMem (j : ℕ) (hj : j < legs.length) :
      tip j ∈ armSet tree hub (e ⟨j, len ▸ hj⟩).val := by
    rw [show tip j = far ⟨j, len ▸ hj⟩ by exact dite_eq_left (len ▸ hj)]
    exact farMem ⟨j, len ▸ hj⟩
  let restricted : ArmModel legs → V := fun x => f x.val
  have modelMem (j p : ℕ) (hj : j < legs.length) (pos : 1 ≤ p) (pLe : p ≤ legs[j]) :
      f (.leg j p) ∈ armSet tree hub (e ⟨j, len ▸ hj⟩).val := by
    rw [lookup j hj] at pLe
    change (rootPath tree hub (tip j)).getVert (min p (T.dist hub (tip j))) ∈ _
    rw [min_eq_left pLe]
    exact armSet_prefix tree (tipMem j hj) pos pLe
  have modelDepth (j p : ℕ) (hj : j < legs.length) (pLe : p ≤ legs[j]) :
      T.dist hub (f (.leg j p)) = p := by
    rw [lookup j hj] at pLe
    change T.dist hub ((rootPath tree hub (tip j)).getVert (min p (T.dist hub (tip j)))) = p
    rw [min_eq_left pLe]
    exact path_position_depth tree (rootPath_isPath tree hub (tip j))
      (by rw [rootPath_length]; exact pLe)
  have surj : Function.Surjective restricted := by
    intro v
    by_cases eq : v = hub
    · exact ⟨⟨.center, trivial⟩, eq.symm⟩
    let first := (rootPath tree hub v).getVert 1
    have hv : v ∈ armSet tree hub first := ⟨depth_pos tree eq, rfl⟩
    let a : H := ⟨first, armSet_first_adj tree hv⟩
    let j := e.symm a
    have hj : j.val < legs.length := len.symm ▸ j.isLt
    have tipEq : tip j.val = far j := dite_eq_left j.isLt
    have pLe : T.dist hub v ≤ legs[j.val] := by
      rw [lookup j.val hj, tipEq]
      apply farMax j
      simpa only [j, Equiv.apply_symm_apply] using hv
    refine ⟨⟨.leg j.val (T.dist hub v), ⟨hj, depth_pos tree eq, pLe⟩⟩, ?_⟩
    have ji : j.val < Fintype.card H := j.isLt
    have idx : (⟨j.val, ji⟩ : Fin (Fintype.card H)) = j := Fin.ext rfl
    have mem := modelMem j.val (T.dist hub v) hj (depth_pos tree eq) pLe
    rw [idx] at mem
    exact armSet_depth_injective tree hub (e j).val low mem
      (by simpa only [j, Equiv.apply_symm_apply] using hv) (modelDepth j.val _ hj pLe)
  have inj : Function.Injective restricted := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ eq
    apply Subtype.ext
    cases x with
    | center =>
      cases y with
      | center => rfl
      | leg k q =>
        obtain ⟨hk, hq, hqLe⟩ := hy
        change hub = f (.leg k q) at eq
        have depth := modelDepth k q hk hqLe
        rw [← eq, SimpleGraph.dist_self] at depth
        omega
    | leg j p =>
      obtain ⟨hj, hp, hpLe⟩ := hx
      cases y with
      | center =>
        change f (.leg j p) = hub at eq
        have depth := modelDepth j p hj hpLe
        rw [eq, SimpleGraph.dist_self] at depth
        omega
      | leg k q =>
        obtain ⟨hk, hq, hqLe⟩ := hy
        change f (.leg j p) = f (.leg k q) at eq
        have firstJ := (modelMem j p hj hp hpLe).2
        have firstK := (modelMem k q hk hq hqLe).2
        rw [eq] at firstJ
        have same : (e ⟨j, len ▸ hj⟩).val = (e ⟨k, len ▸ hk⟩).val := firstJ.symm.trans firstK
        have ind := congrArg Fin.val (e.injective (Subtype.ext same))
        have dep := (modelDepth j p hj hpLe).symm.trans
          ((congrArg (T.dist hub) eq).trans (modelDepth k q hk hqLe))
        exact congrArg₂ VertexWeightedSpiderBurning.SpiderVertex.leg ind dep
  refine ⟨legs, f, ?_, surj, ?_⟩
  · rw [← armModel_card, Nat.card_congr (Equiv.ofBijective restricted ⟨inj, surj⟩),
      Nat.card_eq_fintype_card]
  · intro x y
    apply modelVertex_dist_le
    intro j p eq
    have hy := y.property
    rw [eq] at hy
    obtain ⟨hj, _, hp⟩ := hy
    rw [← lookup j hj]
    exact hp

/-- The exact capacity theorem transfers to the admitted activation model. -/
theorem weighted_spider_exact_capacity [Fintype V] (tree : T.IsTree) (hub : V)
    (low : ∀ v, v ≠ hub → (T.neighborSet v).ncard < 3)
    (w : V → ℕ) (positive : ∀ v, 0 < w v) (B : ℕ) (hB : 0 < B)
    (enough : Fintype.card V ≤ VertexWeightedSpiderBurning.cap (maximumDelay w) B) :
    ∃ S : Calendar V, Legal T w S ∧ Completes T w S B := by
  let W := maximumDelay w
  have bounded (v : V) : w v ≤ W := Finset.le_sup (f := w) (Finset.mem_univ v)
  have hW : 0 < W := (positive hub).trans_le (bounded hub)
  obtain ⟨legs, f, order, surj, distance⟩ := exists_spider_model tree hub low
  obtain ⟨seq, len, _, cover⟩ :=
    VertexWeightedSpiderBurning.spider_burn_uniform W hW B hB legs (order.symm ▸ enough)
  let centers (i : Fin B) : V := f seq[Fin.cast len.symm i]
  apply legal_calendar_of_dist_cover T tree.connected w positive W B bounded centers
  intro v
  obtain ⟨y, hy⟩ := surj v
  obtain ⟨i, hi⟩ := cover y.val y.property
  refine ⟨Fin.cast len i, ?_⟩
  have bound := Nat.mul_le_mul_right W (distance seq[i] y)
  have eq : centers (Fin.cast len i) = f seq[i] := rfl
  rw [eq, ← hy]
  exact bound.trans (by simpa only [Fin.val_cast, len] using hi)

theorem weighted_spider_target (V : Type) [Fintype V] (T : SimpleGraph V)
    (tree : T.IsTree) (onlyHub : ∃! hub : V, 3 ≤ (T.neighborSet hub).ncard)
    (w : V → ℕ) (positive : ∀ v, 0 < w v) :
    ∃ S : Calendar V, Legal T w S ∧ Completes T w S
      (Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * (maximumDelay w : ℝ)))) := by
  obtain ⟨hub, _, unique⟩ := onlyHub
  have low (v : V) (ne : v ≠ hub) : (T.neighborSet v).ncard < 3 :=
    Nat.lt_of_not_ge (fun h => ne (unique v h))
  let W := maximumDelay w
  let B := Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * (W : ℝ)))
  have hW : 0 < W := (positive hub).trans_le (Finset.le_sup (f := w) (Finset.mem_univ hub))
  let : Nonempty V := ⟨hub⟩
  have hN : 0 < Fintype.card V := Fintype.card_pos
  have hproduct : (0 : ℝ) < (Fintype.card V : ℝ) * (W : ℝ) := by positivity
  have hsqrt : 0 < Real.sqrt ((Fintype.card V : ℝ) * (W : ℝ)) := Real.sqrt_pos.mpr hproduct
  have hceil : Real.sqrt ((Fintype.card V : ℝ) * (W : ℝ)) ≤ (B : ℝ) := Nat.le_ceil _
  have hB : 0 < B := by exact_mod_cast hsqrt.trans_le hceil
  have hSqReal : (Fintype.card V : ℝ) * (W : ℝ) ≤ (B : ℝ) * (B : ℝ) := by
    nlinarith [Real.sq_sqrt hproduct.le]
  have hSq : Fintype.card V * W ≤ B * B := by exact_mod_cast hSqReal
  exact weighted_spider_exact_capacity tree hub low w positive B hB
    (VertexWeightedSpiderBurning.cap_ge_of_sq W (Fintype.card V) B hW hSq)

end

end YuWeightedBurning
