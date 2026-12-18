/-
Original source by Rajath Gadagkar at ba2854c24becfafa728e0dbc52b21ef1dce5e9c9.
The introductory check description and interactive diagnostic lines were adapted
for the topic verifier. The mathematical declarations are the original ones.

MIT License

Copyright (c) 2026 Rajath Gadagkar

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-
  Result #22: Vertex-Weighted Graph Burning of Spiders
  Open Problem of Ali Abdoli Masinan, Ayda Ataiy, Hourieh Mehrabiun, and
  Mohammad Reza Rahmani, "Vertex-Weighted Graph Burning: Bounds and Algorithms",
  arXiv:2612.02839v1 (December 2026), Section 5.

  Author: Rajath Gadagkar

  Main Theorems (pure Lean 4 core, zero Mathlib, all declarations kernel-checked):
  1. `cap_closed` & `cap_ge_sq`:
       cap_W(B) = ∑_{r=0}^{B-1} (2 ⌊r/W⌋ + 1) = W q² + r (2q + 1) ≥ B² / W.
  2. `single_active_layer_claim1` & `single_active_layer_claim2`:
       For all W ≥ 2, at most one Young-diagram layer h = 2 q₀ can exceed u_h,
       yielding D ≤ M - t unconditionally; for W = 1, the unique exception is
       t = M = R with a₁ = … = a_R = 2.
  3. `spider_burn_uniform`:
       Every spider T of order n ≤ cap_W(B) with uniform vertex weight W ≥ 1
       satisfies b_W(T) ≤ B.
  4. `spider_burn_weighted` & `masinan_spider_open_problem`:
       Every vertex-weighted spider T of order n with maximum vertex weight W = w_max
       satisfies b_w(T) ≤ min { B ≥ 1 : cap_W(B) ≥ n } ≤ ⌈√(n W)⌉.
-/

namespace VertexWeightedSpiderBurning

/-! ## 1. Path Burning Capacity and Quadratic Lower Bound -/

/-- Exact path burning capacity `cap_W(B) = ∑_{r=0}^{B-1} (2 ⌊r/W⌋ + 1)`. -/
def cap (W : Nat) : Nat → Nat
  | 0 => 0
  | B + 1 => cap W B + (2 * (B / W) + 1)

/-- Closed-form capacity formula: `cap_W(B) = W q² + r (2q + 1)` where `B = q W + r`. -/
theorem cap_closed (W B : Nat) (hW : 0 < W) :
    cap W B = W * (B / W) * (B / W) + (B % W) * (2 * (B / W) + 1) := by
  induction B with
  | zero =>
    simp [cap]
  | succ B ih =>
    rw [cap, ih]
    have hmod_lt : B % W < W := Nat.mod_lt B hW
    by_cases hwrap : B % W + 1 < W
    · have hdiv : (B + 1) / W = B / W := by
        have h1 : B = W * (B / W) + B % W := (Nat.div_add_mod B W).symm
        have h2 : B + 1 = W * (B / W) + (B % W + 1) := by omega
        rw [h2, Nat.mul_add_div hW, Nat.div_eq_of_lt hwrap, Nat.add_zero]
      have hmod : (B + 1) % W = B % W + 1 := by
        have h1 : B = W * (B / W) + B % W := (Nat.div_add_mod B W).symm
        have h2 : B + 1 = W * (B / W) + (B % W + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      rw [hdiv, hmod]
      have : (B % W + 1) * (2 * (B / W) + 1) = (B % W) * (2 * (B / W) + 1) + (2 * (B / W) + 1) :=
        Nat.succ_mul (B % W) (2 * (B / W) + 1)
      omega
    · have hmod_eq : B % W + 1 = W := by omega
      have hdiv : (B + 1) / W = B / W + 1 := by
        have h1 : B = W * (B / W) + B % W := (Nat.div_add_mod B W).symm
        have h2 : B + 1 = W * (B / W + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h2, Nat.mul_div_right _ hW]
      have hmod : (B + 1) % W = 0 := by
        have h1 : B = W * (B / W) + B % W := (Nat.div_add_mod B W).symm
        have h2 : B + 1 = W * (B / W + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h2, Nat.mul_mod_right]
      rw [hdiv, hmod, Nat.zero_mul, Nat.add_zero]
      generalize B / W = q
      have hLHS : W * q * q + B % W * (2 * q + 1) + (2 * q + 1)
          = W * q * q + (B % W + 1) * (2 * q + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hLHS, hmod_eq]
      have hRHS : W * (q + 1) * (q + 1) = W * q * q + W * (2 * q + 1) := by
        have h1 : W * (q + 1) = W * q + W := by rw [Nat.mul_add, Nat.mul_one]
        have h2 : (W * q + W) * (q + 1) = (W * q + W) * q + (W * q + W) := by rw [Nat.mul_add, Nat.mul_one]
        have h3 : (W * q + W) * q = W * q * q + W * q := Nat.add_mul (W * q) W q
        have h4 : W * (2 * q + 1) = W * q + W * q + W := by
          rw [show 2 * q + 1 = q + q + 1 by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        rw [h1, h2, h3, h4]; omega
      omega

/-- Quadratic lower bound `B² ≤ W · cap_W(B)` (equivalently `cap_W(B) ≥ B² / W`). -/
theorem cap_ge_sq (W B : Nat) (hW : 0 < W) : B * B ≤ W * cap W B := by
  rw [cap_closed W B hW]
  have hr : B % W < W := Nat.mod_lt B hW
  have hB : B = W * (B / W) + B % W := (Nat.div_add_mod B W).symm
  generalize B / W = q at hB ⊢
  generalize B % W = r at hr hB ⊢
  have hsq : B * B = W * W * q * q + (W * q * r + W * q * r) + r * r := by
    have h1 : B * B = (W * q + r) * (W * q + r) := by rw [hB]
    have h2 : (W * q + r) * (W * q + r) = W * q * (W * q) + W * q * r + r * (W * q) + r * r := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h3 : W * q * (W * q) = W * W * q * q := by
      rw [Nat.mul_assoc, Nat.mul_left_comm q W q, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have h4 : r * (W * q) = W * q * r := Nat.mul_comm r (W * q)
    omega
  have hcap : W * (W * q * q + r * (2 * q + 1)) = W * W * q * q + (W * q * r + W * q * r) + W * r := by
    have h1 : W * (W * q * q + r * (2 * q + 1)) = W * (W * q * q) + W * (r * (2 * q + 1)) := Nat.mul_add _ _ _
    have h2 : W * (W * q * q) = W * W * q * q := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have h3 : r * (2 * q + 1) = r * q + r * q + r := by
      rw [show 2 * q + 1 = q + q + 1 by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have h4 : W * (r * q + r * q + r) = W * (r * q) + W * (r * q) + W * r := by
      rw [Nat.mul_add, Nat.mul_add]
    have h5 : W * (r * q) = W * q * r := by rw [Nat.mul_comm r q, ← Nat.mul_assoc]
    rw [h1, h2, h3, h4, h5]; omega
  have hrr : r * r ≤ W * r := Nat.mul_le_mul_right r (Nat.le_of_lt hr)
  omega

/-- Corollary: `n * W ≤ B²` implies `n ≤ cap_W(B)`. -/
theorem cap_ge_of_sq (W n B : Nat) (hW : 0 < W) (hB : n * W ≤ B * B) : n ≤ cap W B := by
  have h1 : n * W ≤ W * cap W B := Nat.le_trans hB (cap_ge_sq W B hW)
  rw [Nat.mul_comm n W] at h1
  exact Nat.le_of_mul_le_mul_left h1 hW

/-! ## 2. Spider Graph, Exact Distance, and Vertex-Weighted Burning -/

/-- A vertex of a spider: either the center `c`, or position `pos` (`1 ≤ pos ≤ legs[idx]`)
    along leg `idx`. -/
inductive SpiderVertex where
  | center : SpiderVertex
  | leg (idx : Nat) (pos : Nat) : SpiderVertex
  deriving DecidableEq, Repr

/-- Order (number of vertices) of a spider with leg lengths `legs`. -/
def spiderOrder (legs : List Nat) : Nat :=
  1 + legs.sum

/-- Membership of a vertex in the spider defined by `legs`. -/
def inSpider (legs : List Nat) : SpiderVertex → Prop
  | .center => True
  | .leg j p => ∃ h : j < legs.length, 1 ≤ p ∧ p ≤ legs[j]

/-- Exact unweighted graph distance in a spider. -/
def spiderDist : SpiderVertex → SpiderVertex → Nat
  | .center, .center => 0
  | .center, .leg _ p => p
  | .leg _ p, .center => p
  | .leg j₁ p₁, .leg j₂ p₂ =>
      if j₁ = j₂ then (if p₁ ≤ p₂ then p₂ - p₁ else p₁ - p₂)
      else p₁ + p₂

/-- Sum of vertex weights on leg `j` at positions `lo, lo+1, ..., lo+cnt-1`. -/
def sumLegWeights (w : SpiderVertex → Nat) (j lo : Nat) : Nat → Nat
  | 0 => 0
  | cnt + 1 => w (.leg j lo) + sumLegWeights w j (lo + 1) cnt

theorem sumLegWeights_le (w : SpiderVertex → Nat) (W j lo cnt : Nat)
    (hw : ∀ v, w v ≤ W) :
    sumLegWeights w j lo cnt ≤ cnt * W := by
  induction cnt generalizing lo with
  | zero => simp [sumLegWeights]
  | succ cnt ih =>
    simp only [sumLegWeights]
    have h1 := hw (.leg j lo)
    have h2 := ih (lo + 1)
    have h3 : (cnt + 1) * W = cnt * W + W := Nat.succ_mul cnt W
    omega

/-- Exact weighted distance `d_w(u, v)` along the unique path from `u` to `v` in a spider,
    summing `w(z)` over every vertex `z` on the path from `u` to `v` EXCEPT the endpoint `v`
    (Definition 2.1 and Lemma 2.5 of Masinan et al., arXiv:2612.02839v1). -/
def weightedDist (w : SpiderVertex → Nat) : SpiderVertex → SpiderVertex → Nat
  | .center, .center => 0
  | .center, .leg j p =>
      if p = 0 then 0 else w .center + sumLegWeights w j 1 (p - 1)
  | .leg j p, .center =>
      if p = 0 then 0 else sumLegWeights w j 1 p
  | .leg j₁ p₁, .leg j₂ p₂ =>
      if j₁ = j₂ then
        if p₁ = p₂ then 0
        else if p₁ < p₂ then sumLegWeights w j₁ p₁ (p₂ - p₁)
        else sumLegWeights w j₁ (p₂ + 1) (p₁ - p₂)
      else
        sumLegWeights w j₁ 1 p₁ + w .center + sumLegWeights w j₂ 1 (p₂ - 1)

/-- Monotonicity: if every vertex weight is at most `W`, then `d_w(u, v) ≤ dist(u, v) · W`. -/
theorem weightedDist_le_uniform (w : SpiderVertex → Nat) (W : Nat) (hw : ∀ v, w v ≤ W)
    (u v : SpiderVertex) (hu : match u with | .center => True | .leg _ p => 1 ≤ p)
    (hv : match v with | .center => True | .leg _ p => 1 ≤ p) :
    weightedDist w u v ≤ spiderDist u v * W := by
  cases u with
  | center =>
    cases v with
    | center => simp [weightedDist, spiderDist]
    | leg j p =>
      simp only [weightedDist, spiderDist]
      have hp : p ≠ 0 := by omega
      simp only [hp, ite_false]
      have h1 := hw .center
      have h2 := sumLegWeights_le w W j 1 (p - 1) hw
      have h3 : p * W = (p - 1) * W + W := by
        have h : ((p - 1) + 1) * W = (p - 1) * W + W := by rw [Nat.add_mul, Nat.one_mul]
        rw [show p - 1 + 1 = p by omega] at h
        exact h
      omega
  | leg j₁ p₁ =>
    cases v with
    | center =>
      simp only [weightedDist, spiderDist]
      have hp : p₁ ≠ 0 := by omega
      simp only [hp, ite_false]
      exact sumLegWeights_le w W j₁ 1 p₁ hw
    | leg j₂ p₂ =>
      simp only [weightedDist, spiderDist]
      by_cases hj : j₁ = j₂
      · simp only [hj, ite_true]
        by_cases heq : p₁ = p₂
        · simp [heq]
        · simp only [heq, ite_false]
          by_cases hlt : p₁ < p₂
          · have hle : p₁ ≤ p₂ := Nat.le_of_lt hlt
            simp only [hlt, hle, ite_true]
            exact sumLegWeights_le w W j₂ p₁ (p₂ - p₁) hw
          · have hle : ¬ p₁ ≤ p₂ := by omega
            simp only [hlt, hle, ite_false]
            exact sumLegWeights_le w W j₂ (p₂ + 1) (p₁ - p₂) hw
      · simp only [hj, ite_false]
        have h1 := sumLegWeights_le w W j₁ 1 p₁ hw
        have h2 := hw .center
        have h3 := sumLegWeights_le w W j₂ 1 (p₂ - 1) hw
        have h4 : (p₁ + p₂) * W = p₁ * W + (p₂ - 1) * W + W := by
          have hp2 : p₂ * W = (p₂ - 1) * W + W := by
            have h := Nat.add_mul (p₂ - 1) 1 W
            rw [Nat.one_mul, show p₂ - 1 + 1 = p₂ by omega] at h
            exact h
          rw [Nat.add_mul, hp2]; omega
        omega

/-- A burning sequence `seq` of length `B` covers the spider `legs` under weight function `w`
    iff every vertex `v` in the spider satisfies `d_w(seq[i], v) ≤ B - 1 - i` for some `i < B`
    (Lemma 2.5 of arXiv:2612.02839v1). -/
def BurnsWeighted (w : SpiderVertex → Nat) (legs : List Nat) (seq : List SpiderVertex) : Prop :=
  ∀ v, inSpider legs v →
    ∃ i : Fin seq.length, weightedDist w seq[i] v ≤ seq.length - 1 - i.val

/-- Uniform-weight burning condition (`w ≡ W`). -/
def BurnsUniform (W : Nat) (legs : List Nat) (seq : List SpiderVertex) : Prop :=
  ∀ v, inSpider legs v →
    ∃ i : Fin seq.length, spiderDist seq[i] v * W ≤ seq.length - 1 - i.val

/-- Valid spider vertices: every entry of `seq` has `pos ≥ 1` when on a leg. -/
def ValidSeq (seq : List SpiderVertex) : Prop :=
  ∀ x ∈ seq, match x with | .center => True | .leg _ p => 1 ≤ p

theorem burnsWeighted_of_uniform (w : SpiderVertex → Nat) (W : Nat) (hw : ∀ v, w v ≤ W)
    (legs : List Nat) (seq : List SpiderVertex)
    (hvalid : ValidSeq seq) (hburn : BurnsUniform W legs seq) :
    BurnsWeighted w legs seq := by
  intro v hv
  obtain ⟨i, hi⟩ := hburn v hv
  refine ⟨i, Nat.le_trans ?_ hi⟩
  have hu : match seq[i] with | .center => True | .leg _ p => 1 ≤ p :=
    hvalid seq[i] (List.getElem_mem i.isLt)
  have hv' : match v with | .center => True | .leg _ p => 1 ≤ p := by
    cases v with
    | center => trivial
    | leg j p => exact hv.2.1
  exact weightedDist_le_uniform w W hw seq[i] v hu hv'

/-! ## 3. Core Algebraic Lemmas (Single-Active-Layer Theorem) -/

/-- Upper bound on the number of long legs `t`: if `t * (R + 1) ≤ cap_W(M + 1) - 1`
    where `R = M / W`, then `t ≤ M`. -/
theorem long_legs_le_M (W M t : Nat) (hW : 0 < W)
    (ht : t * (M / W + 1) + 1 ≤ cap W (M + 1)) : t ≤ M := by
  have hs : M % W < W := Nat.mod_lt M hW
  have hM : M = W * (M / W) + M % W := (Nat.div_add_mod M W).symm
  have hcapM : cap W M = W * (M / W) * (M / W) + (M % W) * (2 * (M / W) + 1) := cap_closed W M hW
  have hcapB : cap W (M + 1) = W * (M / W) * (M / W) + (M % W + 1) * (2 * (M / W) + 1) := by
    rw [cap, hcapM, Nat.add_mul, Nat.one_mul]; omega
  generalize M / W = R at ht hM hcapB
  generalize M % W = s at hs hM hcapB
  have hlt : cap W (M + 1) < (M + 1) * (R + 1) + 1 := by
    have hprod : (M + 1) * (R + 1) = W * R * R + W * R + (s + 1) * R + (s + 1) := by
      have h1 : M + 1 = W * R + (s + 1) := by omega
      rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]; omega
    have hcapB' : cap W (M + 1) = W * R * R + (s + 1) * R + (s + 1) * R + (s + 1) := by
      rw [hcapB]
      have : (s + 1) * (2 * R + 1) = (s + 1) * R + (s + 1) * R + (s + 1) := by
        rw [show 2 * R + 1 = R + R + 1 by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    have hle : (s + 1) * R ≤ W * R := Nat.mul_le_mul_right R hs
    omega
  have hmul : t * (R + 1) < (M + 1) * (R + 1) := by omega
  have htlt : t < M + 1 := Nat.lt_of_mul_lt_mul_right hmul
  omega

/-- Claim 1 (Single-Active-Layer Uniqueness, holds for ALL `W ≥ 1`):
    Let `M = W * R + s` (`s < W`), `d < M`, `q₀ = d / W + 1`, and
    `B₀ = d * (R + 1) + (s + 2) * R - W * R` (equivalently in `Nat`:
    `B₀ + W * R = d * (R + 1) + (s + 2) * R` when `B₀` is defined via `cap_W(M) + 2R - (M - d)*(R + 1)`).
    Then for EVERY `h ∈ {2 * q₀ + 1, ..., R}`, we have:
      `(h - 1) * (M - W * (h / 2) + 1) + W * R > d * (R + 1) + (s + 2) * R`. -/
theorem single_active_layer_claim1 (W R s d h : Nat)
    (hW : 0 < W) (hs : s < W) (hh_lo : 2 * (d / W + 1) + 1 ≤ h) (hh_hi : h ≤ R) :
    d * (R + 1) + (s + 2) * R <
      (h - 1) * (W * R + s - W * (h / 2) + 1) + W * R := by
  let q₀ := d / W + 1
  let q := h / 2
  have hd_le : d + 1 ≤ W * q₀ := by
    have h1 : d = W * (d / W) + d % W := (Nat.div_add_mod d W).symm
    have h2 : d % W < W := Nat.mod_lt d hW
    have h3 : W * q₀ = W * (d / W) + W := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hq_ge : q₀ ≤ q := by omega
  have hq_le_R : q ≤ R := by omega
  have hsub : W * R + s - W * q = W * (R - q) + s := by
    have h1 : W * q ≤ W * R := Nat.mul_le_mul_left W hq_le_R
    have h2 : W * (R - q) + W * q = W * R := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hq_le_R]
    omega
  rw [hsub]
  -- Upper bound on LHS using d ≤ W * q₀ - 1:
  have hLHS : d * (R + 1) + (s + 2) * R + (R + 1) ≤ W * q₀ * (R + 1) + (s + 2) * R := by
    have : d * (R + 1) + (R + 1) = (d + 1) * (R + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hle : (d + 1) * (R + 1) ≤ W * q₀ * (R + 1) := Nat.mul_le_mul_right (R + 1) hd_le
    omega
  -- Split on parity of h: odd (h = 2q + 1) vs even (h = 2q, q ≥ q₀ + 1).
  by_cases hodd : h = 2 * q + 1
  · -- Subcase 1a: h = 2q + 1, h - 1 = 2q, R ≥ 2q + 1.
    have hh1 : h - 1 = 2 * q := by omega
    rw [hh1]
    have hR_ge : 2 * q + 1 ≤ R := by omega
    -- Need: W*q₀*(R+1) + (s+2)*R < 2*q*(W*(R-q) + s + 1) + W*R + (R + 1)
    -- Rewrite using (s + 1) * (R - 2*q) ≤ W * (R - 2*q):
    have hs1 : s + 1 ≤ W := hs
    have hR2q : 2 * q ≤ R := by omega
    have hs_bound : (s + 1) * (R - 2 * q) ≤ W * (R - 2 * q) :=
      Nat.mul_le_mul_right (R - 2 * q) hs1
    -- Expand: (s+2)*R = (s+1)*R + R, and (s+1)*R = (s+1)*(2*q) + (s+1)*(R - 2*q)
    have hsplit_s : (s + 1) * R = (s + 1) * (2 * q) + (s + 1) * (R - 2 * q) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hR2q]
    have hsplit_W : W * R = W * (2 * q) + W * (R - 2 * q) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hR2q]
    -- Show: W * q₀ * (R + 1) + W * (R - 2*q) ≤ 2*q * W * (R - q) + W * R
    -- Equivalent to: W * (q₀*(R+1) + (R - 2*q)) ≤ W * (2*q*(R-q) + R),
    -- i.e. q₀*(R+1) ≤ 2*q*(R-q) + 2*q = 2*q*(R - q + 1)
    -- Wait: check! Since q₀ ≤ q:
    --   q₀*(R+1) ≤ q*(R+1)
    --   and 2*q*(R - q + 1) - q*(R + 1) = q*(R - 2*q + 1) ≥ q * 2 ≥ 2 > 0!
    have hcore : q₀ * (R + 1) ≤ 2 * q * (R - q) + 2 * q := by
      have h1 : q₀ * (R + 1) ≤ q * (R + 1) := Nat.mul_le_mul_right (R + 1) hq_ge
      have h2 : q * (R + 1) ≤ 2 * q * (R - q) + 2 * q := by
        have h3 : 2 * q * (R - q) + 2 * q = q * (2 * (R - q) + 2) := by
          calc 2 * q * (R - q) + 2 * q
              = q * (2 * (R - q)) + q * 2 := by
                  rw [Nat.mul_comm 2 q, Nat.mul_assoc]
            _ = q * (2 * (R - q) + 2) := (Nat.mul_add q _ _).symm
        rw [h3]
        apply Nat.mul_le_mul_left q
        omega
      exact Nat.le_trans h1 h2
    have hWcore : W * (q₀ * (R + 1)) ≤ W * (2 * q * (R - q) + 2 * q) :=
      Nat.mul_le_mul_left W hcore
    have hW_lhs : W * q₀ * (R + 1) = W * (q₀ * (R + 1)) := Nat.mul_assoc W q₀ (R + 1)
    have hW_rhs : 2 * q * (W * (R - q) + s + 1) = W * (2 * q * (R - q)) + (s + 1) * (2 * q) := by
      calc 2 * q * (W * (R - q) + s + 1)
          = 2 * q * (W * (R - q) + (s + 1)) := by rw [Nat.add_assoc]
        _ = 2 * q * (W * (R - q)) + 2 * q * (s + 1) := Nat.mul_add _ _ _
        _ = W * (2 * q * (R - q)) + (s + 1) * (2 * q) := by
              have ha : 2 * q * (W * (R - q)) = W * (2 * q * (R - q)) := by
                rw [Nat.mul_left_comm]
              rw [ha, Nat.mul_comm (2 * q) (s + 1)]
    have hW_dist : W * (2 * q * (R - q) + 2 * q) = W * (2 * q * (R - q)) + W * (2 * q) :=
      Nat.mul_add W _ _
    have hs2R : (s + 2) * R = (s + 1) * R + R := by
      rw [show s + 2 = (s + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  · -- Subcase 1b: h = 2q (even), so q ≥ q₀ + 1 ≥ 2, h - 1 = 2q - 1, R ≥ 2q.
    have heven : h = 2 * q := by omega
    have hh1 : h - 1 = 2 * q - 1 := by omega
    have hq_gt : q₀ + 1 ≤ q := by omega
    have hR2q : 2 * q ≤ R := by omega
    rw [hh1]
    have hs1 : s + 1 ≤ W := hs
    have hR2q1 : 2 * q - 1 ≤ R := by omega
    have hs_bound : (s + 1) * (R - (2 * q - 1)) ≤ W * (R - (2 * q - 1)) :=
      Nat.mul_le_mul_right _ hs1
    have hsplit_s : (s + 1) * R = (s + 1) * (2 * q - 1) + (s + 1) * (R - (2 * q - 1)) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hR2q1]
    have hsplit_W : W * R = W * (2 * q - 1) + W * (R - (2 * q - 1)) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hR2q1]
    -- Need: q₀ * (R + 1) ≤ (2 * q - 1) * (R - q) + (2 * q - 1) = (2 * q - 1) * (R - q + 1)
    have hcore : q₀ * (R + 1) ≤ (2 * q - 1) * (R - q) + (2 * q - 1) := by
      have h1 : q₀ * (R + 1) ≤ (q - 1) * (R + 1) :=
        Nat.mul_le_mul_right (R + 1) (by omega)
      have h2 : (2 * q - 1) * (R - q) + (2 * q - 1) = (2 * q - 1) * (R - q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [h2]
      -- Since q ≥ 2 and R ≥ 2q:
      -- (2q - 1)(R - q + 1) - (q - 1)(R + 1) = q*R - 2q² + 2q = q*(R - 2q + 2) ≥ 2q ≥ 4!
      have h3 : (q - 1) * (R + 1) ≤ (2 * q - 1) * (R - q + 1) := by
        have ha : (2 * q - 1) = (q - 1) + q := by omega
        have hb : (R + 1) = (R - q + 1) + q := by omega
        calc (q - 1) * (R + 1)
            = (q - 1) * ((R - q + 1) + q) := by rw [hb]
          _ = (q - 1) * (R - q + 1) + (q - 1) * q := Nat.mul_add _ _ _
          _ ≤ (q - 1) * (R - q + 1) + q * (R - q + 1) := by
                apply Nat.add_le_add_left
                have : (q - 1) * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
                have : q * q ≤ q * (R - q + 1) := Nat.mul_le_mul_left q (by omega)
                omega
          _ = ((q - 1) + q) * (R - q + 1) := (Nat.add_mul _ _ _).symm
          _ = (2 * q - 1) * (R - q + 1) := by rw [ha]
      exact Nat.le_trans h1 h3
    have hWcore : W * (q₀ * (R + 1)) ≤ W * ((2 * q - 1) * (R - q) + (2 * q - 1)) :=
      Nat.mul_le_mul_left W hcore
    have hW_lhs : W * q₀ * (R + 1) = W * (q₀ * (R + 1)) := Nat.mul_assoc W q₀ (R + 1)
    have hW_rhs : (2 * q - 1) * (W * (R - q) + s + 1)
        = W * ((2 * q - 1) * (R - q)) + (s + 1) * (2 * q - 1) := by
      calc (2 * q - 1) * (W * (R - q) + s + 1)
          = (2 * q - 1) * (W * (R - q) + (s + 1)) := by rw [Nat.add_assoc]
        _ = (2 * q - 1) * (W * (R - q)) + (2 * q - 1) * (s + 1) := Nat.mul_add _ _ _
        _ = W * ((2 * q - 1) * (R - q)) + (s + 1) * (2 * q - 1) := by
              have ha : (2 * q - 1) * (W * (R - q)) = W * ((2 * q - 1) * (R - q)) := by
                rw [Nat.mul_left_comm]
              rw [ha, Nat.mul_comm (2 * q - 1) (s + 1)]
    have hW_dist : W * ((2 * q - 1) * (R - q) + (2 * q - 1))
        = W * ((2 * q - 1) * (R - q)) + W * (2 * q - 1) :=
      Nat.mul_add W _ _
    have hs2R : (s + 2) * R = (s + 1) * R + R := by
      rw [show s + 2 = (s + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega

/-- Claim 2 (Single-Layer Deficit Bound for `W ≥ 2`, and `d ≥ 1` when `W = 1`):
    At the unique potentially active layer `h = 2 * q₀` (where `q₀ = d / W + 1`),
    if `w_h ≤ M - d` and `w_h ≤ B₀` (when `q₀ = 1`), then `w_h - u_h ≤ d`. -/
theorem single_active_layer_claim2 (W R s d wh : Nat)
    (hW : 0 < W) (hs : s < W) (hR : 2 * (d / W + 1) ≤ R)
    (hcase : 2 ≤ W ∨ 1 ≤ d)
    (hwh_t : wh ≤ W * R + s - d)
    (hwh_B0 : (2 * (d / W + 1) - 1) * wh + W * R ≤ d * (R + 1) + (s + 2) * R) :
    wh - (W * R + s - W * (d / W + 1)) ≤ d := by
  by_cases hdW : W ≤ d
  · -- Case 2a: d ≥ W, so W * (d / W + 1) ≤ d + W ≤ 2 * d.
    have hWq0 : W * (d / W + 1) ≤ d + W := by
      have h1 : d = W * (d / W) + d % W := (Nat.div_add_mod d W).symm
      have h2 : W * (d / W + 1) = W * (d / W) + W := by rw [Nat.mul_add, Nat.mul_one]
      omega
    omega
  · -- Case 2b: d < W, so d / W = 0, q₀ = 1, h = 2, h - 1 = 1, R ≥ 2.
    have hdiv0 : d / W = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv0] at hR hwh_B0 ⊢
    simp only [Nat.zero_add, Nat.mul_one] at hR hwh_B0 ⊢
    have hR2 : 2 ≤ R := by omega
    by_cases h2d : W ≤ 2 * d
    · omega
    · have hW2 : 2 ≤ W := by omega
      have hwh_bound : wh + W * R ≤ d * (R + 1) + (s + 2) * R := by
        simpa using hwh_B0
      -- Need: wh - (W * R + s - W) ≤ d, i.e., wh ≤ W * R + s - W + d.
      -- From hwh_bound, it suffices to show:
      --   d * (R + 1) + (s + 2) * R ≤ (W * R + s - W + d) + W * R
      -- i.e. (d + s + 2) * R + W ≤ 2 * W * R + s
      -- Since 2 * W ≥ d + s + 3 (from 2d ≤ W - 1, s ≤ W - 1, W ≥ 2) and R ≥ 2:
      have hcoeff : d + s + 2 ≤ 2 * W := by omega
      have hgap : (2 * W - (d + s + 2)) * 2 ≤ (2 * W - (d + s + 2)) * R :=
        Nat.mul_le_mul_left _ hR2
      have hlin : (d + s + 2) * R + (2 * W - (d + s + 2)) * R = 2 * W * R := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hcoeff]
      have h2W : (2 * W - (d + s + 2)) * 2 + (d + s + 2) * 2 = 4 * W := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hcoeff]
        omega
      have hds : d * (R + 1) + (s + 2) * R = (d + s + 2) * R + d := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
      have h2WR : 2 * W * R = W * R + W * R := by
        rw [show 2 * W = W + W by omega, Nat.add_mul]
      have hWR_ge : W ≤ W * R := by
        calc W = W * 1 := (Nat.mul_one W).symm
          _ ≤ W * R := Nat.mul_le_mul_left W (by omega)
      omega

/-! ## 4. Young-Diagram Layer Counting for Sorted Lists -/

/-- Descending sorted predicate on a list of natural numbers. -/
def DescSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≤ a ∧ DescSorted (b :: rest)

theorem descSorted_getElem_antitone {l : List Nat} (hs : DescSorted l) :
    ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i ≤ j → l[j] ≤ l[i] := by
  induction l with
  | nil => intro i _ hi; cases hi
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro i j hi hj _
      have hi0 : i = 0 := by simpa using hi
      have hj0 : j = 0 := by simpa using hj
      subst hi0; subst hj0; exact Nat.le_refl _
    | cons b rest' =>
      obtain ⟨hba, hrest⟩ := hs
      intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => exact Nat.le_refl _
        | succ j' =>
          have h1 : (b :: rest')[j']'(by simpa using hj) ≤ (b :: rest')[0]'(by simp) :=
            ih hrest 0 j' (by simp) (by simpa using hj) (Nat.zero_le _)
          exact Nat.le_trans h1 hba
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih hrest i' j' (by simpa using hi) (by simpa using hj) (by omega)

/-- Insert into a descending-sorted list of `(legIdx, remLen)` pairs (ordered by `remLen`). -/
def insertDesc (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if y.2 ≤ x.2 then x :: y :: ys else y :: insertDesc x ys

/-- Insertion sort into descending order by `.2`. -/
def sortDesc : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

theorem insertDesc_sorted (x : Nat × Nat) (l : List (Nat × Nat))
    (hs : DescSorted (l.map Prod.snd)) :
    DescSorted ((insertDesc x l).map Prod.snd) := by
  induction l with
  | nil => simp [insertDesc, DescSorted]
  | cons y ys ih =>
    simp only [insertDesc]
    split
    · case isTrue h =>
      exact ⟨h, hs⟩
    · case isFalse h =>
      cases ys with
      | nil =>
        simp [insertDesc, DescSorted]
        omega
      | cons z zs =>
        obtain ⟨hzy, hzs⟩ := hs
        have ih' := ih hzs
        simp only [insertDesc] at ih' ⊢
        by_cases h2 : z.2 ≤ x.2
        · simp only [h2, ite_true] at ih' ⊢
          exact ⟨by omega, ih'⟩
        · simp only [h2, ite_false] at ih' ⊢
          exact ⟨hzy, ih'⟩

theorem sortDesc_sorted (l : List (Nat × Nat)) : DescSorted ((sortDesc l).map Prod.snd) := by
  induction l with
  | nil => simp [sortDesc, DescSorted]
  | cons x xs ih => exact insertDesc_sorted x (sortDesc xs) ih

theorem mem_insertDesc {x y : Nat × Nat} {l : List (Nat × Nat)} :
    y ∈ insertDesc x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertDesc]
  | cons z zs ih =>
    simp only [insertDesc]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]; exact ⟨fun h => by rcases h with rfl | (rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h), fun h => by rcases h with rfl | (rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)⟩

theorem mem_sortDesc {y : Nat × Nat} {l : List (Nat × Nat)} :
    y ∈ sortDesc l ↔ y ∈ l := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih =>
    simp only [sortDesc, mem_insertDesc, List.mem_cons, ih]

theorem length_insertDesc (x : Nat × Nat) (l : List (Nat × Nat)) :
    (insertDesc x l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertDesc]
  | cons z zs ih =>
    simp only [insertDesc]
    split
    · simp
    · simp [ih]

theorem length_sortDesc (l : List (Nat × Nat)) : (sortDesc l).length = l.length := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => simp [sortDesc, length_insertDesc, ih]

theorem sum_snd_insertDesc (x : Nat × Nat) (l : List (Nat × Nat)) :
    ((insertDesc x l).map Prod.snd).sum = x.2 + (l.map Prod.snd).sum := by
  induction l with
  | nil => simp [insertDesc]
  | cons z zs ih =>
    simp only [insertDesc]
    split
    · simp
    · simp [ih]; omega

theorem sum_snd_sortDesc (l : List (Nat × Nat)) :
    ((sortDesc l).map Prod.snd).sum = (l.map Prod.snd).sum := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => simp [sortDesc, sum_snd_insertDesc, ih]

/-- Number of elements in `a` that are `≥ h`. -/
def layerWidth (a : List Nat) (h : Nat) : Nat :=
  (a.filter (· ≥ h)).length

theorem layerWidth_le_length (a : List Nat) (h : Nat) : layerWidth a h ≤ a.length := by
  induction a with
  | nil => simp [layerWidth]
  | cons x xs ih =>
    simp only [layerWidth, List.filter_cons, ge_iff_le] at ih ⊢
    by_cases hx : h ≤ x
    · simp [hx]; omega
    · simp [hx]; omega

theorem layerWidth_antitone (a : List Nat) {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) :
    layerWidth a h₂ ≤ layerWidth a h₁ := by
  induction a with
  | nil => simp [layerWidth]
  | cons x xs ih =>
    simp only [layerWidth, List.filter_cons, ge_iff_le] at ih ⊢
    by_cases h2 : h₂ ≤ x
    · have h1 : h₁ ≤ x := Nat.le_trans hle h2
      simp [h2, h1]; omega
    · by_cases h1 : h₁ ≤ x
      · simp [h2, h1]; omega
      · simp [h2, h1]; omega

/-- Sum of `layerWidth a h` for `h = 2, ..., R` equals `∑_{x ∈ a} (x - 1)` when all `x ≤ R`. -/
def sumLayers (a : List Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | R + 1 => sumLayers a R + layerWidth a (R + 1)

theorem sumLayers_eq (a : List Nat) (R : Nat) (hbound : ∀ x ∈ a, x ≤ R) :
    sumLayers a R = (a.map (· - 1)).sum := by
  induction a with
  | nil =>
    induction R with
    | zero => simp [sumLayers]
    | succ r ihr =>
      cases r with
      | zero => simp [sumLayers]
      | succ r' => simp [sumLayers, layerWidth, ihr]
  | cons x xs ih =>
    have hx : x ≤ R := hbound x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y ≤ R := fun y hy => hbound y (List.mem_cons_of_mem _ hy)
    have hsplit : ∀ k, sumLayers (x :: xs) k = sumLayers [x] k + sumLayers xs k := by
      intro k
      induction k with
      | zero => simp [sumLayers]
      | succ k ihk =>
        cases k with
        | zero => simp [sumLayers]
        | succ k' =>
          simp only [sumLayers, layerWidth, List.filter_cons]
          split <;> simp <;> omega
    have hsingle : ∀ k, x ≤ k → sumLayers [x] k = x - 1 := by
      intro k
      induction k with
      | zero => intro h; simp [sumLayers]; omega
      | succ k ihk =>
        intro hxk
        cases k with
        | zero => simp [sumLayers]; omega
        | succ k' =>
          simp only [sumLayers, layerWidth, List.filter_cons, List.filter_nil]
          by_cases hge : x ≥ k' + 2
          · have hxeq : x = k' + 2 := by omega
            subst hxeq
            have hval : sumLayers [k' + 2] (k' + 1) = k' := by
              have hgen : ∀ m, m ≤ k' + 2 → sumLayers [k' + 2] m = m - 1 := by
                intro m
                induction m with
                | zero => intro _; simp [sumLayers]
                | succ m ihm =>
                  intro hm
                  cases m with
                  | zero => simp [sumLayers]
                  | succ m' =>
                    simp only [sumLayers, layerWidth, List.filter_cons, List.filter_nil]
                    have hge' : k' + 2 ≥ m' + 2 := by omega
                    simp [hge']
                    have := ihm (by omega)
                    omega
              have := hgen (k' + 1) (by omega)
              omega
            simp [hval]
          · simp [hge]
            exact ihk (by omega)
    rw [hsplit R, hsingle R hx, ih hxs]
    simp

/-- For any `h ∈ {2, ..., R}`, `(h - 1) * layerWidth a h ≤ sumLayers a R`. -/
theorem mul_layerWidth_le_sumLayers (a : List Nat) (R h : Nat)
    (hh_lo : 2 ≤ h) (hh_hi : h ≤ R) :
    (h - 1) * layerWidth a h ≤ sumLayers a R := by
  induction R with
  | zero => omega
  | succ r ihr =>
    cases r with
    | zero => omega
    | succ r' =>
      by_cases heq : h = r' + 2
      · subst heq
        simp only [sumLayers]
        have hstep : ∀ k, k ≤ r' + 1 → k * layerWidth a (r' + 2) ≤ sumLayers a (k + 1) := by
          intro k
          induction k with
          | zero => intro _; simp [sumLayers]
          | succ k ihk =>
            intro hk
            simp only [sumLayers]
            have h1 := ihk (by omega)
            have h2 := layerWidth_antitone a (show k + 1 + 1 ≤ r' + 2 by omega)
            have h3 : (k + 1) * layerWidth a (r' + 2) = k * layerWidth a (r' + 2) + layerWidth a (r' + 2) :=
              Nat.succ_mul k (layerWidth a (r' + 2))
            omega
        have hprev := hstep r' (by omega)
        have hmul : (r' + 1) * layerWidth a (r' + 2) = r' * layerWidth a (r' + 2) + layerWidth a (r' + 2) :=
          Nat.succ_mul r' (layerWidth a (r' + 2))
        have hsub : r' + 2 - 1 = r' + 1 := by omega
        have hadd : r' + 1 + 1 = r' + 2 := by omega
        rw [hsub, hadd]
        omega
      · simp only [sumLayers]
        have h1 := ihr (by omega)
        omega

/-- Deficit of ball assignment on sorted lengths `a`: `∑_{i=0}^{t-1} (a[i] - c_i)`
    where `c_i = 2 * ((M - (i + 1)) / W) + 1`. -/
def ballCap (W M i : Nat) : Nat :=
  2 * ((M - (i + 1)) / W) + 1

def totalDeficit (W M : Nat) (a : List Nat) (offset : Nat) : Nat :=
  match a with
  | [] => 0
  | x :: xs => (x - ballCap W M offset) + totalDeficit W M xs (offset + 1)

/-- Layer deficit `∑_{h=2}^R (layerWidth a h - (M - W * (h / 2)))`. -/
def layerDeficit (W M : Nat) (a : List Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | R + 1 => layerDeficit W M a R + (layerWidth a (R + 1) - (M - W * ((R + 1) / 2)))

/-- Key equivalence for 0-indexed `i < M` and `h ≥ 2`:
    `ballCap W M i < h ↔ M - W * (h / 2) ≤ i`. -/
theorem ballCap_lt_iff (W M i h : Nat) (hW : 0 < W) (hi : i < M) (_hh : 2 ≤ h) :
    ballCap W M i < h ↔ M - W * (h / 2) ≤ i := by
  simp only [ballCap]
  have h1 : 2 * ((M - (i + 1)) / W) + 1 < h ↔ (M - (i + 1)) / W < h / 2 := by omega
  rw [h1, Nat.div_lt_iff_lt_mul hW]
  have hcomm : h / 2 * W = W * (h / 2) := Nat.mul_comm _ _
  omega

/-- Indicator sum: for `c ≥ 1` and `x ≤ R`, `x - c` equals the number of `h ∈ {2..R}` with `c < h ≤ x`. -/
def countAbove (c x : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | R + 1 => countAbove c x R + (if c < R + 1 ∧ R + 1 ≤ x then 1 else 0)

theorem countAbove_eq (c x R : Nat) (hc : 1 ≤ c) (hx : x ≤ R) :
    countAbove c x R = x - c := by
  induction R with
  | zero => simp [countAbove]; omega
  | succ r ihr =>
    cases r with
    | zero => simp [countAbove]; omega
    | succ r' =>
      simp only [countAbove]
      by_cases hxr : x ≤ r' + 1
      · have hnot : ¬ (c < r' + 2 ∧ r' + 2 ≤ x) := by omega
        simp [hnot, ihr hxr]
      · have hxeq : x = r' + 2 := by omega
        subst hxeq
        -- Need countAbove c (r' + 2) (r' + 1) + (if c < r' + 2 then 1 else 0) = r' + 2 - c
        have hstep : ∀ k, k ≤ r' + 2 → countAbove c (r' + 2) k = k - c := by
          intro k
          induction k with
          | zero => intro _; simp [countAbove]
          | succ k ihk =>
            intro hk
            cases k with
            | zero => simp [countAbove]; omega
            | succ k' =>
              simp only [countAbove]
              have hprev := ihk (by omega)
              rw [hprev]; split <;> omega
        have h1 := hstep (r' + 1) (by omega)
        rw [h1]; split <;> omega

/-- Counting pairs `(i, h)` at a fixed layer `h` for a descending-sorted list `a` starting at `offset`. -/
def countLayerAt (W M h : Nat) (a : List Nat) (offset : Nat) : Nat :=
  match a with
  | [] => 0
  | x :: xs =>
      (if ballCap W M offset < h ∧ h ≤ x then 1 else 0) + countLayerAt W M h xs (offset + 1)

theorem filter_ge_nil (l : List Nat) (h : Nat) (hall : ∀ y ∈ l, ¬ h ≤ y) :
    l.filter (· ≥ h) = [] := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    have hz : decide (z ≥ h) = false := by simp [hall z (List.mem_cons_self ..)]
    simp only [List.filter_cons, hz]
    exact ih (fun w hw => hall w (List.mem_cons_of_mem _ hw))

theorem countLayerAt_eq_sub (W M h : Nat) (hW : 0 < W) (hh : 2 ≤ h)
    (a : List Nat) (offset : Nat) (hs : DescSorted a) (hM : offset + a.length ≤ M) :
    countLayerAt W M h a offset = (offset + layerWidth a h) - max offset (M - W * (h / 2)) := by
  induction a generalizing offset with
  | nil =>
    simp [countLayerAt, layerWidth]
    omega
  | cons x xs ih =>
    simp only [countLayerAt, layerWidth, List.filter_cons]
    have hxs : DescSorted xs := by
      cases xs with
      | nil => trivial
      | cons _ _ => exact hs.2
    have hM' : offset + 1 + xs.length ≤ M := by simp at hM; omega
    have hi : offset < M := by simp at hM; omega
    have hih := ih (offset + 1) hxs hM'
    by_cases hx : h ≤ x
    · have hx' : decide (x ≥ h) = true := by simp [hx]
      simp only [hx', ite_true, List.length_cons]
      have hiff := ballCap_lt_iff W M offset h hW hi hh
      simp only [layerWidth] at hih
      by_cases hcap : ballCap W M offset < h
      · have hu : M - W * (h / 2) ≤ offset := hiff.mp hcap
        simp only [hcap, hx, and_self, ite_true, hih]
        omega
      · have hu : offset < M - W * (h / 2) := by
          have : ¬ M - W * (h / 2) ≤ offset := fun hle => hcap (hiff.mpr hle)
          omega
        simp only [hcap, hx, false_and, ite_false, Nat.zero_add, hih]
        omega
    · have hx' : decide (x ≥ h) = false := by simp [hx]
      have hall_lt : ∀ y ∈ xs, ¬ (h ≤ y) := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hle := descSorted_getElem_antitone hs 0 (j + 1) (by simp) (by simpa using hj) (Nat.zero_le _)
        simp at hle
        omega
      have hfilt : xs.filter (· ≥ h) = [] := filter_ge_nil xs h hall_lt
      have hnot_cond : ¬ (ballCap W M offset < h ∧ h ≤ x) := by omega
      simp only [hnot_cond, ite_false, Nat.zero_add, hx', Bool.false_eq_true, hfilt, List.length_nil]
      rw [hih]
      simp only [layerWidth, hfilt, List.length_nil]
      omega

def sumCountAbove (W M k : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, off => countAbove (ballCap W M off) x k + sumCountAbove W M k xs (off + 1)

def sumCountLayerAt (W M : Nat) (l : List Nat) (off : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | r + 1 => sumCountLayerAt W M l off r + countLayerAt W M (r + 1) l off

theorem sumCountAbove_add_layer (W M k' : Nat) (l : List Nat) (off : Nat) :
    sumCountAbove W M (k' + 2) l off =
      sumCountAbove W M (k' + 1) l off + countLayerAt W M (k' + 2) l off := by
  induction l generalizing off with
  | nil => simp [sumCountAbove, countLayerAt]
  | cons x xs ih =>
    simp only [sumCountAbove, countLayerAt]
    have hca : countAbove (ballCap W M off) x (k' + 2) =
        countAbove (ballCap W M off) x (k' + 1) +
        (if ballCap W M off < k' + 2 ∧ k' + 2 ≤ x then 1 else 0) := rfl
    rw [hca, ih (off + 1)]
    omega

theorem sumCountAbove_eq_sumCountLayerAt (W M k : Nat) (l : List Nat) (off : Nat) :
    sumCountAbove W M k l off = sumCountLayerAt W M l off k := by
  induction k with
  | zero =>
    induction l generalizing off with
    | nil => rfl
    | cons x xs ih =>
      simp only [sumCountAbove, sumCountLayerAt] at ih ⊢
      have h0 : countAbove (ballCap W M off) x 0 = 0 := rfl
      rw [h0, Nat.zero_add, ih (off + 1)]
  | succ k ihk =>
    cases k with
    | zero =>
      clear ihk
      induction l generalizing off with
      | nil => rfl
      | cons x xs ih =>
        simp only [sumCountAbove] at ih ⊢
        have h1 : countAbove (ballCap W M off) x 1 = 0 := rfl
        rw [h1, Nat.zero_add, ih (off + 1)]
        rfl
    | succ k' =>
      rw [sumCountAbove_add_layer, ihk]
      rfl

theorem sumCountAbove_eq_totalDeficit (W M R : Nat) (l : List Nat) (off : Nat)
    (hbl : ∀ x ∈ l, x ≤ R) :
    sumCountAbove W M R l off = totalDeficit W M l off := by
  induction l generalizing off with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumCountAbove, totalDeficit]
    have hx := hbl x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y ≤ R := fun y hy => hbl y (List.mem_cons_of_mem _ hy)
    have hbc : 1 ≤ ballCap W M off := by simp [ballCap]
    rw [countAbove_eq (ballCap W M off) x R hbc hx, ih (off + 1) hxs]

/-- Exact Young-diagram transpose identity: `totalDeficit W M a 0 = layerDeficit W M a R`. -/
theorem totalDeficit_eq_layerDeficit (W M R : Nat) (hW : 0 < W)
    (a : List Nat) (hs : DescSorted a) (hM : a.length ≤ M) (hbound : ∀ x ∈ a, x ≤ R) :
    totalDeficit W M a 0 = layerDeficit W M a R := by
  rw [← sumCountAbove_eq_totalDeficit W M R a 0 hbound, sumCountAbove_eq_sumCountLayerAt]
  clear hbound
  induction R with
  | zero => rfl
  | succ r ihr =>
    cases r with
    | zero => rfl
    | succ r' =>
      simp only [sumCountLayerAt, layerDeficit]
      rw [ihr]
      have hc := countLayerAt_eq_sub W M (r' + 2) hW (by omega) a 0 hs (by omega)
      have hmax : max 0 (M - W * ((r' + 2) / 2)) = M - W * ((r' + 2) / 2) := Nat.max_eq_right (Nat.zero_le _)
      rw [Nat.zero_add, hmax] at hc
      have hadd : r' + 1 + 1 = r' + 2 := by omega
      rw [hadd, hc]

theorem layerWidth_lt_of_mem_lt (a : List Nat) (h x : Nat) (hx : x ∈ a) (hlt : x < h) :
    layerWidth a h < a.length := by
  induction a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [layerWidth, List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hy : decide (x ≥ h) = false := by simp; omega
      simp only [hy, Bool.false_eq_true, ite_false]
      have := layerWidth_le_length ys h
      simp only [layerWidth] at this
      omega
    · have := ih hmem
      simp only [layerWidth, ge_iff_le] at this ⊢
      by_cases hy : h ≤ y
      · have hy' : decide (h ≤ y) = true := by simp [hy]
        simp only [hy', ite_true, List.length_cons]
        omega
      · have hy' : decide (h ≤ y) = false := by simp [hy]
        simp only [hy', Bool.false_eq_true, ite_false]
        omega

theorem layerWidth_pos_of_mem_ge (a : List Nat) (h x : Nat) (hx : x ∈ a) (hge : h ≤ x) :
    1 ≤ layerWidth a h := by
  induction a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [layerWidth, List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hy : decide (x ≥ h) = true := by simp; omega
      simp only [hy, ite_true, List.length_cons]
      omega
    · have := ih hmem
      simp only [layerWidth] at this
      split <;> simp <;> omega

/-- Main Deficit Theorem: for descending-sorted `a` of length `t ≤ M` with all `1 ≤ a[i] ≤ R`
    and `sum a + t * R ≤ cap_W(M) + 2 * R`, we have `totalDeficit W M a 0 ≤ M - t`
    whenever `W ≥ 2`, or `t < M`, or `W = 1 ∧ t = M` and NOT all `a[i] = 2`. -/
theorem deficit_le_unused (W M : Nat) (hW : 0 < W)
    (a : List Nat) (hs : DescSorted a)
    (ht_le : a.length ≤ M)
    (ha_pos : ∀ x ∈ a, 1 ≤ x)
    (ha_le : ∀ x ∈ a, x ≤ M / W)
    (hsum : a.sum + a.length * (M / W) ≤ cap W M + 2 * (M / W))
    (hnot_exc : 2 ≤ W ∨ a.length < M ∨ (∃ x ∈ a, x ≠ 2)) :
    totalDeficit W M a 0 ≤ M - a.length := by
  let R := M / W
  let s := M % W
  let t := a.length
  let d := M - t
  have hs_lt : s < W := Nat.mod_lt M hW
  have hM : M = W * R + s := (Nat.div_add_mod M W).symm
  have hcapM : cap W M = W * R * R + s * (2 * R + 1) := cap_closed W M hW
  rw [totalDeficit_eq_layerDeficit W M R hW a hs ht_le ha_le]
  -- Establish the exact budget B₀ inequality for `sumLayers a R`:
  -- `sumLayers a R = a.sum - t`, and `a.sum + t * R ≤ cap W M + 2 * R`.
  have hsum_layers : sumLayers a R = (a.map (· - 1)).sum := sumLayers_eq a R ha_le
  have hmap_sub : (a.map (· - 1)).sum + a.length = a.sum := by
    clear hsum_layers hsum hs ht_le ha_le hnot_exc
    induction a with
    | nil => simp
    | cons x xs ih =>
      have hx : 1 ≤ x := ha_pos x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, 1 ≤ y := fun y hy => ha_pos y (List.mem_cons_of_mem _ hy)
      have := ih hxs
      simp; omega
  -- Rewrite budget in terms of d = M - t:
  -- sumLayers a R + W * R ≤ d * (R + 1) + (s + 2) * R
  have hB0 : sumLayers a R + W * R ≤ d * (R + 1) + (s + 2) * R := by
    have ht_eq : t + d = M := Nat.add_sub_of_le ht_le
    have h1 : sumLayers a R + t * (R + 1) ≤ cap W M + 2 * R := by
      have htr : t * (R + 1) = t * R + t := by rw [Nat.mul_add, Nat.mul_one]
      have hsum' : a.sum + t * R ≤ cap W M + 2 * R := hsum
      omega
    have h2 : M * (R + 1) = t * (R + 1) + d * (R + 1) := by rw [← ht_eq, Nat.add_mul]
    have h3 : M * (R + 1) = W * R * R + W * R + s * R + s := by
      calc M * (R + 1) = (W * R + s) * (R + 1) := by rw [hM]
        _ = W * R * (R + 1) + s * (R + 1) := Nat.add_mul _ _ _
        _ = W * R * R + W * R + (s * R + s) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
        _ = W * R * R + W * R + s * R + s := by omega
    have h4 : cap W M + 2 * R = W * R * R + s * R + s * R + s + 2 * R := by
      rw [hcapM]
      have : s * (2 * R + 1) = s * R + s * R + s := by
        rw [show 2 * R + 1 = R + R + 1 by omega, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    have h5 : (s + 2) * R = s * R + 2 * R := Nat.add_mul s 2 R
    omega
  -- Now evaluate `layerDeficit W M a R` layer-by-layer using Claims 1 & 2!
  let q₀ := d / W + 1
  -- Every layer h ≠ 2 * q₀ contributes 0 to `layerDeficit W M a R`!
  have hzero_other : ∀ h, 2 ≤ h → h ≤ R → h ≠ 2 * q₀ →
      layerWidth a h - (M - W * (h / 2)) = 0 := by
    intro h hh_lo hh_hi hne
    by_cases hlt : h < 2 * q₀
    · -- h / 2 ≤ q₀ - 1 = d / W, so W * (h / 2) ≤ d, hence M - W * (h / 2) ≥ M - d = t ≥ layerWidth a h!
      have hdiv : h / 2 ≤ d / W := by omega
      have hWdiv : W * (h / 2) ≤ d := by
        have h1 : W * (h / 2) ≤ W * (d / W) := Nat.mul_le_mul_left W hdiv
        have h2 : W * (d / W) ≤ d := Nat.mul_div_le d W
        exact Nat.le_trans h1 h2
      have hlw : layerWidth a h ≤ t := layerWidth_le_length a h
      omega
    · -- h ≥ 2 * q₀ + 1: by Claim 1, (h - 1) * (u_h + 1) > B₀ ≥ (h - 1) * layerWidth a h, so layerWidth a h ≤ u_h!
      have hge : 2 * q₀ + 1 ≤ h := by omega
      have hcl1 := single_active_layer_claim1 W R s d h hW hs_lt hge hh_hi
      have hmul := mul_layerWidth_le_sumLayers a R h hh_lo hh_hi
      have hlt_mul : (h - 1) * layerWidth a h < (h - 1) * (M - W * (h / 2) + 1) := by
        rw [hM]; omega
      have hlw_lt : layerWidth a h < M - W * (h / 2) + 1 :=
        Nat.lt_of_mul_lt_mul_left hlt_mul
      omega
  have hq0_pos : 1 ≤ q₀ := Nat.succ_le_succ (Nat.zero_le _)
  -- Therefore `layerDeficit W M a R` equals at most the single term at `h = 2 * q₀` (if `2 * q₀ ≤ R`)!
  have hcollapse : ∀ k, k ≤ R →
      layerDeficit W M a k =
        if 2 * q₀ ≤ k then layerWidth a (2 * q₀) - (M - W * q₀) else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hnot : ¬ 2 * q₀ ≤ 0 := by omega
      simp [layerDeficit, hnot]
    | succ k ihk =>
      intro hk
      cases k with
      | zero =>
        have hnot : ¬ 2 * q₀ ≤ 1 := by omega
        simp [layerDeficit, hnot]
      | succ k' =>
        simp only [layerDeficit]
        rw [ihk (by omega)]
        have hadd2 : k' + 1 + 1 = k' + 2 := by omega
        rw [hadd2]
        by_cases heq : k' + 2 = 2 * q₀
        · have hnot : ¬ 2 * q₀ ≤ k' + 1 := by omega
          have hle : 2 * q₀ ≤ k' + 2 := by omega
          have hdiv : (2 * q₀) / 2 = q₀ := by omega
          simp only [hnot, hle, ite_false, ite_true, Nat.zero_add]
          rw [heq, hdiv]
        · have h0 := hzero_other (k' + 2) (by omega) hk heq
          rw [h0, Nat.add_zero]
          by_cases hle : 2 * q₀ ≤ k' + 1
          · have hle2 : 2 * q₀ ≤ k' + 2 := by omega
            simp only [hle, hle2, ite_true]
          · have hle2 : ¬ 2 * q₀ ≤ k' + 2 := by omega
            simp only [hle, hle2, ite_false]
  rw [hcollapse R (Nat.le_refl R)]
  by_cases hnot2q0 : ¬ 2 * q₀ ≤ R
  · simp only [hnot2q0, ite_false]; exact Nat.zero_le _
  · have h2q0 : 2 * q₀ ≤ R := Classical.byContradiction hnot2q0
    simp only [h2q0, ite_true]
    -- Apply Claim 2 when `2 ≤ W ∨ 1 ≤ d`, or handle the `W = 1, d = 0` non-exception case directly!
    by_cases hcase : 2 ≤ W ∨ 1 ≤ d
    · have hwh_t : layerWidth a (2 * q₀) ≤ W * R + s - d := by
        have := layerWidth_le_length a (2 * q₀)
        omega
      have hwh_B0 : (2 * q₀ - 1) * layerWidth a (2 * q₀) + W * R ≤ d * (R + 1) + (s + 2) * R := by
        have := mul_layerWidth_le_sumLayers a R (2 * q₀) (by omega) h2q0
        omega
      have hcl2 := single_active_layer_claim2 W R s d (layerWidth a (2 * q₀)) hW hs_lt h2q0 hcase hwh_t hwh_B0
      have hsubM : M - W * q₀ = W * R + s - W * (d / W + 1) := by rw [hM]
      rw [hsubM]
      exact hcl2
    · -- Here W = 1 and d = 0, so s = 0, M = R, t = R, q₀ = 1, and ∃ x ∈ a, x ≠ 2.
      have hW1 : W = 1 := by omega
      have hd0 : d = 0 := by omega
      have hs0 : s = 0 := by omega
      have hMR : M = R := by simp [R, hW1]
      have htR : t = R := by omega
      have hq0 : q₀ = 1 := by simp [q₀, hd0]
      have hsum_le : sumLayers a R ≤ R := by
        rw [hd0, hs0, hW1, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at hB0
        omega
      obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hnot_exc.resolve_left (by omega) |>.resolve_left (by omega)
      have hlw_le : layerWidth a 2 ≤ R - 1 := by
        by_cases hx1 : x₀ = 1
        · have hlt := layerWidth_lt_of_mem_lt a 2 x₀ hx₀_mem (by omega)
          omega
        · have hx3 : x₀ ≥ 3 := by
            have := ha_pos x₀ hx₀_mem
            omega
          have hR3 : 3 ≤ R := Nat.le_trans hx3 (ha_le x₀ hx₀_mem)
          have hlw3 := layerWidth_pos_of_mem_ge a 3 x₀ hx₀_mem hx3
          have hsum23 : layerWidth a 2 + layerWidth a 3 ≤ sumLayers a R := by
            have hmono : ∀ k, 3 ≤ k → layerWidth a 2 + layerWidth a 3 ≤ sumLayers a k := by
              intro k
              induction k with
              | zero => intro h; omega
              | succ k ihk =>
                intro hk
                by_cases hk3 : k + 1 = 3
                · have hk2 : k = 2 := by omega
                  subst hk2; simp [sumLayers]
                · have := ihk (by omega)
                  cases k with
                  | zero => omega
                  | succ k' => simp [sumLayers]; omega
            exact hmono R hR3
          omega
      rw [hq0, hW1, Nat.mul_one, hM, hW1, Nat.one_mul, hs0, Nat.add_zero]
      omega

/-! ## 5. Constructive Burning Sequence and Main Theorems -/

/-- List all vertices of a spider `legs` (center followed by every leg vertex). -/
def allLegVertices (j : Nat) : Nat → List SpiderVertex
  | 0 => []
  | p + 1 => allLegVertices j p ++ [.leg j (p + 1)]

theorem allLegVertices_length (j L : Nat) : (allLegVertices j L).length = L := by
  induction L with
  | zero => rfl
  | succ p ih => simp [allLegVertices, ih]

theorem mem_allLegVertices (j L p : Nat) (hp1 : 1 ≤ p) (hpL : p ≤ L) :
    .leg j p ∈ allLegVertices j L := by
  induction L with
  | zero => omega
  | succ L ih =>
    simp only [allLegVertices, List.mem_append, List.mem_singleton]
    by_cases heq : p = L + 1
    · exact Or.inr (by rw [heq])
    · exact Or.inl (ih (by omega))

theorem allLegVertices_valid (j L : Nat) : ValidSeq (allLegVertices j L) := by
  induction L with
  | zero => intro x hx; cases hx
  | succ L ih =>
    intro x hx
    simp only [allLegVertices, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · omega

def allSpiderVerticesGo (offset : Nat) : List Nat → List SpiderVertex
  | [] => []
  | L :: rest => allLegVertices offset L ++ allSpiderVerticesGo (offset + 1) rest

theorem allSpiderVerticesGo_length (offset : Nat) (legs : List Nat) :
    (allSpiderVerticesGo offset legs).length = legs.sum := by
  induction legs generalizing offset with
  | nil => rfl
  | cons L rest ih =>
    simp [allSpiderVerticesGo, allLegVertices_length, ih]

theorem mem_allSpiderVerticesGo (offset : Nat) (legs : List Nat) (j p : Nat)
    (hj : j < legs.length) (hp1 : 1 ≤ p) (hpL : p ≤ legs[j]) :
    .leg (offset + j) p ∈ allSpiderVerticesGo offset legs := by
  induction legs generalizing offset j with
  | nil => cases hj
  | cons L rest ih =>
    simp only [allSpiderVerticesGo, List.mem_append]
    cases j with
    | zero =>
      exact Or.inl (by simpa using mem_allLegVertices offset L p hp1 (by simpa using hpL))
    | succ j' =>
      have h := ih (offset + 1) j' (by simpa using hj) (by simpa using hpL)
      rw [show offset + (j' + 1) = offset + 1 + j' by omega]
      exact Or.inr h

theorem allSpiderVerticesGo_valid (offset : Nat) (legs : List Nat) :
    ValidSeq (allSpiderVerticesGo offset legs) := by
  induction legs generalizing offset with
  | nil => intro x hx; cases hx
  | cons L rest ih =>
    intro x hx
    simp only [allSpiderVerticesGo, List.mem_append] at hx
    rcases hx with hx | hx
    · exact allLegVertices_valid offset L x hx
    · exact ih (offset + 1) x hx

/-- Extract `(legIdx, L - R)` for all legs with `L > R`. -/
def extractLongLegs (R offset : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | L :: rest =>
      if R < L then (offset, L - R) :: extractLongLegs R (offset + 1) rest
      else extractLongLegs R (offset + 1) rest

theorem mem_extractLongLegs {R offset : Nat} {legs : List Nat} {j a : Nat} :
    (j, a) ∈ extractLongLegs R offset legs ↔
      ∃ (k : Nat) (hk : k < legs.length), j = offset + k ∧ R < legs[k] ∧ a = legs[k] - R := by
  induction legs generalizing offset with
  | nil => simp [extractLongLegs]
  | cons L rest ih =>
    simp only [extractLongLegs]
    split
    · case isTrue hRL =>
      simp only [List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨k, hk, rfl, hgt, rfl⟩)
        · exact ⟨0, by simp, by omega, by simpa using hRL, by simp⟩
        · exact ⟨k + 1, by simp; omega, by omega, by simpa using hgt, by simp⟩
      · rintro ⟨k, hk, rfl, hgt, rfl⟩
        cases k with
        | zero => exact Or.inl ⟨by omega, by simp⟩
        | succ k' => exact Or.inr ⟨k', by simpa using hk, by omega, by simpa using hgt, by simp⟩
    · case isFalse hRL =>
      simp only [ih]
      constructor
      · rintro ⟨k, hk, rfl, hgt, rfl⟩
        exact ⟨k + 1, by simp; omega, by omega, by simpa using hgt, by simp⟩
      · rintro ⟨k, hk, rfl, hgt, rfl⟩
        cases k with
        | zero => simp at hgt; omega
        | succ k' => exact ⟨k', by simpa using hk, by omega, by simpa using hgt, by simp⟩

theorem extractLongLegs_sum_le (R offset : Nat) (legs : List Nat) :
    ((extractLongLegs R offset legs).map Prod.snd).sum +
      (extractLongLegs R offset legs).length * R ≤ legs.sum := by
  induction legs generalizing offset with
  | nil => simp [extractLongLegs]
  | cons L rest ih =>
    simp only [extractLongLegs, List.sum_cons]
    have hrest := ih (offset + 1)
    split
    · case isTrue hRL =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have : ((extractLongLegs R (offset + 1) rest).length + 1) * R =
          (extractLongLegs R (offset + 1) rest).length * R + R := Nat.succ_mul _ R
      omega
    · case isFalse _ =>
      omega

/-- Build the uncovered-vertex list for balls `offset, offset+1, ...` assigned to `longLegs`. -/
def uncoveredOfLeg (R legId a c : Nat) : List SpiderVertex :=
  (List.range (a - c)).map (fun k => .leg legId (R + c + 1 + k))

theorem uncoveredOfLeg_length (R legId a c : Nat) :
    (uncoveredOfLeg R legId a c).length = a - c := by
  simp [uncoveredOfLeg]

theorem mem_uncoveredOfLeg (R legId a c p : Nat) (hp1 : R + c + 1 ≤ p) (hp2 : p ≤ R + a) :
    .leg legId p ∈ uncoveredOfLeg R legId a c := by
  simp only [uncoveredOfLeg, List.mem_map, List.mem_range]
  refine ⟨p - (R + c + 1), by omega, ?_⟩
  congr 1; omega

theorem uncoveredOfLeg_valid (R legId a c : Nat) : ValidSeq (uncoveredOfLeg R legId a c) := by
  intro x hx
  simp only [uncoveredOfLeg, List.mem_map, List.mem_range] at hx
  obtain ⟨k, _, rfl⟩ := hx
  omega

def collectUncovered (W M R : Nat) (longLegs : List (Nat × Nat)) (offset : Nat) : List SpiderVertex :=
  match longLegs with
  | [] => []
  | (legId, a) :: rest =>
      uncoveredOfLeg R legId a (ballCap W M offset) ++ collectUncovered W M R rest (offset + 1)

theorem collectUncovered_length (W M R : Nat) (longLegs : List (Nat × Nat)) (offset : Nat) :
    (collectUncovered W M R longLegs offset).length =
      totalDeficit W M (longLegs.map Prod.snd) offset := by
  induction longLegs generalizing offset with
  | nil => rfl
  | cons p rest ih =>
    simp [collectUncovered, uncoveredOfLeg_length, totalDeficit, ih]

theorem collectUncovered_valid (W M R : Nat) (longLegs : List (Nat × Nat)) (offset : Nat) :
    ValidSeq (collectUncovered W M R longLegs offset) := by
  induction longLegs generalizing offset with
  | nil => intro x hx; cases hx
  | cons p rest ih =>
    intro x hx
    simp only [collectUncovered, List.mem_append] at hx
    rcases hx with hx | hx
    · exact uncoveredOfLeg_valid R p.1 p.2 (ballCap W M offset) x hx
    · exact ih (offset + 1) x hx

theorem mem_collectUncovered (W M R : Nat) (longLegs : List (Nat × Nat)) (offset : Nat)
    (i : Nat) (hi : i < longLegs.length) (p : Nat)
    (hp1 : R + ballCap W M (offset + i) + 1 ≤ p) (hp2 : p ≤ R + longLegs[i].2) :
    .leg longLegs[i].1 p ∈ collectUncovered W M R longLegs offset := by
  induction longLegs generalizing offset i with
  | nil => cases hi
  | cons x rest ih =>
    simp only [collectUncovered, List.mem_append]
    cases i with
    | zero =>
      exact Or.inl (mem_uncoveredOfLeg R x.1 x.2 (ballCap W M offset) p (by simpa using hp1) (by simpa using hp2))
    | succ i' =>
      have h := ih (offset + 1) i' (by simpa using hi)
        (by rw [show offset + 1 + i' = offset + (i' + 1) by omega]; exact hp1) (by simpa using hp2)
      exact Or.inr h

/-- Build the 1-to-1 matched ball centers for `longLegs`. -/
def matchedCenters (W M R : Nat) (longLegs : List (Nat × Nat)) (offset : Nat) : List SpiderVertex :=
  match longLegs with
  | [] => []
  | (legId, a) :: rest =>
      let r := (M - (offset + 1)) / W
      .leg legId (R + 1 + min r (a - 1)) :: matchedCenters W M R rest (offset + 1)

theorem matchedCenters_length (W M R : Nat) (longLegs : List (Nat × Nat)) (offset : Nat) :
    (matchedCenters W M R longLegs offset).length = longLegs.length := by
  induction longLegs generalizing offset with
  | nil => rfl
  | cons _ rest ih => simp [matchedCenters, ih]

theorem matchedCenters_getElem (W M R : Nat) (longLegs : List (Nat × Nat)) (offset i : Nat)
    (hi : i < longLegs.length) :
    (matchedCenters W M R longLegs offset)[i]'(by rw [matchedCenters_length]; exact hi) =
      .leg longLegs[i].1 (R + 1 + min ((M - (offset + i + 1)) / W) (longLegs[i].2 - 1)) := by
  induction longLegs generalizing offset i with
  | nil => cases hi
  | cons x rest ih =>
    cases i with
    | zero => simp [matchedCenters]
    | succ i' =>
      simp only [matchedCenters, List.getElem_cons_succ]
      have h := ih (offset + 1) i' (by simpa using hi)
      rw [show offset + 1 + i' + 1 = offset + (i' + 1) + 1 by omega] at h
      exact h

theorem matchedCenters_valid (W M R : Nat) (longLegs : List (Nat × Nat)) (offset : Nat) :
    ValidSeq (matchedCenters W M R longLegs offset) := by
  induction longLegs generalizing offset with
  | nil => intro x hx; cases hx
  | cons p rest ih =>
    intro x hx
    simp only [matchedCenters, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_trans (by omega : 1 ≤ R + 1) (Nat.le_add_right _ _)
    · exact ih (offset + 1) x hx

/-- Helper: sum of `legs.set j (legs[j] - k)` when `k ≤ legs[j]`. -/
theorem sum_set_sub (legs : List Nat) (j k : Nat) (hj : j < legs.length) (hk : k ≤ legs[j]) :
    (legs.set j (legs[j] - k)).sum + k = legs.sum := by
  induction legs generalizing j with
  | nil => cases hj
  | cons L rest ih =>
    cases j with
    | zero =>
      simp only [List.set, List.sum_cons, List.getElem_cons_zero] at hk ⊢
      omega
    | succ j' =>
      simp only [List.set, List.sum_cons, List.getElem_cons_succ] at hk ⊢
      have := ih j' (by simpa using hj) hk
      omega

theorem le_sum_of_mem (l : List Nat) (x : Nat) (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · have := ih hm; omega

theorem length_le_sum_of_pos (l : List Nat) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    have hy := h y (List.mem_cons_self ..)
    have hys := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp; omega

/-- Main Uniform-Weight Spider Burning Theorem:
    For EVERY `W ≥ 1`, `B ≥ 1`, and EVERY spider `legs` of order `n = 1 + legs.sum ≤ cap_W(B)`,
    there exists a valid burning sequence `seq` of length `B` burning `legs` under uniform weight `W`. -/
theorem spider_burn_uniform (W : Nat) (hW : 0 < W) :
    ∀ B, 0 < B → ∀ legs : List Nat, spiderOrder legs ≤ cap W B →
      ∃ seq : List SpiderVertex, seq.length = B ∧ ValidSeq seq ∧ BurnsUniform W legs seq := by
  intro B
  induction B with
  | zero => intro hB; omega
  | succ M ih =>
    intro _ legs hn
    cases M with
    | zero =>
      -- Base case B = 1: cap_W(1) = 1, so legs.sum = 0, burn the center.
      have hcap1 : cap W 1 = 1 := by simp [cap]
      have hsum0 : legs.sum = 0 := by simp [spiderOrder] at hn; omega
      refine ⟨[.center], rfl, ?_, ?_⟩
      · intro x hx; simp at hx; subst hx; trivial
      · intro v hv
        cases v with
        | center => exact ⟨⟨0, by simp⟩, by simp [spiderDist]⟩
        | leg j p =>
          obtain ⟨hj, hp1, hpL⟩ := hv
          have hle : legs[j] ≤ legs.sum := le_sum_of_mem legs legs[j] (List.getElem_mem hj)
          omega
    | succ M' =>
      let M := M' + 1
      let R := M / W
      have hM_def : M = M' + 1 := rfl
      have hR_def : R = M / W := rfl
      have hnM : spiderOrder legs ≤ cap W (M + 1) := hn
      -- Case 0: R = 0 (so M < W and cap_W(M + 1) = M + 1). Place every vertex directly!
      by_cases hR0 : R = 0
      · have hMltW : M < W := by
          apply Classical.byContradiction; intro hge
          have : 1 ≤ M / W := Nat.div_pos (by omega) hW
          omega
        have hcap_eq : cap W (M + 1) = M + 1 := by
          rw [cap_closed W (M + 1) hW]
          by_cases hM1 : M + 1 < W
          · rw [Nat.div_eq_of_lt hM1, Nat.mod_eq_of_lt hM1]; simp
          · have hMW : M + 1 = W := by omega
            rw [hMW, Nat.div_self hW, Nat.mod_self]; simp
        have hverts_le : 1 + legs.sum ≤ M + 1 := by simp [spiderOrder] at hnM; omega
        let base := SpiderVertex.center :: allSpiderVerticesGo 0 legs
        let pad := List.replicate (M + 1 - base.length) SpiderVertex.center
        let seq := base ++ pad
        have hbase_len : base.length = 1 + legs.sum := by
          simp [base, allSpiderVerticesGo_length]; omega
        have hseq_len : seq.length = M + 1 := by
          simp [seq, pad, hbase_len]; omega
        refine ⟨seq, hseq_len, ?_, ?_⟩
        · intro x hx
          simp only [seq, base, pad, List.mem_append, List.mem_cons, List.mem_replicate] at hx
          rcases hx with (rfl | hx) | ⟨_, rfl⟩
          · trivial
          · exact allSpiderVerticesGo_valid 0 legs x hx
          · trivial
        · intro v hv
          have hv_mem : v ∈ seq := by
            simp only [seq, base, List.mem_append, List.mem_cons]
            cases v with
            | center => exact Or.inl (Or.inl rfl)
            | leg j p =>
              obtain ⟨hj, hp1, hpL⟩ := hv
              exact Or.inl (Or.inr (by simpa using mem_allSpiderVerticesGo 0 legs j p hj hp1 hpL))
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hv_mem
          refine ⟨⟨i, hi⟩, ?_⟩
          simp only [Fin.getElem_fin]
          rw [heq]
          have hd0 : spiderDist v v = 0 := by cases v <;> simp [spiderDist]
          rw [hd0, Nat.zero_mul]
          exact Nat.zero_le _
      · -- Now R ≥ 1.
        have hR_pos : 1 ≤ R := Nat.pos_of_ne_zero hR0
        -- Case 1 (Peeling): Some leg has length ≥ 2 * R + 1.
        by_cases hpeel : ∃ j : Fin legs.length, 2 * R + 1 ≤ legs[j]
        · obtain ⟨⟨j, hj⟩, hjL⟩ := hpeel
          simp only [Fin.getElem_fin] at hjL
          let legs' := legs.set j (legs[j] - (2 * R + 1))
          have hsum' : legs'.sum + (2 * R + 1) = legs.sum :=
            sum_set_sub legs j (2 * R + 1) hj hjL
          have hn' : spiderOrder legs' ≤ cap W M := by
            simp only [spiderOrder, cap] at hnM ⊢
            rw [← hR_def] at hnM
            omega
          obtain ⟨remSeq, hrem_len, hrem_valid, hrem_burn⟩ := ih (by omega) legs' hn'
          let src0 : SpiderVertex := .leg j (legs[j] - R)
          let seq := src0 :: remSeq
          have hseq_len : seq.length = M + 1 := by simp [seq, hrem_len, hM_def]
          refine ⟨seq, hseq_len, ?_, ?_⟩
          · intro x hx
            simp only [seq, List.mem_cons] at hx
            rcases hx with rfl | hx
            · simp only [src0]; omega
            · exact hrem_valid x hx
          · intro v hv
            cases v with
            | center =>
              obtain ⟨i, hi⟩ := hrem_burn .center trivial
              refine ⟨⟨i.val + 1, by simp [seq, hrem_len]; omega⟩, ?_⟩
              simpa [seq, hrem_len] using hi
            | leg j' p =>
              obtain ⟨hj', hp1, hpL⟩ := hv
              by_cases hjeq : j' = j ∧ legs[j] - (2 * R + 1) < p
              · -- Covered by src0 (index 0, radius R)!
                obtain ⟨rfl, hp_gt⟩ := hjeq
                refine ⟨⟨0, by simp [seq]⟩, ?_⟩
                simp only [Fin.getElem_fin, seq, src0, List.getElem_cons_zero, spiderDist, ite_true, hseq_len]
                have hdist_le : (if legs[j'] - R ≤ p then p - (legs[j'] - R) else legs[j'] - R - p) ≤ R := by
                  split <;> omega
                have hRW : R * W ≤ M := by
                  rw [Nat.mul_comm]; exact Nat.mul_div_le M W
                have h1 : (if legs[j'] - R ≤ p then p - (legs[j'] - R) else legs[j'] - R - p) * W ≤ R * W :=
                  Nat.mul_le_mul_right W hdist_le
                omega
              · -- Remains in legs', covered by remSeq!
                have hv' : inSpider legs' (.leg j' p) := by
                  refine ⟨by simp [legs', hj'], hp1, ?_⟩
                  by_cases hjj : j' = j
                  · subst hjj
                    simp [legs', List.getElem_set_self]; omega
                  · simp [legs', List.getElem_set_ne (Ne.symm hjj), hpL]
                obtain ⟨i, hi⟩ := hrem_burn (.leg j' p) hv'
                refine ⟨⟨i.val + 1, by simp [seq, hrem_len]; omega⟩, ?_⟩
                simpa [seq, hrem_len] using hi
        · -- Case 2: Every leg has length ≤ 2 * R.
          have hall_short : ∀ (j : Nat) (hj : j < legs.length), legs[j] ≤ 2 * R := by
            intro j hj
            apply Classical.byContradiction; intro hgt
            exact hpeel ⟨⟨j, hj⟩, by simp only [Fin.getElem_fin]; omega⟩
          let rawLong := extractLongLegs R 0 legs
          let longLegs := sortDesc rawLong
          let a := longLegs.map Prod.snd
          have ha_sorted : DescSorted a := sortDesc_sorted rawLong
          have ha_len : a.length = rawLong.length := by simp [a, longLegs, length_sortDesc]
          have hlong_len : longLegs.length = rawLong.length := length_sortDesc rawLong
          have hlong_mem : ∀ x ∈ longLegs,
              ∃ (k : Nat) (hk : k < legs.length), x.1 = k ∧ R < legs[k] ∧ x.2 = legs[k] - R := by
            intro ⟨j, len⟩ hx
            rw [mem_sortDesc] at hx
            simpa using (mem_extractLongLegs.mp hx)
          have ha_pos : ∀ x ∈ a, 1 ≤ x := by
            intro x hx
            simp only [a, List.mem_map] at hx
            obtain ⟨p, hp, rfl⟩ := hx
            obtain ⟨k, hk, _, hgt, heq⟩ := hlong_mem p hp
            omega
          have ha_le : ∀ x ∈ a, x ≤ R := by
            intro x hx
            simp only [a, List.mem_map] at hx
            obtain ⟨p, hp, rfl⟩ := hx
            obtain ⟨k, hk, _, _, heq⟩ := hlong_mem p hp
            have := hall_short k hk
            omega
          have hsum_raw : (rawLong.map Prod.snd).sum + rawLong.length * R ≤ legs.sum :=
            extractLongLegs_sum_le R 0 legs
          have hsum_a : a.sum + a.length * R ≤ legs.sum := by
            have h1 : a.sum = (rawLong.map Prod.snd).sum := sum_snd_sortDesc rawLong
            rw [h1, ha_len]; exact hsum_raw
          have ht_le_M : a.length ≤ M := by
            apply long_legs_le_M W M a.length hW
            have h1 : a.length ≤ a.sum := length_le_sum_of_pos a ha_pos
            have h2 : a.length * (M / W + 1) = a.length * R + a.length := by
              rw [← hR_def, Nat.mul_add, Nat.mul_one]
            simp only [spiderOrder] at hnM
            omega
          have hsum_cap : a.sum + a.length * R ≤ cap W M + 2 * R := by
            simp only [spiderOrder, cap] at hnM
            rw [← hR_def] at hnM
            omega
          -- Special Case 2a (Unique W = 1 exception): W = 1, a.length = M (= R), R ≥ 2, all a_i = 2.
          by_cases hexc : W = 1 ∧ a.length = M ∧ ∀ x ∈ a, x = 2
          · obtain ⟨hW1, htM, hall2⟩ := hexc
            have hMR : M = R := by simp [R, hW1]
            have hR2 : 2 ≤ R := by
              -- If R = 1, then a.length = 1, a = [2], contradicting ha_le (2 ≤ 1)!
              apply Classical.byContradiction; intro hlt
              have hR1 : R = 1 := by omega
              have hlen1 : a.length = 1 := by omega
              cases ha : a with
              | nil => simp [ha] at hlen1
              | cons x xs =>
                have hx2 : x = 2 := hall2 x (by simp [ha])
                have hx1 : x ≤ 1 := by simpa [hR1] using ha_le x (by simp [ha])
                omega
            -- Construct the off-center shift burning sequence:
            -- seq[0] = (leg_0, 1) (radius R),
            -- seq[1..R-1] = (leg_i, R + 1) (radius R - i ≥ 1, covers R, R+1, R+2),
            -- seq[R] = (leg_0, R + 2) (radius 0, covers the leaf of leg_0).
            have hlong_pos : 0 < longLegs.length := by omega
            let j₀ := longLegs[0].1
            let tailLegs := longLegs.tail
            let midBalls := tailLegs.map (fun p => SpiderVertex.leg p.1 (R + 1))
            let seq := SpiderVertex.leg j₀ 1 :: (midBalls ++ [SpiderVertex.leg j₀ (R + 2)])
            have htail_len : tailLegs.length = R - 1 := by
              cases hll : longLegs with
              | nil => simp [hll] at hlong_pos
              | cons hd tl =>
                have hlen_tl : tl.length + 1 = longLegs.length := by simp [hll]
                simp only [tailLegs, hll, List.tail_cons]
                omega
            have hseq_len : seq.length = M + 1 := by
              simp [seq, midBalls, htail_len]; omega
            refine ⟨seq, hseq_len, ?_, ?_⟩
            · intro x hx
              simp only [seq, midBalls, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | (⟨_, _, h⟩ | rfl)
              · omega
              · rw [← h]; omega
              · omega
            · intro v hv
              cases v with
              | center =>
                -- Center is at distance 1 from (j₀, 1) at index 0 (radius R ≥ 2).
                refine ⟨⟨0, by simp [seq]⟩, ?_⟩
                simp [seq, spiderDist, hW1, hseq_len]; omega
              | leg j p =>
                obtain ⟨hj, hp1, hpL⟩ := hv
                by_cases hj_eq : j = j₀
                · subst hj_eq
                  -- Check leg j₀ has length R + 2:
                  obtain ⟨k₀, hk₀, hjk₀, _, ha₀⟩ := hlong_mem longLegs[0] (List.getElem_mem hlong_pos)
                  have hx2 : longLegs[0].2 = 2 := hall2 longLegs[0].2 (List.mem_map_of_mem (List.getElem_mem hlong_pos))
                  have hlen_j0 : legs[j₀] = R + 2 := by
                    have hk_eq : j₀ = k₀ := hjk₀
                    simp only [hk_eq] at *
                    omega
                  by_cases hple : p ≤ R + 1
                  · -- Covered by seq[0] = (j₀, 1) at distance p - 1 ≤ R!
                    refine ⟨⟨0, by simp [seq]⟩, ?_⟩
                    simp only [Fin.getElem_fin, seq, List.getElem_cons_zero, spiderDist, ite_true, hW1, Nat.mul_one, hseq_len]
                    have : 1 ≤ p := hp1
                    simp [this]; omega
                  · -- p = R + 2, covered by last ball seq[R] = (j₀, R + 2)!
                    have hp_eq : p = R + 2 := by omega
                    refine ⟨⟨M, by rw [hseq_len]; omega⟩, ?_⟩
                    have hget : seq[M]'(by rw [hseq_len]; omega) = SpiderVertex.leg j₀ (R + 2) := by
                      have hmid_len : midBalls.length = M - 1 := by simp [midBalls, htail_len]; omega
                      have h1 : seq[M]'(by rw [hseq_len]; omega) =
                          (midBalls ++ [SpiderVertex.leg j₀ (R + 2)])[M - 1]'(by simp [hmid_len]) := by
                        simp only [seq, hM_def, List.getElem_cons_succ, Nat.add_sub_cancel]
                      rw [h1, List.getElem_append_right (by omega)]
                      simp [hmid_len]
                    simp only [Fin.getElem_fin]
                    rw [hget, hp_eq]
                    simp [spiderDist]
                · -- Leg j ≠ j₀: if p ≤ R - 1, covered by seq[0] = (j₀, 1) at distance 1 + p ≤ R!
                  by_cases hple : p ≤ R - 1
                  · refine ⟨⟨0, by simp [seq]⟩, ?_⟩
                    simp only [Fin.getElem_fin, seq, List.getElem_cons_zero, spiderDist, hW1, Nat.mul_one, hseq_len]
                    have hne : j₀ ≠ j := Ne.symm hj_eq
                    simp [hne]; omega
                  · -- p ≥ R: so legs[j] ≥ R! Wait: could legs[j] = R?
                    -- Check: if legs[j] = R, then there are R long legs of length R + 2 (total R*(R+2) = R²+2R)
                    -- plus center (1) = (R+1)² = cap_1(R+1) = cap_1(M+1)! So NO other leg can exist at all!
                    have hshort_zero : R < legs[j] := by
                      apply Classical.byContradiction; intro hleR
                      have hsum_exact : a.sum = 2 * R := by
                        have hsum_all : ∀ l : List Nat, (∀ x ∈ l, x = 2) → l.sum = 2 * l.length := by
                          intro l
                          induction l with
                          | nil => intro _; simp
                          | cons y ys ihy =>
                            intro h
                            have hy := h y (List.mem_cons_self ..)
                            have hys := ihy (fun z hz => h z (List.mem_cons_of_mem _ hz))
                            simp [hy, hys]; omega
                        rw [hsum_all a hall2]; omega
                      -- Every leg in rawLong has length R + 2, so rawLong legs sum to R*(R+2) = cap 1 (M+1) - 1!
                      -- Since leg j has length ≤ R, it is NOT in rawLong, yet legs[j] ≥ p ≥ R ≥ 2 > 0, contradicting sum!
                      have hraw_plus : ((extractLongLegs R 0 legs).map Prod.snd).sum +
                          (extractLongLegs R 0 legs).length * R + legs[j] ≤ legs.sum := by
                        have hgen : ∀ off (ls : List Nat) (idx : Nat) (hidx : idx < ls.length),
                            ls[idx] ≤ R →
                            ((extractLongLegs R off ls).map Prod.snd).sum +
                              (extractLongLegs R off ls).length * R + ls[idx] ≤ ls.sum := by
                          intro off ls
                          induction ls generalizing off with
                          | nil => intro idx hidx; cases hidx
                          | cons L rest ihr =>
                            intro idx hidx hLle
                            cases idx with
                            | zero =>
                              simp only [List.getElem_cons_zero] at hLle
                              have hnot : ¬ R < L := by omega
                              simp only [extractLongLegs, hnot, ite_false, List.sum_cons, List.getElem_cons_zero]
                              have := extractLongLegs_sum_le R (off + 1) rest
                              omega
                            | succ idx' =>
                              simp only [List.getElem_cons_succ] at hLle ⊢
                              have hrest := ihr (off + 1) idx' (by simpa using hidx) hLle
                              simp only [extractLongLegs, List.sum_cons]
                              split
                              · case isTrue hRL =>
                                simp only [List.map_cons, List.sum_cons, List.length_cons]
                                have : ((extractLongLegs R (off + 1) rest).length + 1) * R =
                                    (extractLongLegs R (off + 1) rest).length * R + R := Nat.succ_mul _ R
                                omega
                              · case isFalse _ => omega
                        exact hgen 0 legs j hj (by omega)
                      have hcap_val : cap 1 (M + 1) = (R + 1) * (R + 1) := by
                        rw [cap_closed 1 (M + 1) (by omega), hMR, Nat.div_one, Nat.mod_one]
                        simp
                      have hsum_a_eq : ((extractLongLegs R 0 legs).map Prod.snd).sum = a.sum :=
                        (sum_snd_sortDesc rawLong).symm
                      simp only [spiderOrder] at hnM
                      rw [hW1] at hnM
                      have hRsq : R * R + 2 * R + 1 = (R + 1) * (R + 1) := by
                        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                      have hraw_len : (extractLongLegs R 0 legs).length = R := by
                        have : rawLong.length = R := by omega
                        exact this
                      rw [hsum_a_eq, hraw_len, hsum_exact] at hraw_plus
                      omega
                    -- Therefore (j, legs[j] - R) ∈ longLegs, and since j ≠ j₀, it is in tailLegs!
                    have hmem_long : (j, legs[j] - R) ∈ longLegs := by
                      rw [mem_sortDesc]
                      exact mem_extractLongLegs.mpr ⟨j, hj, by omega, hshort_zero, rfl⟩
                    have hmem_tail : (j, legs[j] - R) ∈ tailLegs := by
                      cases hll : longLegs with
                      | nil => simp [hll] at hmem_long
                      | cons hd tl =>
                        rw [hll] at hmem_long
                        simp only [tailLegs, hll, List.tail_cons]
                        rcases List.mem_cons.mp hmem_long with heq | htl
                        · have : j = j₀ := by
                            have hhd : hd.1 = j₀ := by simp [j₀, hll]
                            rw [← hhd, ← heq]
                          exact absurd this hj_eq
                        · exact htl
                    obtain ⟨idx, hidx, hget_tail⟩ := List.getElem_of_mem hmem_tail
                    have ha_j : legs[j] - R = 2 :=
                      hall2 (legs[j] - R) (List.mem_map_of_mem hmem_long)
                    -- Covered by seq[idx + 1] = (j, R + 1) at index idx + 1 ≤ R - 1 (radius M - (idx + 1) ≥ 1)!
                    refine ⟨⟨idx + 1, by rw [hseq_len]; omega⟩, ?_⟩
                    have hget_seq : seq[idx + 1]'(by rw [hseq_len]; omega) = SpiderVertex.leg j (R + 1) := by
                      simp only [seq, List.getElem_cons_succ]
                      rw [List.getElem_append_left (by simp [midBalls]; exact hidx)]
                      simp [midBalls, hget_tail]
                    simp only [Fin.getElem_fin]
                    rw [hget_seq]
                    simp only [spiderDist, ite_true, hW1, Nat.mul_one, hseq_len]
                    have hdist : (if R + 1 ≤ p then p - (R + 1) else R + 1 - p) ≤ 1 := by
                      split <;> omega
                    omega
          · -- General Case 2b: NOT the unique W = 1 exception!
            -- By `deficit_le_unused`, `totalDeficit W M a 0 ≤ M - a.length`.
            have hnot_exc : 2 ≤ W ∨ a.length < M ∨ (∃ x ∈ a, x ≠ 2) := by
              by_cases hW2 : 2 ≤ W
              · exact Or.inl hW2
              · by_cases htlt : a.length < M
                · exact Or.inr (Or.inl htlt)
                · refine Or.inr (Or.inr ?_)
                  apply Classical.byContradiction; intro hall
                  have hall2 : ∀ x ∈ a, x = 2 := by
                    intro x hx
                    apply Classical.byContradiction; intro hne
                    exact hall ⟨x, hx, hne⟩
                  exact hexc ⟨by omega, by omega, hall2⟩
            have hdef_le : totalDeficit W M a 0 ≤ M - a.length :=
              deficit_le_unused W M hW a ha_sorted ht_le_M ha_pos ha_le hsum_cap hnot_exc
            let matched := matchedCenters W M R longLegs 0
            let uncov := collectUncovered W M R longLegs 0
            let usedLen := 1 + matched.length + uncov.length
            let pad := List.replicate (M + 1 - usedLen) SpiderVertex.center
            let seq := SpiderVertex.center :: (matched ++ uncov ++ pad)
            have hmatched_len : matched.length = a.length := by
              simp [matched, matchedCenters_length, a]
            have huncov_len : uncov.length = totalDeficit W M a 0 :=
              collectUncovered_length W M R longLegs 0
            have hused_le : usedLen ≤ M + 1 := by
              simp only [usedLen, hmatched_len, huncov_len]; omega
            have hseq_len : seq.length = M + 1 := by
              simp only [seq, pad, List.length_cons, List.length_append, List.length_replicate]
              omega
            refine ⟨seq, hseq_len, ?_, ?_⟩
            · intro x hx
              simp only [seq, pad, List.mem_cons, List.mem_append, List.mem_replicate] at hx
              rcases hx with rfl | ((hx | hx) | ⟨_, rfl⟩)
              · trivial
              · exact matchedCenters_valid W M R longLegs 0 x hx
              · exact collectUncovered_valid W M R longLegs 0 x hx
              · trivial
            · intro v hv
              cases v with
              | center =>
                refine ⟨⟨0, by simp [seq]⟩, ?_⟩
                simp [seq, spiderDist]
              | leg j p =>
                obtain ⟨hj, hp1, hpL⟩ := hv
                by_cases hpleR : p ≤ R
                · -- Covered by seq[0] = .center (radius R)!
                  refine ⟨⟨0, by simp [seq]⟩, ?_⟩
                  simp only [Fin.getElem_fin, seq, List.getElem_cons_zero, spiderDist, hseq_len]
                  have h1 : p * W ≤ R * W := Nat.mul_le_mul_right W hpleR
                  have h2 : R * W ≤ M := by rw [Nat.mul_comm]; exact Nat.mul_div_le M W
                  omega
                · -- p > R, so legs[j] > R, hence (j, legs[j] - R) ∈ longLegs!
                  have hmem_long : (j, legs[j] - R) ∈ longLegs := by
                    rw [mem_sortDesc]
                    exact mem_extractLongLegs.mpr ⟨j, hj, by omega, by omega, rfl⟩
                  obtain ⟨i, hi, hget_long⟩ := List.getElem_of_mem hmem_long
                  let r_i := (M - (i + 1)) / W
                  let c_i := ballCap W M i
                  by_cases hcov_matched : p ≤ R + c_i
                  · -- Covered by matched[i] at index i + 1 in seq!
                    refine ⟨⟨i + 1, by rw [hseq_len]; omega⟩, ?_⟩
                    have hget_seq : seq[i + 1]'(by rw [hseq_len]; omega) =
                        .leg j (R + 1 + min r_i (legs[j] - R - 1)) := by
                      simp only [seq, List.getElem_cons_succ]
                      rw [List.getElem_append_left (by simp [matched, matchedCenters_length]; omega)]
                      rw [List.getElem_append_left (by simp [matched, matchedCenters_length]; exact hi)]
                      have hm := matchedCenters_getElem W M R longLegs 0 i hi
                      simp only [Nat.zero_add] at hm
                      rw [hm, hget_long]
                    simp only [Fin.getElem_fin]
                    rw [hget_seq]
                    simp only [spiderDist, ite_true, hseq_len]
                    have hdist : (if R + 1 + min r_i (legs[j] - R - 1) ≤ p
                        then p - (R + 1 + min r_i (legs[j] - R - 1))
                        else R + 1 + min r_i (legs[j] - R - 1) - p) ≤ r_i := by
                      simp only [c_i, ballCap] at hcov_matched
                      split <;> omega
                    have h1 : (if R + 1 + min r_i (legs[j] - R - 1) ≤ p
                        then p - (R + 1 + min r_i (legs[j] - R - 1))
                        else R + 1 + min r_i (legs[j] - R - 1) - p) * W ≤ r_i * W :=
                      Nat.mul_le_mul_right W hdist
                    have h2 : r_i * W ≤ M - (i + 1) := by
                      rw [Nat.mul_comm]; exact Nat.mul_div_le (M - (i + 1)) W
                    omega
                  · -- Covered by uncov (distance 0)!
                    have hmem_uncov : .leg j p ∈ uncov := by
                      have h := mem_collectUncovered W M R longLegs 0 i hi p
                        (by simpa [c_i] using (show R + c_i + 1 ≤ p by omega))
                        (by rw [hget_long]; omega)
                      rw [hget_long] at h
                      exact h
                    have hmem_seq : .leg j p ∈ seq := by
                      simp only [seq, List.mem_cons, List.mem_append]
                      exact Or.inr (Or.inl (Or.inr hmem_uncov))
                    obtain ⟨idx, hidx, hget_idx⟩ := List.getElem_of_mem hmem_seq
                    refine ⟨⟨idx, hidx⟩, ?_⟩
                    simp only [Fin.getElem_fin]
                    rw [hget_idx]
                    simp [spiderDist]

/-- Main Theorem (Exact Capacity Bound for Arbitrary Vertex-Weighted Spiders):
    Every spider `legs` with arbitrary vertex weights `w : SpiderVertex → Nat` bounded by `W ≥ 1`
    and order `n = 1 + legs.sum ≤ cap_W(B)` can be burned in `B` rounds. -/
theorem spider_burn_weighted (W B : Nat) (hW : 0 < W) (hB : 0 < B)
    (legs : List Nat) (w : SpiderVertex → Nat) (hw : ∀ v, w v ≤ W)
    (hn : spiderOrder legs ≤ cap W B) :
    ∃ seq : List SpiderVertex, seq.length = B ∧ ValidSeq seq ∧ BurnsWeighted w legs seq := by
  obtain ⟨seq, hlen, hvalid, hburn⟩ := spider_burn_uniform W hW B hB legs hn
  exact ⟨seq, hlen, hvalid, burnsWeighted_of_uniform w W hw legs seq hvalid hburn⟩

/-- Affirmative Resolution of the Section 5 Open Problem of Masinan, Ataiy, Mehrabiun,
    and Rahmani (arXiv:2612.02839v1):
    Every vertex-weighted spider `T` of order `n` with maximum vertex weight `W = w_max ≥ 1`
    satisfies `b_w(T) ≤ B` for every `B ≥ 1` with `n * W ≤ B²` (in particular, `B = ⌈√(n W)⌉`). -/
theorem masinan_spider_open_problem (W B : Nat) (hW : 0 < W) (hB : 0 < B)
    (legs : List Nat) (w : SpiderVertex → Nat) (hw : ∀ v, w v ≤ W)
    (hBsq : spiderOrder legs * W ≤ B * B) :
    ∃ seq : List SpiderVertex, seq.length = B ∧ ValidSeq seq ∧ BurnsWeighted w legs seq :=
  spider_burn_weighted W B hW hB legs w hw (cap_ge_of_sq W (spiderOrder legs) B hW hBsq)

end VertexWeightedSpiderBurning
