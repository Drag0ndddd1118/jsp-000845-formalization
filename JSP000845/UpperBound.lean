/-
Copyright (c) 2026 Qin Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Qin Zhao
Problem: JSP-000845 (Disjoint Monochromatic Cliques in Edge-Colored Complete Graphs)
Reference:
- J. W. Moon (1966), "Disjoint triangles in chromatic graphs", Mathematics Magazine 39(5): 259–261.
- S. A. Burr, P. Erdős, and J. H. Spencer (1975), "Ramsey theorems for multiple copies of graphs",
  Trans. Amer. Math. Soc. 209: 87–99 (Theorem 6).
-/

import Mathlib.Tactic
import JSP000845.Basic
import JSP000845.LowerBound

namespace JSP000845

/-! ## Helper: Pullback and pushforward of `TwoColoring` and `Triangle` along injections -/

/-- Pull back a `TwoColoring n` along an injection `f : Fin m → Fin n`. -/
def TwoColoring.pullback {m n : Nat} (c : TwoColoring n) (f : Fin m → Fin n)
    (_hf : ∀ i j, f i = f j → i = j) : TwoColoring m where
  color i j := c.color (f i) (f j)
  symm i j := c.symm (f i) (f j)
  irrefl i := c.irrefl (f i)

/-- Push forward a `Triangle m` along an injection `f : Fin m → Fin n`. -/
def Triangle.map {m n : Nat} (f : Fin m → Fin n) (hf : ∀ i j, f i = f j → i = j)
    (t : Triangle m) : Triangle n where
  u := f t.u
  v := f t.v
  w := f t.w
  uv_ne h := t.uv_ne (hf _ _ h)
  vw_ne h := t.vw_ne (hf _ _ h)
  wu_ne h := t.wu_ne (hf _ _ h)

theorem Triangle.map_isMonochromatic {m n : Nat} (c : TwoColoring n)
    (f : Fin m → Fin n) (hf : ∀ i j, f i = f j → i = j) (t : Triangle m) :
    (t.map f hf).isMonochromatic c ↔ t.isMonochromatic (c.pullback f hf) := by
  rfl

theorem Triangle.map_disjoint {m n : Nat} (f : Fin m → Fin n) (hf : ∀ i j, f i = f j → i = j)
    {t₁ t₂ : Triangle m} (h : Triangle.Disjoint t₁ t₂) :
    Triangle.Disjoint (t₁.map f hf) (t₂.map f hf) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨fun he => h1 (hf _ _ he), fun he => h2 (hf _ _ he), fun he => h3 (hf _ _ he),
         fun he => h4 (hf _ _ he), fun he => h5 (hf _ _ he), fun he => h6 (hf _ _ he),
         fun he => h7 (hf _ _ he), fun he => h8 (hf _ _ he), fun he => h9 (hf _ _ he)⟩

theorem PairwiseDisjoint_map {m n : Nat} (f : Fin m → Fin n) (hf : ∀ i j, f i = f j → i = j) :
    ∀ ts : List (Triangle m), PairwiseDisjoint ts → PairwiseDisjoint (ts.map (Triangle.map f hf))
  | [], _ => trivial
  | t :: ts, ⟨hd, hts⟩ => by
    refine ⟨?_, PairwiseDisjoint_map f hf ts hts⟩
    intro s hs
    simp only [List.mem_map] at hs
    rcases hs with ⟨s', hs', rfl⟩
    exact Triangle.map_disjoint f hf (hd s' hs')

theorem ValidPacking_map {m n : Nat} (c : TwoColoring n)
    (f : Fin m → Fin n) (hf : ∀ i j, f i = f j → i = j)
    (ts : List (Triangle m)) (h : ValidPacking (c.pullback f hf) ts) :
    ValidPacking c (ts.map (Triangle.map f hf)) := by
  refine ⟨PairwiseDisjoint_map f hf ts h.1, ?_⟩
  intro s hs
  simp only [List.mem_map] at hs
  rcases hs with ⟨s', hs', rfl⟩
  exact (Triangle.map_isMonochromatic c f hf s').mpr (h.2 s' hs')

/-- Flip both colors in a `TwoColoring`. -/
def TwoColoring.flip {n : Nat} (c : TwoColoring n) : TwoColoring n where
  color u v := if u == v then false else !(c.color u v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have hne1 : (u == v) = false := beq_false_of_ne h
      have hne2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      simp [hne1, hne2, c.symm u v]
  irrefl u := by simp

theorem Triangle.isMonochromatic_flip {n : Nat} (c : TwoColoring n) (t : Triangle n) :
    t.isMonochromatic c.flip ↔ t.isMonochromatic c := by
  unfold Triangle.isMonochromatic TwoColoring.flip
  have h1 : (t.u == t.v) = false := beq_false_of_ne t.uv_ne
  have h2 : (t.v == t.w) = false := beq_false_of_ne t.vw_ne
  have h3 : (t.w == t.u) = false := beq_false_of_ne t.wu_ne
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  cases c.color t.u t.v <;> cases c.color t.v t.w <;> cases c.color t.w t.u <;> simp

/-! ## Removing vertices from `Fin n` -/

/-- Skip a single vertex `a : Fin (n + 1)`. -/
def skipOne {n : Nat} (a : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < a.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipOne_inj {n : Nat} (a : Fin (n + 1)) :
    ∀ i j : Fin n, skipOne a i = skipOne a j → i = j := by
  intro i j h
  unfold skipOne at h
  split at h <;> split at h <;> simp [Fin.ext_iff] at h ⊢ <;> omega

theorem skipOne_ne {n : Nat} (a : Fin (n + 1)) (i : Fin n) : skipOne a i ≠ a := by
  unfold skipOne
  split <;> intro h <;> simp [Fin.ext_iff] at h <;> omega

theorem skipOne_surj {n : Nat} (a x : Fin (n + 1)) (hne : x ≠ a) :
    ∃ i : Fin n, skipOne a i = x := by
  by_cases hlt : x.val < a.val
  · refine ⟨⟨x.val, by omega⟩, ?_⟩
    simp [skipOne, hlt]
  · have hgt : a.val < x.val := by
      have : x.val ≠ a.val := fun he => hne (Fin.ext he)
      omega
    refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
    have hnot : ¬ (x.val - 1 < a.val) := by omega
    simp [skipOne, hnot, Fin.ext_iff]
    omega

/-- Existence of an embedding `Fin (n - 3) → Fin n` avoiding a triangle `t`. -/
theorem avoidTriangle {n : Nat} (hn : 3 ≤ n) (t : Triangle n) :
    ∃ f : Fin (n - 3) → Fin n, (∀ i j, f i = f j → i = j) ∧
      (∀ i, f i ≠ t.u ∧ f i ≠ t.v ∧ f i ≠ t.w) ∧
      (∀ x : Fin n, x ≠ t.u → x ≠ t.v → x ≠ t.w → ∃ i, f i = x) := by
  cases n with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero => omega
    | succ m2 =>
      cases m2 with
      | zero => omega
      | succ m3 =>
        let f1 := skipOne t.u
        obtain ⟨v', hv'⟩ := skipOne_surj t.u t.v (Ne.symm t.uv_ne)
        let f2 := skipOne v'
        obtain ⟨w', hw'⟩ := skipOne_surj t.u t.w t.wu_ne
        have hw'_ne_v' : w' ≠ v' := by
          intro h; apply t.vw_ne; rw [← hv', ← hw', h]
        obtain ⟨w'', hw''⟩ := skipOne_surj v' w' hw'_ne_v'
        let f3 := skipOne w''
        let f : Fin m3 → Fin (m3 + 3) := fun i => f1 (f2 (f3 i))
        refine ⟨f, ?_, ?_, ?_⟩
        · intro i j h
          exact skipOne_inj w'' i j (skipOne_inj v' _ _ (skipOne_inj t.u _ _ h))
        · intro i
          refine ⟨skipOne_ne t.u _, ?_, ?_⟩
          · intro h; apply skipOne_ne v' (f3 i); exact skipOne_inj t.u _ _ (by rw [hv']; exact h)
          · intro h
            have h1 : f2 (f3 i) = w' := skipOne_inj t.u _ _ (by rw [hw']; exact h)
            apply skipOne_ne w'' i; exact skipOne_inj v' _ _ (by rw [hw'']; exact h1)
        · intro x hxu hxv hxw
          obtain ⟨x1, hx1⟩ := skipOne_surj t.u x hxu
          have hx1_ne : x1 ≠ v' := by intro h; apply hxv; rw [← hx1, h, hv']
          obtain ⟨x2, hx2⟩ := skipOne_surj v' x1 hx1_ne
          have hx2_ne : x2 ≠ w'' := by
            intro h; apply hxw; rw [← hx1, ← hx2, h, hw'', hw']
          obtain ⟨x3, hx3⟩ := skipOne_surj w'' x2 hx2_ne
          exact ⟨x3, by dsimp [f, f1, f2, f3]; rw [hx3, hx2, hx1]⟩

/-! ## Ramsey number `R(3, 3) = 6` and the pentagon `C_5` -/

/-- Every 2-edge-coloring of `K_6` contains a monochromatic triangle. -/
theorem ramsey_3_3_twoColoring (c : TwoColoring 6) :
    ∃ t : Triangle 6, t.isMonochromatic c := by
  have hsym (u v : Fin 6) (col : Bool) (h : c.color u v = col) : c.color v u = col := by
    rw [← c.symm]; exact h
  -- Pigeonhole on the 5 edges from vertex 0 to vertices 1, 2, 3, 4, 5
  let b1 := c.color 0 1
  let b2 := c.color 0 2
  let b3 := c.color 0 3
  let b4 := c.color 0 4
  let b5 := c.color 0 5
  have h3 : ∃ (a b d : Fin 6) (col : Bool),
      a ≠ 0 ∧ b ≠ 0 ∧ d ≠ 0 ∧ a ≠ b ∧ b ≠ d ∧ d ≠ a ∧
      c.color 0 a = col ∧ c.color 0 b = col ∧ c.color 0 d = col := by
    cases hb1 : b1 <;> cases hb2 : b2 <;> cases hb3 : b3 <;> cases hb4 : b4 <;> cases hb5 : b5
    · exact ⟨1, 2, 3, false, by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb3⟩
    · exact ⟨1, 2, 3, false, by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb3⟩
    · exact ⟨1, 2, 3, false, by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb3⟩
    · exact ⟨1, 2, 3, false, by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb3⟩
    · exact ⟨1, 2, 4, false, by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb4⟩
    · exact ⟨1, 2, 4, false, by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb4⟩
    · exact ⟨1, 2, 5, false, by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb5⟩
    · exact ⟨3, 4, 5, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb3, hb4, hb5⟩
    · exact ⟨1, 3, 4, false, by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb3, hb4⟩
    · exact ⟨1, 3, 4, false, by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb3, hb4⟩
    · exact ⟨1, 3, 5, false, by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb3, hb5⟩
    · exact ⟨2, 4, 5, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb2, hb4, hb5⟩
    · exact ⟨1, 4, 5, false, by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb4, hb5⟩
    · exact ⟨2, 3, 5, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb2, hb3, hb5⟩
    · exact ⟨2, 3, 4, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb2, hb3, hb4⟩
    · exact ⟨2, 3, 4, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb2, hb3, hb4⟩
    · exact ⟨2, 3, 4, false, by decide, by decide, by decide, by decide, by decide, by decide, hb2, hb3, hb4⟩
    · exact ⟨2, 3, 4, false, by decide, by decide, by decide, by decide, by decide, by decide, hb2, hb3, hb4⟩
    · exact ⟨2, 3, 5, false, by decide, by decide, by decide, by decide, by decide, by decide, hb2, hb3, hb5⟩
    · exact ⟨1, 4, 5, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb4, hb5⟩
    · exact ⟨2, 4, 5, false, by decide, by decide, by decide, by decide, by decide, by decide, hb2, hb4, hb5⟩
    · exact ⟨1, 3, 5, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb3, hb5⟩
    · exact ⟨1, 3, 4, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb3, hb4⟩
    · exact ⟨1, 3, 4, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb3, hb4⟩
    · exact ⟨3, 4, 5, false, by decide, by decide, by decide, by decide, by decide, by decide, hb3, hb4, hb5⟩
    · exact ⟨1, 2, 5, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb5⟩
    · exact ⟨1, 2, 4, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb4⟩
    · exact ⟨1, 2, 4, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb4⟩
    · exact ⟨1, 2, 3, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb3⟩
    · exact ⟨1, 2, 3, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb3⟩
    · exact ⟨1, 2, 3, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb3⟩
    · exact ⟨1, 2, 3, true,  by decide, by decide, by decide, by decide, by decide, by decide, hb1, hb2, hb3⟩
  rcases h3 with ⟨a, b, d, col, ha0, hb0, hd0, hab, hbd, hda, h0a, h0b, h0d⟩
  by_cases h_ab : c.color a b = col
  · exact ⟨⟨0, a, b, Ne.symm ha0, hab, hb0⟩, ⟨by rw [h0a, h_ab], by rw [h_ab, hsym 0 b col h0b]⟩⟩
  by_cases h_bd : c.color b d = col
  · exact ⟨⟨0, b, d, Ne.symm hb0, hbd, hd0⟩, ⟨by rw [h0b, h_ab |> fun _ => h_bd], by rw [h_bd, hsym 0 d col h0d]⟩⟩
  by_cases h_da : c.color d a = col
  · exact ⟨⟨0, d, a, Ne.symm hd0, hda, ha0⟩, ⟨by rw [h0d, h_da], by rw [h_da, hsym 0 a col h0a]⟩⟩
  have h_ab' : c.color a b = !col := by cases col <;> cases h : c.color a b <;> simp_all
  have h_bd' : c.color b d = !col := by cases col <;> cases h : c.color b d <;> simp_all
  have h_da' : c.color d a = !col := by cases col <;> cases h : c.color d a <;> simp_all
  exact ⟨⟨a, b, d, hab, hbd, hda⟩, ⟨by rw [h_ab', h_bd'], by rw [h_bd', h_da']⟩⟩

/-- Every 2-edge-coloring of `K_n` with `n ≥ 6` contains a monochromatic triangle. -/
theorem ramsey_3_3_ge6 {n : Nat} (hn : 6 ≤ n) (c : TwoColoring n) :
    ∃ t : Triangle n, t.isMonochromatic c := by
  let f : Fin 6 → Fin n := fun i => ⟨i.val, by omega⟩
  have hf : ∀ i j : Fin 6, f i = f j → i = j := fun i j h => by
    simp [f, Fin.ext_iff] at h; exact Fin.ext h
  obtain ⟨t, ht⟩ := ramsey_3_3_twoColoring (c.pullback f hf)
  exact ⟨t.map f hf, (Triangle.map_isMonochromatic c f hf t).mpr ht⟩

/-- The Red/Blue pentagon coloring of `K_5`: cycle edges `0-1-2-3-4-0` are Red (`false`),
diagonals `0-2-4-1-3-0` are Blue (`true`). -/
def pentagonColoring : TwoColoring 5 where
  color i j :=
    if i == j then false
    else
      let d := (i.val + 5 - j.val) % 5
      !(d == 1 || d == 4)
  symm i j := by
    fin_cases i <;> fin_cases j <;> rfl
  irrefl i := by
    fin_cases i <;> rfl

/-- Sharpness witness for the unique exception `n = 5`: `pentagonColoring` has NO monochromatic
triangle, so every valid packing leaves all 5 vertices uncovered (exceeding `optimalUncoveredBound 5 = 2`). -/
theorem pentagon_five_lower_bound :
    ∀ t : Triangle 5, ¬ t.isMonochromatic pentagonColoring := by
  intro ⟨u, v, w, huv, hvw, hwu⟩ hmono
  have hcheck : ∀ a b d : Fin 5, a ≠ b → b ≠ d → d ≠ a →
      ¬ (pentagonColoring.color a b = pentagonColoring.color b d ∧
         pentagonColoring.color b d = pentagonColoring.color d a) := by decide
  exact hcheck u v w huv hvw hwu hmono

/-- Corollary: `n = 5` is a genuine exception to Moon's `2 + (n - 2) % 3` bound. -/
theorem pentagon_five_leaves_five :
    ∃ c : TwoColoring 5, ∀ ts : List (Triangle 5), ValidPacking c ts → 5 - 3 * ts.length = 5 := by
  refine ⟨pentagonColoring, fun ts hpack => ?_⟩
  cases ts with
  | nil => rfl
  | cons t rest =>
    exfalso
    exact pentagon_five_lower_bound t (hpack.2 t (List.mem_cons_self))

/-! ## Every triangle-free 2-coloring of `K_5` is isomorphic to `pentagonColoring` -/

private theorem no_three_same_from_zero (c : TwoColoring 5)
    (hfree : ∀ t : Triangle 5, ¬ t.isMonochromatic c)
    (col : Bool) (a b d : Fin 5)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hd0 : d ≠ 0)
    (hab : a ≠ b) (hbd : b ≠ d) (hda : d ≠ a)
    (h0a : c.color 0 a = col) (h0b : c.color 0 b = col) (h0d : c.color 0 d = col) : False := by
  have hsym (u v : Fin 5) (k : Bool) (h : c.color u v = k) : c.color v u = k := by
    rw [← c.symm]; exact h
  by_cases h_ab : c.color a b = col
  · exact hfree ⟨0, a, b, Ne.symm ha0, hab, hb0⟩ ⟨by rw [h0a, h_ab], by rw [h_ab, hsym 0 b col h0b]⟩
  by_cases h_bd : c.color b d = col
  · exact hfree ⟨0, b, d, Ne.symm hb0, hbd, hd0⟩ ⟨by rw [h0b, h_bd], by rw [h_bd, hsym 0 d col h0d]⟩
  by_cases h_da : c.color d a = col
  · exact hfree ⟨0, d, a, Ne.symm hd0, hda, ha0⟩ ⟨by rw [h0d, h_da], by rw [h_da, hsym 0 a col h0a]⟩
  have h_ab' : c.color a b = !col := by cases col <;> cases h : c.color a b <;> simp_all
  have h_bd' : c.color b d = !col := by cases col <;> cases h : c.color b d <;> simp_all
  have h_da' : c.color d a = !col := by cases col <;> cases h : c.color d a <;> simp_all
  exact hfree ⟨a, b, d, hab, hbd, hda⟩ ⟨by rw [h_ab', h_bd'], by rw [h_bd', h_da']⟩

private theorem no_three_same_from (c : TwoColoring 5)
    (hfree : ∀ t : Triangle 5, ¬ t.isMonochromatic c)
    (v : Fin 5) (col : Bool) (a b d : Fin 5)
    (hav : a ≠ v) (hbv : b ≠ v) (hdv : d ≠ v)
    (hab : a ≠ b) (hbd : b ≠ d) (hda : d ≠ a)
    (hva : c.color v a = col) (hvb : c.color v b = col) (hvd : c.color v d = col) : False := by
  have hsym (u w : Fin 5) (k : Bool) (h : c.color u w = k) : c.color w u = k := by
    rw [← c.symm]; exact h
  by_cases h_ab : c.color a b = col
  · exact hfree ⟨v, a, b, Ne.symm hav, hab, hbv⟩ ⟨by rw [hva, h_ab], by rw [h_ab, hsym v b col hvb]⟩
  by_cases h_bd : c.color b d = col
  · exact hfree ⟨v, b, d, Ne.symm hbv, hbd, hdv⟩ ⟨by rw [hvb, h_bd], by rw [h_bd, hsym v d col hvd]⟩
  by_cases h_da : c.color d a = col
  · exact hfree ⟨v, d, a, Ne.symm hdv, hda, hav⟩ ⟨by rw [hvd, h_da], by rw [h_da, hsym v a col hva]⟩
  have h_ab' : c.color a b = !col := by cases col <;> cases h : c.color a b <;> simp_all
  have h_bd' : c.color b d = !col := by cases col <;> cases h : c.color b d <;> simp_all
  have h_da' : c.color d a = !col := by cases col <;> cases h : c.color d a <;> simp_all
  exact hfree ⟨a, b, d, hab, hbd, hda⟩ ⟨by rw [h_ab', h_bd'], by rw [h_bd', h_da']⟩

/-- Given a triangle-free `TwoColoring 5`, there is a bijection `e : Fin 5 → Fin 5` pulling it back
to `pentagonColoring`. -/
theorem triangleFree_five_iso_pentagon (c : TwoColoring 5)
    (hfree : ∀ t : Triangle 5, ¬ t.isMonochromatic c) :
    ∃ e : Fin 5 → Fin 5, (∀ i j, e i = e j → i = j) ∧
      ∀ i j, c.color (e i) (e j) = pentagonColoring.color i j := by
  have hsym (u v : Fin 5) : c.color v u = c.color u v := c.symm v u
  have force_of_ordered (v0 v1 v2 v3 v4 : Fin 5)
      (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
      (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
      (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
      (r01 : c.color v0 v1 = false) (r04 : c.color v0 v4 = false)
      (b02 : c.color v0 v2 = true) (b03 : c.color v0 v3 = true) :
      ∃ e : Fin 5 → Fin 5, (∀ i j, e i = e j → i = j) ∧
        ∀ i j, c.color (e i) (e j) = pentagonColoring.color i j := by
    have b14 : c.color v1 v4 = true := by
      cases h : c.color v1 v4
      · exact False.elim (hfree ⟨v0, v1, v4, h01, h14, Ne.symm h04⟩ ⟨by rw [r01, h], by rw [h, hsym, r04]⟩)
      · rfl
    have r23 : c.color v2 v3 = false := by
      cases h : c.color v2 v3
      · rfl
      · exact False.elim (hfree ⟨v0, v2, v3, h02, h23, Ne.symm h03⟩ ⟨by rw [b02, h], by rw [h, hsym, b03]⟩)
    -- v1 cannot send true to both v2 and v3 (else v1 has 3 true neighbors v2, v3, v4)
    have h1_not_both : ¬ (c.color v1 v2 = true ∧ c.color v1 v3 = true) := by
      rintro ⟨h12t, h13t⟩
      exact no_three_same_from c hfree v1 true v2 v3 v4
        (Ne.symm h12) (Ne.symm h13) (Ne.symm h14) h23 h34 (Ne.symm h24) h12t h13t b14
    -- Helper once v1-v2 is red and v1-v3 is blue
    have finish (w0 w1 w2 w3 w4 : Fin 5)
        (g01 : w0 ≠ w1) (g02 : w0 ≠ w2) (g03 : w0 ≠ w3) (g04 : w0 ≠ w4)
        (g12 : w1 ≠ w2) (g13 : w1 ≠ w3) (g14 : w1 ≠ w4)
        (g23 : w2 ≠ w3) (g24 : w2 ≠ w4) (g34 : w3 ≠ w4)
        (e01 : c.color w0 w1 = false) (e04 : c.color w0 w4 = false)
        (e02 : c.color w0 w2 = true) (e03 : c.color w0 w3 = true)
        (e14 : c.color w1 w4 = true) (e23 : c.color w2 w3 = false)
        (e12 : c.color w1 w2 = false) :
        ∃ e : Fin 5 → Fin 5, (∀ i j, e i = e j → i = j) ∧
          ∀ i j, c.color (e i) (e j) = pentagonColoring.color i j := by
      have e13 : c.color w1 w3 = true := by
        cases h : c.color w1 w3
        · exact False.elim (hfree ⟨w1, w2, w3, g12, g23, Ne.symm g13⟩ ⟨by rw [e12, e23], by rw [e23, hsym, h]⟩)
        · rfl
      have e24 : c.color w2 w4 = true := by
        cases h : c.color w2 w4
        · exact False.elim (no_three_same_from c hfree w2 false w1 w3 w4
            g12 (Ne.symm g23) (Ne.symm g24) g13 g34 (Ne.symm g14)
            (by rw [hsym, e12]) e23 h)
        · rfl
      have e34 : c.color w3 w4 = false := by
        cases h : c.color w3 w4
        · rfl
        · exact False.elim (no_three_same_from c hfree w4 true w1 w2 w3
            g14 g24 g34 g12 g23 (Ne.symm g13)
            (by rw [hsym, e14]) (by rw [hsym, e24]) (by rw [hsym, h]))
      let e : Fin 5 → Fin 5
        | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4
      refine ⟨e, ?_, ?_⟩
      · intro i j heq
        fin_cases i <;> fin_cases j <;> simp [e] at heq ⊢
        all_goals first
          | exact False.elim (g01 heq) | exact False.elim (g01 heq.symm)
          | exact False.elim (g02 heq) | exact False.elim (g02 heq.symm)
          | exact False.elim (g03 heq) | exact False.elim (g03 heq.symm)
          | exact False.elim (g04 heq) | exact False.elim (g04 heq.symm)
          | exact False.elim (g12 heq) | exact False.elim (g12 heq.symm)
          | exact False.elim (g13 heq) | exact False.elim (g13 heq.symm)
          | exact False.elim (g14 heq) | exact False.elim (g14 heq.symm)
          | exact False.elim (g23 heq) | exact False.elim (g23 heq.symm)
          | exact False.elim (g24 heq) | exact False.elim (g24 heq.symm)
          | exact False.elim (g34 heq) | exact False.elim (g34 heq.symm)
      · intro i j
        fin_cases i <;> fin_cases j <;> dsimp [e, pentagonColoring]
        all_goals try exact c.irrefl _
        all_goals first
          | exact e01 | exact e02 | exact e03 | exact e04
          | exact e12 | exact e13 | exact e14 | exact e23 | exact e24 | exact e34
          | (rw [hsym]; first | exact e01 | exact e02 | exact e03 | exact e04 | exact e12 | exact e13 | exact e14 | exact e23 | exact e24 | exact e34)
    by_cases h12f : c.color v1 v2 = false
    · exact finish v0 v1 v2 v3 v4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 r01 r04 b02 b03 b14 r23 h12f
    · have h13f : c.color v1 v3 = false := by
        cases h1 : c.color v1 v2 <;> cases h2 : c.color v1 v3 <;> simp_all
      exact finish v0 v1 v3 v2 v4 h01 h03 h02 h04 h13 h12 h14 (Ne.symm h23) h34 h24
        r01 r04 b03 b02 b14 (by rw [hsym, r23]) h13f
  -- Classify edges from 0 to {1, 2, 3, 4}: exactly 2 false and 2 true
  cases h1 : c.color 0 1 <;> cases h2 : c.color 0 2 <;> cases h3 : c.color 0 3 <;> cases h4 : c.color 0 4
  · exact False.elim (no_three_same_from_zero c hfree false 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3)
  · exact False.elim (no_three_same_from_zero c hfree false 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3)
  · exact False.elim (no_three_same_from_zero c hfree false 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h4)
  · exact force_of_ordered 0 1 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3 h4
  · exact False.elim (no_three_same_from_zero c hfree false 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h3 h4)
  · exact force_of_ordered 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h3 h2 h4
  · exact force_of_ordered 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h4 h2 h3
  · exact False.elim (no_three_same_from_zero c hfree true 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h3 h4)
  · exact False.elim (no_three_same_from_zero c hfree false 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h3 h4)
  · exact force_of_ordered 0 2 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h3 h1 h4
  · exact force_of_ordered 0 2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h4 h1 h3
  · exact False.elim (no_three_same_from_zero c hfree true 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h3 h4)
  · exact force_of_ordered 0 3 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h4 h1 h2
  · exact False.elim (no_three_same_from_zero c hfree true 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h4)
  · exact False.elim (no_three_same_from_zero c hfree true 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3)
  · exact False.elim (no_three_same_from_zero c hfree true 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3)

/-! ## Moon (1966): Every 2-edge-coloring of `K_8` contains 2 disjoint monochromatic triangles -/

private def crossColorLe (m0 m1 m2 : Nat) (u v : Nat) : Bool :=
  if u == v then false
  else if v < 5 then
    let d := (v + 5 - u) % 5
    !(d == 1 || d == 4)
  else if u >= 5 then false
  else
    let mk := if v == 5 then m0 else if v == 6 then m1 else m2
    ((mk >>> u) &&& 1) == 0

private def crossColor (m0 m1 m2 : Nat) (u v : Nat) : Bool :=
  if u ≤ v then crossColorLe m0 m1 m2 u v else crossColorLe m0 m1 m2 v u

private def isMonoPair (m0 m1 m2 : Nat) (p : (Nat × Nat × Nat) × (Nat × Nat × Nat)) : Bool :=
  let ((a, b, c), (d, e, f)) := p
  let x1 := crossColor m0 m1 m2 a b
  let y1 := crossColor m0 m1 m2 b c
  let z1 := crossColor m0 m1 m2 c a
  let x2 := crossColor m0 m1 m2 d e
  let y2 := crossColor m0 m1 m2 e f
  let z2 := crossColor m0 m1 m2 f d
  (x1 == y1) && (y1 == z1) && (x2 == y2) && (y2 == z2)

private def moonWitnessPairs : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) :=
  [ ((1, 4, 5), (2, 3, 7)), ((1, 5, 6), (3, 4, 7)), ((1, 3, 5), (4, 6, 7)), ((1, 3, 6), (2, 4, 5)),
    ((2, 4, 5), (3, 6, 7)), ((1, 2, 5), (4, 6, 7)), ((1, 6, 7), (2, 4, 5)), ((1, 3, 7), (2, 4, 5)),
    ((0, 4, 7), (2, 5, 6)), ((0, 2, 7), (1, 4, 5)), ((0, 3, 5), (2, 4, 6)), ((0, 3, 7), (2, 5, 6)),
    ((2, 3, 7), (4, 5, 6)), ((0, 1, 5), (2, 4, 6)), ((0, 6, 7), (1, 4, 5)), ((0, 2, 6), (1, 4, 5)),
    ((1, 5, 7), (2, 3, 6)), ((0, 2, 5), (4, 6, 7)), ((0, 3, 5), (1, 2, 6)), ((0, 1, 5), (4, 6, 7)),
    ((0, 3, 7), (1, 4, 5)), ((0, 5, 7), (1, 2, 6)), ((1, 2, 5), (3, 6, 7)), ((0, 1, 7), (2, 3, 6)),
    ((0, 4, 5), (3, 6, 7)), ((0, 1, 5), (2, 3, 7)), ((0, 1, 5), (2, 4, 7)), ((0, 3, 5), (1, 4, 6)) ]

private theorem moonWitnessPairs_valid :
    ∀ p ∈ moonWitnessPairs,
      let ((a, b, c), (d, e, f)) := p
      a < 8 ∧ b < 8 ∧ c < 8 ∧ d < 8 ∧ e < 8 ∧ f < 8 ∧
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ d ≠ e ∧ e ≠ f ∧ f ≠ d ∧
      a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ c ≠ d ∧ c ≠ e ∧ c ≠ f := by decide

private def checkTriple (m0 m1 m2 : Nat) : Bool :=
  moonWitnessPairs.any (isMonoPair m0 m1 m2)

private def checkRangeM2 (m0 m1 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let m2 := 31 - k
    if m2 < m1 then true
    else checkTriple m0 m1 m2 && checkRangeM2 m0 m1 k

private def checkRangeM1 (m0 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let m1 := 31 - k
    if m1 < m0 then true
    else checkRangeM2 m0 m1 (32 - m1) && checkRangeM1 m0 k

private def checkRangeM0 : Nat → Bool
  | 0 => true
  | k + 1 =>
    let m0 := 31 - k
    checkRangeM1 m0 (32 - m0) && checkRangeM0 k

private theorem checkRangeM2_spec {m0 m1 : Nat} :
    ∀ k, k ≤ 32 → m1 ≤ 32 - k → checkRangeM2 m0 m1 k = true →
      ∀ m2, 32 - k ≤ m2 → m2 < 32 → m1 ≤ m2 → checkTriple m0 m1 m2 = true
  | 0, _, _, _, m2, h1, h2, _ => by omega
  | k + 1, hk, hm1, h, m2, h1, h2, hle => by
    unfold checkRangeM2 at h
    by_cases hlt : 31 - k < m1
    · omega
    · simp only [hlt, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : m2 = 31 - k
      · subst heq; exact h.1
      · exact checkRangeM2_spec k (by omega) (by omega) h.2 m2 (by omega) h2 hle

private theorem checkRangeM1_spec {m0 : Nat} :
    ∀ k, k ≤ 32 → m0 ≤ 32 - k → checkRangeM1 m0 k = true →
      ∀ m1 m2, 32 - k ≤ m1 → m1 < 32 → m0 ≤ m1 → m1 ≤ m2 → m2 < 32 →
        checkTriple m0 m1 m2 = true
  | 0, _, _, _, m1, _, h1, h2, _, _, _ => by omega
  | k + 1, hk, hm0, h, m1, m2, h1, h2, hle01, hle12, h2lt => by
    unfold checkRangeM1 at h
    by_cases hlt : 31 - k < m0
    · omega
    · simp only [hlt, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : m1 = 31 - k
      · subst heq
        exact checkRangeM2_spec (32 - (31 - k)) (by omega) (by omega) h.1 m2 (by omega) h2lt hle12
      · exact checkRangeM1_spec k (by omega) (by omega) h.2 m1 m2 (by omega) h2 hle01 hle12 h2lt

private theorem checkRangeM0_spec :
    ∀ k, k ≤ 32 → checkRangeM0 k = true →
      ∀ m0 m1 m2, 32 - k ≤ m0 → m0 ≤ m1 → m1 ≤ m2 → m2 < 32 →
        checkTriple m0 m1 m2 = true
  | 0, _, _, m0, _, _, h1, h2, h3, h4 => by omega
  | k + 1, hk, h, m0, m1, m2, h1, hle01, hle12, h2lt => by
    unfold checkRangeM0 at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : m0 = 31 - k
    · subst heq
      exact checkRangeM1_spec (32 - (31 - k)) (by omega) (by omega) h.1 m1 m2 (by omega) (by omega) hle01 hle12 h2lt
    · exact checkRangeM0_spec k (by omega) h.2 m0 m1 m2 (by omega) hle01 hle12 h2lt

-- Split into small chunks of `m0` so each kernel reduction step stays fast and lightweight.
private theorem checkM0_0_7 :
    ∀ m0, m0 < 8 → ∀ m1 m2, m0 ≤ m1 → m1 ≤ m2 → m2 < 32 → checkTriple m0 m1 m2 = true := by
  have hc0 : checkRangeM1 0 32 = true := by decide
  have hc1 : checkRangeM1 1 31 = true := by decide
  have hc2 : checkRangeM1 2 30 = true := by decide
  have hc3 : checkRangeM1 3 29 = true := by decide
  have hc4 : checkRangeM1 4 28 = true := by decide
  have hc5 : checkRangeM1 5 27 = true := by decide
  have hc6 : checkRangeM1 6 26 = true := by decide
  have hc7 : checkRangeM1 7 25 = true := by decide
  intro m0 hm0 m1 m2 h01 h12 h2_
  interval_cases m0
  · exact checkRangeM1_spec 32 (by omega) (by omega) hc0 m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 31 (by omega) (by omega) hc1 m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 30 (by omega) (by omega) hc2 m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 29 (by omega) (by omega) hc3 m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 28 (by omega) (by omega) hc4 m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 27 (by omega) (by omega) hc5 m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 26 (by omega) (by omega) hc6 m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 25 (by omega) (by omega) hc7 m1 m2 (by omega) (by omega) h01 h12 h2_

private theorem checkM0_8_15 :
    ∀ m0, 8 ≤ m0 → m0 < 16 → ∀ m1 m2, m0 ≤ m1 → m1 ≤ m2 → m2 < 32 → checkTriple m0 m1 m2 = true := by
  have hc8  : checkRangeM1 8  24 = true := by decide
  have hc9  : checkRangeM1 9  23 = true := by decide
  have hc10 : checkRangeM1 10 22 = true := by decide
  have hc11 : checkRangeM1 11 21 = true := by decide
  have hc12 : checkRangeM1 12 20 = true := by decide
  have hc13 : checkRangeM1 13 19 = true := by decide
  have hc14 : checkRangeM1 14 18 = true := by decide
  have hc15 : checkRangeM1 15 17 = true := by decide
  intro m0 hlo hhi m1 m2 h01 h12 h2_
  interval_cases m0
  · exact checkRangeM1_spec 24 (by omega) (by omega) hc8  m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 23 (by omega) (by omega) hc9  m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 22 (by omega) (by omega) hc10 m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 21 (by omega) (by omega) hc11 m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 20 (by omega) (by omega) hc12 m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 19 (by omega) (by omega) hc13 m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 18 (by omega) (by omega) hc14 m1 m2 (by omega) (by omega) h01 h12 h2_
  · exact checkRangeM1_spec 17 (by omega) (by omega) hc15 m1 m2 (by omega) (by omega) h01 h12 h2_

private theorem checkM0_16_31 :
    ∀ m0, 16 ≤ m0 → m0 < 32 → ∀ m1 m2, m0 ≤ m1 → m1 ≤ m2 → m2 < 32 → checkTriple m0 m1 m2 = true := by
  have h : checkRangeM0 16 = true := by decide
  intro m0 hlo hhi m1 m2 h01 h12 h2
  exact checkRangeM0_spec 16 (by omega) h m0 m1 m2 (by omega) h01 h12 h2

private theorem checkTriple_all_sorted {m0 m1 m2 : Nat}
    (h01 : m0 ≤ m1) (h12 : m1 ≤ m2) (h2 : m2 < 32) : checkTriple m0 m1 m2 = true := by
  by_cases h1 : m0 < 8
  · exact checkM0_0_7 m0 h1 m1 m2 h01 h12 h2
  · by_cases h2' : m0 < 16
    · exact checkM0_8_15 m0 (by omega) h2' m1 m2 h01 h12 h2
    · exact checkM0_16_31 m0 (by omega) (by omega) m1 m2 h01 h12 h2

private def maskOf (c : TwoColoring 8) (v : Fin 8) (e : Fin 5 → Fin 8) : Nat :=
  (if c.color v (e 0) == false then 1 else 0) +
  (if c.color v (e 1) == false then 2 else 0) +
  (if c.color v (e 2) == false then 4 else 0) +
  (if c.color v (e 3) == false then 8 else 0) +
  (if c.color v (e 4) == false then 16 else 0)

private theorem maskOf_lt (c : TwoColoring 8) (v : Fin 8) (e : Fin 5 → Fin 8) :
    maskOf c v e < 32 := by
  unfold maskOf
  split <;> split <;> split <;> split <;> split <;> omega

private theorem maskOf_bit (c : TwoColoring 8) (v : Fin 8) (e : Fin 5 → Fin 8) (i : Fin 5) :
    (((maskOf c v e) >>> i.val) &&& 1 == 0) = c.color v (e i) := by
  have hcheck : ∀ (b0 b1 b2 b3 b4 : Bool) (k : Fin 5),
      ((((if b0 == false then 1 else 0) +
         (if b1 == false then 2 else 0) +
         (if b2 == false then 4 else 0) +
         (if b3 == false then 8 else 0) +
         (if b4 == false then 16 else 0)) >>> k.val) &&& 1 == 0) =
      match k with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 := by decide
  have h := hcheck (c.color v (e 0)) (c.color v (e 1)) (c.color v (e 2)) (c.color v (e 3)) (c.color v (e 4)) i
  fin_cases i <;> simpa [maskOf] using h

private theorem two_disjoint_of_red_tri_and_pentagon (c : TwoColoring 8)
    (e : Fin 8 → Fin 8) (he : ∀ i j, e i = e j → i = j)
    (hpent : ∀ i j : Fin 5, c.color (e ⟨i.val, by omega⟩) (e ⟨j.val, by omega⟩) = pentagonColoring.color i j)
    (h56 : c.color (e 5) (e 6) = false)
    (h67 : c.color (e 6) (e 7) = false)
    (h75 : c.color (e 7) (e 5) = false) :
    ∃ t₁ t₂ : Triangle 8, Triangle.Disjoint t₁ t₂ ∧
      t₁.isMonochromatic c ∧ t₂.isMonochromatic c := by
  let ep : Fin 5 → Fin 8 := fun i => e ⟨i.val, by omega⟩
  let m0 := maskOf c (e 5) ep
  let m1 := maskOf c (e 6) ep
  let m2 := maskOf c (e 7) ep
  -- Sort (5, 6, 7) by mask value into (q0, q1, q2)
  have hsort : ∃ (q0 q1 q2 : Fin 8),
      (q0 = e 5 ∨ q0 = e 6 ∨ q0 = e 7) ∧
      (q1 = e 5 ∨ q1 = e 6 ∨ q1 = e 7) ∧
      (q2 = e 5 ∨ q2 = e 6 ∨ q2 = e 7) ∧
      q0 ≠ q1 ∧ q1 ≠ q2 ∧ q2 ≠ q0 ∧
      c.color q0 q1 = false ∧ c.color q1 q2 = false ∧ c.color q2 q0 = false ∧
      maskOf c q0 ep ≤ maskOf c q1 ep ∧ maskOf c q1 ep ≤ maskOf c q2 ep := by
    have hne56 : e 5 ≠ e 6 := fun h => by have := he 5 6 h; omega
    have hne67 : e 6 ≠ e 7 := fun h => by have := he 6 7 h; omega
    have hne75 : e 7 ≠ e 5 := fun h => by have := he 7 5 h; omega
    have h65 : c.color (e 6) (e 5) = false := by rw [c.symm]; exact h56
    have h76 : c.color (e 7) (e 6) = false := by rw [c.symm]; exact h67
    have h57 : c.color (e 5) (e 7) = false := by rw [c.symm]; exact h75
    by_cases h01 : m0 ≤ m1
    · by_cases h12 : m1 ≤ m2
      · exact ⟨e 5, e 6, e 7, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hne56, hne67, hne75, h56, h67, h75, h01, h12⟩
      · by_cases h02 : m0 ≤ m2
        · exact ⟨e 5, e 7, e 6, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Ne.symm hne75, Ne.symm hne67, Ne.symm hne56, h57, h76, h65, h02, by omega⟩
        · exact ⟨e 7, e 5, e 6, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), hne75, hne56, hne67, h75, h56, h67, by omega, h01⟩
    · by_cases h02 : m0 ≤ m2
      · exact ⟨e 6, e 5, e 7, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), Ne.symm hne56, Ne.symm hne75, Ne.symm hne67, h65, h57, h76, by omega, h02⟩
      · by_cases h12 : m1 ≤ m2
        · exact ⟨e 6, e 7, e 5, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl, hne67, hne75, hne56, h67, h75, h56, h12, by omega⟩
        · exact ⟨e 7, e 6, e 5, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl, Ne.symm hne67, Ne.symm hne56, Ne.symm hne75, h76, h65, h57, by omega, by omega⟩
  rcases hsort with ⟨q0, q1, q2, hq0, hq1, hq2, hq01, hq12, hq20, hc01, hc12, hc20, hm01, hm12⟩
  let f : Fin 8 → Fin 8
    | ⟨0, _⟩ => e 0 | ⟨1, _⟩ => e 1 | ⟨2, _⟩ => e 2 | ⟨3, _⟩ => e 3 | ⟨4, _⟩ => e 4
    | ⟨5, _⟩ => q0  | ⟨6, _⟩ => q1  | ⟨7, _⟩ => q2
  have hne_ep_q (i : Fin 5) (q : Fin 8) (hq : q = e 5 ∨ q = e 6 ∨ q = e 7) : ep i ≠ q := by
    intro h
    rcases hq with rfl | rfl | rfl <;> (have := he ⟨i.val, by omega⟩ _ h; simp [Fin.ext_iff] at this; omega)
  have hf_inj : ∀ i j : Fin 8, f i = f j → i = j := by
    intro i j h
    by_cases hi : i.val < 5
    · by_cases hj : j.val < 5
      · have hfi : f i = e ⟨i.val, by omega⟩ := by match i, hi with | ⟨0, _⟩, _ => rfl | ⟨1, _⟩, _ => rfl | ⟨2, _⟩, _ => rfl | ⟨3, _⟩, _ => rfl | ⟨4, _⟩, _ => rfl
        have hfj : f j = e ⟨j.val, by omega⟩ := by match j, hj with | ⟨0, _⟩, _ => rfl | ⟨1, _⟩, _ => rfl | ⟨2, _⟩, _ => rfl | ⟨3, _⟩, _ => rfl | ⟨4, _⟩, _ => rfl
        rw [hfi, hfj] at h
        have := he _ _ h; exact Fin.ext (congrArg Fin.val this)
      · exfalso
        have hfi : f i = ep ⟨i.val, hi⟩ := by match i, hi with | ⟨0, _⟩, _ => rfl | ⟨1, _⟩, _ => rfl | ⟨2, _⟩, _ => rfl | ⟨3, _⟩, _ => rfl | ⟨4, _⟩, _ => rfl
        rw [hfi] at h
        fin_cases j <;> first
          | exact hne_ep_q ⟨i.val, hi⟩ q0 hq0 h
          | exact hne_ep_q ⟨i.val, hi⟩ q1 hq1 h
          | exact hne_ep_q ⟨i.val, hi⟩ q2 hq2 h
          | (dsimp at hj; omega)
    · by_cases hj : j.val < 5
      · exfalso
        have hfj : f j = ep ⟨j.val, hj⟩ := by match j, hj with | ⟨0, _⟩, _ => rfl | ⟨1, _⟩, _ => rfl | ⟨2, _⟩, _ => rfl | ⟨3, _⟩, _ => rfl | ⟨4, _⟩, _ => rfl
        rw [hfj] at h
        fin_cases i <;> first
          | exact hne_ep_q ⟨j.val, hj⟩ q0 hq0 h.symm
          | exact hne_ep_q ⟨j.val, hj⟩ q1 hq1 h.symm
          | exact hne_ep_q ⟨j.val, hj⟩ q2 hq2 h.symm
          | (dsimp at hi; omega)
      · fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact False.elim (hq01 h)
          | exact False.elim (hq20 h.symm)
          | exact False.elim (hq01 h.symm)
          | exact False.elim (hq12 h)
          | exact False.elim (hq20 h)
          | exact False.elim (hq12 h.symm)
          | (dsimp at hi hj; omega)
  let k0 := maskOf c q0 ep
  let k1 := maskOf c q1 ep
  let k2 := maskOf c q2 ep
  have hcol_eq : ∀ i j : Fin 8, c.color (f i) (f j) = crossColor k0 k1 k2 i.val j.val := by
    have hlt_eq : ∀ (a b : Fin 8), a.val < b.val → c.color (f a) (f b) = crossColor k0 k1 k2 a.val b.val := by
      intro a b hab
      have hne : (a.val == b.val) = false := beq_false_of_ne (by omega)
      have hle : a.val ≤ b.val := by omega
      unfold crossColor crossColorLe
      simp only [hle, ↓reduceIte, hne, Bool.false_eq_true]
      by_cases hb5 : b.val < 5
      · simp only [hb5, ↓reduceIte]
        have hfa : f a = e ⟨a.val, by omega⟩ := by fin_cases a <;> first | rfl | (dsimp at hab hb5; omega)
        have hfb : f b = e ⟨b.val, by omega⟩ := by fin_cases b <;> first | rfl | (dsimp at hb5; omega)
        rw [hfa, hfb, hpent ⟨a.val, by omega⟩ ⟨b.val, hb5⟩]
        unfold pentagonColoring
        have hne' : (⟨a.val, by omega⟩ : Fin 5) ≠ ⟨b.val, hb5⟩ := by intro h; simp [Fin.ext_iff] at h; omega
        simp only [beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte]
        have hmod : ∀ u v : Fin 5,
            Bool.not ((u.val + 5 - v.val) % 5 == 1 || (u.val + 5 - v.val) % 5 == 4) =
            Bool.not ((v.val + 5 - u.val) % 5 == 1 || (v.val + 5 - u.val) % 5 == 4) := by decide
        exact hmod ⟨a.val, by omega⟩ ⟨b.val, hb5⟩
      · simp only [hb5, ↓reduceIte]
        by_cases ha5 : a.val ≥ 5
        · simp only [ha5, ↓reduceIte]
          fin_cases a <;> fin_cases b <;> first | exact hc01 | (rw [c.symm]; exact hc20) | exact hc12 | (dsimp at ha5 hb5 hab; omega)
        · simp only [ha5, ↓reduceIte]
          have hfa : f a = ep ⟨a.val, by omega⟩ := by fin_cases a <;> first | rfl | (dsimp at ha5; omega)
          rw [hfa, c.symm]
          fin_cases b <;> first
            | simpa [f, k0] using (maskOf_bit c q0 ep ⟨a.val, by omega⟩).symm
            | simpa [f, k1] using (maskOf_bit c q1 ep ⟨a.val, by omega⟩).symm
            | simpa [f, k2] using (maskOf_bit c q2 ep ⟨a.val, by omega⟩).symm
            | (dsimp at hb5; omega)
    intro i j
    by_cases hij : i.val = j.val
    · have : i = j := Fin.ext hij
      subst this; rw [c.irrefl]; unfold crossColor crossColorLe; simp
    · by_cases hlt : i.val < j.val
      · exact hlt_eq i j hlt
      · have hgt : j.val < i.val := by omega
        rw [c.symm, hlt_eq j i hgt]
        unfold crossColor
        have h1 : ¬ (i.val ≤ j.val) := by omega
        have h2 : j.val ≤ i.val := by omega
        simp [h1, h2]
  have hall := checkTriple_all_sorted hm01 hm12 (maskOf_lt c q2 ep)
  unfold checkTriple at hall
  rw [List.any_eq_true] at hall
  rcases hall with ⟨⟨⟨a, b, c'⟩, ⟨d, e', f'⟩⟩, hmem, hmono⟩
  have hval := moonWitnessPairs_valid _ hmem
  rcases hval with ⟨ha, hb, hc', hd, he', hf', hab, hbc, hca, hde, hef, hfd,
    had, hae, haf, hbd, hbe, hbf, hcd, hce, hcf⟩
  simp only [isMonoPair, Bool.and_eq_true, beq_iff_eq] at hmono
  rcases hmono with ⟨⟨⟨hm1, hm2⟩, hm3⟩, hm4⟩
  let t1 : Triangle 8 :=
    ⟨f ⟨a, ha⟩, f ⟨b, hb⟩, f ⟨c', hc'⟩,
      fun h => hab (congrArg Fin.val (hf_inj _ _ h)),
      fun h => hbc (congrArg Fin.val (hf_inj _ _ h)),
      fun h => hca (congrArg Fin.val (hf_inj _ _ h))⟩
  let t2 : Triangle 8 :=
    ⟨f ⟨d, hd⟩, f ⟨e', he'⟩, f ⟨f', hf'⟩,
      fun h => hde (congrArg Fin.val (hf_inj _ _ h)),
      fun h => hef (congrArg Fin.val (hf_inj _ _ h)),
      fun h => hfd (congrArg Fin.val (hf_inj _ _ h))⟩
  refine ⟨t1, t2, ?_, ?_, ?_⟩
  · exact ⟨fun h => had (congrArg Fin.val (hf_inj _ _ h)),
           fun h => hae (congrArg Fin.val (hf_inj _ _ h)),
           fun h => haf (congrArg Fin.val (hf_inj _ _ h)),
           fun h => hbd (congrArg Fin.val (hf_inj _ _ h)),
           fun h => hbe (congrArg Fin.val (hf_inj _ _ h)),
           fun h => hbf (congrArg Fin.val (hf_inj _ _ h)),
           fun h => hcd (congrArg Fin.val (hf_inj _ _ h)),
           fun h => hce (congrArg Fin.val (hf_inj _ _ h)),
           fun h => hcf (congrArg Fin.val (hf_inj _ _ h))⟩
  · exact ⟨by rw [hcol_eq, hcol_eq]; exact hm1, by rw [hcol_eq, hcol_eq]; exact hm2⟩
  · exact ⟨by rw [hcol_eq, hcol_eq]; exact hm3, by rw [hcol_eq, hcol_eq]; exact hm4⟩

/-- **Moon (1966) base case `n = 8`**: every 2-edge-coloring of `K_8` contains two
vertex-disjoint monochromatic triangles. -/
theorem moon_eight_two_triangles (c : TwoColoring 8) :
    ∃ t₁ t₂ : Triangle 8, Triangle.Disjoint t₁ t₂ ∧
      t₁.isMonochromatic c ∧ t₂.isMonochromatic c := by
  obtain ⟨t1, ht1⟩ := ramsey_3_3_ge6 (by omega) c
  obtain ⟨g, hg_inj, hg_avoid, _⟩ := avoidTriangle (by omega) t1
  let cU := c.pullback g hg_inj
  by_cases hU : ∃ t2 : Triangle 5, t2.isMonochromatic cU
  · rcases hU with ⟨t2, ht2⟩
    refine ⟨t1, t2.map g hg_inj, ?_, ht1, (Triangle.map_isMonochromatic c g hg_inj t2).mpr ht2⟩
    exact ⟨(hg_avoid t2.u).1.symm, (hg_avoid t2.v).1.symm, (hg_avoid t2.w).1.symm,
           (hg_avoid t2.u).2.1.symm, (hg_avoid t2.v).2.1.symm, (hg_avoid t2.w).2.1.symm,
           (hg_avoid t2.u).2.2.symm, (hg_avoid t2.v).2.2.symm, (hg_avoid t2.w).2.2.symm⟩
  · have hfree : ∀ t : Triangle 5, ¬ t.isMonochromatic cU := fun t ht => hU ⟨t, ht⟩
    obtain ⟨ep, hep_inj, hep_col⟩ := triangleFree_five_iso_pentagon cU hfree
    let e : Fin 8 → Fin 8
      | ⟨0, _⟩ => g (ep 0) | ⟨1, _⟩ => g (ep 1) | ⟨2, _⟩ => g (ep 2)
      | ⟨3, _⟩ => g (ep 3) | ⟨4, _⟩ => g (ep 4)
      | ⟨5, _⟩ => t1.u     | ⟨6, _⟩ => t1.v     | ⟨7, _⟩ => t1.w
    have he_inj : ∀ i j : Fin 8, e i = e j → i = j := by
      intro i j h
      by_cases hi : i.val < 5
      · by_cases hj : j.val < 5
        · have hfi : e i = g (ep ⟨i.val, hi⟩) := by fin_cases i <;> first | rfl | (dsimp at hi; omega)
          have hfj : e j = g (ep ⟨j.val, hj⟩) := by fin_cases j <;> first | rfl | (dsimp at hj; omega)
          rw [hfi, hfj] at h
          have h1 := congrArg Fin.val (hep_inj _ _ (hg_inj _ _ h))
          exact Fin.ext h1
        · exfalso
          have hfi : e i = g (ep ⟨i.val, hi⟩) := by fin_cases i <;> first | rfl | (dsimp at hi; omega)
          rw [hfi] at h
          fin_cases j <;> first | exact (hg_avoid _).1 h | exact (hg_avoid _).2.1 h | exact (hg_avoid _).2.2 h | (dsimp at hj; omega)
      · by_cases hj : j.val < 5
        · exfalso
          have hfj : e j = g (ep ⟨j.val, hj⟩) := by fin_cases j <;> first | rfl | (dsimp at hj; omega)
          rw [hfj] at h
          fin_cases i <;> first | exact (hg_avoid _).1 h.symm | exact (hg_avoid _).2.1 h.symm | exact (hg_avoid _).2.2 h.symm | (dsimp at hi; omega)
        · fin_cases i <;> fin_cases j <;> first
            | rfl
            | exact False.elim (t1.uv_ne h)
            | exact False.elim (t1.wu_ne h.symm)
            | exact False.elim (t1.uv_ne h.symm)
            | exact False.elim (t1.vw_ne h)
            | exact False.elim (t1.wu_ne h)
            | exact False.elim (t1.vw_ne h.symm)
            | (dsimp at hi hj; omega)
    have hpent : ∀ i j : Fin 5,
        c.color (e ⟨i.val, by omega⟩) (e ⟨j.val, by omega⟩) = pentagonColoring.color i j := by
      intro i j
      have hfi : e ⟨i.val, by omega⟩ = g (ep i) := by fin_cases i <;> rfl
      have hfj : e ⟨j.val, by omega⟩ = g (ep j) := by fin_cases j <;> rfl
      rw [hfi, hfj]; exact hep_col i j
    cases hcol : c.color t1.u t1.v
    · exact two_disjoint_of_red_tri_and_pentagon c e he_inj hpent hcol
        (by rw [← ht1.1, hcol]) (by rw [← ht1.2, ← ht1.1, hcol])
    · -- Flip colors and cyclically rotate C_5 by the pentagon self-complementation `i ↦ 2 * i mod 5`
      let rot : Fin 5 → Fin 5
        | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 3
      let e' : Fin 8 → Fin 8
        | ⟨0, _⟩ => e 0 | ⟨1, _⟩ => e 2 | ⟨2, _⟩ => e 4
        | ⟨3, _⟩ => e 1 | ⟨4, _⟩ => e 3
        | ⟨5, _⟩ => t1.u | ⟨6, _⟩ => t1.v | ⟨7, _⟩ => t1.w
      have he'_inj : ∀ i j : Fin 8, e' i = e' j → i = j := by
        intro i j h
        let σ : Fin 8 → Fin 8
          | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 3 | 5 => 5 | 6 => 6 | 7 => 7
        have hσ : ∀ k : Fin 8, e' k = e (σ k) := by intro k; fin_cases k <;> rfl
        have hσ_inj : ∀ a b : Fin 8, σ a = σ b → a = b := by decide
        rw [hσ i, hσ j] at h
        exact hσ_inj i j (he_inj _ _ h)
      have hpent' : ∀ i j : Fin 5,
          c.flip.color (e' ⟨i.val, by omega⟩) (e' ⟨j.val, by omega⟩) = pentagonColoring.color i j := by
        intro i j
        by_cases hij : i = j
        · subst hij; rw [c.flip.irrefl]; exact (pentagonColoring.irrefl i).symm
        · have hne : e' ⟨i.val, by omega⟩ ≠ e' ⟨j.val, by omega⟩ :=
            fun h => hij (Fin.ext (by have := congrArg Fin.val (he'_inj _ _ h); exact this))
          have hfi : e' ⟨i.val, by omega⟩ = e ⟨(rot i).val, by omega⟩ := by fin_cases i <;> rfl
          have hfj : e' ⟨j.val, by omega⟩ = e ⟨(rot j).val, by omega⟩ := by fin_cases j <;> rfl
          change (if (e' ⟨i.val, by omega⟩ == e' ⟨j.val, by omega⟩) = true then false
                  else !c.color (e' ⟨i.val, by omega⟩) (e' ⟨j.val, by omega⟩)) = pentagonColoring.color i j
          have hbeq : (e' ⟨i.val, by omega⟩ == e' ⟨j.val, by omega⟩) = false := beq_false_of_ne hne
          rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, hfi, hfj, hpent]
          have hrot : ∀ a b : Fin 5, a ≠ b →
              Bool.not (pentagonColoring.color (rot a) (rot b)) = pentagonColoring.color a b := by decide
          exact hrot i j hij
      have h56' : c.flip.color (e' 5) (e' 6) = false := by
        change c.flip.color t1.u t1.v = false
        unfold TwoColoring.flip; simp [beq_false_of_ne t1.uv_ne, hcol]
      have h67' : c.flip.color (e' 6) (e' 7) = false := by
        change c.flip.color t1.v t1.w = false
        unfold TwoColoring.flip; simp [beq_false_of_ne t1.vw_ne, ← ht1.1, hcol]
      have h75' : c.flip.color (e' 7) (e' 5) = false := by
        change c.flip.color t1.w t1.u = false
        unfold TwoColoring.flip; simp [beq_false_of_ne t1.wu_ne, ← ht1.2, ← ht1.1, hcol]
      obtain ⟨s1, s2, hdisj, hs1, hs2⟩ :=
        two_disjoint_of_red_tri_and_pentagon c.flip e' he'_inj hpent' h56' h67' h75'
      exact ⟨s1, s2, hdisj,
        (Triangle.isMonochromatic_flip c s1).mp hs1,
        (Triangle.isMonochromatic_flip c s2).mp hs2⟩

/-! ## Moon (1966) Complete Triangle Upper Bound for all `n ≥ 2, n ≠ 5` -/

/-- The Upper Bound Theorem of Moon (1966) for JSP-000845:
For every `n ≥ 2` with `n ≠ 5` (the unique exception is `n = 5`, where Red/Blue `C_5` leaves 5
uncovered), every 2-edge-coloring of `K_n` admits a packing of pairwise vertex-disjoint
monochromatic triangles leaving at most `optimalUncoveredBound n = 2 + (n - 2) % 3` vertices
uncovered. -/
def jsp000845UpperBoundStatement : Prop :=
  ∀ (n : Nat), 2 ≤ n → n ≠ 5 →
    ∀ (c : TwoColoring n),
      ∃ (ts : List (Triangle n)),
        ValidPacking c ts ∧ n - 3 * ts.length ≤ optimalUncoveredBound n

theorem jsp000845_upper_bound_proven : jsp000845UpperBoundStatement := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hne5 c
    by_cases hle4 : n ≤ 4
    · refine ⟨[], ⟨trivial, fun _ h => nomatch h⟩, ?_⟩
      unfold optimalUncoveredBound; omega
    · by_cases hle7 : n ≤ 7
      · obtain ⟨t, ht⟩ := ramsey_3_3_ge6 (by omega) c
        refine ⟨[t], ?_, ?_⟩
        · constructor
          · constructor
            · intro _ h; cases h
            · trivial
          · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact ht
        · unfold optimalUncoveredBound; simp; omega
      · by_cases h8 : n = 8
        · subst h8
          obtain ⟨t1, t2, hdisj, ht1, ht2⟩ := moon_eight_two_triangles c
          refine ⟨[t1, t2], ?_, ?_⟩
          · constructor
            · constructor
              · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hdisj
              · constructor
                · intro _ h; cases h
                · trivial
            · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl <;> assumption
          · unfold optimalUncoveredBound; simp
        · -- n ≥ 9: extract one monochromatic triangle and apply IH on the remaining n - 3 ≥ 6 vertices
          obtain ⟨t, ht⟩ := ramsey_3_3_ge6 (by omega) c
          obtain ⟨f, hf_inj, hf_avoid, _⟩ := avoidTriangle (by omega) t
          obtain ⟨ts', hpack', hbound'⟩ := ih (n - 3) (by omega) (by omega) (by omega) (c.pullback f hf_inj)
          let ts := ts'.map (Triangle.map f hf_inj)
          have hpack_ts : ValidPacking c ts := ValidPacking_map c f hf_inj ts' hpack'
          refine ⟨t :: ts, ⟨⟨?_, hpack_ts.1⟩, ?_⟩, ?_⟩
          · intro s hs
            simp only [ts, List.mem_map] at hs
            rcases hs with ⟨s', _, rfl⟩
            exact ⟨(hf_avoid s'.u).1.symm, (hf_avoid s'.v).1.symm, (hf_avoid s'.w).1.symm,
                   (hf_avoid s'.u).2.1.symm, (hf_avoid s'.v).2.1.symm, (hf_avoid s'.w).2.1.symm,
                   (hf_avoid s'.u).2.2.symm, (hf_avoid s'.v).2.2.symm, (hf_avoid s'.w).2.2.symm⟩
          · intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs'
            · exact ht
            · exact hpack_ts.2 s hs'
          · have hlen : (t :: ts).length = ts'.length + 1 := by simp [ts]
            rw [hlen]
            unfold optimalUncoveredBound at hbound' ⊢
            omega

/-- Combined exact Moon (1966) theorem for all `n ≥ 2, n ≠ 5`. -/
theorem jsp000845_exact_triangles (n : Nat) (hn : 2 ≤ n) (hne5 : n ≠ 5) :
    (∃ c : TwoColoring n, ∀ ts : List (Triangle n), ValidPacking c ts →
      n - 3 * ts.length ≥ optimalUncoveredBound n) ∧
    (∀ c : TwoColoring n, ∃ ts : List (Triangle n), ValidPacking c ts ∧
      n - 3 * ts.length ≤ optimalUncoveredBound n) :=
  ⟨⟨canonicalColoring n, fun ts hpack => canonicalColoring_lower_bound n hn ts hpack⟩,
   jsp000845_upper_bound_proven n hn hne5⟩

end JSP000845
