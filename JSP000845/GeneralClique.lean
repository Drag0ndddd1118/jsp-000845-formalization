/-
Copyright (c) 2026 Qin Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Qin Zhao
Problem: JSP-000845 / Erdős Problem #1015
Reference:
- S. A. Burr, P. Erdős, and J. H. Spencer (1975), "Ramsey theorems for multiple copies of graphs",
  Trans. Amer. Math. Soc. 209: 87–99 (Theorem 6).
- P. Erdős (1947), "Some remarks on the theory of graphs", Bull. AMS 53: 292–294.
- Formal statement signatures aligned verbatim with `google-deepmind/formal-conjectures`
  (`FormalConjectures/ErdosProblems/1015.lean` and `FormalConjectures/Wikipedia/RamseyNumbers.lean`).
-/

import Mathlib

open Filter

namespace JSP000845

/-! ## Exact definitions aligned with `FormalConjectures/Wikipedia/RamseyNumbers.lean`
and `FormalConjectures/ErdosProblems/1015.lean` -/

/-- `IsGraphRamsey n k l` means every simple graph `G` on `Fin n` has either a `k`-clique in `G`
or an `l`-clique in `Gᶜ`. -/
def IsGraphRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ (Gᶜ).CliqueFree l)

/-- The classical two-color graph Ramsey number `R(k, l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  sInf {n : ℕ | IsGraphRamsey n k l}

local notation "R(" k ", " l ")" => classicalRamsey k l

/-- `CanLeave t n b` means that in any two-colouring of the edges of `K_n` there are vertex-disjoint
monochromatic copies of `K_t` (not necessarily of the same colour) that cover all but at most `b`
vertices. -/
def CanLeave (t n b : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ P : Finset (Finset (Fin n)),
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
    n - (P.biUnion id).card ≤ b

/-- `f t n` is the minimal `b` such that `CanLeave t n b`. -/
noncomputable def f (t n : ℕ) : ℕ :=
  sInf {b | CanLeave t n b}

/-- The exact asymptotic value of `f(t, n)` for `t ≥ 3` and large `n`:
`R(t, t - 1) - 1 + (n - (R(t, t - 1) - 1)) % t`. -/
noncomputable def erdos_1015_answer (t n : ℕ) : ℕ :=
  R(t, t - 1) - 1 + (n - (R(t, t - 1) - 1)) % t

/-! ## Self-contained Ramsey theory lemmas -/

lemma IsGraphRamsey.symm {n k l : ℕ} (h : IsGraphRamsey n k l) : IsGraphRamsey n l k := by
  intro G ⟨h1, h2⟩
  exact h Gᶜ ⟨h2, by simpa using h1⟩

lemma IsGraphRamsey.mono_left {n m k l : ℕ} (hnm : n ≤ m) (h : IsGraphRamsey n k l) :
    IsGraphRamsey m k l := by
  intro G ⟨hG, hGc⟩
  let f : Fin n ↪ Fin m := ⟨fun i => ⟨i.val, by omega⟩, fun i j hij => by
    simp [Fin.ext_iff] at hij; exact Fin.ext hij⟩
  let H : SimpleGraph (Fin n) := G.comap f
  have hH : H.CliqueFree k := by
    intro s hs
    apply hG (s.map f)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact hs.1 ha hb (fun hab => hxy (congrArg f hab))
    · rw [Finset.card_map]; exact hs.2
  have hHc : Hᶜ.CliqueFree l := by
    intro s hs
    apply hGc (s.map f)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hne : a ≠ b := fun hab => hxy (congrArg f hab)
      have hadj := hs.1 ha hb hne
      refine ⟨hxy, ?_⟩
      exact hadj.2
    · rw [Finset.card_map]; exact hs.2
  exact h H ⟨hH, hHc⟩

/-- Helper: lifting a Ramsey property to any `Finset V` of cardinality at least `R(k, l)`. -/
private lemma exists_clique_in_finset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) {n k l : ℕ}
    (hR : IsGraphRamsey n k l) (hU : n ≤ U.card) :
    (∃ K ⊆ U, G.IsNClique k K) ∨ (∃ L ⊆ U, Gᶜ.IsNClique l L) := by
  classical
  let e : Fin U.card ≃ U := U.equivFin.symm
  let inc : Fin n ↪ V := ⟨fun i => (e ⟨i.val, by omega⟩).val, fun i j hij => by
    have : e ⟨i.val, by omega⟩ = e ⟨j.val, by omega⟩ := Subtype.ext hij
    have := e.injective this
    simp [Fin.ext_iff] at this
    exact Fin.ext this⟩
  let H : SimpleGraph (Fin n) := G.comap inc
  have h := hR H
  by_contra hnone
  push Not at hnone
  apply h
  refine ⟨?_, ?_⟩
  · intro s hs
    have hsub : s.map inc ⊆ U := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact (e ⟨a.val, by omega⟩).property
    apply hnone.1 (s.map inc) hsub
    refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hs.1 ha hb (fun hab => hxy (congrArg inc hab))
  · intro s hs
    have hsub : s.map inc ⊆ U := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact (e ⟨a.val, by omega⟩).property
    apply hnone.2 (s.map inc) hsub
    refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hadj := hs.1 ha hb (fun hab => hxy (congrArg inc hab))
    exact ⟨hxy, hadj.2⟩

/-- **Erdős–Szekeres upper bound**: `R(k, l) ≤ C(k + l - 2, k - 1)` for all `k, l ≥ 1`. -/
theorem isGraphRamsey_choose (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    IsGraphRamsey ((k + l - 2).choose (k - 1)) k l := by
  classical
  have aux : ∀ s : ℕ, ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → k + l = s →
      IsGraphRamsey ((k + l - 2).choose (k - 1)) k l := by
    intro s
    induction s with
    | zero => intro k l hk hl hs; omega
    | succ s ih =>
      intro k l hk hl hs
      by_cases hk1 : k = 1
      · subst hk1
        intro G ⟨hG, _⟩
        exact hG {⟨0, by simp⟩} (by simp [SimpleGraph.isNClique_iff])
      · by_cases hl1 : l = 1
        · subst hl1
          intro G ⟨_, hGc⟩
          exact hGc {⟨0, by rw [show k + 1 - 2 = k - 1 by omega, Nat.choose_self]; omega⟩}
            (by simp [SimpleGraph.isNClique_iff])
        · -- k ≥ 2 and l ≥ 2
          have hpascal : (k + l - 2).choose (k - 1) =
              ((k - 1) + l - 2).choose ((k - 1) - 1) + (k + (l - 1) - 2).choose (k - 1) := by
            have he1 : k + l - 2 = (k + l - 3) + 1 := by omega
            have he2 : k - 1 = (k - 2) + 1 := by omega
            have he3 : (k - 1) + l - 2 = k + l - 3 := by omega
            have he4 : k + (l - 1) - 2 = k + l - 3 := by omega
            have he5 : (k - 1) - 1 = k - 2 := by omega
            rw [he3, he4, he5, he1, he2, Nat.choose_succ_succ]
          intro G ⟨hG, hGc⟩
          let n := (k + l - 2).choose (k - 1)
          have hn_pos : 0 < n := Nat.choose_pos (by omega)
          let v0 : Fin n := ⟨0, hn_pos⟩
          let rest : Finset (Fin n) := Finset.univ.erase v0
          let N1 : Finset (Fin n) := rest.filter (fun u => G.Adj v0 u)
          let N2 : Finset (Fin n) := rest.filter (fun u => ¬ G.Adj v0 u)
          have hcard_sum : N1.card + N2.card = n - 1 := by
            have hunion : N1 ∪ N2 = rest := by
              ext u; simp only [N1, N2, Finset.mem_union, Finset.mem_filter]; tauto
            have hdisj : Disjoint N1 N2 := by
              rw [Finset.disjoint_left]; intro u h1 h2
              exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v0),
                Finset.card_univ, Fintype.card_fin]
          have h1R : IsGraphRamsey (((k - 1) + l - 2).choose ((k - 1) - 1)) (k - 1) l :=
            ih (k - 1) l (by omega) hl (by omega)
          have h2R : IsGraphRamsey ((k + (l - 1) - 2).choose (k - 1)) k (l - 1) :=
            ih k (l - 1) hk (by omega) (by omega)
          have hbig : ((k - 1) + l - 2).choose ((k - 1) - 1) ≤ N1.card ∨
                      (k + (l - 1) - 2).choose (k - 1) ≤ N2.card := by
            --Wait: N1.card + N2.card = n - 1 = a + b - 1, so a ≤ N1.card ∨ b ≤ N2.card!
            by_contra hnot
            push Not at hnot
            omega
          rcases hbig with hN1 | hN2
          · rcases exists_clique_in_finset G N1 h1R hN1 with ⟨K, hKN1, hK⟩ | ⟨L, _, hL⟩
            · have hv0_not : v0 ∉ K := fun hv =>
                (Finset.mem_erase.mp (Finset.mem_filter.mp (hKN1 hv)).1).1 rfl
              apply hG (insert v0 K)
              refine ⟨?_, ?_⟩
              · intro x hx y hy hxy
                simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
                rcases hx with rfl | hx <;> rcases hy with rfl | hy
                · exact False.elim (hxy rfl)
                · exact (Finset.mem_filter.mp (hKN1 hy)).2
                · exact (G.adj_comm _ _).mp (Finset.mem_filter.mp (hKN1 hx)).2
                · exact hK.1 hx hy hxy
              · rw [Finset.card_insert_of_notMem hv0_not, hK.2]; omega
            · exact hGc L hL
          · rcases exists_clique_in_finset G N2 h2R hN2 with ⟨K, _, hK⟩ | ⟨L, hLN2, hL⟩
            · exact hG K hK
            · have hv0_not : v0 ∉ L := fun hv =>
                (Finset.mem_erase.mp (Finset.mem_filter.mp (hLN2 hv)).1).1 rfl
              apply hGc (insert v0 L)
              refine ⟨?_, ?_⟩
              · intro x hx y hy hxy
                simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
                rcases hx with rfl | hx <;> rcases hy with rfl | hy
                · exact False.elim (hxy rfl)
                · exact ⟨hxy, (Finset.mem_filter.mp (hLN2 hy)).2⟩
                · exact ⟨hxy, fun h => (Finset.mem_filter.mp (hLN2 hx)).2 ((G.adj_comm _ _).mp h)⟩
                · exact hL.1 hx hy hxy
              · rw [Finset.card_insert_of_notMem hv0_not, hL.2]; omega
  exact aux (k + l) k l hk hl rfl

theorem ramsey_nonempty (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    {n : ℕ | IsGraphRamsey n k l}.Nonempty :=
  ⟨(k + l - 2).choose (k - 1), isGraphRamsey_choose k l hk hl⟩

theorem isGraphRamsey_classicalRamsey (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    IsGraphRamsey R(k, l) k l :=
  Nat.sInf_mem (ramsey_nonempty k l hk hl)

theorem classicalRamsey_le_choose (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    R(k, l) ≤ (k + l - 2).choose (k - 1) :=
  Nat.sInf_le (isGraphRamsey_choose k l hk hl)

theorem classicalRamsey_le_of_isGraphRamsey {n k l : ℕ} (h : IsGraphRamsey n k l) :
    R(k, l) ≤ n :=
  Nat.sInf_le h

theorem not_isGraphRamsey_of_lt {n k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hn : n < R(k, l)) :
    ¬ IsGraphRamsey n k l := by
  intro h
  have hle : R(k, l) ≤ n := Nat.sInf_le (s := {n | IsGraphRamsey n k l}) h
  exact (not_le_of_gt hn) hle

/-- For `t ≥ 3`, `t ≤ R(t, t - 1)` (witnessed by the complete graph `⊤` on `Fin (t - 1)`). -/
theorem self_le_classicalRamsey_pred (t : ℕ) (ht : 3 ≤ t) :
    t ≤ R(t, t - 1) := by
  have hnot : ¬ IsGraphRamsey (t - 1) t (t - 1) := by
    intro h
    apply h (⊤ : SimpleGraph (Fin (t - 1)))
    refine ⟨?_, ?_⟩
    · intro s hs
      have hcard := hs.2
      have hle : s.card ≤ t - 1 := by
        calc s.card ≤ (Finset.univ : Finset (Fin (t - 1))).card := Finset.card_le_univ s
          _ = t - 1 := Fintype.card_fin (t - 1)
      omega
    · intro s hs
      have hcard : 2 ≤ s.card := by have := hs.2; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
      have hadj := hs.1 ha hb hab
      exact hadj.2 hadj.1
  by_contra hlt
  push Not at hlt
  exact hnot ((isGraphRamsey_classicalRamsey t (t - 1) (by omega) (by omega)).mono_left (by omega))

theorem classicalRamsey_mono_kl {k1 k2 l1 l2 : ℕ}
    (hk1 : 1 ≤ k1) (hl1 : 1 ≤ l1) (hk : k1 ≤ k2) (hl : l1 ≤ l2) :
    R(k1, l1) ≤ R(k2, l2) := by
  apply Nat.sInf_le
  intro G ⟨hG, hGc⟩
  apply isGraphRamsey_classicalRamsey k2 l2 (by omega) (by omega) G
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (s := s) (n := k1) (by rw [hs.2]; exact hk)
    exact hG t ⟨hs.1.subset (Finset.coe_subset.mpr hts), htcard⟩
  · intro s hs
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (s := s) (n := l1) (by rw [hs.2]; exact hl)
    exact hGc t ⟨hs.1.subset (Finset.coe_subset.mpr hts), htcard⟩

/-! ## Erdős (1947) exponential lower bound: `2 ^ ((m - 1) / 2) < R(m, m)` for `m ≥ 3` -/

private lemma descFactorial_le_pow (n m : ℕ) : n.descFactorial m ≤ n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    calc (n - m) * n.descFactorial m ≤ n * n ^ m := Nat.mul_le_mul (Nat.sub_le n m) ih

private lemma erdos_1947_arith {m : ℕ} (hm : 3 ≤ m) :
    let n := 2 ^ ((m - 1) / 2)
    2 * n.choose m < 2 ^ (m.choose 2) := by
  intro n
  have hm_fact_gt2 : 2 < m.factorial := by
    have : (3 : ℕ).factorial ≤ m.factorial := Nat.factorial_le hm
    norm_num at this
    omega
  have hexp : m * ((m - 1) / 2) ≤ m.choose 2 := by
    rw [Nat.choose_two_right]
    have h2 : 2 * ((m - 1) / 2) ≤ m - 1 := Nat.mul_div_le (m - 1) 2
    have hmul : 2 * (m * ((m - 1) / 2)) ≤ m * (m - 1) := by
      calc 2 * (m * ((m - 1) / 2)) = m * (2 * ((m - 1) / 2)) := by ring
        _ ≤ m * (m - 1) := Nat.mul_le_mul_left m h2
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hpow : n ^ m ≤ 2 ^ (m.choose 2) := by
    calc n ^ m = (2 ^ ((m - 1) / 2)) ^ m := rfl
      _ = 2 ^ (m * ((m - 1) / 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (m.choose 2) := Nat.pow_le_pow_right (by omega) hexp
  have hcf : m.factorial * n.choose m ≤ n ^ m := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    have hdvd : m.factorial ∣ n.descFactorial m := Nat.factorial_dvd_descFactorial n m
    rw [Nat.mul_div_cancel' hdvd]
    exact descFactorial_le_pow n m
  have hn_pos : 0 < n := by positivity
  by_cases hc0 : n.choose m = 0
  · rw [hc0]; simp
  · have hlt : 2 * n.choose m < m.factorial * n.choose m :=
      Nat.mul_lt_mul_of_pos_right hm_fact_gt2 (by omega)
    omega

/-- **Erdős (1947) counting lower bound**: for every `m ≥ 3`, `2 ^ ((m - 1) / 2) < R(m, m)`. -/
theorem erdos_1947_ramsey_lower {m : ℕ} (hm : 3 ≤ m) :
    2 ^ ((m - 1) / 2) < R(m, m) := by
  classical
  let n := 2 ^ ((m - 1) / 2)
  have hnot : ¬ IsGraphRamsey n m m := by
    let E := {p : Fin n × Fin n // p.1 < p.2}
    let C := E → Bool
    let toGraph (c : C) : SimpleGraph (Fin n) :=
      { Adj := fun u v =>
          if h : u < v then c ⟨(u, v), h⟩ = true
          else if h' : v < u then c ⟨(v, u), h'⟩ = true
          else False
        symm := ⟨fun u v h => by
          by_cases h1 : u < v
          · have h2 : ¬ v < u := not_lt_of_gt h1
            simpa [h1, h2] using h
          · by_cases h2 : v < u
            · simpa [h1, h2] using h
            · simp [h1, h2] at h⟩
        loopless := ⟨by intro u; simp⟩ }
    let edgeSet (S : Finset (Fin n)) : Finset E :=
      Finset.univ.filter (fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S)
    have hedgeSet_card (S : Finset (Fin n)) : (edgeSet S).card = S.card.choose 2 := by
      let f : E → Finset (Fin n) := fun e => {e.val.1, e.val.2}
      have hinj : Set.InjOn f (edgeSet S : Set E) := by
        intro e1 _ e2 _ heq
        apply Subtype.ext
        have h1 : e1.val.1 ∈ ({e2.val.1, e2.val.2} : Finset (Fin n)) := by
          change e1.val.1 ∈ f e2; rw [← heq]; simp [f]
        have h2 : e1.val.2 ∈ ({e2.val.1, e2.val.2} : Finset (Fin n)) := by
          change e1.val.2 ∈ f e2; rw [← heq]; simp [f]
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hlt1 := e1.property
        have hlt2 := e2.property
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exfalso; rw [h1, h2] at hlt1; exact lt_irrefl _ hlt1
        · exact Prod.ext h1 h2
        · exfalso; rw [h1, h2] at hlt1; exact lt_asymm hlt1 hlt2
        · exfalso; rw [h1, h2] at hlt1; exact lt_irrefl _ hlt1
      have himg : (edgeSet S).image f = S.powersetCard 2 := by
        ext T
        simp only [Finset.mem_image, edgeSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powersetCard, f]
        constructor
        · rintro ⟨⟨⟨u, v⟩, huv⟩, ⟨hu, hv⟩, rfl⟩
          refine ⟨?_, Finset.card_pair (ne_of_lt huv)⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rintro ⟨hTS, hTcard⟩
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hTcard
          have ha : a ∈ S := hTS (by simp)
          have hb : b ∈ S := hTS (by simp)
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨⟨(a, b), hlt⟩, ⟨ha, hb⟩, rfl⟩
          · exact ⟨⟨(b, a), hgt⟩, ⟨hb, ha⟩, Finset.pair_comm b a⟩
      rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_powersetCard]
    let badColor (S : Finset (Fin n)) (b : Bool) : Finset C :=
      Finset.univ.filter (fun c => ∀ e ∈ edgeSet S, c e = b)
    have hbadColor_card (S : Finset (Fin n)) (b : Bool) :
        (badColor S b).card = 2 ^ (Fintype.card E - S.card.choose 2) := by
      let rest := Finset.univ \ edgeSet S
      let φ : C → ({e : E // e ∈ rest} → Bool) := fun c e => c e.val
      have hbij : Finset.card (badColor S b) = Fintype.card ({e : E // e ∈ rest} → Bool) := by
        refine Finset.card_bij (fun c _ => φ c) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro c1 hc1 c2 hc2 heq
          funext e
          by_cases he : e ∈ edgeSet S
          · rw [(Finset.mem_filter.mp hc1).2 e he, (Finset.mem_filter.mp hc2).2 e he]
          · exact congrFun heq ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩⟩
        · intro g _
          let c : C := fun e =>
            if he : e ∈ edgeSet S then b else g ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩⟩
          refine ⟨c, ?_, ?_⟩
          · simp only [badColor, Finset.mem_filter, Finset.mem_univ, true_and]
            intro e he; simp [c, he]
          · funext ⟨e, he⟩
            have hnot : e ∉ edgeSet S := (Finset.mem_sdiff.mp he).2
            simp [φ, c, hnot]
      rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hedgeSet_card]
    let badAll : Finset C :=
      ((Finset.univ : Finset (Fin n)).powersetCard m).biUnion
        (fun S => badColor S true ∪ badColor S false)
    have hbadAll_lt : badAll.card < Fintype.card C := by
      have hcardC : Fintype.card C = 2 ^ (Fintype.card E) := by
        simp [C]
      by_cases hnm : m ≤ n
      · have hE_ge : m.choose 2 ≤ Fintype.card E := by
          obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hnm)
          calc m.choose 2 = S.card.choose 2 := by rw [hScard]
            _ = (edgeSet S).card := (hedgeSet_card S).symm
            _ ≤ Fintype.card E := Finset.card_le_univ _
        have hle : badAll.card ≤
            (2 * n.choose m) * 2 ^ (Fintype.card E - m.choose 2) := by
          calc badAll.card
              ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                  (badColor S true ∪ badColor S false).card := Finset.card_biUnion_le
            _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                  ((badColor S true).card + (badColor S false).card) :=
                Finset.sum_le_sum (fun S _ => Finset.card_union_le _ _)
            _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                  (2 * 2 ^ (Fintype.card E - m.choose 2)) := by
                refine Finset.sum_congr rfl (fun S hS => ?_)
                have hSc : S.card = m := (Finset.mem_powersetCard.mp hS).2
                rw [hbadColor_card S true, hbadColor_card S false, hSc]; ring
            _ = n.choose m * (2 * 2 ^ (Fintype.card E - m.choose 2)) := by
                simp [Finset.card_powersetCard]
            _ = (2 * n.choose m) * 2 ^ (Fintype.card E - m.choose 2) := by ring
        have harith := erdos_1947_arith hm
        have hpow_pos : 0 < 2 ^ (Fintype.card E - m.choose 2) := by positivity
        calc badAll.card
            ≤ (2 * n.choose m) * 2 ^ (Fintype.card E - m.choose 2) := hle
          _ < 2 ^ (m.choose 2) * 2 ^ (Fintype.card E - m.choose 2) :=
              Nat.mul_lt_mul_of_pos_right harith hpow_pos
          _ = 2 ^ (Fintype.card E) := by rw [← pow_add, Nat.add_sub_of_le hE_ge]
          _ = Fintype.card C := hcardC.symm
      · have hemp : ((Finset.univ : Finset (Fin n)).powersetCard m) = ∅ := by
          rw [Finset.powersetCard_eq_empty]; simp; omega
        simp [badAll, hemp, hcardC]
    have hex : ∃ c : C, c ∉ badAll := by
      by_contra hall
      push Not at hall
      have hle : Fintype.card C ≤ badAll.card := by
        calc Fintype.card C = (Finset.univ : Finset C).card := (Finset.card_univ).symm
          _ ≤ badAll.card := Finset.card_le_card (fun c _ => hall c)
      omega
    rcases hex with ⟨c, hc⟩
    intro hR
    apply hR (toGraph c)
    refine ⟨?_, ?_⟩
    · intro S hS
      apply hc
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.2⟩, ?_⟩
      refine Finset.mem_union_left _ ?_
      simp only [badColor, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
      have hadj := hS.1 h1 h2 (ne_of_lt e.property)
      simpa [toGraph, e.property] using hadj
    · intro S hS
      apply hc
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.2⟩, ?_⟩
      refine Finset.mem_union_right _ ?_
      simp only [badColor, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
      have hadj := hS.1 h1 h2 (ne_of_lt e.property)
      have hnot_true : c e ≠ true := by
        intro ht; apply hadj.2; simp [toGraph, e.property, ht]
      cases hce : c e <;> simp_all
  by_contra hlt
  push Not at hlt
  exact hnot ((isGraphRamsey_classicalRamsey m m (by omega) (by omega)).mono_left hlt)

/-! ## Burr–Erdős–Spencer (1975, Theorem 6) Exact Theorem for all `t ≥ 3` -/

private lemma card_biUnion_of_pairwiseDisjoint_nClique {t n : ℕ}
    (P : Finset (Finset (Fin n)))
    (hdisj : (P : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hclique : ∀ K ∈ P, K.card = t) :
    (P.biUnion id).card = t * P.card := by
  rw [Finset.card_biUnion hdisj]
  calc ∑ K ∈ P, K.card = ∑ _K ∈ P, t := Finset.sum_congr rfl hclique
    _ = P.card * t := by simp
    _ = t * P.card := mul_comm _ _

/-- **Lower bound (`erdos_1015_lower`)**: for `t ≥ 3` and every `n ≥ R(t, t - 1) - 1`,
`erdos_1015_answer t n ≤ f t n`. -/
theorem erdos_1015_lower (t n : ℕ) (ht : 3 ≤ t) (hn : R(t, t - 1) - 1 ≤ n) :
    erdos_1015_answer t n ≤ f t n := by
  classical
  let r := R(t, t - 1) - 1
  have hR_pos : 1 ≤ R(t, t - 1) := by have := self_le_classicalRamsey_pred t ht; omega
  have hr_lt : r < R(t, t - 1) := by omega
  have hnotR : ¬ IsGraphRamsey r t (t - 1) := not_isGraphRamsey_of_lt (by omega) (by omega) hr_lt
  unfold IsGraphRamsey at hnotR
  push Not at hnotR
  obtain ⟨G0, hG0, hG0c⟩ := hnotR
  -- Construct extremal graph on Fin n: B = {i | i < r} carries G0; A = {i | r ≤ i} is a clique;
  -- all cross edges between A and B are non-edges (i.e. edges of Gᶜ).
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v =>
        if hu : u.val < r then
          if hv : v.val < r then G0.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else False
        else
          if _hv : v.val < r then False else u ≠ v
      symm := ⟨by
        intro u v
        by_cases hu : u.val < r <;> by_cases hv : v.val < r
        · simp [hu, hv, G0.adj_comm]
        · simp [hu, hv]
        · simp [hu, hv]
        · simp [hu, hv, ne_comm]⟩
      loopless := ⟨by
        intro u
        by_cases hu : u.val < r <;> simp [hu]⟩ }
  let A : Finset (Fin n) := Finset.univ.filter (fun u => r ≤ u.val)
  have hA_card : A.card = n - r := by
    let B : Finset (Fin n) := Finset.univ.filter (fun u => u.val < r)
    have hB_card : B.card = r := by
      let fB : Fin r → Fin n := fun i => ⟨i.val, by omega⟩
      have hB_eq : B = Finset.univ.image fB := by
        ext u; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fB]
        constructor
        · intro hu; exact ⟨⟨u.val, hu⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [hB_eq, Finset.card_image_of_injective _ (fun i j h => Fin.ext (by simp [fB, Fin.ext_iff] at h; exact h)),
          Finset.card_univ, Fintype.card_fin]
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro u hA hB
      have h1 := (Finset.mem_filter.mp hA).2
      have h2 := (Finset.mem_filter.mp hB).2
      omega
    have hAB_union : A ∪ B = Finset.univ := by
      ext u; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hsum := Finset.card_union_of_disjoint hAB_disj
    rw [hAB_union, Finset.card_univ, Fintype.card_fin, hB_card] at hsum
    omega
  have hclique_in_A : ∀ K : Finset (Fin n), G.IsNClique t K ∨ Gᶜ.IsNClique t K → K ⊆ A := by
    intro K hK
    rcases hK with hG | hGc
    · by_cases hB : ∃ u ∈ K, u.val < r
      · exfalso
        rcases hB with ⟨u, huK, hur⟩
        have hallB : ∀ v ∈ K, v.val < r := by
          intro v hvK
          by_cases huv : u = v
          · subst huv; exact hur
          · have hadj := hG.1 huK hvK huv
            by_contra hv_ge
            simp [G, hur, hv_ge] at hadj
        have hr_pos : 0 < r := by have := self_le_classicalRamsey_pred t ht; omega
        let proj : Fin n → Fin r := fun x => if hx : x.val < r then ⟨x.val, hx⟩ else ⟨0, hr_pos⟩
        have hinj : Set.InjOn proj (K : Set (Fin n)) := by
          intro x hx y hy hxy
          have hx' := hallB x hx
          have hy' := hallB y hy
          simp only [proj, hx', hy', ↓reduceDIte, Fin.ext_iff] at hxy
          exact Fin.ext hxy
        apply hG0 (K.image proj)
        refine ⟨?_, by rw [Finset.card_image_of_injOn hinj, hG.2]⟩
        intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        have hxy : x ≠ y := fun he => hab (congrArg proj he)
        have hx' := hallB x hx
        have hy' := hallB y hy
        have hadj := hG.1 hx hy hxy
        simp only [G, hx', hy', ↓reduceDIte] at hadj
        simpa [proj, hx', hy'] using hadj
      · push Not at hB
        intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hB v hv⟩
    · exfalso
      -- A is a G-clique, so K ∩ A has at most 1 vertex, leaving ≥ t - 1 vertices in B.
      have hKA_le1 : (K ∩ A).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
        have h1 := hGc.1 (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 huv
        have huA : ¬ u.val < r := by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2; omega
        have hvA : ¬ v.val < r := by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2; omega
        apply h1.2
        simp [G, huA, hvA, huv]
      let KB := K \ A
      have hKB_card : t - 1 ≤ KB.card := by
        have hsum : KB.card + (K ∩ A).card = K.card := by simpa [KB] using Finset.card_sdiff_add_card_inter K A
        have := hGc.2
        omega
      obtain ⟨S, hSKB, hScard⟩ := Finset.exists_subset_card_eq hKB_card
      have hr_pos : 0 < r := by have := self_le_classicalRamsey_pred t ht; omega
      let proj : Fin n → Fin r := fun x => if hx : x.val < r then ⟨x.val, hx⟩ else ⟨0, hr_pos⟩
      have hallB : ∀ x ∈ S, x.val < r := by
        intro x hx
        have hxNA : x ∉ A := (Finset.mem_sdiff.mp (hSKB hx)).2
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hxNA
        exact hxNA
      have hinj : Set.InjOn proj (S : Set (Fin n)) := by
        intro x hx y hy hxy
        have hx' := hallB x hx; have hy' := hallB y hy
        simp only [proj, hx', hy', ↓reduceDIte, Fin.ext_iff] at hxy
        exact Fin.ext hxy
      apply hG0c (S.image proj)
      refine ⟨?_, by rw [Finset.card_image_of_injOn hinj, hScard]⟩
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun he => hab (congrArg proj he)
      have hx' := hallB x hx; have hy' := hallB y hy
      have hadj := hGc.1 (Finset.mem_sdiff.mp (hSKB hx)).1 (Finset.mem_sdiff.mp (hSKB hy)).1 hxy
      refine ⟨hab, ?_⟩
      intro hg0
      apply hadj.2
      simp only [G, hx', hy', ↓reduceDIte]
      simpa [proj, hx', hy'] using hg0
  have hnonempty : {b | CanLeave t n b}.Nonempty :=
    ⟨n, fun H => ⟨∅, by simp, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩⟩
  have hf_mem : CanLeave t n (f t n) := Nat.sInf_mem hnonempty
  obtain ⟨P, hPdisj, hPclique, hPbound⟩ := hf_mem G
  have hbi_sub : P.biUnion id ⊆ A := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨K, hKP, hxK⟩
    exact hclique_in_A K (hPclique K hKP) hxK
  have hbi_card : (P.biUnion id).card = t * P.card :=
    card_biUnion_of_pairwiseDisjoint_nClique P hPdisj (fun K hK =>
      (hPclique K hK).elim (fun h => h.2) (fun h => h.2))
  have hleA : t * P.card ≤ n - r := by
    rw [← hbi_card, ← hA_card]
    exact Finset.card_le_card hbi_sub
  have hdiv : t * P.card ≤ (n - r) - (n - r) % t := by
    have hq : P.card ≤ (n - r) / t := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hmul : t * P.card ≤ t * ((n - r) / t) := Nat.mul_le_mul_left t hq
    have hdm : t * ((n - r) / t) + (n - r) % t = n - r := Nat.div_add_mod (n - r) t
    omega
  have hbi_le_n : t * P.card ≤ n := by rw [← hbi_card]; simpa using Finset.card_le_univ (P.biUnion id)
  have hmod_le : (n - r) % t ≤ n - r := Nat.mod_le _ _
  have hr_le_n : r ≤ n := hn
  rw [hbi_card] at hPbound
  unfold erdos_1015_answer
  change r + (n - r) % t ≤ f t n
  omega

/-- Helper: partition a clique `C` into pairwise disjoint `t`-cliques leaving `C.card % t` vertices. -/
private lemma partition_clique_mod {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (t : ℕ) (ht : 0 < t) :
    ∀ C : Finset V, G.IsClique (C : Set V) →
      ∃ P : Finset (Finset V),
        (P : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ K ∈ P, K ⊆ C ∧ G.IsNClique t K) ∧
        (P.biUnion id).card = t * (C.card / t) := by
  intro C
  induction hcard : C.card using Nat.strong_induction_on generalizing C with
  | h m ih =>
    intro hC
    by_cases hm : m < t
    · refine ⟨∅, by simp, fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
      simp [Nat.div_eq_of_lt hm]
    · obtain ⟨K, hKC, hKcard⟩ := Finset.exists_subset_card_eq (s := C) (by omega : t ≤ C.card)
      let C' := C \ K
      have hC'_card : C'.card = m - t := by
        rw [Finset.card_sdiff_of_subset hKC, hcard, hKcard]
      obtain ⟨P', hP'disj, hP'cl, hP'card⟩ := ih (m - t) (by omega) C' hC'_card (hC.subset (Finset.coe_subset.mpr Finset.sdiff_subset))
      have hK_not_mem : K ∉ P' := by
        intro hKP'
        have hsub := (hP'cl K hKP').1
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
        exact (Finset.mem_sdiff.mp (hsub hx)).2 hx
      refine ⟨insert K P', ?_, ?_, ?_⟩
      · intro X hX Y hY hXY
        simp only [Finset.mem_coe, Finset.mem_insert] at hX hY
        rcases hX with rfl | hX <;> rcases hY with rfl | hY
        · exact False.elim (hXY rfl)
        · change Disjoint X Y; rw [Finset.disjoint_left]; intro x hxX hxY
          exact (Finset.mem_sdiff.mp ((hP'cl Y hY).1 hxY)).2 hxX
        · change Disjoint X Y; rw [Finset.disjoint_left]; intro x hxX hxY
          exact (Finset.mem_sdiff.mp ((hP'cl X hX).1 hxX)).2 hxY
        · exact hP'disj hX hY hXY
      · intro X hX
        simp only [Finset.mem_insert] at hX
        rcases hX with rfl | hX
        · exact ⟨hKC, hC.subset hKC, hKcard⟩
        · exact ⟨(hP'cl X hX).1.trans Finset.sdiff_subset, (hP'cl X hX).2⟩
      · have hbi_disj : Disjoint K (P'.biUnion id) := by
          rw [Finset.disjoint_left]; intro x hxK hxbi
          rcases Finset.mem_biUnion.mp hxbi with ⟨Y, hYP', hxY⟩
          exact (Finset.mem_sdiff.mp ((hP'cl Y hYP').1 hxY)).2 hxK
        rw [Finset.biUnion_insert, id, Finset.card_union_of_disjoint hbi_disj, hKcard, hP'card]
        have hdiv : m / t = (m - t) / t + 1 := by
          conv_lhs => rw [show m = (m - t) + t by omega]
          rw [Nat.add_div_right _ ht]
        rw [hdiv]; ring

/-- Helper: greedily extract disjoint monochromatic `K_t`'s from `W` until `< R(t, t)` remain. -/
private lemma greedy_extract_monochromatic {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (t : ℕ) (ht : 1 ≤ t) :
    ∀ W : Finset V,
      ∃ (P : Finset (Finset V)) (U : Finset V),
        U ⊆ W ∧
        P.biUnion id ⊆ W ∧
        Disjoint U (P.biUnion id) ∧
        (P : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
        U.card + (P.biUnion id).card = W.card ∧
        U.card < R(t, t) := by
  intro W
  induction hcard : W.card using Nat.strong_induction_on generalizing W with
  | h m ih =>
    by_cases hm : m < R(t, t)
    · refine ⟨∅, W, Finset.Subset.rfl, by simp, by simp, by simp, fun _ h => (Finset.notMem_empty _ h).elim, by simpa using hcard, by omega⟩
    · have hR := isGraphRamsey_classicalRamsey t t ht ht
      have hK_ex : ∃ K ⊆ W, G.IsNClique t K ∨ Gᶜ.IsNClique t K := by
        rcases exists_clique_in_finset G W hR (by omega) with ⟨K, hKW, hK⟩ | ⟨L, hLW, hL⟩
        · exact ⟨K, hKW, Or.inl hK⟩
        · exact ⟨L, hLW, Or.inr hL⟩
      rcases hK_ex with ⟨K, hKW, hK⟩
      have hKc : K.card = t := hK.elim (fun h => h.2) (fun h => h.2)
      let W' := W \ K
      have ht_le_m : t ≤ m := by rw [← hcard, ← hKc]; exact Finset.card_le_card hKW
      have hW'_card : W'.card = m - t := by
        rw [Finset.card_sdiff_of_subset hKW, hcard, hKc]
      obtain ⟨P', U, hUW', hP'W', hUP', hP'disj, hP'cl, hsum', hUlt⟩ :=
        ih (m - t) (by omega) W' hW'_card
      have hdisjK_P' : Disjoint K (P'.biUnion id) := by
        rw [Finset.disjoint_left]; intro x hxK hxP'
        exact (Finset.mem_sdiff.mp (hP'W' hxP')).2 hxK
      refine ⟨insert K P', U, hUW'.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_, hUlt⟩
      · rw [Finset.biUnion_insert, id]
        exact Finset.union_subset hKW (hP'W'.trans Finset.sdiff_subset)
      · rw [Finset.biUnion_insert, id, Finset.disjoint_union_right]
        refine ⟨?_, hUP'⟩
        rw [Finset.disjoint_left]; intro x hxU hxK
        exact (Finset.mem_sdiff.mp (hUW' hxU)).2 hxK
      · intro X hX Y hY hXY
        simp only [Finset.mem_coe, Finset.mem_insert] at hX hY
        rcases hX with rfl | hX <;> rcases hY with rfl | hY
        · exact False.elim (hXY rfl)
        · change Disjoint X Y; rw [Finset.disjoint_left]; intro x hxK hxY
          exact (Finset.mem_sdiff.mp (hP'W' (Finset.mem_biUnion.mpr ⟨Y, hY, hxY⟩))).2 hxK
        · change Disjoint X Y; rw [Finset.disjoint_left]; intro x hxX hxK
          exact (Finset.mem_sdiff.mp (hP'W' (Finset.mem_biUnion.mpr ⟨X, hX, hxX⟩))).2 hxK
        · exact hP'disj hX hY hXY
      · intro X hX; simp only [Finset.mem_insert] at hX
        rcases hX with rfl | hX
        · exact hK
        · exact hP'cl X hX
      · rw [Finset.biUnion_insert, id, Finset.card_union_of_disjoint hdisjK_P', hKc]
        omega

/-- **Reservoir absorption lemma (Burr–Erdős–Spencer 1975)**:
Given disjoint `U` and a `G`-clique `C` with `(t - 1) * U.card ≤ C.card`, we can extract
pairwise disjoint monochromatic `K_t`'s from `U ∪ C` until the remaining part `U'` of `U`
has size `≤ R(t, t - 1) - 1`, while the remaining part `C'` of `C` stays a `G`-clique. -/
private lemma absorb_into_clique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (t : ℕ) (ht : 3 ≤ t) :
    ∀ (U C : Finset V),
      Disjoint U C →
      G.IsClique (C : Set V) →
      (t - 1) * U.card ≤ C.card →
      ∃ (P : Finset (Finset V)) (U' C' : Finset V),
        U' ⊆ U ∧ C' ⊆ C ∧
        P.biUnion id ⊆ U ∪ C ∧
        Disjoint (U' ∪ C') (P.biUnion id) ∧
        (P : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
        (U' ∪ C').card + (P.biUnion id).card = (U ∪ C).card ∧
        U'.card ≤ R(t, t - 1) - 1 := by
  classical
  intro U
  induction huc : U.card using Nat.strong_induction_on generalizing U with
  | h u ih =>
    intro C hdisj hC hinv
    let r := R(t, t - 1) - 1
    have hR_ge : t ≤ R(t, t - 1) := self_le_classicalRamsey_pred t ht
    by_cases hu : u ≤ r
    · exact ⟨∅, U, C, Finset.Subset.rfl, Finset.Subset.rfl, by simp, by simp, by simp,
        fun _ h => (Finset.notMem_empty _ h).elim, by simp, by omega⟩
    · have hUR : R(t, t - 1) ≤ U.card := by omega
      have hR := isGraphRamsey_classicalRamsey t (t - 1) (by omega) (by omega)
      rcases exists_clique_in_finset G U hR hUR with ⟨K, hKU, hK⟩ | ⟨S, hSU, hS⟩
      · -- Case A: U contains a G-clique K of size t.
        let U1 := U \ K
        have hU1_card : U1.card = u - t := by
          rw [Finset.card_sdiff_of_subset hKU, huc, hK.2]
        have hinv1 : (t - 1) * U1.card ≤ C.card := by
          calc (t - 1) * U1.card ≤ (t - 1) * u := Nat.mul_le_mul_left _ (by omega)
            _ ≤ C.card := hinv
        obtain ⟨P', U', C', hU'U1, hC'C, hP'sub, hdisjP', hP'disj, hP'cl, hsum', hU'le⟩ :=
          ih (u - t) (by omega) U1 hU1_card C (hdisj.mono_left Finset.sdiff_subset) hC (by rwa [← hU1_card])
        have hK_disj_U1C : Disjoint K (U1 ∪ C) := by
          rw [Finset.disjoint_union_right]
          exact ⟨Finset.disjoint_sdiff, hdisj.mono_left hKU⟩
        have hK_disj_P' : Disjoint K (P'.biUnion id) := hK_disj_U1C.mono_right hP'sub
        refine ⟨insert K P', U', C', hU'U1.trans Finset.sdiff_subset, hC'C, ?_, ?_, ?_, ?_, ?_, hU'le⟩
        · rw [Finset.biUnion_insert, id]
          exact Finset.union_subset (hKU.trans Finset.subset_union_left)
            (hP'sub.trans (Finset.union_subset_union_left Finset.sdiff_subset))
        · rw [Finset.biUnion_insert, id, Finset.disjoint_union_right]
          exact ⟨(hK_disj_U1C.mono_right (Finset.union_subset_union hU'U1 hC'C)).symm, hdisjP'⟩
        · intro X hX Y hY hXY
          simp only [Finset.mem_coe, Finset.mem_insert] at hX hY
          rcases hX with rfl | hX <;> rcases hY with rfl | hY
          · exact False.elim (hXY rfl)
          · exact hK_disj_P'.mono_right (Finset.subset_biUnion_of_mem id hY)
          · exact (hK_disj_P'.mono_right (Finset.subset_biUnion_of_mem id hX)).symm
          · exact hP'disj hX hY hXY
        · intro X hX; simp only [Finset.mem_insert] at hX
          rcases hX with rfl | hX
          · exact Or.inl hK
          · exact hP'cl X hX
        · rw [Finset.biUnion_insert, id, Finset.card_union_of_disjoint hK_disj_P', hK.2]
          have huc1 : (U1 ∪ C).card = U1.card + C.card := Finset.card_union_of_disjoint (hdisj.mono_left Finset.sdiff_subset)
          have huc0 : (U ∪ C).card = U.card + C.card := Finset.card_union_of_disjoint hdisj
          omega
      · -- Case B: U contains a Gᶜ-clique S of size t - 1.
        by_cases hsubB1 : ∃ c ∈ C, ∀ s ∈ S, ¬ G.Adj c s
        · -- Subcase B1: some c ∈ C is completely non-adjacent to S in G → K = insert c S is Gᶜ-K_t.
          rcases hsubB1 with ⟨c, hcC, hcS⟩
          have hc_not_S : c ∉ S := fun hcS' => Finset.disjoint_right.mp hdisj hcC (hSU hcS')
          let K := insert c S
          have hK_cl : Gᶜ.IsNClique t K := by
            refine ⟨?_, by rw [Finset.card_insert_of_notMem hc_not_S, hS.2]; omega⟩
            intro x hx y hy hxy
            simp only [K, Finset.mem_coe, Finset.mem_insert] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact False.elim (hxy rfl)
            · exact ⟨hxy, hcS y hy⟩
            · exact ⟨hxy, fun h => hcS x hx ((G.adj_comm _ _).mp h)⟩
            · exact hS.1 hx hy hxy
          let U1 := U \ S
          let C1 := C.erase c
          have hU1_card : U1.card = u - (t - 1) := by
            rw [Finset.card_sdiff_of_subset hSU, huc, hS.2]
          have hC1_card : C1.card = C.card - 1 := Finset.card_erase_of_mem hcC
          have hinv1 : (t - 1) * U1.card ≤ C1.card := by
            have hsq : 1 ≤ (t - 1) * (t - 1) := Nat.mul_pos (by omega) (by omega)
            have : (t - 1) * U1.card + (t - 1) * (t - 1) = (t - 1) * u := by
              rw [hU1_card, ← mul_add, Nat.sub_add_cancel (by omega : t - 1 ≤ u)]
            omega
          obtain ⟨P', U', C', hU'U1, hC'C1, hP'sub, hdisjP', hP'disj, hP'cl, hsum', hU'le⟩ :=
            ih (u - (t - 1)) (by omega) U1 hU1_card C1
              (hdisj.mono Finset.sdiff_subset (Finset.erase_subset c C))
              (hC.subset (by intro x hx; exact Finset.mem_of_mem_erase (Finset.mem_coe.mp hx))) (by rwa [← hU1_card])
          have hK_disj_U1C1 : Disjoint K (U1 ∪ C1) := by
            rw [Finset.disjoint_left]; intro x hxK hx1
            simp only [K, Finset.mem_insert] at hxK
            simp only [Finset.mem_union] at hx1
            rcases hxK with rfl | hxS <;> rcases hx1 with hxU1 | hxC1
            · exact Finset.disjoint_right.mp hdisj hcC (Finset.mem_sdiff.mp hxU1).1
            · exact (Finset.mem_erase.mp hxC1).1 rfl
            · exact (Finset.mem_sdiff.mp hxU1).2 hxS
            · exact Finset.disjoint_left.mp hdisj (hSU hxS) (Finset.mem_of_mem_erase hxC1)
          have hK_disj_P' : Disjoint K (P'.biUnion id) := hK_disj_U1C1.mono_right hP'sub
          have hK_sub : K ⊆ U ∪ C := by
            intro x hx; simp only [K, Finset.mem_insert] at hx
            rcases hx with rfl | hxS
            · exact Finset.mem_union_right _ hcC
            · exact Finset.mem_union_left _ (hSU hxS)
          refine ⟨insert K P', U', C', hU'U1.trans Finset.sdiff_subset,
            hC'C1.trans (Finset.erase_subset c C), ?_, ?_, ?_, ?_, ?_, hU'le⟩
          · rw [Finset.biUnion_insert, id]
            exact Finset.union_subset hK_sub
              (hP'sub.trans (Finset.union_subset_union Finset.sdiff_subset (Finset.erase_subset c C)))
          · rw [Finset.biUnion_insert, id, Finset.disjoint_union_right]
            exact ⟨(hK_disj_U1C1.mono_right (Finset.union_subset_union hU'U1 hC'C1)).symm, hdisjP'⟩
          · intro X hX Y hY hXY
            simp only [Finset.mem_coe, Finset.mem_insert] at hX hY
            rcases hX with rfl | hX <;> rcases hY with rfl | hY
            · exact False.elim (hXY rfl)
            · exact hK_disj_P'.mono_right (Finset.subset_biUnion_of_mem id hY)
            · exact (hK_disj_P'.mono_right (Finset.subset_biUnion_of_mem id hX)).symm
            · exact hP'disj hX hY hXY
          · intro X hX; simp only [Finset.mem_insert] at hX
            rcases hX with rfl | hX
            · exact Or.inr hK_cl
            · exact hP'cl X hX
          · rw [Finset.biUnion_insert, id, Finset.card_union_of_disjoint hK_disj_P', hK_cl.2]
            have huc1 : (U1 ∪ C1).card = U1.card + C1.card := Finset.card_union_of_disjoint (hdisj.mono Finset.sdiff_subset (Finset.erase_subset c C))
            have huc0 : (U ∪ C).card = U.card + C.card := Finset.card_union_of_disjoint hdisj
            have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨c, hcC⟩
            omega
        · -- Subcase B2: every c ∈ C has a G-neighbor in S. By pigeonhole, some s ∈ S has ≥ t - 1 G-neighbors in C.
          push Not at hsubB1
          have hC_big : S.card * (t - 1) ≤ C.card := by
            rw [hS.2]
            calc (t - 1) * (t - 1) ≤ (t - 1) * u := Nat.mul_le_mul_left _ (by omega)
              _ ≤ C.card := hinv
          let pick : V → V := fun c =>
            if hc : ∃ s ∈ S, G.Adj c s then Classical.choose hc else c
          have hmaps : ∀ c ∈ C, pick c ∈ S := by
            intro c hc
            have hex := hsubB1 c hc
            simp only [pick, hex, ↓reduceDIte]
            exact (Classical.choose_spec hex).1
          have hex_s : ∃ s ∈ S, t - 1 ≤ (C.filter (fun c => pick c = s)).card := by
            have hsum_fib : ∑ s ∈ S, (C.filter (fun c => pick c = s)).card = C.card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext c; simp only [Finset.mem_biUnion, Finset.mem_filter]
                exact ⟨fun ⟨_, _, hc, _⟩ => hc, fun hc => ⟨pick c, hmaps c hc, hc, rfl⟩⟩
              · intro s1 _ s2 _ hne
                change Disjoint _ _; rw [Finset.disjoint_left]; intro c h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            by_contra hno
            push Not at hno
            have hlt : ∑ s ∈ S, (C.filter (fun c => pick c = s)).card ≤ ∑ _s ∈ S, (t - 2) :=
              Finset.sum_le_sum (fun s hs => by have := hno s hs; omega)
            rw [hsum_fib, Finset.sum_const, smul_eq_mul] at hlt
            have : S.card * (t - 2) < S.card * (t - 1) := by
              have hSp : 0 < S.card := by rw [hS.2]; omega
              exact Nat.mul_lt_mul_of_pos_left (by omega) hSp
            omega
          rcases hex_s with ⟨s, hsS, hs_card⟩
          obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hs_card
          have hTC : T ⊆ C := fun c hc => (Finset.mem_filter.mp (hT_sub hc)).1
          have hs_adj_T : ∀ c ∈ T, G.Adj s c := by
            intro c hc
            have hf := Finset.mem_filter.mp (hT_sub hc)
            have hex := hsubB1 c hf.1
            have hspec := Classical.choose_spec hex
            have heq : Classical.choose hex = s := by
              simpa [pick, hex] using hf.2
            exact (G.adj_comm _ _).mp (heq ▸ hspec.2)
          have hs_not_T : s ∉ T := fun hsT => Finset.disjoint_left.mp hdisj (hSU hsS) (hTC hsT)
          let K := insert s T
          have hK_cl : G.IsNClique t K := by
            refine ⟨?_, by rw [Finset.card_insert_of_notMem hs_not_T, hT_card]; omega⟩
            intro x hx y hy hxy
            simp only [K, Finset.mem_coe, Finset.mem_insert] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact False.elim (hxy rfl)
            · exact hs_adj_T y hy
            · exact (G.adj_comm _ _).mp (hs_adj_T x hx)
            · exact hC (hTC hx) (hTC hy) hxy
          let U1 := U.erase s
          let C1 := C \ T
          have hU1_card : U1.card = u - 1 := by rw [Finset.card_erase_of_mem (hSU hsS), huc]
          have hC1_card : C1.card = C.card - (t - 1) := by
            rw [Finset.card_sdiff_of_subset hTC, hT_card]
          have hinv1 : (t - 1) * U1.card ≤ C1.card := by
            have : (t - 1) * U1.card + (t - 1) = (t - 1) * u := by
              rw [hU1_card, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ u)]
            omega
          obtain ⟨P', U', C', hU'U1, hC'C1, hP'sub, hdisjP', hP'disj, hP'cl, hsum', hU'le⟩ :=
            ih (u - 1) (by omega) U1 hU1_card C1
              (hdisj.mono (Finset.erase_subset s U) Finset.sdiff_subset)
              (hC.subset (by intro x hx; exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).1)) (by rwa [← hU1_card])
          have hK_disj_U1C1 : Disjoint K (U1 ∪ C1) := by
            rw [Finset.disjoint_left]; intro x hxK hx1
            simp only [K, Finset.mem_insert] at hxK
            simp only [Finset.mem_union] at hx1
            rcases hxK with rfl | hxT <;> rcases hx1 with hxU1 | hxC1
            · exact (Finset.mem_erase.mp hxU1).1 rfl
            · exact Finset.disjoint_left.mp hdisj (hSU hsS) (Finset.mem_sdiff.mp hxC1).1
            · exact Finset.disjoint_right.mp hdisj (hTC hxT) (Finset.mem_of_mem_erase hxU1)
            · exact (Finset.mem_sdiff.mp hxC1).2 hxT
          have hK_disj_P' : Disjoint K (P'.biUnion id) := hK_disj_U1C1.mono_right hP'sub
          have hK_sub : K ⊆ U ∪ C := by
            intro x hx; simp only [K, Finset.mem_insert] at hx
            rcases hx with rfl | hxT
            · exact Finset.mem_union_left _ (hSU hsS)
            · exact Finset.mem_union_right _ (hTC hxT)
          refine ⟨insert K P', U', C', hU'U1.trans (Finset.erase_subset s U),
            hC'C1.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_, hU'le⟩
          · rw [Finset.biUnion_insert, id]
            exact Finset.union_subset hK_sub
              (hP'sub.trans (Finset.union_subset_union (Finset.erase_subset s U) Finset.sdiff_subset))
          · rw [Finset.biUnion_insert, id, Finset.disjoint_union_right]
            exact ⟨(hK_disj_U1C1.mono_right (Finset.union_subset_union hU'U1 hC'C1)).symm, hdisjP'⟩
          · intro X hX Y hY hXY
            simp only [Finset.mem_coe, Finset.mem_insert] at hX hY
            rcases hX with rfl | hX <;> rcases hY with rfl | hY
            · exact False.elim (hXY rfl)
            · exact hK_disj_P'.mono_right (Finset.subset_biUnion_of_mem id hY)
            · exact (hK_disj_P'.mono_right (Finset.subset_biUnion_of_mem id hX)).symm
            · exact hP'disj hX hY hXY
          · intro X hX; simp only [Finset.mem_insert] at hX
            rcases hX with rfl | hX
            · exact Or.inl hK_cl
            · exact hP'cl X hX
          · rw [Finset.biUnion_insert, id, Finset.card_union_of_disjoint hK_disj_P', hK_cl.2]
            have huc1 : (U1 ∪ C1).card = U1.card + C1.card := Finset.card_union_of_disjoint (hdisj.mono (Finset.erase_subset s U) Finset.sdiff_subset)
            have huc0 : (U ∪ C).card = U.card + C.card := Finset.card_union_of_disjoint hdisj
            have hC_ge : t - 1 ≤ C.card := by rw [← hT_card]; exact Finset.card_le_card hTC
            omega

/-- Arithmetic helper: if `r ≤ n`, `rem ≤ r + t - 1`, and `rem % t = n % t`, then
`rem ≤ r + (n - r) % t`. -/
private lemma rem_le_answer {t n r rem : ℕ} (ht : 0 < t) (hrn : r ≤ n)
    (hrem_le : rem ≤ r + t - 1) (hmod : rem % t = n % t) :
    rem ≤ r + (n - r) % t := by
  by_cases h : rem < r
  · omega
  · have hd_lt : rem - r < t := by omega
    have hq1 : (r + (rem - r)) % t = n % t := by rwa [Nat.add_sub_cancel' (by omega)]
    have hq2 : (r + (n - r) % t) % t = n % t := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_cancel' hrn]
    have hlt2 : (n - r) % t < t := Nat.mod_lt _ ht
    -- Equal modulo t and both in [0, t) implies equality!
    have hsum_eq : (r + (rem - r)) % t = (r + (n - r) % t) % t := hq1.trans hq2.symm
    have hmod_eq : (rem - r) % t = ((n - r) % t) % t := by
      have : rem - r ≡ (n - r) % t [MOD t] := Nat.ModEq.add_left_cancel' r hsum_eq
      exact this
    rw [Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt hlt2] at hmod_eq
    omega

/-- Upper bound for a single graph assuming it contains a `G`-clique `C0` of size `M = t * R(t, t)`. -/
private lemma upper_of_clique {t n : ℕ} (ht : 3 ≤ t) (hn : R(t, t - 1) - 1 ≤ n)
    (G : SimpleGraph (Fin n)) (C0 : Finset (Fin n))
    (hC0_cl : G.IsNClique (t * R(t, t)) C0) :
    ∃ P : Finset (Finset (Fin n)),
      (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
      n - (P.biUnion id).card ≤ erdos_1015_answer t n := by
  classical
  let r := R(t, t - 1) - 1
  -- Step 1: Greedily extract cliques outside C0 until U0.card < R(t, t).
  obtain ⟨P1, U0, hU0W, hP1W, hU0P1, hP1disj, hP1cl, hsum1, hU0lt⟩ :=
    greedy_extract_monochromatic G t (by omega) (Finset.univ \ C0)
  have hdisj_U0C0 : Disjoint U0 C0 := by
    rw [Finset.disjoint_left]; intro x hxU hxC
    exact (Finset.mem_sdiff.mp (hU0W hxU)).2 hxC
  have hinv0 : (t - 1) * U0.card ≤ C0.card := by
    rw [hC0_cl.2]
    exact Nat.mul_le_mul (by omega) (by omega)
  -- Step 2: Absorb U0 into C0 until U1.card ≤ r.
  obtain ⟨P2, U1, C1, hU1U0, hC1C0, hP2sub, hdisjP2, hP2disj, hP2cl, hsum2, hU1le⟩ :=
    absorb_into_clique G t ht U0 C0 hdisj_U0C0 hC0_cl.1 hinv0
  -- Step 3: Partition remaining clique C1 into t-cliques leaving C1.card % t vertices.
  obtain ⟨P3, hP3disj, hP3cl, hP3card⟩ :=
    partition_clique_mod G t (by omega) C1 (hC0_cl.1.subset (by intro x hx; exact hC1C0 (Finset.mem_coe.mp hx)))
  -- Step 4: Combine P = P1 ∪ P2 ∪ P3.
  have hdisj12 : Disjoint (P1.biUnion id) (P2.biUnion id) := by
    have hdisj1_U0C0 : Disjoint (P1.biUnion id) (U0 ∪ C0) := by
      rw [Finset.disjoint_union_right]
      refine ⟨hU0P1.symm, ?_⟩
      rw [Finset.disjoint_left]; intro x hx1 hxC
      exact (Finset.mem_sdiff.mp (hP1W hx1)).2 hxC
    exact hdisj1_U0C0.mono_right hP2sub
  have hdisj13 : Disjoint (P1.biUnion id) (P3.biUnion id) := by
    rw [Finset.disjoint_left]; intro x hx1 hx3
    rcases Finset.mem_biUnion.mp hx3 with ⟨K, hK3, hxK⟩
    exact (Finset.mem_sdiff.mp (hP1W hx1)).2 (hC1C0 ((hP3cl K hK3).1 hxK))
  have hdisj23 : Disjoint (P2.biUnion id) (P3.biUnion id) := by
    have hsub3 : P3.biUnion id ⊆ U1 ∪ C1 := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨K, hK3, hxK⟩
      exact Finset.mem_union_right _ ((hP3cl K hK3).1 hxK)
    exact (hdisjP2.mono_left hsub3).symm
  have hdisj_P1P2 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro K hK1 hK2
    have hcl := (hP1cl K hK1).elim (fun h => h.2) (fun h => h.2)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    exact Finset.disjoint_left.mp hdisj12
      (Finset.mem_biUnion.mpr ⟨K, hK1, hx⟩) (Finset.mem_biUnion.mpr ⟨K, hK2, hx⟩)
  have hdisj_P1P3 : Disjoint P1 P3 := by
    rw [Finset.disjoint_left]; intro K hK1 hK3
    have hcl := (hP1cl K hK1).elim (fun h => h.2) (fun h => h.2)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    exact Finset.disjoint_left.mp hdisj13
      (Finset.mem_biUnion.mpr ⟨K, hK1, hx⟩) (Finset.mem_biUnion.mpr ⟨K, hK3, hx⟩)
  have hdisj_P2P3 : Disjoint P2 P3 := by
    rw [Finset.disjoint_left]; intro K hK2 hK3
    have hcl := (hP2cl K hK2).elim (fun h => h.2) (fun h => h.2)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    exact Finset.disjoint_left.mp hdisj23
      (Finset.mem_biUnion.mpr ⟨K, hK2, hx⟩) (Finset.mem_biUnion.mpr ⟨K, hK3, hx⟩)
  let P := P1 ∪ P2 ∪ P3
  have hPdisj : (P : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro X hX Y hY hXY
    simp only [P, Finset.mem_coe, Finset.mem_union] at hX hY
    rcases hX with (hX | hX) | hX <;> rcases hY with (hY | hY) | hY
    · exact hP1disj hX hY hXY
    · exact hdisj12.mono (Finset.subset_biUnion_of_mem id hX) (Finset.subset_biUnion_of_mem id hY)
    · exact hdisj13.mono (Finset.subset_biUnion_of_mem id hX) (Finset.subset_biUnion_of_mem id hY)
    · exact (hdisj12.mono (Finset.subset_biUnion_of_mem id hY) (Finset.subset_biUnion_of_mem id hX)).symm
    · exact hP2disj hX hY hXY
    · exact hdisj23.mono (Finset.subset_biUnion_of_mem id hX) (Finset.subset_biUnion_of_mem id hY)
    · exact (hdisj13.mono (Finset.subset_biUnion_of_mem id hY) (Finset.subset_biUnion_of_mem id hX)).symm
    · exact (hdisj23.mono (Finset.subset_biUnion_of_mem id hY) (Finset.subset_biUnion_of_mem id hX)).symm
    · exact hP3disj hX hY hXY
  have hPcl : ∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K := by
    intro K hK; simp only [P, Finset.mem_union] at hK
    rcases hK with (hK | hK) | hK
    · exact hP1cl K hK
    · exact hP2cl K hK
    · exact Or.inl (hP3cl K hK).2
  have hbi_card : (P.biUnion id).card =
      (P1.biUnion id).card + (P2.biUnion id).card + (P3.biUnion id).card := by
    change ((P1 ∪ P2 ∪ P3).biUnion id).card = _
    rw [Finset.union_biUnion, Finset.union_biUnion,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12]
  have hbi_eq_t : (P.biUnion id).card = t * P.card :=
    card_biUnion_of_pairwiseDisjoint_nClique P hPdisj (fun K hK =>
      (hPcl K hK).elim (fun h => h.2) (fun h => h.2))
  have hbi_12 : (P1.biUnion id).card + (P2.biUnion id).card + (U1.card + C1.card) = n := by
    have hdisj_U1C1 : Disjoint U1 C1 := hdisj_U0C0.mono hU1U0 hC1C0
    have hU1C1 := Finset.card_union_of_disjoint hdisj_U1C1
    have hU0C0 := Finset.card_union_of_disjoint hdisj_U0C0
    have hsdiff : (Finset.univ \ C0).card + C0.card = n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have : C0.card ≤ n := by simpa using Finset.card_le_univ C0
      omega
    omega
  refine ⟨P, hPdisj, hPcl, ?_⟩
  have hrem_true : n - (P.biUnion id).card = U1.card + C1.card % t := by
    have hdm := Nat.div_add_mod C1.card t
    rw [hbi_card, hP3card]
    omega
  have hrem_le : n - (P.biUnion id).card ≤ r + t - 1 := by
    have hmod_lt : C1.card % t < t := Nat.mod_lt _ (by omega)
    omega
  have hmod : (n - (P.biUnion id).card) % t = n % t := by
    have hle_n : (P.biUnion id).card ≤ n := by simpa using Finset.card_le_univ (P.biUnion id)
    rw [hbi_eq_t] at hle_n ⊢
    have hsum : (n - t * P.card) + t * P.card = n := Nat.sub_add_cancel hle_n
    conv_rhs => rw [← hsum]
    rw [Nat.add_mul_mod_self_left]
  exact rem_le_answer (by omega) hn hrem_le hmod

/-- **Upper bound (`erdos_1015_upper`)**: for `t ≥ 3` and every `n ≥ R(M, M) + R(t, t - 1) - 1`
where `M = t * R(t, t)`, we have `f t n ≤ erdos_1015_answer t n`. -/
theorem erdos_1015_upper (t n : ℕ) (ht : 3 ≤ t)
    (hn : R(t * R(t, t), t * R(t, t)) + (R(t, t - 1) - 1) ≤ n) :
    f t n ≤ erdos_1015_answer t n := by
  classical
  let M := t * R(t, t)
  have hM_pos : 1 ≤ M := by
    have hRt : 1 ≤ R(t, t) := by
      have h1 := self_le_classicalRamsey_pred t ht
      have h2 := classicalRamsey_mono_kl (by omega) (by omega) (le_refl t) (by omega : t - 1 ≤ t)
      omega
    exact Nat.mul_pos (by omega) hRt
  have hcan : CanLeave t n (erdos_1015_answer t n) := by
    intro G
    have hRMM := isGraphRamsey_classicalRamsey M M hM_pos hM_pos
    have hn_ge_M : R(M, M) ≤ n := by change R(M, M) + (R(t, t - 1) - 1) ≤ n at hn; omega
    have hn_ge_r : R(t, t - 1) - 1 ≤ n := by change R(M, M) + (R(t, t - 1) - 1) ≤ n at hn; omega
    rcases exists_clique_in_finset G Finset.univ hRMM (by simp; exact hn_ge_M) with ⟨C0, _, hC0⟩ | ⟨C0, _, hC0⟩
    · exact upper_of_clique ht hn_ge_r G C0 hC0
    · obtain ⟨P, hPdisj, hPcl, hPbound⟩ := upper_of_clique ht hn_ge_r Gᶜ C0 hC0
      refine ⟨P, hPdisj, ?_, hPbound⟩
      intro K hK
      rcases hPcl K hK with h1 | h2
      · exact Or.inr h1
      · exact Or.inl (by simpa using h2)
  exact Nat.sInf_le hcan

/-! ## All 4 theorems matching `FormalConjectures/ErdosProblems/1015.lean` verbatim -/

/-- **Main theorem (`erdos_1015`)**: for every `t ≥ 3` and all sufficiently large `n`,
`f(t, n) = R(t, t - 1) - 1 + (n - (R(t, t - 1) - 1)) % t`. -/
theorem erdos_1015 :
    ∀ t ≥ 3, ∀ᶠ n in atTop, f t n = erdos_1015_answer t n := by
  intro t ht
  rw [Filter.eventually_atTop]
  refine ⟨R(t * R(t, t), t * R(t, t)) + (R(t, t - 1) - 1), fun n hn => ?_⟩
  exact le_antisymm (erdos_1015_upper t n ht hn) (erdos_1015_lower t n ht (by omega))

/-- **Variant 1 (`erdos_1015.variants.linear`)**: `f(t, n)` does NOT grow linearly in `t`. -/
theorem erdos_1015_variants_linear :
    ¬ ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * t := by
  rintro ⟨C, hC⟩
  have hpow_gt : ∃ t : ℕ, 4 ≤ t ∧ C * (t : ℝ) < (2 ^ ((t - 2) / 2) : ℝ) := by
    let k := Nat.ceil (max C 1) + 8
    let t := 2 * k + 2
    refine ⟨t, by omega, ?_⟩
    have hdiv : (t - 2) / 2 = k := by omega
    rw [hdiv]
    have hCk : C ≤ (k : ℝ) := by
      have : C ≤ max C 1 := le_max_left _ _
      have := Nat.le_ceil (max C 1)
      push_cast [k]; linarith
    have hk_ge : 8 ≤ k := by omega
    have h2k : (2 * k + 2 : ℝ) * k < (2 : ℝ) ^ k := by
      have hnat : (2 * k + 2) * k < 2 ^ k := by
        have hind : ∀ j : ℕ, 8 ≤ j → (2 * j + 2) * j < 2 ^ j := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => norm_num
          | succ m hm ihm =>
            have : (2 * (m + 1) + 2) * (m + 1) ≤ 2 * ((2 * m + 2) * m) := by nlinarith
            calc (2 * (m + 1) + 2) * (m + 1) ≤ 2 * ((2 * m + 2) * m) := this
              _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ihm (by omega)
              _ = 2 ^ (m + 1) := by rw [pow_succ']
        exact hind k hk_ge
      exact_mod_cast hnat
    have hle : C * (t : ℝ) ≤ (k : ℝ) * (2 * k + 2) := by
      push_cast [t]; nlinarith
    linarith
  obtain ⟨t, ht4, hlt⟩ := hpow_gt
  have hlo : ∀ᶠ n in atTop, (2 ^ ((t - 2) / 2) : ℝ) ≤ (f t n : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨R(t, t - 1) - 1, fun n hn => ?_⟩
    have h1 : 2 ^ ((t - 2) / 2) < R(t - 1, t - 1) := by
      have := erdos_1947_ramsey_lower (m := t - 1) (by omega)
      simpa [show (t - 1 - 1) / 2 = (t - 2) / 2 by omega] using this
    have h2 : R(t - 1, t - 1) ≤ R(t, t - 1) :=
      classicalRamsey_mono_kl (by omega) (by omega) (by omega) (le_refl _)
    have h3 : erdos_1015_answer t n ≤ f t n := erdos_1015_lower t n (by omega) hn
    have h4 : 2 ^ ((t - 2) / 2) ≤ erdos_1015_answer t n := by
      unfold erdos_1015_answer; omega
    exact_mod_cast h4.trans h3
  have hboth := (hC t (by omega)).and hlo
  obtain ⟨n, h1, h2⟩ := hboth.exists
  linarith

/-- **Variant 2 (`erdos_1015.variants.root`)**: it is NOT true that `f(t, n)^(1/t) → 1`. -/
theorem erdos_1015_variants_root :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ᶠ n in atTop,
      (f t n : ℝ) ^ (1 / (t : ℝ)) ≤ 1 + ε := by
  intro hall
  have h := hall (1 / 10) (by norm_num)
  rw [Filter.eventually_atTop] at h
  obtain ⟨T, hT⟩ := h
  let k := max T 4
  let t := 2 * k + 2
  have ht_ge : T ≤ t := by omega
  have ht_ev := hT t ht_ge
  have hlo : ∀ᶠ n in atTop, (2 ^ k : ℝ) ≤ (f t n : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨R(t, t - 1) - 1, fun n hn => ?_⟩
    have h1 : 2 ^ k < R(t - 1, t - 1) := by
      simpa [show (t - 1 - 1) / 2 = k by omega] using erdos_1947_ramsey_lower (m := t - 1) (by omega)
    have h2 : R(t - 1, t - 1) ≤ R(t, t - 1) :=
      classicalRamsey_mono_kl (by omega) (by omega) (by omega) (le_refl _)
    have h3 : erdos_1015_answer t n ≤ f t n := erdos_1015_lower t n (by omega) hn
    have h4 : 2 ^ k ≤ erdos_1015_answer t n := by unfold erdos_1015_answer; omega
    exact_mod_cast h4.trans h3
  obtain ⟨n, hup, hlow⟩ := (ht_ev.and hlo).exists
  have hfn_nn : (0 : ℝ) ≤ (f t n : ℝ) := Nat.cast_nonneg _
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hpow : (f t n : ℝ) ≤ (11 / 10 : ℝ) ^ t := by
    have h1 : ((f t n : ℝ) ^ (1 / (t : ℝ))) ^ (t : ℝ) ≤ (1 + 1 / 10 : ℝ) ^ (t : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hfn_nn _) hup (le_of_lt ht_pos)
    rw [← Real.rpow_mul hfn_nn, one_div_mul_cancel (ne_of_gt ht_pos), Real.rpow_one,
        Real.rpow_natCast] at h1
    norm_num at h1
    exact h1
  have hgt : (11 / 10 : ℝ) ^ t < (2 ^ k : ℝ) := by
    have h1 : (11 / 10 : ℝ) ^ 2 < 2 := by norm_num
    have h2 : (11 / 10 : ℝ) ^ (2 * k + 2) = (11 / 10 : ℝ) ^ 2 * ((11 / 10 : ℝ) ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add, add_comm]
    -- Use k ≥ 4: (1.21)^2 * (1.21)^k < 2^k because (1.21)^4 = 2.1435... < 16 / 1.4641 = 10.92...
    -- More cleanly: (121 / 100)^2 = 14641 / 10000 < 2, and (121 / 100) < 2, so for k ≥ 2:
    -- (121 / 100) * (121 / 100)^k ≤ (121 / 100) * (121 / 100)^2 * (3 / 2)^(k-2) < 2^k.
    have hstep : (11 / 10 : ℝ) ^ (2 * k + 2) < (2 : ℝ) ^ k := by
      have hk4 : 4 ≤ k := le_max_right T 4
      have hind : ∀ j : ℕ, 4 ≤ j → (11 / 10 : ℝ) ^ (2 * j + 2) < (2 : ℝ) ^ j := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => norm_num
        | succ m _ ihm =>
          have hlhs : (11 / 10 : ℝ) ^ (2 * (m + 1) + 2) = (11 / 10 : ℝ) ^ (2 * m + 2) * (11 / 10 : ℝ) ^ 2 := by
            rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, pow_add]
          rw [hlhs, pow_succ]
          have hsq : (11 / 10 : ℝ) ^ 2 < 2 := by norm_num
          have hpos : (0 : ℝ) < (11 / 10 : ℝ) ^ (2 * m + 2) := by positivity
          exact mul_lt_mul'' ihm hsq (le_of_lt hpos) (by norm_num)
      exact hind k hk4
    simpa [t] using hstep
  linarith

/-- **Variant 3 (`erdos_1015.variants.upper`)**: `f(t, n) ≤ C * 4^t` for all `t ≥ 1` and large `n`. -/
theorem erdos_1015_variants_upper :
    ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * 4 ^ t := by
  refine ⟨1, fun t ht => ?_⟩
  by_cases ht1 : t = 1
  · subst ht1
    rw [Filter.eventually_atTop]
    refine ⟨0, fun n _ => ?_⟩
    have hcan : CanLeave 1 n 0 := by
      intro G
      refine ⟨Finset.univ.image (fun v => ({v} : Finset (Fin n))), ?_, ?_, ?_⟩
      · intro X hX Y hY hXY
        rcases Finset.mem_image.mp hX with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hY with ⟨y, _, rfl⟩
        change Disjoint ({x} : Finset (Fin n)) {y}
        rw [Finset.disjoint_singleton_left, Finset.mem_singleton]
        intro h; exact hXY (by rw [h])
      · intro K hK
        rcases Finset.mem_image.mp hK with ⟨x, _, rfl⟩
        left; exact SimpleGraph.isNClique_singleton.mpr rfl
      · have hbi : (Finset.univ.image (fun v => ({v} : Finset (Fin n)))).biUnion id = Finset.univ := by
          ext x; simp
        simp [hbi]
    have hf0 : f 1 n = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le hcan)
    rw [hf0]; norm_num
  · by_cases ht2 : t = 2
    · subst ht2
      rw [Filter.eventually_atTop]
      refine ⟨0, fun n _ => ?_⟩
      have hcan : CanLeave 2 n 1 := by
        intro G
        have aux : ∀ W : Finset (Fin n),
            ∃ P : Finset (Finset (Fin n)),
              (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
              P.biUnion id ⊆ W ∧
              (∀ K ∈ P, G.IsNClique 2 K ∨ Gᶜ.IsNClique 2 K) ∧
              W.card - (P.biUnion id).card ≤ 1 := by
          intro W
          induction hcard : W.card using Nat.strong_induction_on generalizing W with
          | h m ih =>
            by_cases hm : m ≤ 1
            · exact ⟨∅, by simp, by simp, fun _ h => (Finset.notMem_empty _ h).elim, by simp; omega⟩
            · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
              let K : Finset (Fin n) := {a, b}
              have hKc : K.card = 2 := Finset.card_pair hab
              have hKW : K ⊆ W := by intro x hx; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
              have hKcl : G.IsNClique 2 K ∨ Gᶜ.IsNClique 2 K := by
                by_cases hadj : G.Adj a b
                · left; refine ⟨?_, hKc⟩
                  intro x hx y hy hxy
                  simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
                  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                  · exact False.elim (hxy rfl)
                  · exact hadj
                  · exact (G.adj_comm _ _).mp hadj
                  · exact False.elim (hxy rfl)
                · right; refine ⟨?_, hKc⟩
                  intro x hx y hy hxy
                  simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
                  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                  · exact False.elim (hxy rfl)
                  · exact ⟨hab, hadj⟩
                  · exact ⟨Ne.symm hab, fun h => hadj ((G.adj_comm _ _).mp h)⟩
                  · exact False.elim (hxy rfl)
              let W' := W \ K
              have hW'c : W'.card = m - 2 := by rw [Finset.card_sdiff_of_subset hKW, hcard, hKc]
              obtain ⟨P', hP'disj, hP'W', hP'cl, hP'bd⟩ := ih (m - 2) (by omega) W' hW'c
              have hK_disj : Disjoint K (P'.biUnion id) := by
                rw [Finset.disjoint_left]; intro x hxK hxP'
                exact (Finset.mem_sdiff.mp (hP'W' hxP')).2 hxK
              refine ⟨insert K P', ?_, ?_, ?_, ?_⟩
              · intro X hX Y hY hXY
                simp only [Finset.mem_coe, Finset.mem_insert] at hX hY
                rcases hX with rfl | hX <;> rcases hY with rfl | hY
                · exact False.elim (hXY rfl)
                · exact hK_disj.mono_right (Finset.subset_biUnion_of_mem id hY)
                · exact (hK_disj.mono_right (Finset.subset_biUnion_of_mem id hX)).symm
                · exact hP'disj hX hY hXY
              · rw [Finset.biUnion_insert, id]
                exact Finset.union_subset hKW (hP'W'.trans Finset.sdiff_subset)
              · intro X hX; simp only [Finset.mem_insert] at hX
                rcases hX with rfl | hX
                · exact hKcl
                · exact hP'cl X hX
              · rw [Finset.biUnion_insert, id, Finset.card_union_of_disjoint hK_disj, hKc]
                omega
        obtain ⟨P, hPdisj, _, hPcl, hPbd⟩ := aux Finset.univ
        exact ⟨P, hPdisj, hPcl, by simpa using hPbd⟩
      have hf1 : f 2 n ≤ 1 := Nat.sInf_le hcan
      have : (f 2 n : ℝ) ≤ 1 := by exact_mod_cast hf1
      linarith
    · -- t ≥ 3
      have ht3 : 3 ≤ t := by omega
      filter_upwards [erdos_1015 t ht3] with n hn
      rw [hn]
      have hR_le : R(t, t - 1) ≤ (2 * t - 3).choose (t - 1) := by
        simpa [show t + (t - 1) - 2 = 2 * t - 3 by omega] using
          classicalRamsey_le_choose t (t - 1) (by omega) (by omega)
      have hch_le : (2 * t - 3).choose (t - 1) ≤ 2 ^ (2 * t - 3) :=
        Nat.choose_le_two_pow _ _
      have h2_eq : 2 ^ (2 * t) = 4 ^ t := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      have hpow_le : 2 ^ (2 * t - 3) + t ≤ 4 ^ t := by
        rw [← h2_eq]
        have hstep : 2 ^ (2 * t - 3) + 2 ^ (2 * t - 3) ≤ 2 ^ (2 * t) := by
          have : 2 * 2 ^ (2 * t - 3) ≤ 2 ^ (2 * t) := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have ht_le : t ≤ 2 ^ (2 * t - 3) := by
          have : t ≤ 2 ^ t := Nat.le_of_lt (Nat.lt_two_pow_self)
          exact this.trans (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      have hans_le : erdos_1015_answer t n ≤ 4 ^ t := by
        unfold erdos_1015_answer
        have hmod_lt : (n - (R(t, t - 1) - 1)) % t < t := Nat.mod_lt _ (by omega)
        omega
      simpa using (show (erdos_1015_answer t n : ℝ) ≤ (4 ^ t : ℝ) by exact_mod_cast hans_le)

end JSP000845
