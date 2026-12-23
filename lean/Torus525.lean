import Mathlib

/-! The complete graph on 125 points splits into 31 copies of the 5 by 25 torus. -/

set_option linter.style.longLine false

namespace JE03

open SimpleGraph

/-! ### The central notion -/

/-- The graphs `F i` on the points of `G` split `G` into copies of `H`: each `F i` is isomorphic
to `H`, the edge sets of the `F i` are pairwise disjoint, and their union is the edge set of `G`. -/
structure Splits {V W ι : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (F : ι → SimpleGraph V) : Prop where
  copy : ∀ i, Nonempty (H ≃g F i)
  disjoint : ∀ i j, i ≠ j → Disjoint (F i).edgeSet (F j).edgeSet
  cover : ⋃ i, (F i).edgeSet = G.edgeSet

/-- The `r` by `c` grid `P_r □ P_c`. -/
abbrev grid (r c : ℕ) : SimpleGraph (Fin r × Fin c) := pathGraph r □ pathGraph c

/-- The `r` by `c` torus `C_r □ C_c`. -/
abbrev torus (r c : ℕ) : SimpleGraph (Fin r × Fin c) := cycleGraph r □ cycleGraph c

/-! ### Labellings given by numerals

A labelling is a list of rows; a row is one numeral whose digits in base 1000, first cell first,
are the labels of its cells. -/

/-- The label in row `x`, column `y` of the labelling `g` with `c` columns. -/
def entry (c : ℕ) (g : List ℕ) (x y : ℕ) : ℕ := g.getD x 0 / 1000 ^ (c - 1 - y) % 1000

/-- The `i`-th labelling of the list `D`, as a function from the cells to `Fin N`. -/
def lab (N : ℕ) [NeZero N] {r c : ℕ} (D : List (List ℕ)) (i : ℕ) (p : Fin r × Fin c) : Fin N :=
  Fin.ofNat N (entry c (D.getD i []) p.1 p.2)

/-! ### A counting criterion -/

theorem splits_of_cover {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (H : SimpleGraph W) (lab : ι → W → V) (hbij : ∀ i, Function.Bijective (lab i))
    (m : ℕ) (Φ : ι × Fin m → Sym2 V)
    (hΦ : ∀ i p q, H.Adj p q → ∃ a, Φ (i, a) = s(lab i p, lab i q))
    (hcard : Fintype.card ι * m = (Fintype.card V).choose 2)
    (hcov : ∀ u v, u ≠ v → ∃ i p q, H.Adj p q ∧ lab i p = u ∧ lab i q = v) :
    Splits (⊤ : SimpleGraph V) H (fun i => H.map (lab i)) := by
  have hsub : (⊤ : SimpleGraph V).edgeFinset ⊆ Finset.univ.image Φ := by
    intro e he
    induction e with
    | h u v =>
      have huv : u ≠ v := by simpa using he
      obtain ⟨i, p, q, hpq, rfl, rfl⟩ := hcov u v huv
      obtain ⟨a, ha⟩ := hΦ i p q hpq
      exact Finset.mem_image.2 ⟨(i, a), Finset.mem_univ _, ha⟩
  have hinjΦ : Function.Injective Φ := by
    have h1 := Finset.card_le_card hsub
    rw [card_edgeFinset_top_eq_card_choose_two, ← hcard] at h1
    have h2 : (Finset.univ.image Φ).card = (Finset.univ : Finset (ι × Fin m)).card := by
      refine le_antisymm Finset.card_image_le ?_
      simpa using h1
    have h3 := Finset.card_image_iff.1 h2
    intro x y hxy
    exact h3 (by simp) (by simp) hxy
  have key : ∀ i e, e ∈ (H.map (lab i)).edgeSet → ∃ a, Φ (i, a) = e := by
    intro i e he
    induction e with
    | h u v =>
      obtain ⟨_, p, q, hpq, rfl, rfl⟩ := (map_adj' _ _ _ _).1 he
      exact hΦ i p q hpq
  refine ⟨fun i => ⟨⟨Equiv.ofBijective (lab i) (hbij i), ?_⟩⟩, ?_, ?_⟩
  · intro p q
    simp only [Equiv.ofBijective_apply, map_adj']
    constructor
    · rintro ⟨-, p', q', h, hp, hq⟩
      rwa [(hbij i).1 hp, (hbij i).1 hq] at h
    · intro h
      exact ⟨fun hh => h.ne ((hbij i).1 hh), p, q, h, rfl, rfl⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hi hj
    obtain ⟨a, ha⟩ := key i e hi
    obtain ⟨b, hb⟩ := key j e hj
    exact hij (congrArg Prod.fst (hinjΦ (ha.trans hb.symm)))
  · ext e
    induction e with
    | h u v =>
      simp only [Set.mem_iUnion, mem_edgeSet, top_adj]
      constructor
      · rintro ⟨i, h⟩
        exact h.ne
      · intro huv
        obtain ⟨i, p, q, hpq, rfl, rfl⟩ := hcov u v huv
        exact ⟨i, (map_adj' _ _ _ _).2 ⟨huv, p, q, hpq, rfl, rfl⟩⟩

/-! ### The check that the kernel evaluates

A set of numbers is stored as the number whose binary digits it marks. -/

/-- The union of the sets in the list. -/
def orAll (l : List ℕ) : ℕ := l.foldr Nat.lor 0

theorem testBit_orAll (l : List ℕ) (c : ℕ) :
    (orAll l).testBit c = true ↔ ∃ m ∈ l, m.testBit c = true := by
  induction l with
  | nil => simp [orAll]
  | cons a l ih =>
    have h : orAll (a :: l) = a ||| orAll l := rfl
    simp [h, Nat.testBit_or, ih]

/-- The cells of an `r` by `c` array. -/
def cells (r c : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun x => (List.range c).map fun y => (x, y)

/-- The edges of the grid: right neighbours, then lower neighbours. -/
def gridEdges (r c : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (cells r (c - 1)).map (fun p => (p, (p.1, p.2 + 1))) ++
    (cells (r - 1) c).map (fun p => (p, (p.1 + 1, p.2)))

/-- The edges of the torus: right neighbours, then lower neighbours, cyclically. -/
def torusEdges (r c : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (cells r c).map (fun p => (p, (p.1, (p.2 + 1) % c))) ++
    (cells r c).map (fun p => (p, ((p.1 + 1) % r, p.2)))

/-- The two ordered pairs `(u, v)`, `(v, u)` of the labels at the ends of the edge `e`, as the
numbers `u * N + v`, `v * N + u`. -/
def edgeBits (N c : ℕ) (g : List ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  Nat.lor (2 ^ (entry c g e.1.1 e.1.2 % N * N + entry c g e.2.1 e.2.2 % N))
    (2 ^ (entry c g e.2.1 e.2.2 % N * N + entry c g e.1.1 e.1.2 % N))

/-- `D` has `k` labellings; the numbers of cells and of edges are right; every labelling takes
every value below `N`; every ordered pair of different numbers below `N` occurs at an edge. -/
def check (k r c N : ℕ) (E : List ((ℕ × ℕ) × (ℕ × ℕ))) (D : List (List ℕ)) : Bool :=
  Nat.beq D.length k && Nat.beq (r * c) N && Nat.beq (k * E.length) (N * (N - 1) / 2) &&
  (D.all fun g => Nat.beq (orAll ((cells r c).map fun p => 2 ^ (entry c g p.1 p.2 % N)))
    (2 ^ N - 1)) &&
  Nat.beq (Nat.lor (orAll (D.map fun g => orAll (E.map (edgeBits N c g))))
    (orAll ((List.range N).map fun u => 2 ^ (u * N + u)))) (2 ^ (N * N) - 1)

theorem mem_cells {r c : ℕ} {p : ℕ × ℕ} : p ∈ cells r c ↔ p.1 < r ∧ p.2 < c := by
  obtain ⟨x, y⟩ := p
  simp [cells]

theorem pair_eq {N a b u v : ℕ} (hb : b < N) (hv : v < N) (h : a * N + b = u * N + v) :
    a = u ∧ b = v := by
  have hN : 0 < N := by omega
  have h1 := congrArg (· / N) h
  have h2 := congrArg (· % N) h
  simp only [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hv,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hv, Nat.add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- The check is sound, for every graph `H` on the cells whose edges are listed by `E`. -/
theorem splits_of_check {k r c N : ℕ} [NeZero N] (H : SimpleGraph (Fin r × Fin c))
    (E : List ((ℕ × ℕ) × (ℕ × ℕ))) (D : List (List ℕ))
    (hE : ∀ p q : Fin r × Fin c, H.Adj p q ↔
      (((p.1 : ℕ), (p.2 : ℕ)), ((q.1 : ℕ), (q.2 : ℕ))) ∈ E ∨
      (((q.1 : ℕ), (q.2 : ℕ)), ((p.1 : ℕ), (p.2 : ℕ))) ∈ E)
    (hr : ∀ e ∈ E, (e.1.1 < r ∧ e.1.2 < c) ∧ (e.2.1 < r ∧ e.2.2 < c))
    (hc : check k r c N E D = true) :
    Splits (⊤ : SimpleGraph (Fin N)) H (fun i : Fin k => H.map (lab N D i)) := by
  simp only [check, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hk, hN⟩, hcard⟩, hlab⟩, hcov⟩ := hc
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hget : ∀ i : Fin k, D.getD i [] ∈ D := by
    intro i
    have : (i : ℕ) < D.length := hk ▸ i.2
    rw [List.getD_eq_getElem _ _ this]
    exact List.getElem_mem this
  refine splits_of_cover H _ ?_ E.length
    (fun x => s(Fin.ofNat N (entry c (D.getD x.1 []) (E[x.2]).1.1 (E[x.2]).1.2),
      Fin.ofNat N (entry c (D.getD x.1 []) (E[x.2]).2.1 (E[x.2]).2.2))) ?_ ?_ ?_
  · intro i
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, by simp [hN]⟩
    intro u
    have h1 : (2 ^ N - 1).testBit u = true := by
      rw [Nat.testBit_two_pow_sub_one]; simp
    rw [← hlab _ (hget i), testBit_orAll] at h1
    obtain ⟨m, hm, hb⟩ := h1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
    have hp' := mem_cells.1 hp
    exact ⟨(⟨p.1, hp'.1⟩, ⟨p.2, hp'.2⟩), Fin.ext hb⟩
  · intro i p q hpq
    rcases (hE p q).1 hpq with h | h
    · obtain ⟨a, ha, h'⟩ := List.mem_iff_getElem.1 h
      exact ⟨⟨a, ha⟩, by simp [lab, h']⟩
    · obtain ⟨a, ha, h'⟩ := List.mem_iff_getElem.1 h
      exact ⟨⟨a, ha⟩, by simp [lab, h', Sym2.eq_swap]⟩
  · rw [Fintype.card_fin, Fintype.card_fin, Nat.choose_two_right, hcard]
  · intro u v huv
    have huv' : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    have h1 : (2 ^ (N * N) - 1).testBit (u * N + v) = true := by
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      have := u.2
      have := v.2
      nlinarith
    rw [← hcov] at h1
    change (_ ||| _ : ℕ).testBit _ = true at h1
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_orAll, testBit_orAll] at h1
    rcases h1 with ⟨m, hm, hb⟩ | ⟨m, hm, hb⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hm
      rw [testBit_orAll] at hb
      obtain ⟨m, hm, hb⟩ := hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
      have hbd := hr e he
      have hadj : H.Adj (⟨e.1.1, hbd.1.1⟩, ⟨e.1.2, hbd.1.2⟩) (⟨e.2.1, hbd.2.1⟩, ⟨e.2.2, hbd.2.2⟩) :=
        (hE _ _).2 (Or.inl he)
      change (_ ||| _ : ℕ).testBit _ = true at hb
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
        decide_eq_true_eq, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · obtain ⟨h2, h3⟩ := pair_eq (Nat.mod_lt _ hNpos) v.2 hb
        refine ⟨⟨i, hk ▸ hi⟩, _, _, hadj, Fin.ext ?_, Fin.ext ?_⟩
        · simpa [lab, List.getElem?_eq_getElem hi, Fin.ofNat] using h2
        · simpa [lab, List.getElem?_eq_getElem hi, Fin.ofNat] using h3
      · obtain ⟨h2, h3⟩ := pair_eq (Nat.mod_lt _ hNpos) v.2 hb
        refine ⟨⟨i, hk ▸ hi⟩, _, _, hadj.symm, Fin.ext ?_, Fin.ext ?_⟩
        · simpa [lab, List.getElem?_eq_getElem hi, Fin.ofNat] using h2
        · simpa [lab, List.getElem?_eq_getElem hi, Fin.ofNat] using h3
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hm
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
      obtain ⟨h2, h3⟩ := pair_eq (List.mem_range.1 hw) v.2 hb
      exact absurd (h2.symm.trans h3) huv'

/-- The check for copies of the grid. -/
theorem grid_splits {k r c N : ℕ} [NeZero N] (D : List (List ℕ))
    (hc : check k r c N (gridEdges r c) D = true) :
    Splits (⊤ : SimpleGraph (Fin N)) (grid r c) (fun i : Fin k => (grid r c).map (lab N D i)) := by
  refine splits_of_check _ _ D ?_ ?_ hc
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩
    simp only [boxProd_adj, pathGraph_adj, gridEdges, List.mem_append, List.mem_map, mem_cells,
      Prod.exists, Prod.mk.injEq, Fin.mk.injEq]
    constructor
    · rintro (⟨h | h, rfl⟩ | ⟨h | h, rfl⟩)
      · exact Or.inl (Or.inr ⟨x, y, by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨x', y, by omega, by omega, by omega⟩)
      · exact Or.inl (Or.inl ⟨x, y, by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨x, y', by omega, by omega, by omega⟩)
    · rintro ((⟨a, b, h⟩ | ⟨a, b, h⟩) | (⟨a, b, h⟩ | ⟨a, b, h⟩)) <;> omega
  · intro e he
    simp only [gridEdges, List.mem_append, List.mem_map, mem_cells] at he
    rcases he with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> dsimp only <;> omega

theorem cycle_adj {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ ((u : ℕ) + 1) % n = v ∨ ((v : ℕ) + 1) % n = u := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  have aux : ∀ a b, a < n → b < n → ((n - b + a) % n = 1 ↔ (b + 1) % n = a) := by
    intro a b ha hb
    have e1 : (b + 1) % n = if b + 1 = n then 0 else b + 1 := by
      split_ifs with h
      · simp [h]
      · exact Nat.mod_eq_of_lt (by omega)
    have e2 : (n - b + a) % n = if a < b then n - b + a else a - b := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show n - b + a = (a - b) + n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [e1, e2]
    split_ifs <;> omega
  rw [cycleGraph_adj', Fin.sub_def, Fin.sub_def]
  simp only [aux u v hu hv, aux v u hv hu]
  exact or_comm

/-- The check for copies of the torus. -/
theorem torus_splits {k r c N : ℕ} [NeZero N] (h2 : 2 ≤ r ∧ 2 ≤ c) (D : List (List ℕ))
    (hc : check k r c N (torusEdges r c) D = true) :
    Splits (⊤ : SimpleGraph (Fin N)) (torus r c)
      (fun i : Fin k => (torus r c).map (lab N D i)) := by
  refine splits_of_check _ _ D ?_ ?_ hc
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩
    simp only [boxProd_adj, cycle_adj h2.1, cycle_adj h2.2, torusEdges, List.mem_append,
      List.mem_map, mem_cells, Prod.exists, Prod.mk.injEq, Fin.mk.injEq]
    constructor
    · rintro (⟨h | h, rfl⟩ | ⟨h | h, rfl⟩)
      · exact Or.inl (Or.inr ⟨x, y, ⟨hx, hy⟩, ⟨rfl, rfl⟩, h, rfl⟩)
      · exact Or.inr (Or.inr ⟨x', y, ⟨hx', hy⟩, ⟨rfl, rfl⟩, h, rfl⟩)
      · exact Or.inl (Or.inl ⟨x, y, ⟨hx, hy⟩, ⟨rfl, rfl⟩, rfl, h⟩)
      · exact Or.inr (Or.inl ⟨x, y', ⟨hx, hy'⟩, ⟨rfl, rfl⟩, rfl, h⟩)
    · rintro ((⟨a, b, -, ⟨rfl, rfl⟩, h, h'⟩ | ⟨a, b, -, ⟨rfl, rfl⟩, h, h'⟩) |
        (⟨a, b, -, ⟨rfl, rfl⟩, h, h'⟩ | ⟨a, b, -, ⟨rfl, rfl⟩, h, h'⟩)) <;> simp [h, h']
  · intro e he
    have hx := fun a => Nat.mod_lt a (show 0 < r by omega)
    have hy := fun a => Nat.mod_lt a (show 0 < c by omega)
    simp only [torusEdges, List.mem_append, List.mem_map, mem_cells] at he
    rcases he with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨hp, hp.1, hy _⟩
    · exact ⟨hp, hx _, hp.2⟩

/-! ### A necessary condition: counting edges

This part is general: no data, no kernel evaluation. -/

/-- If the graphs `F i` split `G` into copies of `H`, then the number of copies times the number
of edges of `H` is the number of edges of `G`. -/
theorem splits_card {V W ι : Type*} [Fintype V] [Fintype W] [Fintype ι] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} {F : ι → SimpleGraph V}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (h : Splits G H F) :
    Fintype.card ι * H.edgeFinset.card = G.edgeFinset.card := by
  classical
  have h1 : G.edgeFinset = Finset.univ.biUnion (fun i => (F i).edgeFinset) := by
    ext e
    simp only [mem_edgeFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [← h.cover]
    simp
  rw [h1, Finset.card_biUnion]
  · have h2 : ∀ i, (F i).edgeFinset.card = H.edgeFinset.card := fun i => by
      obtain ⟨φ⟩ := h.copy i
      exact φ.card_edgeFinset_eq.symm
    simp [h2]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hi hj
    exact Set.disjoint_left.1 (h.disjoint i j hij) (mem_edgeFinset.1 hi) (mem_edgeFinset.1 hj)

open Classical in
/-- The `m` by `n` torus, `m, n ≥ 3`, has `2 * m * n` edges. -/
theorem torus_card_edges {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (torus m n).edgeFinset.card = 2 * m * n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := (torus (a + 3) (b + 3)).sum_degrees_eq_twice_card_edges
  have hd : ∀ v, (torus (a + 3) (b + 3)).degree v = 4 := by
    intro v
    rw [degree_boxProd, cycleGraph_degree_three_le, cycleGraph_degree_three_le]
  have hs : ∑ _v : Fin (a + 3) × Fin (b + 3), 4 = 2 * (torus (a + 3) (b + 3)).edgeFinset.card := by
    rw [← h]
    refine Finset.sum_congr rfl fun v _ => ?_
    symm
    convert hd v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at hs
  linarith

/-- An `(m, n)`-torus design, `m, n ≥ 3`, with `k` tori has `4 * k + 1 = m * n`; so it has
`(m * n - 1) / 4` tori. -/
theorem torus_count {m n k : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {F : Fin k → SimpleGraph (Fin (m * n))} (h : Splits ⊤ (torus m n) F) :
    4 * k + 1 = m * n := by
  classical
  have h1 := splits_card h
  rw [torus_card_edges hm hn, Fintype.card_fin, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, Nat.choose_two_right] at h1
  have h9 : 9 ≤ m * n := Nat.mul_le_mul hm hn
  obtain ⟨N, hN⟩ : ∃ N, m * n = N + 1 := ⟨m * n - 1, by omega⟩
  rw [mul_assoc 2 m n, hN, Nat.add_sub_cancel] at h1
  have h2 : (N + 1) * N = 4 * k * (N + 1) ∨ (N + 1) * N = 4 * k * (N + 1) + 1 := by
    have h3 : k * (2 * (N + 1)) * 2 = 4 * k * (N + 1) := by ring
    omega
  rcases h2 with h2 | h2
  · have h4 : (N + 1) * N = (N + 1) * (4 * k) := by rw [h2]; ring
    have h5 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos N) h4
    omega
  · have h4 : (N + 1) ∣ 1 := by
      have h5 : (N + 1) ∣ (N + 1) * N := Dvd.intro _ rfl
      have h6 : (N + 1) ∣ 4 * k * (N + 1) := Dvd.intro_left _ rfl
      rw [h2] at h5
      exact (Nat.dvd_add_right h6).1 h5
    have := Nat.le_of_dvd Nat.one_pos h4
    omega

/-- If an `(m, n)`-torus design exists, `m, n ≥ 3`, then `m * n ≡ 1 (mod 4)`. -/
theorem torus_design_necessary {m n k : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {F : Fin k → SimpleGraph (Fin (m * n))} (h : Splits ⊤ (torus m n) F) :
    m * n % 4 = 1 := by
  have := torus_count hm hn h
  omega

/-! ### The data and the theorems -/

/-- The 31 labellings of the 5 by 25 torus, row by row. -/
def data_5_25 : List (List ℕ) := [
  [000_026_052_076_101_001_027_053_077_102_002_028_054_078_103_003_029_050_079_104_004_025_051_075_100,
   005_031_057_081_106_006_032_058_082_107_007_033_059_083_108_008_034_055_084_109_009_030_056_080_105,
   011_037_063_087_112_012_038_064_088_113_013_039_060_089_114_014_035_061_085_110_010_036_062_086_111,
   015_041_067_091_116_016_042_068_092_117_017_043_069_093_118_018_044_065_094_119_019_040_066_090_115,
   020_046_072_096_121_021_047_073_097_122_022_048_074_098_123_023_049_070_099_124_024_045_071_095_120],
  [000_025_050_076_102_001_026_051_077_103_002_027_052_078_104_003_028_053_079_100_004_029_054_075_101,
   006_031_056_082_108_007_032_057_083_109_008_033_058_084_105_009_034_059_080_106_005_030_055_081_107,
   010_035_060_086_112_011_036_061_087_113_012_037_062_088_114_013_038_063_089_110_014_039_064_085_111,
   015_040_065_091_117_016_041_066_092_118_017_042_067_093_119_018_043_068_094_115_019_044_069_090_116,
   021_046_071_097_123_022_047_072_098_124_023_048_073_099_120_024_049_074_095_121_020_045_070_096_122],
  [000_029_053_078_102_003_027_051_076_100_001_025_054_079_103_004_028_052_077_101_002_026_050_075_104,
   009_033_057_082_106_007_031_055_080_109_005_034_058_083_107_008_032_056_081_105_006_030_059_084_108,
   014_038_062_087_111_012_036_060_085_114_010_039_063_088_112_013_037_061_086_110_011_035_064_089_113,
   015_044_068_093_117_018_042_066_091_115_016_040_069_094_118_019_043_067_092_116_017_041_065_090_119,
   024_048_072_097_121_022_046_070_095_124_020_049_073_098_122_023_047_071_096_120_021_045_074_099_123],
  [000_013_108_078_073_043_026_021_116_086_056_069_039_009_104_099_082_052_047_017_112_120_090_060_030,
   032_040_010_105_075_070_058_028_023_118_088_096_066_036_006_101_114_084_054_049_019_002_122_092_062,
   064_072_042_012_107_077_085_055_025_020_115_103_098_068_038_008_016_111_081_051_046_034_004_124_094,
   091_079_074_044_014_109_117_087_057_027_022_005_100_095_065_035_048_018_113_083_053_061_031_001_121,
   123_106_076_071_041_011_024_119_089_059_029_037_007_102_097_067_050_045_015_110_080_093_063_033_003],
  [000_120_108_116_104_112_082_090_078_086_099_069_052_060_073_056_026_039_047_030_043_013_021_009_017,
   070_040_028_036_049_032_002_010_023_006_019_114_122_105_118_101_096_084_092_075_088_058_066_054_062,
   115_085_098_081_094_077_072_055_068_051_064_034_042_025_038_046_016_004_012_020_008_103_111_124_107,
   035_005_018_001_014_022_117_100_113_121_109_079_087_095_083_091_061_074_057_065_053_048_031_044_027,
   080_050_063_071_059_067_037_045_033_041_029_024_007_015_003_011_106_119_102_110_123_093_076_089_097],
  [000_049_045_046_047_048_067_068_069_065_066_085_086_087_088_089_108_109_105_106_107_001_002_003_004,
   057_076_077_078_079_075_124_120_121_122_123_017_018_019_015_016_035_036_037_038_039_058_059_055_056,
   114_008_009_005_006_007_026_027_028_029_025_074_070_071_072_073_092_093_094_090_091_110_111_112_113,
   041_060_061_062_063_064_083_084_080_081_082_101_102_103_104_100_024_020_021_022_023_042_043_044_040,
   098_117_118_119_115_116_010_011_012_013_014_033_034_030_031_032_051_052_053_054_050_099_095_096_097],
  [000_001_045_069_088_107_108_002_046_065_089_085_109_003_047_066_067_086_105_004_048_049_068_087_106,
   075_076_120_019_038_057_058_077_121_015_039_035_059_078_122_016_017_036_055_079_123_124_018_037_056,
   025_026_070_094_113_007_008_027_071_090_114_110_009_028_072_091_092_111_005_029_073_074_093_112_006,
   100_101_020_044_063_082_083_102_021_040_064_060_084_103_022_041_042_061_080_104_023_024_043_062_081,
   050_051_095_119_013_032_033_052_096_115_014_010_034_053_097_116_117_011_030_054_098_099_118_012_031],
  [000_040_094_018_067_116_006_055_109_033_082_122_046_095_024_073_088_012_061_110_039_054_103_027_076,
   042_057_106_030_084_008_048_097_021_070_124_014_063_112_036_085_100_029_078_002_051_091_015_069_118,
   059_099_023_072_121_045_060_114_038_087_011_026_075_004_053_102_017_066_115_044_093_108_032_081_005,
   096_111_035_089_013_062_077_001_050_104_028_068_117_041_090_019_034_083_007_056_105_020_074_123_047,
   113_003_052_101_025_079_119_043_092_016_065_080_009_058_107_031_071_120_049_098_022_037_086_010_064],
  [000_054_094_109_024_039_088_103_018_033_073_122_012_027_067_082_006_046_061_076_116_040_055_095_110,
   008_057_097_112_002_042_091_106_021_036_051_100_015_030_070_085_014_029_069_084_124_048_063_078_118,
   011_060_075_115_005_045_099_114_004_044_059_108_023_038_053_093_017_032_072_087_102_026_066_081_121,
   019_068_083_123_013_028_077_117_007_047_062_111_001_041_056_096_020_035_050_090_105_034_074_089_104,
   022_071_086_101_016_031_080_120_010_025_065_119_009_049_064_079_003_043_058_098_113_037_052_092_107],
  [000_072_090_113_006_029_096_119_012_030_053_120_018_036_059_077_024_042_060_083_101_048_066_089_107,
   058_100_023_041_064_082_004_047_065_088_106_028_071_094_112_005_052_095_118_011_034_076_124_017_035,
   111_033_051_099_117_010_057_075_123_016_039_081_104_022_040_063_105_003_046_069_087_009_027_070_093,
   044_086_109_002_045_068_110_008_026_074_092_014_032_050_098_116_038_056_079_122_015_062_080_103_021,
   097_019_037_055_078_121_043_061_084_102_020_067_085_108_001_049_091_114_007_025_073_115_013_031_054],
  [000_048_090_012_059_101_024_066_113_030_077_120_042_089_006_053_096_018_060_107_029_072_119_036_083,
   082_100_047_094_011_058_076_023_065_112_034_052_124_041_088_005_028_095_017_064_106_004_071_118_035,
   039_057_104_046_093_010_033_075_022_069_111_009_051_123_040_087_105_027_099_016_063_081_003_070_117,
   116_014_056_103_045_092_110_032_079_021_068_086_008_050_122_044_062_109_026_098_015_038_080_002_074,
   073_091_013_055_102_049_067_114_031_078_020_043_085_007_054_121_019_061_108_025_097_115_037_084_001],
  [000_037_016_120_079_058_090_074_028_007_111_023_102_081_060_044_051_030_014_118_097_109_088_067_046,
   002_039_018_122_076_055_092_071_025_009_113_020_104_083_062_041_053_032_011_115_099_106_085_069_048,
   004_036_015_124_078_057_094_073_027_006_110_022_101_080_064_043_050_034_013_117_096_108_087_066_045,
   001_038_017_121_075_059_091_070_029_008_112_024_103_082_061_040_052_031_010_119_098_105_089_068_047,
   003_035_019_123_077_056_093_072_026_005_114_021_100_084_063_042_054_033_012_116_095_107_086_065_049],
  [000_109_016_028_060_097_051_088_120_007_044_023_030_067_079_111_090_102_014_046_058_037_074_081_118,
   055_039_071_083_115_002_106_018_025_062_099_053_085_122_009_041_020_032_069_076_113_092_104_011_048,
   110_094_101_013_045_057_036_073_080_117_004_108_015_027_064_096_050_087_124_006_043_022_034_066_078,
   040_024_031_068_075_112_091_103_010_047_059_038_070_082_119_001_105_017_029_061_098_052_089_121_008,
   095_054_086_123_005_042_021_033_065_077_114_093_100_012_049_056_035_072_084_116_003_107_019_026_063],
  [000_061_112_038_089_010_071_122_048_099_020_056_107_033_084_005_066_117_043_094_015_051_102_028_079,
   059_115_041_092_018_069_100_026_077_003_054_110_036_087_013_064_120_046_097_023_074_105_031_082_008,
   113_049_095_021_072_123_034_080_006_057_108_044_090_016_067_118_029_075_001_052_103_039_085_011_062,
   042_078_004_050_101_027_088_014_060_111_037_098_024_070_121_047_083_009_055_106_032_093_019_065_116,
   096_007_058_109_030_081_017_068_119_040_091_002_053_104_025_076_012_063_114_035_086_022_073_124_045],
  [000_051_112_048_084_015_066_102_038_099_005_056_117_028_089_020_071_107_043_079_010_061_122_033_094,
   069_115_026_087_023_059_105_041_077_013_074_120_031_092_003_064_110_046_082_018_054_100_036_097_008,
   108_034_090_001_062_123_049_080_016_052_113_039_095_006_067_103_029_085_021_057_118_044_075_011_072,
   047_098_009_065_101_037_088_024_055_116_027_078_014_070_106_042_093_004_060_121_032_083_019_050_111,
   086_012_073_109_040_076_002_063_124_030_091_017_053_114_045_081_007_068_104_035_096_022_058_119_025],
  [000_011_090_049_103_057_068_022_076_030_114_120_054_008_087_041_027_106_060_019_098_084_038_117_071,
   063_074_003_082_036_115_101_055_014_093_047_033_112_066_020_079_085_044_123_052_006_017_096_025_109,
   121_107_061_015_099_028_039_118_072_001_080_091_045_104_058_012_023_077_031_110_069_050_009_088_042,
   034_040_124_053_007_086_097_026_105_064_018_004_083_037_116_070_056_010_094_048_102_113_067_021_075,
   092_078_032_111_065_024_005_089_043_122_051_062_016_095_029_108_119_073_002_081_035_046_100_059_013],
  [000_084_090_076_087_098_027_038_049_030_041_120_106_117_103_114_068_054_060_071_057_011_022_008_019,
   115_074_055_066_052_063_017_003_014_020_006_085_096_082_093_079_033_044_025_036_047_101_112_123_109,
   080_039_045_031_042_028_107_118_104_110_121_050_061_072_058_069_023_009_015_001_012_091_077_088_099,
   070_004_010_021_007_018_097_083_094_075_086_040_026_037_048_034_113_124_105_116_102_056_067_053_064,
   035_119_100_111_122_108_062_073_059_065_051_005_016_002_013_024_078_089_095_081_092_046_032_043_029],
  [000_038_104_065_006_097_105_071_012_078_044_052_018_084_045_111_024_085_026_117_058_091_032_123_064,
   060_098_039_100_066_007_040_106_072_013_079_112_053_019_080_046_059_020_086_027_118_001_092_033_124,
   120_008_099_035_101_067_075_041_107_073_014_047_113_054_015_081_119_055_021_087_028_061_002_093_034,
   030_068_009_095_036_102_010_076_042_108_074_082_048_114_050_016_029_115_056_022_088_121_062_003_094,
   090_103_069_005_096_037_070_011_077_043_109_017_083_049_110_051_089_025_116_057_023_031_122_063_004],
  [000_091_104_012_045_058_024_032_065_078_111_052_085_123_006_044_105_018_026_064_097_038_071_084_117,
   007_098_106_019_027_060_001_039_072_080_118_059_092_100_013_046_112_020_033_066_079_040_053_086_124,
   014_075_113_021_034_067_008_041_054_087_120_061_099_107_015_028_119_002_035_073_081_047_055_093_101,
   016_082_115_003_036_074_010_048_056_094_102_068_076_114_022_030_121_009_042_050_088_029_062_095_108,
   023_089_122_005_043_051_017_025_063_096_109_070_083_116_004_037_103_011_049_057_090_031_069_077_110],
  [000_066_095_104_008_037_078_107_011_040_074_110_019_048_052_081_022_026_055_089_118_034_063_092_121,
   010_051_080_114_018_047_088_117_021_025_059_120_004_033_062_091_007_036_065_099_103_044_073_077_106,
   020_061_090_124_003_032_098_102_006_035_069_105_014_043_072_076_017_046_050_084_113_029_058_087_116,
   005_071_075_109_013_042_083_112_016_045_054_115_024_028_057_086_002_031_060_094_123_039_068_097_101,
   015_056_085_119_023_027_093_122_001_030_064_100_009_038_067_096_012_041_070_079_108_049_053_082_111],
  [000_034_095_011_052_118_022_063_104_040_081_110_026_092_008_074_078_019_055_121_037_066_107_048_089,
   047_051_117_033_099_010_044_080_021_062_103_007_073_114_025_091_120_036_077_018_059_088_004_065_106,
   069_098_014_050_116_032_061_102_043_084_020_029_090_006_072_113_017_058_124_035_076_105_046_087_003,
   086_115_031_097_013_054_083_024_060_101_042_071_112_028_094_005_039_075_016_057_123_002_068_109_045,
   108_012_053_119_030_096_100_041_082_023_064_093_009_070_111_027_056_122_038_079_015_049_085_001_067],
  [000_065_027_014_121_083_023_105_092_054_036_076_063_045_007_119_034_016_103_085_072_112_099_056_043,
   041_081_068_025_012_124_039_021_108_090_052_117_079_061_048_005_070_032_019_101_088_003_110_097_059,
   057_122_084_066_028_010_050_037_024_106_093_008_115_077_064_046_086_073_030_017_104_044_001_113_095,
   098_013_120_082_069_026_091_053_035_022_109_049_006_118_075_062_102_089_071_033_015_055_042_004_111,
   114_029_011_123_080_067_107_094_051_038_020_060_047_009_116_078_018_100_087_074_031_096_058_040_002],
  [000_112_027_092_007_072_034_099_014_054_119_076_016_056_121_036_023_063_103_043_083_065_105_045_085,
   124_081_021_061_101_041_003_068_108_048_088_070_110_025_090_005_117_032_097_012_052_039_079_019_059,
   093_050_115_030_095_010_122_037_077_017_057_044_084_024_064_104_086_001_066_106_046_008_073_113_028,
   062_049_089_004_069_109_091_006_071_111_026_013_053_118_033_098_055_120_035_075_015_102_042_082_022,
   031_018_058_123_038_078_060_100_040_080_020_107_047_087_002_067_029_094_009_074_114_096_011_051_116],
  [000_052_065_058_071_064_111_104_117_105_123_045_038_026_044_032_084_097_085_078_091_018_006_024_012,
   028_075_093_081_099_087_014_002_015_008_021_073_061_054_067_055_107_120_113_101_119_041_034_047_035,
   051_103_116_109_122_110_037_025_043_031_049_096_089_077_090_083_005_023_011_004_017_069_057_070_063,
   079_001_019_007_020_013_060_053_066_059_072_124_112_100_118_106_033_046_039_027_040_092_080_098_086,
   102_029_042_030_048_036_088_076_094_082_095_022_010_003_016_009_056_074_062_050_068_115_108_121_114],
  [000_018_065_117_044_091_084_006_058_105_032_045_097_024_071_123_111_038_085_012_064_052_104_026_078,
   087_075_002_054_101_028_041_093_015_067_119_107_034_081_008_055_073_120_047_099_021_014_061_113_035,
   049_037_089_011_063_110_103_025_077_004_051_069_116_043_090_017_005_057_109_031_083_096_023_070_122,
   106_124_046_098_020_072_060_112_039_086_013_001_053_100_027_079_092_019_066_118_040_033_080_007_059,
   068_056_108_030_082_009_022_074_121_048_095_088_010_062_114_036_029_076_003_050_102_115_042_094_016],
  [000_014_071_108_040_077_086_023_055_117_029_038_095_007_069_101_110_047_084_016_053_062_124_031_093,
   044_028_085_022_059_116_100_037_099_006_068_052_114_046_083_015_004_061_123_030_092_076_013_070_107,
   058_067_104_036_098_005_019_051_113_045_082_091_003_060_122_034_043_075_012_074_106_115_027_089_021,
   097_081_018_050_112_049_033_090_002_064_121_105_042_079_011_073_057_119_026_088_020_009_066_103_035,
   111_120_032_094_001_063_072_109_041_078_010_024_056_118_025_087_096_008_065_102_039_048_080_017_054],
  [000_062_071_055_069_053_110_124_108_117_101_038_047_031_040_029_086_095_084_093_077_014_023_007_016,
   116_028_037_046_030_044_076_085_099_083_092_004_013_022_006_015_052_061_070_059_068_100_114_123_107,
   082_019_003_012_021_005_067_051_060_074_058_115_104_113_122_106_043_027_036_045_034_091_075_089_098,
   073_105_119_103_112_121_033_042_026_035_049_081_090_079_088_097_009_018_002_011_020_057_066_050_064,
   039_096_080_094_078_087_024_008_017_001_010_072_056_065_054_063_120_109_118_102_111_048_032_041_025],
  [000_027_072_092_112_007_034_054_099_119_014_036_056_076_121_016_043_063_083_103_023_045_065_085_105,
   067_094_114_009_029_074_096_116_011_031_051_078_123_018_038_058_080_100_020_040_060_087_107_002_047,
   109_006_026_071_091_111_013_033_053_098_118_015_035_055_075_120_022_042_062_082_102_004_049_069_089,
   046_073_093_113_008_028_050_095_115_010_030_057_077_122_017_037_064_084_104_024_044_066_086_106_001,
   088_110_005_025_070_090_117_012_032_052_097_124_019_039_059_079_101_021_041_061_081_108_003_048_068],
  [000_045_072_099_121_023_043_065_092_119_016_036_063_085_112_014_034_056_083_105_007_027_054_076_103,
   074_094_116_018_040_067_087_114_011_038_060_080_107_009_031_058_078_100_002_029_051_096_123_020_047,
   118_013_035_062_089_111_006_033_055_082_109_004_026_053_075_102_022_049_071_098_120_015_042_069_091,
   037_057_084_106_008_030_050_077_104_001_028_073_095_122_024_046_066_093_115_017_044_064_086_113_010,
   081_101_003_025_052_079_124_021_048_070_097_117_019_041_068_090_110_012_039_061_088_108_005_032_059],
  [000_053_081_114_017_045_098_101_009_037_065_118_021_029_057_085_013_041_074_077_105_033_061_094_122,
   036_089_117_020_028_056_109_012_040_073_076_004_032_060_093_121_049_052_080_113_016_069_097_100_008,
   072_120_003_031_064_092_015_048_051_084_112_035_068_096_104_007_055_088_116_024_027_075_108_011_044,
   083_006_039_067_095_103_026_059_087_115_023_071_079_107_010_043_091_124_002_030_063_111_019_047_050,
   119_042_070_078_106_014_062_090_123_001_034_082_110_018_046_054_102_005_038_066_099_022_025_058_086],
  [000_033_081_009_057_105_013_061_114_037_085_118_041_094_017_065_098_021_074_122_045_053_101_029_077,
   056_089_012_060_113_036_069_117_040_093_016_049_097_020_073_121_004_052_100_028_076_109_032_080_008,
   112_015_068_116_044_092_120_048_096_024_072_075_003_051_104_027_055_108_031_084_007_035_088_011_064,
   043_071_124_047_095_023_026_079_002_050_103_006_059_107_030_083_111_039_087_010_063_091_019_067_115,
   099_102_025_078_001_054_082_005_058_106_034_062_110_038_086_014_042_090_018_066_119_022_070_123_046]]

/-- The complete graph on 125 points splits into 31 copies of the 5 by 25 torus. -/
theorem design_5_25 :
    Splits (⊤ : SimpleGraph (Fin 125)) (torus 5 25)
      (fun i : Fin 31 => (torus 5 25).map (lab 125 data_5_25 i)) :=
  torus_splits (by decide) data_5_25 (by decide +kernel)

/-- The same without the explicit copies. -/
theorem design_5_25_exists :
    ∃ F : Fin 31 → SimpleGraph (Fin 125), Splits ⊤ (torus 5 25) F :=
  ⟨_, design_5_25⟩

end JE03

#print axioms JE03.design_5_25
#print axioms JE03.design_5_25_exists
#print axioms JE03.splits_card
#print axioms JE03.torus_card_edges
#print axioms JE03.torus_count
#print axioms JE03.torus_design_necessary
