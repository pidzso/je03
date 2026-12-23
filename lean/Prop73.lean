import Mathlib

/-! Every pair 3 <= m <= n with mn = 1 (mod 4) and mn <= 49 has an (m,n)-torus design. -/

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

/-- The 5 labellings of the 3 by 7 torus, row by row. -/
def data_3_7 : List (List ℕ) := [
  [020_000_001_005_004_010_012,
   008_015_017_014_007_002_009,
   016_003_013_019_018_011_006],
  [020_001_002_006_000_011_013,
   009_016_018_010_008_003_005,
   017_004_014_015_019_012_007],
  [020_002_003_007_001_012_014,
   005_017_019_011_009_004_006,
   018_000_010_016_015_013_008],
  [020_003_004_008_002_013_010,
   006_018_015_012_005_000_007,
   019_001_011_017_016_014_009],
  [020_004_000_009_003_014_011,
   007_019_016_013_006_001_008,
   015_002_012_018_017_010_005]]

/-- The complete graph on 21 points splits into 5 copies of the 3 by 7 torus. -/
theorem design_3_7 :
    Splits (⊤ : SimpleGraph (Fin 21)) (torus 3 7)
      (fun i : Fin 5 => (torus 3 7).map (lab 21 data_3_7 i)) :=
  torus_splits (by decide) data_3_7 (by decide +kernel)

/-- The same without the explicit copies. -/
theorem design_3_7_exists :
    ∃ F : Fin 5 → SimpleGraph (Fin 21), Splits ⊤ (torus 3 7) F :=
  ⟨_, design_3_7⟩

/-- The 8 labellings of the 3 by 11 torus, row by row. -/
def data_3_11 : List (List ℕ) := [
  [032_031_017_001_008_029_021_000_009_025_023,
   012_018_006_007_022_005_002_020_011_024_019,
   004_027_016_003_028_010_013_030_015_014_026],
  [032_016_018_002_009_030_022_001_010_026_024,
   013_019_007_008_023_006_003_021_012_025_020,
   005_028_017_004_029_011_014_031_000_015_027],
  [032_017_019_003_010_031_023_002_011_027_025,
   014_020_008_009_024_007_004_022_013_026_021,
   006_029_018_005_030_012_015_016_001_000_028],
  [032_018_020_004_011_016_024_003_012_028_026,
   015_021_009_010_025_008_005_023_014_027_022,
   007_030_019_006_031_013_000_017_002_001_029],
  [032_019_021_005_012_017_025_004_013_029_027,
   000_022_010_011_026_009_006_024_015_028_023,
   008_031_020_007_016_014_001_018_003_002_030],
  [032_020_022_006_013_018_026_005_014_030_028,
   001_023_011_012_027_010_007_025_000_029_024,
   009_016_021_008_017_015_002_019_004_003_031],
  [032_021_023_007_014_019_027_006_015_031_029,
   002_024_012_013_028_011_008_026_001_030_025,
   010_017_022_009_018_000_003_020_005_004_016],
  [032_022_024_008_015_020_028_007_000_016_030,
   003_025_013_014_029_012_009_027_002_031_026,
   011_018_023_010_019_001_004_021_006_005_017]]

/-- The complete graph on 33 points splits into 8 copies of the 3 by 11 torus. -/
theorem design_3_11 :
    Splits (⊤ : SimpleGraph (Fin 33)) (torus 3 11)
      (fun i : Fin 8 => (torus 3 11).map (lab 33 data_3_11 i)) :=
  torus_splits (by decide) data_3_11 (by decide +kernel)

/-- The same without the explicit copies. -/
theorem design_3_11_exists :
    ∃ F : Fin 8 → SimpleGraph (Fin 33), Splits ⊤ (torus 3 11) F :=
  ⟨_, design_3_11⟩

/-- The 11 labellings of the 3 by 15 torus, row by row. -/
def data_3_15 : List (List ℕ) := [
  [044_024_014_030_007_027_023_029_040_034_038_018_041_003_035,
   013_010_032_019_022_042_037_020_028_025_004_005_012_017_011,
   002_000_006_001_016_015_036_039_009_026_031_033_008_043_021],
  [044_025_015_031_008_028_024_030_041_035_039_019_042_004_036,
   014_011_033_020_023_043_038_021_029_026_005_006_013_018_012,
   003_001_007_002_017_016_037_040_010_027_032_034_009_022_000],
  [044_026_016_032_009_029_025_031_042_036_040_020_043_005_037,
   015_012_034_021_024_022_039_000_030_027_006_007_014_019_013,
   004_002_008_003_018_017_038_041_011_028_033_035_010_023_001],
  [044_027_017_033_010_030_026_032_043_037_041_021_022_006_038,
   016_013_035_000_025_023_040_001_031_028_007_008_015_020_014,
   005_003_009_004_019_018_039_042_012_029_034_036_011_024_002],
  [044_028_018_034_011_031_027_033_022_038_042_000_023_007_039,
   017_014_036_001_026_024_041_002_032_029_008_009_016_021_015,
   006_004_010_005_020_019_040_043_013_030_035_037_012_025_003],
  [044_029_019_035_012_032_028_034_023_039_043_001_024_008_040,
   018_015_037_002_027_025_042_003_033_030_009_010_017_000_016,
   007_005_011_006_021_020_041_022_014_031_036_038_013_026_004],
  [044_030_020_036_013_033_029_035_024_040_022_002_025_009_041,
   019_016_038_003_028_026_043_004_034_031_010_011_018_001_017,
   008_006_012_007_000_021_042_023_015_032_037_039_014_027_005],
  [044_031_021_037_014_034_030_036_025_041_023_003_026_010_042,
   020_017_039_004_029_027_022_005_035_032_011_012_019_002_018,
   009_007_013_008_001_000_043_024_016_033_038_040_015_028_006],
  [044_032_000_038_015_035_031_037_026_042_024_004_027_011_043,
   021_018_040_005_030_028_023_006_036_033_012_013_020_003_019,
   010_008_014_009_002_001_022_025_017_034_039_041_016_029_007],
  [044_033_001_039_016_036_032_038_027_043_025_005_028_012_022,
   000_019_041_006_031_029_024_007_037_034_013_014_021_004_020,
   011_009_015_010_003_002_023_026_018_035_040_042_017_030_008],
  [044_034_002_040_017_037_033_039_028_022_026_006_029_013_023,
   001_020_042_007_032_030_025_008_038_035_014_015_000_005_021,
   012_010_016_011_004_003_024_027_019_036_041_043_018_031_009]]

/-- The complete graph on 45 points splits into 11 copies of the 3 by 15 torus. -/
theorem design_3_15 :
    Splits (⊤ : SimpleGraph (Fin 45)) (torus 3 15)
      (fun i : Fin 11 => (torus 3 15).map (lab 45 data_3_15 i)) :=
  torus_splits (by decide) data_3_15 (by decide +kernel)

/-- The same without the explicit copies. -/
theorem design_3_15_exists :
    ∃ F : Fin 11 → SimpleGraph (Fin 45), Splits ⊤ (torus 3 15) F :=
  ⟨_, design_3_15⟩

/-- The 11 labellings of the 5 by 9 torus, row by row. -/
def data_5_9 : List (List ℕ) := [
  [044_019_024_039_030_041_028_035_008,
   033_025_017_037_031_016_038_012_029,
   015_013_003_018_034_010_043_011_020,
   004_009_000_032_021_023_007_014_002,
   022_040_001_027_005_042_026_006_036],
  [044_020_025_040_031_042_029_036_009,
   034_026_018_038_032_017_039_013_030,
   016_014_004_019_035_011_022_012_021,
   005_010_001_033_000_024_008_015_003,
   023_041_002_028_006_043_027_007_037],
  [044_021_026_041_032_043_030_037_010,
   035_027_019_039_033_018_040_014_031,
   017_015_005_020_036_012_023_013_000,
   006_011_002_034_001_025_009_016_004,
   024_042_003_029_007_022_028_008_038],
  [044_000_027_042_033_022_031_038_011,
   036_028_020_040_034_019_041_015_032,
   018_016_006_021_037_013_024_014_001,
   007_012_003_035_002_026_010_017_005,
   025_043_004_030_008_023_029_009_039],
  [044_001_028_043_034_023_032_039_012,
   037_029_021_041_035_020_042_016_033,
   019_017_007_000_038_014_025_015_002,
   008_013_004_036_003_027_011_018_006,
   026_022_005_031_009_024_030_010_040],
  [044_002_029_022_035_024_033_040_013,
   038_030_000_042_036_021_043_017_034,
   020_018_008_001_039_015_026_016_003,
   009_014_005_037_004_028_012_019_007,
   027_023_006_032_010_025_031_011_041],
  [044_003_030_023_036_025_034_041_014,
   039_031_001_043_037_000_022_018_035,
   021_019_009_002_040_016_027_017_004,
   010_015_006_038_005_029_013_020_008,
   028_024_007_033_011_026_032_012_042],
  [044_004_031_024_037_026_035_042_015,
   040_032_002_022_038_001_023_019_036,
   000_020_010_003_041_017_028_018_005,
   011_016_007_039_006_030_014_021_009,
   029_025_008_034_012_027_033_013_043],
  [044_005_032_025_038_027_036_043_016,
   041_033_003_023_039_002_024_020_037,
   001_021_011_004_042_018_029_019_006,
   012_017_008_040_007_031_015_000_010,
   030_026_009_035_013_028_034_014_022],
  [044_006_033_026_039_028_037_022_017,
   042_034_004_024_040_003_025_021_038,
   002_000_012_005_043_019_030_020_007,
   013_018_009_041_008_032_016_001_011,
   031_027_010_036_014_029_035_015_023],
  [044_007_034_027_040_029_038_023_018,
   043_035_005_025_041_004_026_000_039,
   003_001_013_006_022_020_031_021_008,
   014_019_010_042_009_033_017_002_012,
   032_028_011_037_015_030_036_016_024]]

/-- The complete graph on 45 points splits into 11 copies of the 5 by 9 torus. -/
theorem design_5_9 :
    Splits (⊤ : SimpleGraph (Fin 45)) (torus 5 9)
      (fun i : Fin 11 => (torus 5 9).map (lab 45 data_5_9 i)) :=
  torus_splits (by decide) data_5_9 (by decide +kernel)

/-- The same without the explicit copies. -/
theorem design_5_9_exists :
    ∃ F : Fin 11 → SimpleGraph (Fin 45), Splits ⊤ (torus 5 9) F :=
  ⟨_, design_5_9⟩

/-- The 2 labellings of the 3 by 3 torus, row by row. -/
def data_3_3 : List (List ℕ) := [
  [000_001_002,
   003_004_005,
   006_007_008],
  [000_005_007,
   004_006_002,
   008_001_003]]

/-- The complete graph on 9 points splits into 2 copies of the 3 by 3 torus. -/
theorem design_3_3 :
    Splits (⊤ : SimpleGraph (Fin 9)) (torus 3 3)
      (fun i : Fin 2 => (torus 3 3).map (lab 9 data_3_3 i)) :=
  torus_splits (by decide) data_3_3 (by decide +kernel)

/-- The same without the explicit copies. -/
theorem design_3_3_exists :
    ∃ F : Fin 2 → SimpleGraph (Fin 9), Splits ⊤ (torus 3 3) F :=
  ⟨_, design_3_3⟩

/-- The 6 labellings of the 5 by 5 torus, row by row. -/
def data_5_5 : List (List ℕ) := [
  [000_001_003_002_004,
   005_006_008_007_009,
   015_016_018_017_019,
   010_011_013_012_014,
   020_021_023_022_024],
  [006_007_005_008_009,
   011_012_010_013_014,
   001_002_000_003_004,
   016_017_015_018_019,
   021_022_020_023_024],
  [000_009_017_013_021,
   006_015_014_022_003,
   018_011_020_004_007,
   012_023_001_005_019,
   024_002_008_016_010],
  [001_009_018_010_022,
   007_016_014_023_000,
   015_012_021_004_008,
   013_020_002_006_019,
   024_003_005_017_011],
  [005_014_002_018_021,
   011_000_019_022_008,
   003_016_020_009_012,
   017_023_006_010_004,
   024_007_013_001_015],
  [006_014_003_015_022,
   012_001_019_023_005,
   000_017_021_009_013,
   018_020_007_011_004,
   024_008_010_002_016]]

/-- The complete graph on 25 points splits into 6 copies of the 5 by 5 torus. -/
theorem design_5_5 :
    Splits (⊤ : SimpleGraph (Fin 25)) (torus 5 5)
      (fun i : Fin 6 => (torus 5 5).map (lab 25 data_5_5 i)) :=
  torus_splits (by decide) data_5_5 (by decide +kernel)

/-- The same without the explicit copies. -/
theorem design_5_5_exists :
    ∃ F : Fin 6 → SimpleGraph (Fin 25), Splits ⊤ (torus 5 5) F :=
  ⟨_, design_5_5⟩

/-- The 12 labellings of the 7 by 7 torus, row by row. -/
def data_7_7 : List (List ℕ) := [
  [000_001_005_002_004_003_006,
   007_008_012_009_011_010_013,
   035_036_040_037_039_038_041,
   014_015_019_016_018_017_020,
   028_029_033_030_032_031_034,
   021_022_026_023_025_024_027,
   042_043_047_044_046_045_048],
  [008_009_007_010_012_011_013,
   015_016_014_017_019_018_020,
   001_002_000_003_005_004_006,
   022_023_021_024_026_025_027,
   036_037_035_038_040_039_041,
   029_030_028_031_033_032_034,
   043_044_042_045_047_046_048],
  [016_017_015_018_014_019_020,
   023_024_022_025_021_026_027,
   009_010_008_011_007_012_013,
   030_031_029_032_028_033_034,
   002_003_001_004_000_005_006,
   037_038_036_039_035_040_041,
   044_045_043_046_042_047_048],
  [000_013_038_018_030_026_043,
   008_035_020_031_025_044_005,
   040_015_028_027_045_004_009,
   016_033_022_042_006_010_039,
   032_023_047_001_007_041_017,
   024_046_002_012_036_014_034,
   048_003_011_037_019_029_021],
  [001_013_039_019_031_021_044,
   009_036_020_032_026_045_000,
   035_016_029_027_046_005_010,
   017_028_023_043_006_011_040,
   033_024_042_002_008_041_018,
   025_047_003_007_037_015_034,
   048_004_012_038_014_030_022],
  [002_013_040_014_032_022_045,
   010_037_020_033_021_046_001,
   036_017_030_027_047_000_011,
   018_029_024_044_006_012_035,
   028_025_043_003_009_041_019,
   026_042_004_008_038_016_034,
   048_005_007_039_015_031_023],
  [007_020_003_025_037_033_043,
   015_000_027_038_032_044_012,
   005_022_035_034_045_011_016,
   023_040_029_042_013_017_004,
   039_030_047_008_014_006_024,
   031_046_009_019_001_021_041,
   048_010_018_002_026_036_028],
  [008_020_004_026_038_028_044,
   016_001_027_039_033_045_007,
   000_023_036_034_046_012_017,
   024_035_030_043_013_018_005,
   040_031_042_009_015_006_025,
   032_047_010_014_002_022_041,
   048_011_019_003_021_037_029],
  [009_020_005_021_039_029_045,
   017_002_027_040_028_046_008,
   001_024_037_034_047_007_018,
   025_036_031_044_013_019_000,
   035_032_043_010_016_006_026,
   033_042_011_015_003_023_041,
   048_012_014_004_022_038_030],
  [014_027_010_032_002_040_043,
   022_007_034_003_039_044_019,
   012_029_000_041_045_018_023,
   030_005_036_042_020_024_011,
   004_037_047_015_021_013_031,
   038_046_016_026_008_028_006,
   048_017_025_009_033_001_035],
  [015_027_011_033_003_035_044,
   023_008_034_004_040_045_014,
   007_030_001_041_046_019_024,
   031_000_037_043_020_025_012,
   005_038_042_016_022_013_032,
   039_047_017_021_009_029_006,
   048_018_026_010_028_002_036],
  [016_027_012_028_004_036_045,
   024_009_034_005_035_046_015,
   008_031_002_041_047_014_025,
   032_001_038_044_020_026_007,
   000_039_043_017_023_013_033,
   040_042_018_022_010_030_006,
   048_019_021_011_029_003_037]]

/-- The complete graph on 49 points splits into 12 copies of the 7 by 7 torus. -/
theorem design_7_7 :
    Splits (⊤ : SimpleGraph (Fin 49)) (torus 7 7)
      (fun i : Fin 12 => (torus 7 7).map (lab 49 data_7_7 i)) :=
  torus_splits (by decide) data_7_7 (by decide +kernel)

/-- The same without the explicit copies. -/
theorem design_7_7_exists :
    ∃ F : Fin 12 → SimpleGraph (Fin 49), Splits ⊤ (torus 7 7) F :=
  ⟨_, design_7_7⟩

/-- Every pair `3 ≤ m ≤ n` with `m * n ≡ 1 (mod 4)` and `m * n ≤ 49` has an
`(m, n)`-torus design, with `(m * n - 1) / 4` tori. -/
theorem torus_designs_up_to_49 (m n : ℕ) (hm : 3 ≤ m) (hmn : m ≤ n) (h4 : m * n % 4 = 1)
    (h49 : m * n ≤ 49) :
    ∃ F : Fin ((m * n - 1) / 4) → SimpleGraph (Fin (m * n)), Splits ⊤ (torus m n) F := by
  have h1 : m ≤ 7 := by nlinarith
  have h2 : n ≤ 16 := by nlinarith
  interval_cases m <;> interval_cases n <;> first
    | omega
    | exact design_3_3_exists
    | exact design_3_7_exists
    | exact design_3_11_exists
    | exact design_3_15_exists
    | exact design_5_5_exists
    | exact design_5_9_exists
    | exact design_7_7_exists

end JE03

#print axioms JE03.design_3_7
#print axioms JE03.design_3_7_exists
#print axioms JE03.design_3_11
#print axioms JE03.design_3_11_exists
#print axioms JE03.design_3_15
#print axioms JE03.design_3_15_exists
#print axioms JE03.design_5_9
#print axioms JE03.design_5_9_exists
#print axioms JE03.design_3_3
#print axioms JE03.design_3_3_exists
#print axioms JE03.design_5_5
#print axioms JE03.design_5_5_exists
#print axioms JE03.design_7_7
#print axioms JE03.design_7_7_exists
#print axioms JE03.torus_designs_up_to_49
#print axioms JE03.splits_card
#print axioms JE03.torus_card_edges
#print axioms JE03.torus_count
#print axioms JE03.torus_design_necessary
