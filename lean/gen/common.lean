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
