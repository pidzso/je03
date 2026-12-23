import Mathlib

/-! Complete graphs on 21, 33 and 45 points split into copies of rectangular tori. -/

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

end JE03

#print axioms JE03.design_3_7
#print axioms JE03.design_3_7_exists
#print axioms JE03.design_3_11
#print axioms JE03.design_3_11_exists
#print axioms JE03.design_3_15
#print axioms JE03.design_3_15_exists
#print axioms JE03.design_5_9
#print axioms JE03.design_5_9_exists
