import Mathlib

/-! The complete graph on 64 points splits into 18 copies of the 8 by 8 grid. -/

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

/-- The 18 labellings of the 8 by 8 grid, row by row. -/
def grid8Data : List (List ℕ) := [
  [027_026_025_024_056_057_058_059,
   019_018_017_016_048_049_050_051,
   011_010_009_008_040_041_042_043,
   003_002_001_000_032_033_034_035,
   007_006_005_004_036_037_038_039,
   015_014_013_012_044_045_046_047,
   023_022_021_020_052_053_054_055,
   031_030_029_028_060_061_062_063],
  [000_005_002_007_039_034_037_032,
   040_045_042_047_015_010_013_008,
   016_021_018_023_055_050_053_048,
   056_061_058_063_031_026_029_024,
   060_057_062_059_027_030_025_028,
   020_017_022_019_051_054_049_052,
   044_041_046_043_011_014_009_012,
   004_001_006_003_035_038_033_036],
  [016_002_026_019_023_030_006_020,
   018_000_024_017_021_028_004_022,
   009_027_003_010_014_007_031_013,
   011_025_001_008_012_005_029_015,
   047_061_037_044_040_033_057_043,
   045_063_039_046_042_035_059_041,
   054_036_060_053_049_056_032_050,
   052_038_062_055_051_058_034_048],
  [008_037_029_043_047_025_033_012,
   014_035_027_045_041_031_039_010,
   049_028_036_018_022_032_024_053,
   055_026_034_020_016_038_030_051,
   019_062_006_048_052_002_058_023,
   021_056_000_054_050_004_060_017,
   042_007_063_009_013_059_003_046,
   044_001_057_015_011_061_005_040],
  [010_024_027_018_050_059_056_042,
   026_008_011_002_034_043_040_058,
   001_019_016_025_057_048_051_033,
   017_003_000_009_041_032_035_049,
   053_039_036_045_013_004_007_021,
   037_055_052_061_029_020_023_005,
   062_044_047_038_006_015_012_030,
   046_060_063_054_022_031_028_014],
  [009_036_035_021_053_003_004_041,
   057_020_019_037_005_051_052_025,
   006_043_044_026_058_012_011_038,
   054_027_028_042_010_060_059_022,
   018_063_056_014_046_024_031_050,
   034_015_008_062_030_040_047_002,
   029_048_055_001_033_023_016_061,
   045_000_007_049_017_039_032_013],
  [000_011_058_022_049_029_044_039,
   010_001_048_028_059_023_038_045,
   061_054_007_043_012_032_017_026,
   020_031_046_002_037_009_056_051,
   055_060_013_033_006_042_027_016,
   030_021_036_008_047_003_050_057,
   041_034_019_063_024_052_005_014,
   035_040_025_053_018_062_015_004],
  [001_028_010_023_048_045_059_038,
   031_002_020_009_046_051_037_056,
   011_022_000_029_058_039_049_044,
   021_008_030_003_036_057_047_050,
   054_043_061_032_007_026_012_017,
   040_053_035_062_025_004_018_015,
   060_033_055_042_013_016_006_027,
   034_063_041_052_019_014_024_005],
  [002_009_031_051_020_056_046_037,
   008_003_021_057_030_050_036_047,
   028_023_001_045_010_038_048_059,
   053_062_040_004_035_015_025_018,
   022_029_011_039_000_044_058_049,
   063_052_034_014_041_005_019_024,
   043_032_054_026_061_017_007_012,
   033_042_060_016_055_027_013_006],
  [003_057_008_050_021_047_030_036,
   062_004_053_015_040_018_035_025,
   009_051_002_056_031_037_020_046,
   052_014_063_005_034_024_041_019,
   023_045_028_038_001_059_010_048,
   042_016_033_027_060_006_055_013,
   029_039_022_044_011_049_000_058,
   032_026_043_017_054_012_061_007],
  [000_013_062_017_051_028_047_034,
   012_001_050_029_063_016_035_046,
   057_052_007_040_010_037_022_027,
   019_030_045_002_032_015_060_049,
   053_056_011_036_006_041_026_023,
   031_018_033_014_044_003_048_061,
   042_039_020_059_025_054_005_008,
   038_043_024_055_021_058_009_004],
  [001_029_012_016_050_046_063_035,
   030_002_019_015_045_049_032_060,
   013_017_000_028_062_034_051_047,
   018_014_031_003_033_061_044_048,
   052_040_057_037_007_027_010_022,
   043_055_038_058_024_004_021_009,
   056_036_053_041_011_023_006_026,
   039_059_042_054_020_008_025_005],
  [002_015_030_049_019_060_045_032,
   014_003_018_061_031_048_033_044,
   029_016_001_046_012_035_050_063,
   055_058_043_004_038_009_024_021,
   017_028_013_034_000_047_062_051,
   059_054_039_008_042_005_020_025,
   040_037_052_027_057_022_007_010,
   036_041_056_023_053_026_011_006],
  [003_061_014_048_018_044_031_033,
   058_004_055_009_043_021_038_024,
   015_049_002_060_030_032_019_045,
   054_008_059_005_039_025_042_020,
   016_046_029_035_001_063_012_050,
   041_023_036_026_056_006_053_011,
   028_034_017_047_013_051_000_062,
   037_027_040_022_052_010_057_007],
  [000_015_059_021_052_026_046_033,
   014_001_053_027_058_020_032_047,
   060_051_007_041_008_038_018_029,
   023_024_044_002_035_013_057_054,
   050_061_009_039_006_040_028_019,
   025_022_034_012_045_003_055_056,
   043_036_016_062_031_049_005_010,
   037_042_030_048_017_063_011_004],
  [001_027_014_020_053_047_058_032,
   024_002_023_013_044_054_035_057,
   015_021_000_026_059_033_052_046,
   022_012_025_003_034_056_045_055,
   051_041_060_038_007_029_008_018,
   042_048_037_063_030_004_017_011,
   061_039_050_040_009_019_006_028,
   036_062_043_049_016_010_031_005],
  [002_013_024_054_023_057_044_035,
   012_003_022_056_025_055_034_045,
   027_020_001_047_014_032_053_058,
   048_063_042_004_037_011_030_017,
   021_026_015_033_000_046_059_052,
   062_049_036_010_043_005_016_031,
   041_038_051_029_060_018_007_008,
   039_040_061_019_050_028_009_006],
  [003_056_012_055_022_045_025_034,
   063_004_048_011_042_017_037_030,
   013_054_002_057_024_035_023_044,
   049_010_062_005_036_031_043_016,
   020_047_027_032_001_058_014_053,
   040_019_039_028_061_006_050_009,
   026_033_021_046_015_052_000_059,
   038_029_041_018_051_008_060_007]]

/-- The complete graph on 64 points splits into 18 copies of the 8 by 8 grid. -/
theorem grid8_design :
    Splits (⊤ : SimpleGraph (Fin 64)) (grid 8 8)
      (fun i : Fin 18 => (grid 8 8).map (lab 64 grid8Data i)) :=
  grid_splits grid8Data (by decide +kernel)

/-- The same without the explicit copies. -/
theorem grid8_design_exists :
    ∃ F : Fin 18 → SimpleGraph (Fin 64), Splits ⊤ (grid 8 8) F :=
  ⟨_, grid8_design⟩

end JE03

#print axioms JE03.grid8_design
#print axioms JE03.grid8_design_exists
