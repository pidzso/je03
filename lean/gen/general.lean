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
