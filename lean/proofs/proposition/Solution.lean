import Target

private theorem residue_coordinates (a b s : ℤ) (ha : 0 < a)
    (u v : ℤ) (hbez : a * u + b * v = 1) :
    ∃ j l : ℤ, 0 ≤ j ∧ j < a ∧ s = j * b + l * a := by
  let j := (v * s) % a
  let l := u * s + (v * s / a) * b
  refine ⟨j, l, Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha, ?_⟩
  have he := Int.emod_add_mul_ediv (v * s) a
  change j + a * (v * s / a) = v * s at he
  dsimp only [l]
  linear_combination (norm := ring) -s * hbez - b * he

private theorem residue_coordinates_unique (a b s : ℤ) (ha : 0 < a)
    (u v : ℤ) (hbez : a * u + b * v = 1)
    {j j' l l' : ℤ} (hj : 0 ≤ j) (hja : j < a) (hj' : 0 ≤ j') (hja' : j' < a)
    (he : s = j * b + l * a) (he' : s = j' * b + l' * a) : j = j' ∧ l = l' := by
  have hsub : j - j' = a * (u * (j - j') + v * (l' - l)) := by
    linear_combination (norm := ring) -(j - j') * hbez + v * (he' - he)
  have hm : j % a = j' % a := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [hsub]; simp)
  rw [Int.emod_eq_of_lt hj hja, Int.emod_eq_of_lt hj' hja'] at hm
  subst j'
  refine ⟨rfl, ?_⟩
  have hl : (l - l') * a = 0 := by linear_combination (norm := ring) he' - he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_right ha.ne')

private theorem fib_cassini_difference (t : ℕ) :
    (Nat.fib (t + 1) : ℤ)^2 - (Nat.fib (t + 1) : ℤ) * (Nat.fib t : ℤ) -
      (Nat.fib t : ℤ)^2 = 1 - 2 * (↑(t % 2) : ℤ) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hp : (↑((t + 1) % 2) : ℤ) = 1 - (↑(t % 2) : ℤ) := by omega
    rw [Nat.fib_add_two, hp]
    push_cast at ih ⊢
    linear_combination (norm := ring) -ih

private def blockStep (t : ℕ) : ℤ := Nat.fib (t + 1)
private def blockPrior (t : ℕ) : ℤ := Nat.fib t
private def blockBase (t : ℕ) : ℤ := blockStep t ^ 2 + (↑(t % 2) : ℤ)

private theorem blockStep_pos (t : ℕ) : 0 < blockStep t := by
  unfold blockStep
  exact_mod_cast Nat.fib_pos.2 (by omega : 0 < t + 1)

private theorem blockPrior_nonneg (t : ℕ) : 0 ≤ blockPrior t := by
  unfold blockPrior
  positivity

private theorem blockStep_succ (t : ℕ) : blockStep (t + 1) = blockStep t + blockPrior t := by
  change (Nat.fib (t + 2) : ℤ) = (Nat.fib (t + 1) : ℤ) + (Nat.fib t : ℤ)
  rw [Nat.fib_add_two]
  push_cast
  ring

private theorem blockPrior_succ (t : ℕ) : blockPrior (t + 1) = blockStep t := rfl

private theorem blockBase_succ (t : ℕ) : blockBase (t + 1) = blockBase t + blockStep t * blockStep (t + 1) := by
  have hp : (↑((t + 1) % 2) : ℤ) = 1 - (↑(t % 2) : ℤ) := by omega
  unfold blockBase
  rw [blockStep_succ, hp]
  unfold blockStep blockPrior
  linear_combination (norm := ring) -(fib_cassini_difference t)

private theorem blockBase_strictMono : StrictMono blockBase := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [blockBase_succ]
  have hp := mul_pos (blockStep_pos t) (blockStep_pos (t + 1))
  omega

private theorem blockBase_lower (t : ℕ) : (t : ℤ) + 1 ≤ blockBase t := by
  induction t with
  | zero => norm_num [blockBase, blockStep]
  | succ t ih =>
    have h : blockBase t < blockBase (t + 1) := blockBase_strictMono (Nat.lt_succ_self t)
    omega

private theorem block_coordinates (t : ℕ) (s : ℤ) :
    ∃ j l : ℤ, 0 ≤ j ∧ j < blockStep t ∧ s = j * blockPrior t + l * blockStep t := by
  have hh := Nat.gcd_eq_gcd_ab (Nat.fib (t + 1)) (Nat.fib t)
  have hcop : Nat.gcd (Nat.fib (t + 1)) (Nat.fib t) = 1 := (Nat.fib_coprime_fib_succ t).symm
  rw [hcop, Nat.cast_one] at hh
  exact residue_coordinates (blockStep t) (blockPrior t) s (blockStep_pos t) _ _ hh.symm

private def blockEntry (t : ℕ) (j l : ℤ) : ℤ :=
  blockBase t + j * blockPrior t + l * blockStep t

private theorem block_coordinates_unique (t : ℕ) (s : ℤ)
    {j j' l l' : ℤ} (hj : 0 ≤ j) (hja : j < blockStep t)
    (hj' : 0 ≤ j') (hja' : j' < blockStep t)
    (he : s = j * blockPrior t + l * blockStep t)
    (he' : s = j' * blockPrior t + l' * blockStep t) : j = j' ∧ l = l' := by
  have hh := Nat.gcd_eq_gcd_ab (Nat.fib (t + 1)) (Nat.fib t)
  have hcop : Nat.gcd (Nat.fib (t + 1)) (Nat.fib t) = 1 := (Nat.fib_coprime_fib_succ t).symm
  rw [hcop, Nat.cast_one] at hh
  exact residue_coordinates_unique (blockStep t) (blockPrior t) s
    (blockStep_pos t) _ _ hh.symm hj hja hj' hja' he he'

private theorem exists_band (m : ℤ) (hm : 0 < m) :
    ∃ t : ℕ, blockBase t ≤ m ∧ m < blockBase (t + 1) := by
  have h : ∃ t : ℕ, m < blockBase t := by
    refine ⟨m.toNat, ?_⟩
    have hl := blockBase_lower m.toNat
    rw [Int.toNat_of_nonneg hm.le] at hl
    omega
  have hn := Nat.find_spec h
  have hpos : 0 < Nat.find h := by
    by_contra! hz
    have he : Nat.find h = 0 := by omega
    rw [he] at hn
    norm_num [blockBase, blockStep] at hn
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine ⟨t, ?_, by simpa only [ht] using hn⟩
  exact le_of_not_gt (Nat.find_min h (by omega : t < Nat.find h))

private theorem blockEntry_bounds (t : ℕ) (j l : ℤ)
    (hj : 0 ≤ j) (hja : j < blockStep t) (hl : 0 ≤ l)
    (hlend : l < blockStep (t + 1) + j) :
    blockBase t ≤ blockEntry t j l ∧ blockEntry t j l < blockBase (t + 2) := by
  have ha := blockStep_pos t
  have hb := blockPrior_nonneg t
  have hc := blockStep_pos (t + 1)
  have hd := blockStep_pos (t + 2)
  have hsucc := blockStep_succ t
  have hsucc' : blockStep (t + 2) = blockStep (t + 1) + blockStep t := by
    rw [show t + 2 = (t + 1) + 1 by omega, blockStep_succ, blockPrior_succ]
  constructor
  · unfold blockEntry
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg hj hb)) (mul_nonneg hl ha.le)
  · rw [show t + 2 = (t + 1) + 1 by omega, blockBase_succ, blockBase_succ t]
    unfold blockEntry
    have h1 := mul_le_mul_of_nonneg_right hja.le hb
    have h2 := mul_lt_mul_of_pos_right hlend ha
    have h3 := mul_lt_mul_of_pos_right hja ha
    have hle : blockStep t ≤ blockStep (t + 2) := by omega
    have h4 := mul_le_mul_of_nonneg_left hle hc.le
    have hmul : blockStep t * blockStep (t + 1) =
        blockStep t * blockStep t + blockStep t * blockPrior t := by rw [hsucc, mul_add]
    nlinarith only [h1, h2, h3, h4, hmul]

private theorem previous_coordinates (u : ℕ) (j l : ℤ)
    (hja : j < blockStep u)
    (hlend : l < blockStep (u + 1) + j)
    (hm : blockBase (u + 1) ≤ blockEntry u j l) :
    0 ≤ l - j ∧ l - j < blockStep (u + 1) ∧
    blockEntry u j l - blockBase (u + 1) =
      (l - j) * blockPrior (u + 1) + (j - blockStep u) * blockStep (u + 1) := by
  have he : blockEntry u j l - blockBase (u + 1) =
      (l - j) * blockPrior (u + 1) + (j - blockStep u) * blockStep (u + 1) := by
    rw [blockBase_succ, blockPrior_succ, blockStep_succ]
    unfold blockEntry
    ring
  have hprod := mul_neg_of_neg_of_pos (sub_neg.mpr hja) (blockStep_pos (u + 1))
  have hfirst : 0 ≤ (l - j) * blockStep u := by
    rw [blockPrior_succ] at he
    linarith only [he, hm, hprod]
  exact ⟨nonneg_of_mul_nonneg_left hfirst (blockStep_pos u), by omega, he⟩

private theorem block_exists (m : ℤ) (hm : 0 < m) :
    ∃ t : ℕ, ∃ j l : ℤ, 0 ≤ j ∧ j < blockStep t ∧ 0 ≤ l ∧
      l < blockStep (t + 1) + j ∧ blockEntry t j l = m := by
  obtain ⟨t, hb, hc⟩ := exists_band m hm
  obtain ⟨j, l, hj, hja, he⟩ := block_coordinates t (m - blockBase t)
  by_cases hl : 0 ≤ l
  · have hjprod := mul_nonneg hj (blockPrior_nonneg t)
    have ha := blockStep_pos t
    have hlt : l < blockStep (t + 1) := by
      by_contra! hge
      have hprod := mul_le_mul_of_nonneg_right hge ha.le
      rw [blockBase_succ] at hc
      nlinarith only [hc, he, hprod, hjprod]
    exact ⟨t, j, l, hj, hja, hl, by omega, by unfold blockEntry; omega⟩
  · have hlb : -blockPrior t < l := by
      by_contra! hle
      have h1 := mul_le_mul_of_nonneg_right hle (blockStep_pos t).le
      rcases (blockPrior_nonneg t).eq_or_lt with hzero | hpos
      · have hprod := mul_neg_of_neg_of_pos (lt_of_not_ge hl) (blockStep_pos t)
        rw [← hzero, mul_zero, zero_add] at he
        linarith only [hb, he, hprod]
      · have h2 := mul_lt_mul_of_pos_right hja hpos
        nlinarith only [hb, he, h1, h2]
    cases t with
    | zero => norm_num [blockPrior] at hlb; omega
    | succ u =>
      change -blockStep u < l at hlb
      refine ⟨u, blockStep u + l, j + (blockStep u + l), by omega, by omega,
        by omega, ?_, ?_⟩
      · change j < blockStep (u + 1) at hja
        omega
      · change m - blockBase (u + 1) =
          j * blockPrior (u + 1) + l * blockStep (u + 1) at he
        rw [blockBase_succ, blockPrior_succ, blockStep_succ] at he
        unfold blockEntry
        linear_combination (norm := ring) -he

private theorem blocks_in_band (t u : ℕ) (m j l : ℤ)
    (hbase : blockBase t ≤ m) (hnext : m < blockBase (t + 1))
    (hj : 0 ≤ j) (hja : j < blockStep u) (hl : 0 ≤ l)
    (hlend : l < blockStep (u + 1) + j) (hentry : blockEntry u j l = m) :
    u = t ∨ u + 1 = t := by
  obtain ⟨hlo, hhi⟩ := blockEntry_bounds u j l hj hja hl hlend
  rw [hentry] at hlo hhi
  have hu : u < t + 1 := blockBase_strictMono.lt_iff_lt.mp (hlo.trans_lt hnext)
  have ht : t < u + 2 := blockBase_strictMono.lt_iff_lt.mp (hbase.trans_lt hhi)
  omega

private theorem block_unique (m : ℤ) (hm : 0 < m) {u v : ℕ} {j l j' l' : ℤ}
    (hj : 0 ≤ j) (hja : j < blockStep u) (hl : 0 ≤ l)
    (hlend : l < blockStep (u + 1) + j) (hentry : blockEntry u j l = m)
    (hj' : 0 ≤ j') (hja' : j' < blockStep v) (hl' : 0 ≤ l')
    (hlend' : l' < blockStep (v + 1) + j') (hentry' : blockEntry v j' l' = m) :
    u = v ∧ j = j' ∧ l = l' := by
  by_cases h : u = v
  · subst v
    refine ⟨rfl, block_coordinates_unique u (m - blockBase u) hj hja hj' hja' ?_ ?_⟩
    · unfold blockEntry at hentry; omega
    · unfold blockEntry at hentry'; omega
  · obtain ⟨t, hbase, hnext⟩ := exists_band m hm
    have hu := blocks_in_band t u m j l hbase hnext hj hja hl hlend hentry
    have hv := blocks_in_band t v m j' l' hbase hnext hj' hja' hl' hlend' hentry'
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · omega
    · subst t
      subst u
      obtain ⟨hr, hra, he⟩ := previous_coordinates v j' l' hja' hlend' (hentry' ▸ hbase)
      rw [hentry'] at he
      have hc : m - blockBase (v + 1) =
          j * blockPrior (v + 1) + l * blockStep (v + 1) := by
        unfold blockEntry at hentry
        omega
      have heq := block_coordinates_unique (v + 1) (m - blockBase (v + 1)) hj hja hr hra hc he
      omega
    · subst t
      subst v
      obtain ⟨hr, hra, he⟩ := previous_coordinates u j l hja hlend (hentry ▸ hbase)
      rw [hentry] at he
      have hc : m - blockBase (u + 1) =
          j' * blockPrior (u + 1) + l' * blockStep (u + 1) := by
        unfold blockEntry at hentry'
        omega
      have heq := block_coordinates_unique (u + 1) (m - blockBase (u + 1)) hj' hja' hr hra hc he
      omega
    · omega

private def triangleEntry (n k : ℕ) : ℤ :=
  let i := Nat.greatestFib n
  (Nat.fib (i - 1) : ℤ) ^ 2 + 1 - ((i - 1) % 2 : ℕ) +
    ((n : ℤ) - Nat.fib i) * Nat.fib (i - 2) +
    ((k : ℤ) - 1) * Nat.fib (i - 1)

private theorem triangleEntry_eq_block (n k t : ℕ) (h : Nat.greatestFib n = t + 2) :
    triangleEntry n k =
      blockEntry t ((n : ℤ) - blockStep (t + 1)) ((k : ℤ) - 1) := by
  have hp : (↑((t + 1) % 2) : ℤ) = 1 - (↑(t % 2) : ℤ) := by omega
  unfold triangleEntry blockEntry blockBase blockPrior blockStep
  simp only [h, show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega,
    show t + 1 + 1 = t + 2 by omega, hp]
  ring

private theorem greatestFib_eq_block (n t : ℕ) :
    Nat.greatestFib n = t + 2 ↔ blockStep (t + 1) ≤ (n : ℤ) ∧
      (n : ℤ) < blockStep (t + 1) + blockStep t := by
  have hf := blockStep_succ (t + 1)
  rw [blockPrior_succ] at hf
  rw [← hf]
  change Nat.greatestFib n = t + 2 ↔
    (Nat.fib (t + 2) : ℤ) ≤ n ∧ (n : ℤ) < Nat.fib (t + 3)
  exact_mod_cast (show Nat.greatestFib n = t + 2 ↔
      Nat.fib (t + 2) ≤ n ∧ n < Nat.fib (t + 3) by
    rw [← Nat.le_greatestFib, ← Nat.greatestFib_lt]
    omega)

private theorem triangle_block (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ t, let j := (n : ℤ) - blockStep (t + 1)
         let l := (k : ℤ) - 1
         0 ≤ j ∧ j < blockStep t ∧ 0 ≤ l ∧ l < blockStep (t + 1) + j ∧
           triangleEntry n k = blockEntry t j l := by
  have hi : 2 ≤ Nat.greatestFib n := Nat.le_greatestFib.mpr (by simp; omega)
  let t := Nat.greatestFib n - 2
  have h : Nat.greatestFib n = t + 2 := by dsimp [t]; omega
  obtain ⟨h1, h2⟩ := (greatestFib_eq_block n t).mp h
  refine ⟨t, ?_⟩
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega, triangleEntry_eq_block n k t h⟩

private theorem cell_from_block (t : ℕ) (j l : ℤ) (hj : 0 ≤ j) (hja : j < blockStep t)
    (hl : 0 ≤ l) (hla : l < blockStep (t + 1) + j) :
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n : ℤ) = blockStep (t + 1) + j ∧
      (k : ℤ) = l + 1 ∧ triangleEntry n k = blockEntry t j l := by
  have hrow := Int.toNat_of_nonneg (add_nonneg (blockStep_pos (t + 1)).le hj)
  have hcol := Int.toNat_of_nonneg (show 0 ≤ l + 1 by omega)
  let n := (blockStep (t + 1) + j).toNat
  let k := (l + 1).toNat
  change (n : ℤ) = _ at hrow
  change (k : ℤ) = _ at hcol
  have hi : Nat.greatestFib n = t + 2 :=
    (greatestFib_eq_block n t).mpr ⟨by omega, by omega⟩
  refine ⟨n, k, by omega, by omega, hrow, hcol, ?_⟩
  rw [triangleEntry_eq_block n k t hi, show (n : ℤ) - blockStep (t + 1) = j by omega,
    show (k : ℤ) - 1 = l by omega]

theorem wishpool_solution : wishpool_target_prop := by
  change (∀ n k : ℕ, 1 ≤ k → k ≤ n → 0 < triangleEntry n k) ∧
    ∀ m : ℤ, 0 < m →
      ∃! cell : {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1},
        triangleEntry cell.val.1 cell.val.2 = m
  constructor
  · intro n k hk hkn
    obtain ⟨t, hj, hja, hl, hla, he⟩ := triangle_block n k hk hkn
    have hb := (blockEntry_bounds t _ _ hj hja hl hla).1
    have hlo := blockBase_lower t
    omega
  · intro m hm
    obtain ⟨t, j, l, hj, hja, hl, hla, he⟩ := block_exists m hm
    obtain ⟨n, k, hk, hkn, hn, hc, hcell⟩ := cell_from_block t j l hj hja hl hla
    refine ⟨⟨(n, k), hk, hkn⟩, hcell.trans he, ?_⟩
    rintro ⟨⟨n', k'⟩, hk', hkn'⟩ hm'
    change triangleEntry n' k' = m at hm'
    obtain ⟨t', hj', hja', hl', hla', he'⟩ := triangle_block n' k' hk' hkn'
    obtain ⟨ht, hrows, hcols⟩ :=
      block_unique m hm hj' hja' hl' hla' (he'.symm.trans hm') hj hja hl hla he
    subst t'
    apply Subtype.ext
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
