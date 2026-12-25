import Mathlib
import ForcingToolkitCTM.Vendor.HausdorffCantelli

/-!
# Dyadic codes and Hausdorff dimension

A *code* is a sequence of finite sets of closed dyadic cells, one set per level
`n`; it represents the limsup of the unions of its cells. A code has *exponent*
`b` when level `n ≥ 1` carries at most `2^{b n}` cells.

## Main results

* `ForcingToolkit.DyadicCode.code_of_dimH_lt_line`, `ForcingToolkit.DyadicCode.code_of_dimH_lt_plane`:
  every set `s ⊆ ℝ` (resp. `s ⊆ ℝ × ℝ`) with `dimH s < b` is contained in the
  limsup set of a dyadic code of exponent `b`.
* `ForcingToolkit.DyadicCode.code_of_measure_zero`: the general form, for any family of cells
  of diameter `≤ 2^{-n}` such that every set of small diameter meets at most
  `K` cells of the matching level, starting from `μH[b] s = 0`.
* `ForcingToolkit.DyadicCode.dimH_limsup_le`, `ForcingToolkit.DyadicCode.dimH_line_code_le`,
  `ForcingToolkit.DyadicCode.dimH_plane_code_le`: conversely, the limsup set of a code of
  (eventual) exponent `b` has dimension `≤ b`. This direction is derived from the
  Hausdorff–Cantelli lemma of `google-deepmind/formal-papers-2023`
  (`Papers.arxiv_2306_00847.hausdorffMeasure_limsup_eq_zero_of_summable_diam`),
  which is reused (vendored with attribution in `ForcingToolkitCTM.Vendor.HausdorffCantelli`),
  not re-proved.

Everything is stated with Mathlib's `dimH` and `hausdorffMeasure`; no axioms
beyond Lean's standard ones are used.
-/

open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped ENNReal NNReal Topology

namespace ForcingToolkit.DyadicCode

noncomputable section


/-! ## Cells and codes -/

/-- The closed dyadic interval `[j 2^{-n}, (j+1) 2^{-n}]`. -/
def cell1 (n : ℕ) (j : ℤ) : Set ℝ := Icc ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)

/-- The closed dyadic square of level `n`. -/
def cell2 (n : ℕ) (j : ℤ × ℤ) : Set (ℝ × ℝ) := cell1 n j.1 ×ˢ cell1 n j.2

/-- A code: a finite list of cells at each level. -/
abbrev Code (κ : Type) := ℕ → Finset κ

/-- The limsup represented by a code. -/
def limsupSet {X κ : Type*} (cell : ℕ → κ → Set X) (c : ℕ → Finset κ) : Set X :=
  {x | ∀ N, ∃ n ≥ N, ∃ j ∈ c n, x ∈ cell n j}

/-- Exponent `b`: at most `2^{bn}` cells at each level `n ≥ 1`. -/
def HasExponent {κ : Type*} (c : ℕ → Finset κ) (b : ℝ) : Prop :=
  ∀ n, 1 ≤ n → ((c n).card : ℝ) ≤ (2 : ℝ) ^ (b * n)

/-- Line codes and plane codes. -/
abbrev LineCode := Code ℤ
abbrev PlaneCode := Code (ℤ × ℤ)



/-! ## Elementary facts about cells -/

theorem two_pow_pos' (n : ℕ) : (0 : ℝ) < 2 ^ n := by positivity

theorem ediam_cell1 (n : ℕ) (j : ℤ) : ediam (cell1 n j) = (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [cell1, Real.ediam_Icc]
  have : ((j : ℝ) + 1) / 2 ^ n - (j : ℝ) / 2 ^ n = ((2 : ℝ) ^ n)⁻¹ := by ring
  rw [this, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.inv_pow]
  simp

theorem ediam_cell2 (n : ℕ) (j : ℤ × ℤ) : ediam (cell2 n j) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
  apply ediam_le
  rintro ⟨a1, a2⟩ ⟨ha1, ha2⟩ ⟨b1, b2⟩ ⟨hb1, hb2⟩
  rw [Prod.edist_eq]
  refine max_le ?_ ?_
  · rw [← ediam_cell1 n j.1]; exact edist_le_ediam_of_mem ha1 hb1
  · rw [← ediam_cell1 n j.2]; exact edist_le_ediam_of_mem ha2 hb2

/-- The three cells around a point. -/
def three (m : ℕ) (t : ℝ) : Finset ℤ := {⌊t * 2 ^ m⌋ - 1, ⌊t * 2 ^ m⌋, ⌊t * 2 ^ m⌋ + 1}

/-- A point within `2^{-m}` of `a` lies in one of three consecutive cells. -/
theorem mem_three_cells (m : ℕ) (a y : ℝ) (h : |y - a| ≤ (2⁻¹ : ℝ) ^ m) :
    ∃ j ∈ three m a, y ∈ cell1 m j := by
  set J := ⌊a * 2 ^ m⌋ with hJ
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have h1 : (J : ℝ) ≤ a * 2 ^ m := Int.floor_le _
  have h2 : a * 2 ^ m < J + 1 := Int.lt_floor_add_one _
  have hm : (2⁻¹ : ℝ) ^ m * 2 ^ m = 1 := by rw [inv_pow]; field_simp
  have hy := abs_le.mp h
  have hy1 : (y - a) * 2 ^ m ≤ 1 := by nlinarith
  have hy2 : -1 ≤ (y - a) * 2 ^ m := by nlinarith
  simp only [three, cell1, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left, mem_Icc]
  rw [div_le_iff₀ hp, le_div_iff₀ hp, div_le_iff₀ hp, le_div_iff₀ hp, div_le_iff₀ hp,
    le_div_iff₀ hp]
  push_cast
  by_cases c1 : y * 2 ^ m ≤ J
  · left; constructor <;> nlinarith
  · by_cases c2 : y * 2 ^ m ≤ J + 1
    · right; left; constructor <;> linarith
    · right; right; constructor <;> nlinarith

/-- Covering property on the line: a nonempty set of diameter at most `2^{-m}`
is covered by at most three cells of level `m`. -/
theorem cover1 (m : ℕ) (s : Set ℝ) (hs : s.Nonempty) (hd : ediam s ≤ (2⁻¹ : ℝ≥0∞) ^ m) :
    ∃ F : Finset ℤ, F.card ≤ 3 ∧ s ⊆ ⋃ j ∈ F, cell1 m j := by
  obtain ⟨a, ha⟩ := hs
  refine ⟨three m a, Finset.card_le_three, ?_⟩
  intro y hy
  have hed : edist y a ≤ (2⁻¹ : ℝ≥0∞) ^ m := (edist_le_ediam_of_mem hy ha).trans hd
  have : |y - a| ≤ (2⁻¹ : ℝ) ^ m := by
    rw [edist_dist, Real.dist_eq] at hed
    have h' : ENNReal.ofReal |y - a| ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]; simpa using hed
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'
  obtain ⟨j, hj, hyj⟩ := mem_three_cells m a y this
  exact mem_biUnion hj hyj

theorem cover2 (m : ℕ) (s : Set (ℝ × ℝ)) (hs : s.Nonempty)
    (hd : ediam s ≤ (2⁻¹ : ℝ≥0∞) ^ m) :
    ∃ F : Finset (ℤ × ℤ), F.card ≤ 9 ∧ s ⊆ ⋃ j ∈ F, cell2 m j := by
  obtain ⟨a, ha⟩ := hs
  refine ⟨three m a.1 ×ˢ three m a.2, ?_, ?_⟩
  · rw [Finset.card_product]
    have h1 : (three m a.1).card ≤ 3 := Finset.card_le_three
    have h2 : (three m a.2).card ≤ 3 := Finset.card_le_three
    have := Nat.mul_le_mul h1 h2
    omega
  · intro y hy
    have hed : edist y a ≤ (2⁻¹ : ℝ≥0∞) ^ m := (edist_le_ediam_of_mem hy ha).trans hd
    rw [Prod.edist_eq] at hed
    have conv : ∀ u v : ℝ, edist u v ≤ (2⁻¹ : ℝ≥0∞) ^ m → |u - v| ≤ (2⁻¹ : ℝ) ^ m := by
      intro u v h
      rw [edist_dist, Real.dist_eq] at h
      have h' : ENNReal.ofReal |u - v| ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
        simpa using h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'
    obtain ⟨j1, hj1, hy1⟩ := mem_three_cells m a.1 y.1 (conv _ _ (le_of_max_le_left hed))
    obtain ⟨j2, hj2, hy2⟩ := mem_three_cells m a.2 y.2 (conv _ _ (le_of_max_le_right hed))
    exact mem_biUnion (x := (j1, j2)) (Finset.mem_product.mpr ⟨hj1, hj2⟩)
      (show y ∈ cell2 m (j1, j2) from Set.mem_prod.mpr ⟨hy1, hy2⟩)

/-! ## A code of exponent `b` has dimension `≤ b`

This direction is a corollary of the Hausdorff–Cantelli lemma, which we import
from `google-deepmind/formal-papers-2023` (`arxiv/2306.00847`,
`Papers.arxiv_2306_00847.hausdorffMeasure_limsup_eq_zero_of_summable_diam`,
vendored in `ForcingToolkitCTM.Vendor.HausdorffCantelli`) instead of proving it again. The cells of a code are put in one sequence. -/

section Upper

variable {X κ : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

set_option warn.classDefReducibility false in
/-- An enumeration of the cells of a code (all levels together), used explicitly. -/
noncomputable def cellEnc (c : ℕ → Finset κ) : Encodable (Σ n, {j // j ∈ c n}) :=
  Encodable.ofCountable _

/-- The cells of a code as one sequence; unused indices carry `∅`. -/
noncomputable def enumCells (cell : ℕ → κ → Set X) (c : ℕ → Finset κ) (i : ℕ) : Set X :=
  match @Encodable.decode₂ _ (cellEnc c) i with
  | some σ => cell σ.1 σ.2
  | none => ∅

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem enumCells_encode (cell : ℕ → κ → Set X) (c : ℕ → Finset κ)
    (σ : Σ n, {j // j ∈ c n}) :
    enumCells cell c (@Encodable.encode _ (cellEnc c) σ) = cell σ.1 σ.2 := by
  simp only [enumCells, @Encodable.encodek₂ _ (cellEnc c)]

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem enumCells_of_not_mem_range (cell : ℕ → κ → Set X) (c : ℕ → Finset κ) (i : ℕ)
    (hi : i ∉ Set.range (@Encodable.encode _ (cellEnc c))) : enumCells cell c i = ∅ := by
  unfold enumCells
  cases h : @Encodable.decode₂ _ (cellEnc c) i with
  | none => rfl
  | some σ =>
    exact absurd ⟨σ, (@Encodable.mem_decode₂ _ (cellEnc c) i σ).mp h⟩ hi

/-- The level of the cell with index `i` (`0` at unused indices). -/
noncomputable def levelAt (c : ℕ → Finset κ) (i : ℕ) : ℕ :=
  ((@Encodable.decode₂ _ (cellEnc c) i).map Sigma.fst).getD 0

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The limsup set of a code lies in the limsup of the enumerated cells. -/
theorem limsupSet_subset_limsup (cell : ℕ → κ → Set X) (c : ℕ → Finset κ) :
    limsupSet cell c ⊆ Filter.limsup (enumCells cell c) atTop := by
  intro x hx
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  intro M
  let L := (Finset.range M).sup (levelAt c)
  obtain ⟨n, hn, j, hj, hxj⟩ := hx (L + 1)
  let σ : Σ n, {j // j ∈ c n} := ⟨n, ⟨j, hj⟩⟩
  refine ⟨@Encodable.encode _ (cellEnc c) σ, ?_, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hmem : @Encodable.encode _ (cellEnc c) σ ∈ Finset.range M := Finset.mem_range.mpr hlt
    have hle := Finset.le_sup (f := levelAt c) hmem
    have hlev : levelAt c (@Encodable.encode _ (cellEnc c) σ) = n := by
      simp [levelAt, @Encodable.encodek₂ _ (cellEnc c), σ]
    omega
  · rw [enumCells_encode]
    exact hxj

omit [MeasurableSpace X] [BorelSpace X] in
/-- Real diameter bound for a cell of level `n`. -/
theorem diam_le_of_ediam (s : Set X) (n : ℕ) (h : ediam s ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    Metric.diam s ≤ (2⁻¹ : ℝ) ^ n := by
  have hne : ((2⁻¹ : ℝ≥0∞) ^ n) ≠ ⊤ := by simp
  have := ENNReal.toReal_mono hne h
  simpa [Metric.diam] using this

omit [MeasurableSpace X] [BorelSpace X] in
/-- The `s`-cost of the enumerated cells of a code of exponent `b < s` is summable. -/
theorem summable_enumCells (cell : ℕ → κ → Set X)
    (hdiam : ∀ n j, ediam (cell n j) ≤ (2⁻¹ : ℝ≥0∞) ^ n)
    (c : ℕ → Finset κ) (b s : ℝ) (hbs : b < s) (hs : 0 < s)
    (hc : ∀ n, ((c n).card : ℝ) ≤ (2 : ℝ) ^ (b * n)) :
    Summable (fun i => Metric.diam (enumCells cell c i) ^ s) := by
  let enc := cellEnc c
  have hinj : Function.Injective (@Encodable.encode _ enc) := @Encodable.encode_injective _ enc
  rw [← hinj.summable_iff (fun i hi => by
    rw [enumCells_of_not_mem_range cell c i hi, Metric.diam_empty, Real.zero_rpow hs.ne'])]
  have hcomp : ((fun i => Metric.diam (enumCells cell c i) ^ s) ∘ @Encodable.encode _ enc) =
      fun σ : (Σ n, {j // j ∈ c n}) => Metric.diam (cell σ.1 σ.2) ^ s := by
    funext σ
    simp only [Function.comp, enumCells_encode]
  rw [hcomp]
  have hnn : 0 ≤ fun σ : (Σ n, {j // j ∈ c n}) => Metric.diam (cell σ.1 σ.2) ^ s :=
    fun σ => Real.rpow_nonneg Metric.diam_nonneg _
  rw [summable_sigma_of_nonneg hnn]
  refine ⟨fun n => Summable.of_finite, ?_⟩
  -- level `n` costs at most `r ^ n` with `r = 2^b * (2⁻¹)^s < 1`
  set r : ℝ := (2 : ℝ) ^ b * (2⁻¹ : ℝ) ^ s with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, Real.inv_rpow (by norm_num), ← div_eq_mul_inv,
      div_lt_one (Real.rpow_pos_of_pos (by norm_num) s)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hbs
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun y => hnn ⟨n, y⟩) (fun n => ?_)
    (summable_geometric_of_lt_one hr0 hr1)
  rw [tsum_fintype]
  calc ∑ y : {j // j ∈ c n}, Metric.diam (cell n y) ^ s
      ≤ ∑ _y : {j // j ∈ c n}, ((2⁻¹ : ℝ) ^ n) ^ s := by
        apply Finset.sum_le_sum
        intro y _
        exact Real.rpow_le_rpow Metric.diam_nonneg (diam_le_of_ediam _ n (hdiam n y)) hs.le
    _ = ((c n).card : ℝ) * ((2⁻¹ : ℝ) ^ n) ^ s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (b * n) * ((2⁻¹ : ℝ) ^ n) ^ s := by
        gcongr
        exact hc n
    _ = r ^ n := by
        rw [hr, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ b), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ s), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2⁻¹ : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm s]

/-- A code of eventual exponent `b` has dimension `≤ b`. -/
theorem dimH_limsup_le (cell : ℕ → κ → Set X)
    (hdiam : ∀ n j, ediam (cell n j) ≤ (2⁻¹ : ℝ≥0∞) ^ n)
    (c : ℕ → Finset κ) (b : ℝ) (hb : 0 ≤ b) (n₀ : ℕ)
    (hc : ∀ n, n₀ ≤ n → ((c n).card : ℝ) ≤ (2 : ℝ) ^ (b * n)) :
    dimH (limsupSet cell c) ≤ ENNReal.ofReal b := by
  -- the levels below n₀ do not matter
  let c' : ℕ → Finset κ := fun n => if n₀ ≤ n then c n else ∅
  have heq : limsupSet cell c = limsupSet cell c' := by
    ext x; simp only [limsupSet, Set.mem_ofPred_eq, c']
    constructor
    · intro h N
      obtain ⟨n, hn, j, hj, hx⟩ := h (max N n₀)
      exact ⟨n, le_of_max_le_left hn, j, by rw [ite_eq_left (le_of_max_le_right hn)]; exact hj, hx⟩
    · intro h N
      obtain ⟨n, hn, j, hj, hx⟩ := h N
      by_cases hh : n₀ ≤ n
      · rw [ite_eq_left hh] at hj; exact ⟨n, hn, j, hj, hx⟩
      · rw [ite_eq_right hh] at hj; simp at hj
  have hc' : ∀ n, ((c' n).card : ℝ) ≤ (2 : ℝ) ^ (b * n) := by
    intro n; simp only [c']
    split_ifs with h
    · exact hc n h
    · simp; positivity
  rw [heq]
  apply le_of_forall_gt
  intro e he
  -- pick b' with b < b' and ofReal b' < e
  obtain ⟨b', hbb', hb'e⟩ : ∃ b' : ℝ≥0, ENNReal.ofReal b < b' ∧ (b' : ℝ≥0∞) < e :=
    ENNReal.lt_iff_exists_nnreal_btwn.mp he
  have hb'pos : b < (b' : ℝ) := by
    have := hbb'
    rw [ENNReal.ofReal_lt_iff_lt_toReal hb (by simp)] at this
    simpa using this
  refine lt_of_le_of_lt ?_ hb'e
  apply dimH_le_of_hausdorffMeasure_ne_top
  apply ne_of_lt
  have hbdd : ∀ i, Bornology.IsBounded (enumCells cell c' i) := by
    intro i
    unfold enumCells
    split
    · next σ _ =>
      exact Metric.isBounded_iff_ediam_ne_top.mpr
        (ne_top_of_le_ne_top (by simp) (hdiam σ.1 σ.2))
    · exact Bornology.isBounded_empty
  have hnull := Papers.arxiv_2306_00847.hausdorffMeasure_limsup_eq_zero_of_summable_diam
    (B := enumCells cell c') (s := (b' : ℝ)) (le_of_lt (lt_of_le_of_lt hb hb'pos)) hbdd
    (summable_enumCells cell hdiam c' b b' hb'pos (lt_of_le_of_lt hb hb'pos) hc')
  rw [measure_mono_null (limsupSet_subset_limsup cell c') hnull]
  exact ENNReal.zero_lt_top

end Upper


/-! ## small dimension gives a code -/

section Lower

variable {X κ : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Choice of a level for a set of diameter `δ ≤ 2^{-(k+1)}`. -/
theorem level_choice (b : ℝ) (hb : 0 < b) (k : ℕ) (δ : ℝ≥0∞)
    (hδ : δ ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) (τ : ℝ≥0∞) (hτ : 0 < τ) :
    ∃ m, k + 1 ≤ m ∧ δ ≤ (2⁻¹ : ℝ≥0∞) ^ m ∧
      ((2⁻¹ : ℝ≥0∞) ^ m) ^ b ≤ 2 ^ b * δ ^ b + τ := by
  have hlt : (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  by_cases h0 : δ = 0
  · -- tiny cells
    have ht : Tendsto (fun m : ℕ => ((2⁻¹ : ℝ≥0∞) ^ m) ^ b) atTop (𝓝 0) := by
      have := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
      have hc : Tendsto (fun x : ℝ≥0∞ => x ^ b) (𝓝 0) (𝓝 0) := by
        have := ENNReal.continuous_rpow_const (y := b) |>.tendsto 0
        simpa [ENNReal.zero_rpow_of_pos hb] using this
      exact hc.comp this
    obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds hτ)).exists_forall_of_atTop
    refine ⟨max M (k + 1), le_max_right _ _, by simp [h0], ?_⟩
    exact (hM _ (le_max_left _ _)).le.trans le_add_self
  · -- the largest level with δ ≤ 2^{-m}
    have hex : ∃ m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m < δ := by
      have := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
      exact (this.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr h0))).exists
    classical
    let m₁ := Nat.find hex
    have hm₁ : (2⁻¹ : ℝ≥0∞) ^ m₁ < δ := Nat.find_spec hex
    have hk : k + 1 < m₁ := by
      by_contra hc
      push Not at hc
      have : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ (2⁻¹ : ℝ≥0∞) ^ m₁ :=
        pow_le_pow_of_le_one (by simp) hlt.le hc
      exact absurd (hm₁.trans_le hδ) (not_lt.mpr this)
    have hprev : δ ≤ (2⁻¹ : ℝ≥0∞) ^ (m₁ - 1) := by
      have := Nat.find_min hex (show m₁ - 1 < m₁ by omega)
      exact not_lt.mp this
    refine ⟨m₁ - 1, by omega, hprev, ?_⟩
    have h2 : (2⁻¹ : ℝ≥0∞) ^ (m₁ - 1) ≤ 2 * δ := by
      have : (2⁻¹ : ℝ≥0∞) ^ (m₁ - 1) = 2 * (2⁻¹ : ℝ≥0∞) ^ m₁ := by
        obtain ⟨p, hp⟩ : ∃ p, m₁ = p + 1 := ⟨m₁ - 1, by omega⟩
        rw [hp, Nat.add_sub_cancel, pow_succ]
        calc (2⁻¹ : ℝ≥0∞) ^ p = 2⁻¹ ^ p * (2⁻¹ * 2) := by
              rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
          _ = 2 * (2⁻¹ ^ p * 2⁻¹) := by ring
      rw [this]; gcongr
    calc ((2⁻¹ : ℝ≥0∞) ^ (m₁ - 1)) ^ b ≤ (2 * δ) ^ b := ENNReal.rpow_le_rpow h2 hb.le
      _ = 2 ^ b * δ ^ b := ENNReal.mul_rpow_of_nonneg _ _ hb.le
      _ ≤ 2 ^ b * δ ^ b + τ := le_self_add

/-- Real-to-extended conversion of the exponent bound. -/
theorem card_le_of_cost (b : ℝ) (m : ℕ) (n : ℕ)
    (h : (n : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ m) ^ b ≤ 1) : (n : ℝ) ≤ (2 : ℝ) ^ (b * m) := by
  have hw : ((2⁻¹ : ℝ≥0∞) ^ m) ^ b = ((2 : ℝ≥0∞) ^ (b * m))⁻¹ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.inv_rpow, mul_comm]
  rw [hw] at h
  have h2 : (n : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (b * m) := by
    have := ENNReal.le_inv_iff_mul_le.mpr h
    rwa [inv_inv] at this
  have e : (2 : ℝ≥0∞) ^ (b * m) = ENNReal.ofReal ((2 : ℝ) ^ (b * m)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num)]; simp
  rw [e, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  exact h2

/-- Abstract form: a `μH[b]`-null set lies in the limsup set of a code of exponent `b`. -/
theorem code_of_measure_zero (cell : ℕ → κ → Set X) (K : ℕ)
    (cover : ∀ m (s : Set X), s.Nonempty → ediam s ≤ (2⁻¹ : ℝ≥0∞) ^ m →
      ∃ F : Finset κ, F.card ≤ K ∧ s ⊆ ⋃ j ∈ F, cell m j)
    (s : Set X) (b : ℝ≥0) (hb : 0 < b) (h0 : μH[b] s = 0) :
    ∃ c : ℕ → Finset κ, (∀ n, ((c n).card : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * n)) ∧
      s ⊆ limsupSet cell c := by
  classical
  have hbr : (0 : ℝ) < b := hb
  -- the constant per covering set
  set A : ℝ≥0∞ := (K : ℝ≥0∞) * (2 ^ (b : ℝ) + 1) + 1 with hA
  have hA0 : A ≠ 0 := by simp [hA]
  have hAt : A ≠ ⊤ := by
    simp only [hA]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.rpow_ne_top_of_nonneg hbr.le (by simp), by simp⟩), by simp⟩
  let η : ℕ → ℝ≥0∞ := fun k => (2⁻¹ : ℝ≥0∞) ^ (k + 1) / A
  have hη : ∀ k, 0 < η k := fun k =>
    ENNReal.div_pos (pow_ne_zero _ (by simp)) hAt
  -- covers from the vanishing measure
  have hcov : ∀ k, ∃ t : ℕ → Set X, s ⊆ ⋃ n, t n ∧
      (∀ n, ediam (t n) ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) ∧
      ∑' n, ⨆ (_ : (t n).Nonempty), ediam (t n) ^ (b : ℝ) < η k := by
    intro k
    have h := h0
    rw [Measure.hausdorffMeasure_apply] at h
    have hr : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      apply ENNReal.pow_pos; simp
    have h1 := (iSup_eq_bot.mp (iSup_eq_bot.mp h ((2⁻¹ : ℝ≥0∞) ^ (k + 1)))) hr
    have h2 : ⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n)
        (_ : ∀ n, ediam (t n) ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1)),
        ∑' n, ⨆ (_ : (t n).Nonempty), ediam (t n) ^ (b : ℝ) < η k := by
      rw [show (⊥ : ℝ≥0∞) = 0 from rfl] at h1; rw [h1]; exact hη k
    obtain ⟨t, ht⟩ := iInf_lt_iff.mp h2
    obtain ⟨hs, ht⟩ := iInf_lt_iff.mp ht
    obtain ⟨hd, ht⟩ := iInf_lt_iff.mp ht
    exact ⟨t, hs, hd, ht⟩
  choose t hts htd htc using hcov
  -- levels and cells for each covering set
  have hlev : ∀ k n, ∃ m, k + 1 ≤ m ∧ ∃ F : Finset κ, F.card ≤ K ∧
      t k n ⊆ (⋃ j ∈ F, cell m j) ∧
      (F.card : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ) ≤
        K * (2 ^ (b : ℝ) * (⨆ (_ : (t k n).Nonempty), ediam (t k n) ^ (b : ℝ)) +
          η k * (2⁻¹ : ℝ≥0∞) ^ (n + 1)) := by
    intro k n
    by_cases hne : (t k n).Nonempty
    · have hτ : 0 < η k * (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
        ENNReal.mul_pos (hη k).ne' (pow_ne_zero _ (by simp))
      obtain ⟨m, hm, hδ, hcost⟩ := level_choice b hbr k (ediam (t k n)) (htd k n) _ hτ
      obtain ⟨F, hF, hsub⟩ := cover m (t k n) hne hδ
      refine ⟨m, hm, F, hF, hsub, ?_⟩
      rw [iSup_pos hne]
      calc (F.card : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ)
          ≤ K * ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ) := by gcongr
        _ ≤ _ := by gcongr
    · refine ⟨k + 1, le_rfl, ∅, by simp, ?_, by simp⟩
      rw [not_nonempty_iff_eq_empty.mp hne]; exact empty_subset _
  choose lev hlevk F hFK hFsub hFcost using hlev
  -- total cost
  have htotal : ∑' p : ℕ × ℕ, ((F p.1 p.2).card : ℝ≥0∞) *
      ((2⁻¹ : ℝ≥0∞) ^ lev p.1 p.2) ^ (b : ℝ) ≤ 1 := by
    rw [tsum_prod (f := fun k n => ((F k n).card : ℝ≥0∞) *
      ((2⁻¹ : ℝ≥0∞) ^ lev k n) ^ (b : ℝ))]
    calc ∑' k, ∑' n, ((F k n).card : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ lev k n) ^ (b : ℝ)
        ≤ ∑' k, ∑' n, (K * (2 ^ (b : ℝ) *
            (⨆ (_ : (t k n).Nonempty), ediam (t k n) ^ (b : ℝ)) +
          η k * (2⁻¹ : ℝ≥0∞) ^ (n + 1))) :=
          tsum_le_tsum fun k => tsum_le_tsum fun n => hFcost k n
      _ ≤ ∑' k, A * η k := by
          apply tsum_le_tsum; intro k; dsimp only
          rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left]
          have hg : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
            simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
            exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
          rw [hg, mul_one]
          calc (K : ℝ≥0∞) * ((2 ^ (b : ℝ) *
                ∑' n, ⨆ (_ : (t k n).Nonempty), ediam (t k n) ^ (b : ℝ)) + η k)
              ≤ K * (2 ^ (b : ℝ) * η k + η k) := by gcongr; exact (htc k).le
            _ = K * (2 ^ (b : ℝ) + 1) * η k := by ring
            _ ≤ A * η k := by rw [hA]; gcongr; exact le_self_add
      _ = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
          congr 1; ext k; exact ENNReal.mul_div_cancel hA0 hAt
      _ = 1 := by
          simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
          exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  -- the cells at a given level
  let Sm : ℕ → Set κ := fun m => {j | ∃ p : ℕ × ℕ, lev p.1 p.2 = m ∧ j ∈ F p.1 p.2}
  have hfin : ∀ m (G : Finset κ), (↑G ⊆ Sm m) →
      (G.card : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ) ≤ 1 := by
    intro m G hG
    set w : ℝ≥0∞ := ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ)
    let ind : (ℕ × ℕ) → κ → ℝ≥0∞ := fun p j =>
      if lev p.1 p.2 = m ∧ j ∈ F p.1 p.2 then w else 0
    calc (G.card : ℝ≥0∞) * w = ∑ j ∈ G, w := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ G, ∑' p, ind p j := by
          apply Finset.sum_le_sum; intro j hj
          obtain ⟨p, hp1, hp2⟩ := hG hj
          calc w = ind p j := by simp [ind, hp1, hp2]
            _ ≤ ∑' p, ind p j := le_tsum (f := fun p => ind p j) p
      _ = ∑' p, ∑ j ∈ G, ind p j := by
          rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      _ ≤ ∑' p : ℕ × ℕ, ((F p.1 p.2).card : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ lev p.1 p.2) ^ (b : ℝ) := by
          apply tsum_le_tsum; intro p; dsimp only
          by_cases hp : lev p.1 p.2 = m
          · calc ∑ j ∈ G, ind p j ≤ ∑ j ∈ F p.1 p.2, w := by
                  rw [← Finset.sum_filter_add_sum_filter_not G (fun j => j ∈ F p.1 p.2)]
                  have h2 : ∑ j ∈ G.filter (fun j => j ∉ F p.1 p.2), ind p j = 0 := by
                    apply Finset.sum_eq_zero; intro j hj
                    simp only [Finset.mem_filter] at hj; simp [ind, hj.2]
                  rw [h2, add_zero]
                  calc ∑ j ∈ G.filter (fun j => j ∈ F p.1 p.2), ind p j
                      = ∑ j ∈ G.filter (fun j => j ∈ F p.1 p.2), w := by
                        apply Finset.sum_congr rfl; intro j hj
                        simp only [Finset.mem_filter] at hj; simp [ind, hj.2, hp]
                    _ ≤ ∑ j ∈ F p.1 p.2, w := by
                        apply Finset.sum_le_sum_of_subset
                        intro j hj; exact (Finset.mem_filter.mp hj).2
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hp]
          · have : ∑ j ∈ G, ind p j = 0 := by
              apply Finset.sum_eq_zero; intro j _; simp [ind, hp]
            rw [this]; simp
      _ ≤ 1 := htotal
  have hwpos : ∀ m : ℕ, ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ) ≠ 0 := by
    intro m; apply (ENNReal.rpow_pos (ENNReal.pow_pos (by simp) m) (by simp)).ne'
  have hwtop : ∀ m : ℕ, ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ) ≠ ⊤ := by
    intro m; exact ENNReal.rpow_ne_top_of_nonneg hbr.le (by simp)
  have hSfin : ∀ m, (Sm m).Finite := by
    intro m
    by_contra hinf
    -- a finite subset of size exceeding the budget
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr (hwpos m))
    obtain ⟨G, hG, hGc⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have h1 := hfin m G hG
    rw [hGc] at h1
    have : (N : ℝ≥0∞) ≤ (((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ))⁻¹ :=
      (ENNReal.le_inv_iff_mul_le).mpr h1
    exact absurd hN (not_lt.mpr this)
  refine ⟨fun m => (hSfin m).toFinset, ?_, ?_⟩
  · intro m
    apply card_le_of_cost
    apply hfin m
    simp
  · intro x hx N
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hts N hx)
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hFsub N n hn)
    refine ⟨lev N n, by have := hlevk N n; omega, j, ?_, hxj⟩
    simp only [Set.Finite.mem_toFinset]
    exact ⟨(N, n), rfl, hj⟩

end Lower

/-- Small dimension gives a line code of exponent `b`. -/
theorem code_of_dimH_lt_line (s : Set ℝ) (b : ℝ) (hb : 0 < b) (h : dimH s < ENNReal.ofReal b) :
    ∃ c : LineCode, HasExponent c b ∧ s ⊆ limsupSet cell1 c := by
  let b' : ℝ≥0 := ⟨b, hb.le⟩
  have h' : dimH s < (b' : ℝ≥0∞) := by
    rwa [ENNReal.ofReal_eq_coe_nnreal hb.le] at h
  obtain ⟨c, hc, hs⟩ := code_of_measure_zero cell1 3 cover1 s b' hb
    (hausdorffMeasure_of_dimH_lt h')
  exact ⟨c, fun n _ => hc n, hs⟩

/-- Small dimension gives a plane code of exponent `b`. -/
theorem code_of_dimH_lt_plane (s : Set (ℝ × ℝ)) (b : ℝ) (hb : 0 < b)
    (h : dimH s < ENNReal.ofReal b) :
    ∃ c : PlaneCode, HasExponent c b ∧ s ⊆ limsupSet cell2 c := by
  let b' : ℝ≥0 := ⟨b, hb.le⟩
  have h' : dimH s < (b' : ℝ≥0∞) := by
    rwa [ENNReal.ofReal_eq_coe_nnreal hb.le] at h
  obtain ⟨c, hc, hs⟩ := code_of_measure_zero cell2 9 cover2 s b' hb
    (hausdorffMeasure_of_dimH_lt h')
  exact ⟨c, fun n _ => hc n, hs⟩

/-- A line code of exponent `b` has dimension `≤ b`. -/
theorem dimH_line_code_le (c : LineCode) (b : ℝ) (hb : 0 ≤ b) (hc : HasExponent c b) :
    dimH (limsupSet cell1 c) ≤ ENNReal.ofReal b :=
  dimH_limsup_le cell1 (fun n j => (ediam_cell1 n j).le) c b hb 1 hc

/-- A plane code of exponent `b` has dimension `≤ b`. -/
theorem dimH_plane_code_le (c : PlaneCode) (b : ℝ) (hb : 0 ≤ b) (hc : HasExponent c b) :
    dimH (limsupSet cell2 c) ≤ ENNReal.ofReal b :=
  dimH_limsup_le cell2 ediam_cell2 c b hb 1 hc


end

end ForcingToolkit.DyadicCode
