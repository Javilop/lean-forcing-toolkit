/-
Vendored, unchanged except for this header and the dropped `module`/`public` keywords, from
google-deepmind/formal-papers-2023 at commit b88130070ffb844bc77a5c0ce553e87c8954dea7,
file arxiv/2306.00847/Papers/arxiv_2306_00847/HausdorffCantelli.lean
(declaration `hausdorffMeasure_limsup_eq_zero_of_summable_diam` only).
Upstream licence: Apache-2.0 (see NOTICE in this package). Upstream attribution:
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2, https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper licensed under CC BY 4.0.
Reason for vendoring: the upstream package is pinned to Lean 4.36.0 with `warningAsError = true`,
while this package uses Lean 4.37.0-rc1 (the toolchain of DRMacIver/topology-by-example).
The namespace is kept, so the declaration has the same full name as upstream.
-/
import Mathlib.MeasureTheory.Measure.Hausdorff

namespace Papers.arxiv_2306_00847

open scoped ENNReal NNReal Topology
open Filter Function MeasureTheory Set

noncomputable section

/-- The Hausdorff–Cantelli lemma: if `{B_i}_{i ∈ ℕ}` is a sequence of bounded subsets of a metric
space with `∑ i, diam(B_i)^s < ∞` for `s ≥ 0`, then `μH[s] (limsup_{i → ∞} B_i) = 0`. -/
theorem hausdorffMeasure_limsup_eq_zero_of_summable_diam
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {B : ℕ → Set X} {s : ℝ} (hs : 0 ≤ s)
    (hbdd : ∀ i, Bornology.IsBounded (B i))
    (hsum : Summable (fun i ↦ (Metric.diam (B i)) ^ s)) :
    μH[s] (Filter.limsup B Filter.atTop) = 0 := by
  rcases hs.eq_or_lt with rfl | hspos
  · exfalso
    have hconst : (fun i ↦ (Metric.diam (B i)) ^ (0 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext i
      exact Real.rpow_zero _
    have hlim := hsum.tendsto_atTop_zero
    rw [hconst] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  · have hediam_eq : ∀ i : ℕ, Metric.ediam (B i) = ENNReal.ofReal (Metric.diam (B i)) := by
      intro i
      change Metric.ediam (B i) = ENNReal.ofReal (Metric.ediam (B i)).toReal
      exact (ENNReal.ofReal_toReal (hbdd i).ediam_ne_top).symm
    have hediam_rpow : ∀ i : ℕ,
        Metric.ediam (B i) ^ s = ENNReal.ofReal ((Metric.diam (B i)) ^ s) := by
      intro i
      rw [hediam_eq i, ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs]
    have hdiam_tendsto : Tendsto (fun i ↦ Metric.diam (B i)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun i ↦ ((Metric.diam (B i)) ^ s) ^ s⁻¹) atTop (𝓝 ((0 : ℝ) ^ s⁻¹)) :=
        (Real.continuous_rpow_const (inv_nonneg.2 hs)).tendsto 0 |>.comp hsum.tendsto_atTop_zero
      rw [Real.zero_rpow (inv_ne_zero hspos.ne')] at h1
      refine h1.congr fun i ↦ ?_
      exact Real.rpow_rpow_inv Metric.diam_nonneg hspos.ne'
    have hediam_tendsto : Tendsto (fun i ↦ Metric.ediam (B i)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun i ↦ ENNReal.ofReal (Metric.diam (B i))) atTop
          (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp hdiam_tendsto
      rw [ENNReal.ofReal_zero] at h1
      refine h1.congr fun i ↦ ?_
      exact (hediam_eq i).symm
    let r : ℕ → ℝ≥0∞ := fun N ↦ ⨆ i : {i : ℕ // N ≤ i}, Metric.ediam (B i.1)
    have hr_tendsto : Tendsto r atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      rcases ENNReal.lt_iff_exists_nnreal_btwn.1 hε with ⟨δ, hδ0, hδε⟩
      have hev := (tendsto_order.1 hediam_tendsto).2 (δ : ℝ≥0∞) hδ0
      rw [eventually_atTop] at hev
      rcases hev with ⟨N, hN⟩
      refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      refine (iSup_le fun i ↦ ?_).trans hδε.le
      exact (hN i.1 (hn.trans i.2)).le
    let t : ∀ N : ℕ, {i : ℕ // N ≤ i} → Set X := fun _ i ↦ B i.1
    have ht : ∀ᶠ N in atTop, ∀ i : {i : ℕ // N ≤ i}, Metric.ediam (t N i) ≤ r N :=
      Eventually.of_forall fun N i ↦ le_iSup (fun j : {i : ℕ // N ≤ i} ↦ Metric.ediam (B j.1)) i
    have hst : ∀ᶠ N in atTop, Filter.limsup B atTop ⊆ ⋃ i : {i : ℕ // N ≤ i}, t N i := by
      refine Eventually.of_forall fun N x hx ↦ ?_
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion] at hx
      rcases hx N with ⟨i, hiN, hxi⟩
      exact mem_iUnion.2 ⟨⟨i, hiN⟩, hxi⟩
    have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum
      s (Filter.limsup B atTop) r hr_tendsto t ht hst
    let g : ℕ → ℝ := fun i ↦ (Metric.diam (B i)) ^ s
    have htail_tendsto : Tendsto (fun N : ℕ ↦ ∑' i : ℕ, g (i + N)) atTop (𝓝 0) := by
      have hsub_eq : (fun N : ℕ ↦ ∑' i : ℕ, g (i + N)) =
          fun N : ℕ ↦ (∑' i : ℕ, g i) - ∑ j ∈ Finset.range N, g j := by
        ext N
        exact eq_sub_of_add_eq' (hsum.sum_add_tsum_nat_add N)
      rw [hsub_eq]
      have h1 : Tendsto (fun N : ℕ ↦ (∑' i : ℕ, g i) - ∑ j ∈ Finset.range N, g j) atTop
          (𝓝 ((∑' i : ℕ, g i) - ∑' i : ℕ, g i)) :=
        tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
      have h0 : (∑' i : ℕ, g i) - ∑' i : ℕ, g i = 0 := sub_self _
      rwa [h0] at h1
    have htsum_tendsto :
        Tendsto (fun N : ℕ ↦ ∑' i : {i : ℕ // N ≤ i}, Metric.ediam (t N i) ^ s) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (∑' i : ℕ, g (i + N))) atTop
          (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp htail_tendsto
      rw [ENNReal.ofReal_zero] at h1
      refine h1.congr fun N ↦ ?_
      let eN : ℕ ≃ {i : ℕ // N ≤ i} :=
        { toFun := fun i ↦ ⟨i + N, Nat.le_add_left N i⟩
          invFun := fun j ↦ j.1 - N
          left_inv := fun i ↦ Nat.add_sub_cancel i N
          right_inv := fun j ↦ Subtype.ext (Nat.sub_add_cancel j.2) }
      have htsum_eq : (∑' i : ℕ, g (i + N)) = ∑' j : {i : ℕ // N ≤ i}, g j.1 :=
        eN.tsum_eq (fun j : {i : ℕ // N ≤ i} ↦ g j.1)
      simp only [t, hediam_rpow]
      rw [htsum_eq]
      dsimp [g]
      exact ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg Metric.diam_nonneg s)
        (hsum.subtype _)
    rw [htsum_tendsto.liminf_eq] at hle
    exact nonpos_iff_eq_zero.1 hle

end

end Papers.arxiv_2306_00847
