module

public import C41b.TripleIntersection
public import Mathlib.Topology.Order.IntermediateValue


@[expose] public section

namespace C41b

open MeasureTheory

private lemma rot2_pi_div_four_HStrip {p : ℝ × ℝ} (hp : p ∈ HStrip) :
    rot2 (Real.pi / 4) p ∈ Band := by
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  simp only [Band, Set.mem_ofPred_eq, rot2, hcos, hsin]
  have hdiff : (p.1 * (Real.sqrt 2 / 2) + p.2 * (Real.sqrt 2 / 2)) -
      (p.1 * (Real.sqrt 2 / 2) - p.2 * (Real.sqrt 2 / 2)) = Real.sqrt 2 * p.2 := by ring
  rw [hdiff]
  exact ⟨mul_nonneg (Real.sqrt_nonneg 2) hp.1,
         by nlinarith [hp.2, Real.sqrt_nonneg 2]⟩

private lemma entry_union_mid_sub_L1 (M : ℝ) : EntryArm ∪ MidArm M ⊆ L1 (0, 0) := by
  rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, _⟩)
  · exact ⟨by linarith, h2, Or.inr (by linarith)⟩
  · exact ⟨by linarith, h3, Or.inl h1⟩

private lemma mid_union_exit_sub_L2 (M : ℝ) : MidArm M ∪ ExitArm M ⊆ L2 (0, M) := by
  rintro p (⟨h1, h2, _, h4⟩ | ⟨h1, h2, h3⟩)
  · exact ⟨h1, h4, Or.inl (by linarith)⟩
  · exact ⟨h1, h3, Or.inr h2⟩

private lemma volume_le_toReal_le {S : Set (ℝ × ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (h : volume S ≤ ENNReal.ofReal c) : area S ≤ c := by
  unfold area
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal hc] at h1

private lemma cos_ge_inv_sqrt2 {θ : ℝ} (hlo : -(Real.pi / 4) ≤ θ) (hhi : θ ≤ Real.pi / 4) :
    Real.sqrt 2 / 2 ≤ Real.cos θ := by
  by_cases h0 : 0 ≤ θ
  · rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hhi
  · rw [← Real.cos_neg θ, ← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)

private lemma sin_ge_inv_sqrt2 {θ : ℝ} (hlo : Real.pi / 4 ≤ θ) (hhi : θ ≤ 3 * Real.pi / 4) :
    Real.sqrt 2 / 2 ≤ Real.sin θ := by
  have h : Real.sin θ = Real.cos (θ - Real.pi / 2) := by
    rw [Real.cos_sub_pi_div_two]
  rw [h]
  exact cos_ge_inv_sqrt2 (by linarith) (by linarith)

theorem area_le_of_isAmbidextrousSofa {S : Set (ℝ × ℝ)} (hS : IsAmbidextrousSofa S) :
    area S ≤ 2 * Real.sqrt 2 - 1 := by
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := by linarith
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have htarget_nn : 0 ≤ 2 * Real.sqrt 2 - 1 := by linarith
  by_cases hne : S.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp [area, htarget_nn]
  rcases hS with ⟨M, hM1, hdiam, θ₀, v₀, hθ₀_cont, hv₀_cont, hZ₀, h0₀, h1₀⟩
  let S₀ : Set (ℝ × ℝ) := rigidMotion (θ₀ 0) (v₀ 0) '' S
  let θ : ℝ → ℝ := fun t => θ₀ t - θ₀ 0
  let v : ℝ → ℝ × ℝ := fun t => v₀ t - rot2 (θ t) (v₀ 0)
  have harea_eq : area S = area S₀ := by
    unfold area S₀; rw [volume_rigidMotion_image]
  rw [harea_eq]
  have hθ_cont : Continuous θ := hθ₀_cont.sub continuous_const
  have hv_cont : Continuous v := by
    refine hv₀_cont.sub ?_
    unfold rot2
    exact Continuous.prodMk
      ((continuous_const.mul (Real.continuous_cos.comp hθ_cont)).sub
       (continuous_const.mul (Real.continuous_sin.comp hθ_cont)))
      ((continuous_const.mul (Real.continuous_sin.comp hθ_cont)).add
       (continuous_const.mul (Real.continuous_cos.comp hθ_cont)))
  have hmotion_eq : ∀ t : ℝ, rigidMotion (θ t) (v t) '' S₀ = rigidMotion (θ₀ t) (v₀ t) '' S := by
    intro t
    ext q
    simp only [Set.mem_image, S₀]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      simp only [rigidMotion, v, rot2_add_vec, rot2_add, θ, sub_add_cancel]
      ext <;> simp
    · rintro ⟨p, hp, rfl⟩
      refine ⟨rigidMotion (θ₀ 0) (v₀ 0) p, ⟨p, hp, rfl⟩, ?_⟩
      simp only [rigidMotion, v, rot2_add_vec, rot2_add, θ, sub_add_cancel]
      ext <;> simp
  have hθ0 : θ 0 = 0 := sub_self _
  have hS₀_entry : S₀ ⊆ EntryArm := h0₀
  have hS₀_H : S₀ ⊆ HStrip := fun p hp => (hS₀_entry hp).2
  have hS₀_Z : ∀ t ∈ Set.Icc (0 : ℝ) 1, rigidMotion (θ t) (v t) '' S₀ ⊆ ZCorridor M := fun t ht => by
    rw [hmotion_eq t]; exact hZ₀ t ht
  have hS₀_exit : rigidMotion (θ 1) (v 1) '' S₀ ⊆ ExitArm M := by
    rw [hmotion_eq 1]; exact h1₀
  have hdiam₀ : ∀ p ∈ S₀, ∀ q ∈ S₀, sqDist p q < ((M - 1) / 2) ^ 2 := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [sqDist_rigidMotion]; exact hdiam p hp q hq
  by_contra hgt
  push Not at hgt
  have hgt_s2 : Real.sqrt 2 < area S₀ := by linarith
  have hθ_range : ∀ t ∈ Set.Icc (0 : ℝ) 1, -(Real.pi / 4) < θ t ∧ θ t < 3 * Real.pi / 4 := by
    intro t ht
    constructor
    · by_contra hle; push Not at hle
      have hmem : -(Real.pi / 4) ∈ Set.Icc (θ t) (θ 0) := ⟨hle, by rw [hθ0]; linarith [Real.pi_pos]⟩
      obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc' ht.1 hθ_cont.continuousOn hmem
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hsub : S₀ ⊆ HStrip ∩ rigidMotion (θ s) (v s) ⁻¹' ZCorridor M :=
        fun p hp => ⟨hS₀_H hp, hS₀_Z s hsI ⟨p, hp, rfl⟩⟩
      have hle_vol := le_trans (measure_mono hsub)
        (volume_HStrip_inter_preimage_ZCorridor_diag (by linarith : 0 ≤ M) (Or.inl hθs) (v s))
      have := volume_le_toReal_le hs2_pos.le hle_vol
      linarith
    · by_contra hge; push Not at hge
      have hmem : 3 * Real.pi / 4 ∈ Set.Icc (θ 0) (θ t) := ⟨by rw [hθ0]; linarith [Real.pi_pos], hge⟩
      obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc ht.1 hθ_cont.continuousOn hmem
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hsub : S₀ ⊆ HStrip ∩ rigidMotion (θ s) (v s) ⁻¹' ZCorridor M :=
        fun p hp => ⟨hS₀_H hp, hS₀_Z s hsI ⟨p, hp, rfl⟩⟩
      have hle_vol := le_trans (measure_mono hsub)
        (volume_HStrip_inter_preimage_ZCorridor_diag (by linarith : 0 ≤ M) (Or.inr hθs) (v s))
      have := volume_le_toReal_le hs2_pos.le hle_vol
      linarith
  obtain ⟨p_raw, hp_raw⟩ := hne
  let p₀ : ℝ × ℝ := rigidMotion (θ₀ 0) (v₀ 0) p_raw
  have hp₀ : p₀ ∈ S₀ := ⟨p_raw, hp_raw, rfl⟩
  let M₁ : ℝ := (M + 1) / 2
  let f : ℝ → ℝ := fun t => (rigidMotion (θ t) (v t) p₀).2
  have hf_cont : Continuous f := by
    unfold f rigidMotion rot2
    exact ((continuous_const.mul (Real.continuous_sin.comp hθ_cont)).add
           (continuous_const.mul (Real.continuous_cos.comp hθ_cont))).add (continuous_snd.comp hv_cont)
  have hf0 : f 0 ≤ 1 := by
    have hv0 : v 0 = (0, 0) := by
      dsimp only [v]; rw [hθ0, rot2_zero]; exact sub_self _
    have hp0' : rigidMotion (θ 0) (v 0) p₀ = p₀ := by
      simp only [rigidMotion, hθ0, rot2_zero, hv0]; ext <;> simp
    dsimp only [f]; rw [hp0']; exact (hS₀_entry hp₀).2.2
  have hf1 : M ≤ f 1 := (hS₀_exit ⟨p₀, hp₀, rfl⟩).2.1
  let K : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | f t = M₁ }
  have hK_ne : K.Nonempty := by
    have hmem : M₁ ∈ Set.Icc (f 0) (f 1) := ⟨by dsimp [M₁]; linarith, by dsimp [M₁]; linarith⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn hmem
    exact ⟨t, ht, hft⟩
  have hK_closed : IsClosed K := isClosed_Icc.inter (isClosed_eq hf_cont continuous_const)
  have hK_bddBelow : BddBelow K := ⟨0, fun _ h => h.1.1⟩
  have hK_bddAbove : BddAbove K := ⟨1, fun _ h => h.1.2⟩
  let t₁ : ℝ := sInf K
  let t₂ : ℝ := sSup K
  have ht₁_mem : t₁ ∈ K := hK_closed.csInf_mem hK_ne hK_bddBelow
  have ht₂_mem : t₂ ∈ K := hK_closed.csSup_mem hK_ne hK_bddAbove
  have hy_sep : ∀ t : ℝ, ∀ q ∈ S₀, |(rigidMotion (θ t) (v t) q).2 - f t| < (M - 1) / 2 := by
    intro t q hq
    have hsq := hdiam₀ q hq p₀ hp₀
    rw [← sqDist_rigidMotion (θ t) (v t)] at hsq
    unfold sqDist at hsq
    have hysq : ((rigidMotion (θ t) (v t) q).2 - f t) ^ 2 < ((M - 1) / 2) ^ 2 := by
      dsimp only [f]; nlinarith [sq_nonneg ((rigidMotion (θ t) (v t) q).1 - (rigidMotion (θ t) (v t) p₀).1)]
    have habs : |(rigidMotion (θ t) (v t) q).2 - f t| < |(M - 1) / 2| := sq_lt_sq.mp hysq
    rwa [abs_of_pos (by linarith : 0 < (M - 1) / 2)] at habs
  have hAtK_V : ∀ t ∈ K, rigidMotion (θ t) (v t) '' S₀ ⊆ VStrip := by
    intro t ht
    rintro _ ⟨q, hq, rfl⟩
    have hZ := hS₀_Z t ht.1 ⟨q, hq, rfl⟩
    have hsep := abs_lt.mp (hy_sep t q hq)
    rw [ht.2] at hsep
    have hy_gt1 : 1 < (rigidMotion (θ t) (v t) q).2 := by dsimp [M₁] at hsep; linarith
    have hy_ltM : (rigidMotion (θ t) (v t) q).2 < M := by dsimp [M₁] at hsep; linarith
    rcases hZ with (⟨_, _, h⟩ | ⟨hx0, hx1, _, _⟩) | ⟨_, h, _⟩
    · exfalso; linarith
    · exact ⟨hx0, hx1⟩
    · exfalso; linarith
  have hOn0t₁_L1 : ∀ t ∈ Set.Icc 0 t₁, rigidMotion (θ t) (v t) '' S₀ ⊆ L1 (0, 0) := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 ht₁_mem.1.2⟩
    have hft_le : f t ≤ M₁ := by
      by_contra hgtM; push Not at hgtM
      have hmem : M₁ ∈ Set.Icc (f 0) (f t) := ⟨by dsimp [M₁]; linarith, hgtM.le⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht.1 hf_cont.continuousOn hmem
      have hsK : s ∈ K := ⟨⟨hs.1, le_trans hs.2 htI.2⟩, hfs⟩
      have ht₁_le : t₁ ≤ s := csInf_le hK_bddBelow hsK
      have hst : s < t := lt_of_le_of_ne hs.2 (fun heq => by rw [heq] at hfs; linarith)
      linarith [ht.2]
    rintro _ ⟨q, hq, rfl⟩
    have hZ := hS₀_Z t htI ⟨q, hq, rfl⟩
    have hsep := abs_lt.mp (hy_sep t q hq)
    have hy_ltM : (rigidMotion (θ t) (v t) q).2 < M := by dsimp [M₁] at hft_le; linarith
    rcases hZ with hEM | ⟨_, h, _⟩
    · exact entry_union_mid_sub_L1 M hEM
    · exfalso; linarith
  have hOnt₂1_L2 : ∀ t ∈ Set.Icc t₂ 1, rigidMotion (θ t) (v t) '' S₀ ⊆ L2 (0, M) := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht₂_mem.1.1 ht.1, ht.2⟩
    have hft_ge : M₁ ≤ f t := by
      by_contra hltM; push Not at hltM
      have hmem : M₁ ∈ Set.Icc (f t) (f 1) := ⟨hltM.le, by dsimp [M₁]; linarith⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht.2 hf_cont.continuousOn hmem
      have hsK : s ∈ K := ⟨⟨le_trans htI.1 hs.1, hs.2⟩, hfs⟩
      have hs_le : s ≤ t₂ := le_csSup hK_bddAbove hsK
      have hts : t < s := lt_of_le_of_ne hs.1 (fun heq => by rw [← heq] at hfs; linarith)
      linarith [ht.1]
    rintro _ ⟨q, hq, rfl⟩
    have hZ := hS₀_Z t htI ⟨q, hq, rfl⟩
    have hsep := abs_lt.mp (hy_sep t q hq)
    have hy_gt1 : 1 < (rigidMotion (θ t) (v t) q).2 := by dsimp [M₁] at hft_ge; linarith
    rcases hZ with (⟨_, _, h⟩ | hMid) | hEx
    · exfalso; linarith
    · exact mid_union_exit_sub_L2 M (Or.inl hMid)
    · exact mid_union_exit_sub_L2 M (Or.inr hEx)
  have hθ_gt_atK : ∀ t ∈ K, Real.pi / 4 < θ t := by
    intro t ht
    by_contra hle; push Not at hle
    have hlo := (hθ_range t ht.1).1
    have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (θ t) := cos_ge_inv_sqrt2 hlo.le hle
    have hcos_pos : 0 < Real.cos (θ t) := by linarith
    have hinv_le : 1 / |Real.cos (θ t)| ≤ Real.sqrt 2 := by
      rw [abs_of_pos hcos_pos, div_le_iff₀ hcos_pos]
      nlinarith [hs2_sq]
    have hsub : S₀ ⊆ HStrip ∩ rigidMotion (θ t) (v t) ⁻¹' VStrip :=
      fun p hp => ⟨hS₀_H hp, hAtK_V t ht ⟨p, hp, rfl⟩⟩
    have hvol := le_trans (measure_mono hsub)
      (le_trans (volume_HStrip_inter_preimage_VStrip hcos_pos.ne' (v t))
        (ENNReal.ofReal_le_ofReal hinv_le))
    have := volume_le_toReal_le hs2_pos.le hvol
    linarith
  have hθ1_lt : θ 1 < Real.pi / 4 := by
    by_contra hge; push Not at hge
    have hhi := (hθ_range 1 ⟨by norm_num, le_rfl⟩).2
    have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin (θ 1) := sin_ge_inv_sqrt2 hge hhi.le
    have hsin_pos : 0 < Real.sin (θ 1) := by linarith
    have hinv_le : 1 / |Real.sin (θ 1)| ≤ Real.sqrt 2 := by
      rw [abs_of_pos hsin_pos, div_le_iff₀ hsin_pos]
      nlinarith [hs2_sq]
    have hsub : S₀ ⊆ HStrip ∩ rigidMotion (θ 1) (v 1) ⁻¹' { p | M ≤ p.2 ∧ p.2 ≤ M + 1 } :=
      fun p hp => ⟨hS₀_H hp, (hS₀_exit ⟨p, hp, rfl⟩).2⟩
    have hvol := le_trans (measure_mono hsub)
      (le_trans (volume_HStrip_inter_preimage_HShift hsin_pos.ne' (v 1))
        (ENNReal.ofReal_le_ofReal hinv_le))
    have := volume_le_toReal_le hs2_pos.le hvol
    linarith
  obtain ⟨s₁, hs₁, hθs₁⟩ := intermediate_value_Icc ht₁_mem.1.1 hθ_cont.continuousOn
    ⟨by rw [hθ0]; linarith [Real.pi_pos], (hθ_gt_atK t₁ ht₁_mem).le⟩
  obtain ⟨s₂, hs₂, hθs₂⟩ := intermediate_value_Icc' ht₂_mem.1.2 hθ_cont.continuousOn
    ⟨hθ1_lt.le, (hθ_gt_atK t₂ ht₂_mem).le⟩
  have htriple : rot2 (Real.pi / 4) '' S₀ ⊆ Band ∩ L1 (-(v s₁)) ∩ L2 ((0, M) - v s₂) := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨rot2_pi_div_four_HStrip (hS₀_H hp), ?_⟩, ?_⟩
    · have h1 := hOn0t₁_L1 s₁ hs₁ ⟨p, hp, rfl⟩
      rw [hθs₁] at h1
      rcases h1 with ⟨hx1, hy0, hor⟩
      simp only [rigidMotion, Prod.fst_add, Prod.snd_add] at hx1 hy0 hor
      refine ⟨by simp; linarith, by simp; linarith, ?_⟩
      rcases hor with hl | hr
      · exact Or.inl (by simp; linarith)
      · exact Or.inr (by simp; linarith)
    · have h2 := hOnt₂1_L2 s₂ hs₂ ⟨p, hp, rfl⟩
      rw [hθs₂] at h2
      rcases h2 with ⟨hx0, hy1, hor⟩
      simp only [rigidMotion, Prod.fst_add, Prod.snd_add] at hx0 hy1 hor
      refine ⟨by simp; linarith, by simp; linarith, ?_⟩
      rcases hor with hl | hr
      · exact Or.inl (by simp; linarith)
      · exact Or.inr (by simp; linarith)
  have hvol_final : volume S₀ ≤ ENNReal.ofReal (2 * Real.sqrt 2 - 1) := by
    rw [← volume_rot2_image (Real.pi / 4) S₀]
    exact le_trans (measure_mono htriple) (volume_triple_intersection_le _ _)
  have := volume_le_toReal_le htarget_nn hvol_final
  linarith

lemma unit_square_isAmbidextrousSofa :
    IsAmbidextrousSofa (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  refine ⟨10, by norm_num, ?_, fun _ => 0, fun t => (0, 10 * t),
    continuous_const, Continuous.prodMk continuous_const (continuous_const.mul continuous_id),
    ?_, ?_, ?_⟩
  · rintro ⟨x₁, y₁⟩ ⟨⟨hx10, hx11⟩, ⟨hy10, hy11⟩⟩ ⟨x₂, y₂⟩ ⟨⟨hx20, hx21⟩, ⟨hy20, hy21⟩⟩
    unfold sqDist; nlinarith
  · intro t ht
    rintro _ ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
    refine Or.inl (Or.inr ?_)
    simp only [rigidMotion, rot2_zero, MidArm, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
    exact ⟨by linarith, by linarith, by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · rintro _ ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
    simp only [rigidMotion, rot2_zero, EntryArm, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro _ ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
    simp only [rigidMotion, rot2_zero, ExitArm, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
    exact ⟨by linarith, by linarith, by linarith⟩

lemma area_unit_square : area (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
  unfold area
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, mul_one, ENNReal.toReal_one]

theorem c41b_main_bounds :
    (1 : ℝ) ≤ C_41b ∧
    C_41b ≤ 2 * Real.sqrt 2 - 1 ∧
    C_41b < (22195 : ℝ) / (10000 : ℝ) := by
  let A : Set ℝ := { a : ℝ | ∃ S : Set (ℝ × ℝ), IsAmbidextrousSofa S ∧ a = area S }
  have hne : A.Nonempty := ⟨1, Set.Icc 0 1 ×ˢ Set.Icc 0 1, unit_square_isAmbidextrousSofa, area_unit_square.symm⟩
  have hbdd : BddAbove A := by
    refine ⟨2 * Real.sqrt 2 - 1, ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    exact area_le_of_isAmbidextrousSofa hS
  have hge1 : (1 : ℝ) ≤ C_41b :=
    le_csSup hbdd ⟨Set.Icc 0 1 ×ˢ Set.Icc 0 1, unit_square_isAmbidextrousSofa, area_unit_square.symm⟩
  have hle : C_41b ≤ 2 * Real.sqrt 2 - 1 := by
    refine csSup_le hne ?_
    rintro _ ⟨S, hS, rfl⟩
    exact area_le_of_isAmbidextrousSofa hS
  have hlt : C_41b < (22195 : ℝ) / (10000 : ℝ) := by
    have hs2_lt : Real.sqrt 2 < (15 : ℝ) / (10 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  exact ⟨hge1, hle, hlt⟩

end C41b
