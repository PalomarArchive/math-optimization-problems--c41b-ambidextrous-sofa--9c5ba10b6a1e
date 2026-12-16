module

public import C41b.MeasureTools


@[expose] public section

namespace C41b

open MeasureTheory

def L1 (a : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 ≤ a.1 + 1 ∧ a.2 ≤ p.2 ∧ (a.1 ≤ p.1 ∨ p.2 ≤ a.2 + 1) }

def L2 (b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { p | b.1 ≤ p.1 ∧ p.2 ≤ b.2 + 1 ∧ (p.1 ≤ b.1 + 1 ∨ b.2 ≤ p.2) }

private lemma measurableSet_Band : MeasurableSet Band :=
  (isClosed_le continuous_const (continuous_snd.sub continuous_fst)).measurableSet.inter
  (isClosed_le (continuous_snd.sub continuous_fst) continuous_const).measurableSet

private lemma volume_band_vert_strip {x₀ x₁ : ℝ} :
    volume (Band ∩ (Set.Icc x₀ x₁ ×ˢ Set.univ)) ≤ ENNReal.ofReal (Real.sqrt 2 * (x₁ - x₀)) := by
  have hmeas : MeasurableSet (Band ∩ (Set.Icc x₀ x₁ ×ˢ Set.univ)) :=
    measurableSet_Band.inter (measurableSet_Icc.prod MeasurableSet.univ)
  exact volume_le_of_vert_slices hmeas (Real.sqrt_nonneg 2)
    (fun p hp => hp.2.1)
    (fun x _ => ⟨x, fun y hy => by rcases hy.1 with ⟨h1, h2⟩; constructor <;> linarith⟩)

private lemma volume_band_horiz_strip {y₀ y₁ : ℝ} :
    volume (Band ∩ (Set.univ ×ˢ Set.Icc y₀ y₁)) ≤ ENNReal.ofReal (Real.sqrt 2 * (y₁ - y₀)) := by
  have hmeas : MeasurableSet (Band ∩ (Set.univ ×ˢ Set.Icc y₀ y₁)) :=
    measurableSet_Band.inter (MeasurableSet.univ.prod measurableSet_Icc)
  exact volume_le_of_horiz_slices hmeas (Real.sqrt_nonneg 2)
    (fun p hp => hp.2.2)
    (fun y _ => ⟨y - Real.sqrt 2, fun x hx => by rcases hx.1 with ⟨h1, h2⟩; constructor <;> linarith⟩)

lemma volume_band_rect_vert {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x₀ y₀ : ℝ) :
    volume (Band ∩ (Set.Icc x₀ (x₀ + w) ×ˢ Set.Icc y₀ (y₀ + 1))) ≤
      ENNReal.ofReal (w - (max 0 (1 + w - Real.sqrt 2)) ^ 2 / 4) := by
  have hshift :
      (· + (-x₀, -x₀)) '' (Band ∩ (Set.Icc x₀ (x₀ + w) ×ˢ Set.Icc y₀ (y₀ + 1))) =
      Band ∩ (Set.Icc 0 w ×ˢ Set.Icc (y₀ - x₀) (y₀ - x₀ + 1)) := by
    ext ⟨u, v⟩
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Band, Set.mem_ofPred_eq,
      Prod.exists, Prod.mk_add_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨⟨hb1, hb2⟩, ⟨ha1, ha2⟩, ⟨hc1, hc2⟩⟩, rfl, rfl⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hb1, hb2⟩, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      exact ⟨u + x₀, v + x₀,
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by ring, by ring⟩
  rw [← volume_add_right_image (-x₀, -x₀), hshift]
  set y : ℝ := y₀ - x₀
  let R : Set (ℝ × ℝ) := Set.Icc 0 w ×ˢ Set.Icc y (y + 1)
  have hR_vol : volume R = ENNReal.ofReal w := by
    dsimp only [R]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        sub_zero, show y + 1 - y = 1 by ring, ENNReal.ofReal_one, mul_one]
  by_cases hs : 1 + w - Real.sqrt 2 ≤ 0
  · rw [max_eq_left hs]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    rw [← hR_vol]
    exact measure_mono Set.inter_subset_right
  · push Not at hs
    rw [max_eq_right hs.le]
    set s : ℝ := 1 + w - Real.sqrt 2
    have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
      have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs_le_w : s ≤ w := by linarith
    have hs_lt1 : s < 1 := by linarith
    let T₁ : Set (ℝ × ℝ) := { p ∈ R | p.1 + Real.sqrt 2 < p.2 }
    let T₂ : Set (ℝ × ℝ) := { p ∈ R | p.2 < p.1 }
    have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    have hT₁_meas : MeasurableSet T₁ :=
      hR_meas.inter (isOpen_lt (continuous_fst.add continuous_const) continuous_snd).measurableSet
    have hT₂_meas : MeasurableSet T₂ :=
      hR_meas.inter (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hBR_meas : MeasurableSet (Band ∩ R) := measurableSet_Band.inter hR_meas
    have hdisj12 : Disjoint T₁ T₂ := by
      rw [Set.disjoint_left]; intro p h1 h2; linarith [h1.2, h2.2, Real.sqrt_nonneg 2]
    have hdisjB1 : Disjoint (Band ∩ R) T₁ := by
      rw [Set.disjoint_left]; intro p hB h1; linarith [hB.1.2, h1.2]
    have hdisjB2 : Disjoint (Band ∩ R) T₂ := by
      rw [Set.disjoint_left]; intro p hB h2; linarith [hB.1.1, h2.2]
    have hsum_le : volume (Band ∩ R) + (volume T₁ + volume T₂) ≤ ENNReal.ofReal w := by
      rw [← hR_vol, ← measure_union hdisj12 hT₂_meas,
          ← measure_union (hdisjB1.union_right hdisjB2) (hT₁_meas.union hT₂_meas)]
      refine measure_mono fun p hp => ?_
      rcases hp with h | (h | h)
      · exact h.2
      · exact h.1
      · exact h.1
    have hT₁_ge : ∀ a : ℝ, 0 ≤ a → a ≤ w → a ≤ 1 → a ≤ y + 1 - Real.sqrt 2 →
        ENNReal.ofReal (a ^ 2 / 2) ≤ volume T₁ := by
      intro a ha0 haw ha1 hap
      let ψ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, y + 1 - p.2)
      have hψ_vol : volume (ψ '' openTri a) = volume (openTri a) := by
        have heq : ψ '' openTri a = (· + (0, y + 1)) '' ((fun p : ℝ × ℝ => (p.1, -p.2)) '' openTri a) := by
          ext ⟨u, v⟩
          simp only [Set.mem_image, ψ, Prod.exists, Prod.mk.injEq, Prod.mk_add_mk]
          constructor
          · rintro ⟨u', v', huv, rfl, rfl⟩; exact ⟨u', -v', ⟨u', v', huv, rfl, rfl⟩, by ring, by ring⟩
          · rintro ⟨u', v', ⟨u'', v'', huv, rfl, rfl⟩, rfl, rfl⟩; exact ⟨u'', v'', huv, by ring, by ring⟩
        rw [heq, volume_add_right_image, volume_reflectY_image]
      have hψ_sub : ψ '' openTri a ⊆ T₁ := by
        rintro _ ⟨⟨u, v⟩, ⟨hu0, hv0, huv⟩, rfl⟩
        exact ⟨⟨⟨hu0, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by dsimp [ψ]; linarith⟩
      exact le_trans (volume_openTri_ge ha0) (by rw [← hψ_vol]; exact measure_mono hψ_sub)
    have hT₂_ge : ∀ b : ℝ, 0 ≤ b → b ≤ w → b ≤ 1 → b ≤ w - y →
        ENNReal.ofReal (b ^ 2 / 2) ≤ volume T₂ := by
      intro b hb0 hbw hb1 hbq
      let ψ : ℝ × ℝ → ℝ × ℝ := fun p => (w - p.1, y + p.2)
      have hψ_vol : volume (ψ '' openTri b) = volume (openTri b) := by
        have heq : ψ '' openTri b = (· + (w, y)) '' ((fun p : ℝ × ℝ => (-p.1, p.2)) '' openTri b) := by
          ext ⟨u, v⟩
          simp only [Set.mem_image, ψ, Prod.exists, Prod.mk.injEq, Prod.mk_add_mk]
          constructor
          · rintro ⟨u', v', huv, rfl, rfl⟩; exact ⟨-u', v', ⟨u', v', huv, rfl, rfl⟩, by ring, by ring⟩
          · rintro ⟨u', v', ⟨u'', v'', huv, rfl, rfl⟩, rfl, rfl⟩; exact ⟨u'', v'', huv, by ring, by ring⟩
        rw [heq, volume_add_right_image, volume_reflectX_image]
      have hψ_sub : ψ '' openTri b ⊆ T₂ := by
        rintro _ ⟨⟨u, v⟩, ⟨hu0, hv0, huv⟩, rfl⟩
        exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by dsimp [ψ]; linarith⟩
      exact le_trans (volume_openTri_ge hb0) (by rw [← hψ_vol]; exact measure_mono hψ_sub)
    set p : ℝ := y + 1 - Real.sqrt 2
    set q : ℝ := w - y
    have hpq : p + q = s := by dsimp only [p, q, s]; ring
    have hT_sum : ENNReal.ofReal (s ^ 2 / 4) ≤ volume T₁ + volume T₂ := by
      by_cases hp : p ≤ 0
      · have hqs : s ≤ q := by linarith
        have h1 : ENNReal.ofReal (s ^ 2 / 4) ≤ ENNReal.ofReal (s ^ 2 / 2) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
        exact le_trans h1 (le_trans (hT₂_ge s hs.le hs_le_w hs_lt1.le hqs) le_add_self)
      · push Not at hp
        by_cases hq : q ≤ 0
        · have hps : s ≤ p := by linarith
          have h1 : ENNReal.ofReal (s ^ 2 / 4) ≤ ENNReal.ofReal (s ^ 2 / 2) :=
            ENNReal.ofReal_le_ofReal (by nlinarith)
          exact le_trans h1 (le_trans (hT₁_ge s hs.le hs_le_w hs_lt1.le hps) le_self_add)
        · push Not at hq
          have h1 := hT₁_ge p hp.le (by linarith) (by linarith) le_rfl
          have h2 := hT₂_ge q hq.le (by linarith) (by linarith) le_rfl
          have halg : s ^ 2 / 4 ≤ p ^ 2 / 2 + q ^ 2 / 2 := by nlinarith [sq_nonneg (p - q)]
          calc ENNReal.ofReal (s ^ 2 / 4)
              ≤ ENNReal.ofReal (p ^ 2 / 2 + q ^ 2 / 2) := ENNReal.ofReal_le_ofReal halg
            _ = ENNReal.ofReal (p ^ 2 / 2) + ENNReal.ofReal (q ^ 2 / 2) :=
                ENNReal.ofReal_add (by positivity) (by positivity)
            _ ≤ volume T₁ + volume T₂ := add_le_add h1 h2
    have hw_sub : 0 ≤ w - s ^ 2 / 4 := by nlinarith
    have hsplit : ENNReal.ofReal w = ENNReal.ofReal (w - s ^ 2 / 4) + ENNReal.ofReal (s ^ 2 / 4) := by
      rw [← ENNReal.ofReal_add hw_sub (by positivity)]; ring_nf
    have hfin : volume (Band ∩ R) + ENNReal.ofReal (s ^ 2 / 4) ≤
        ENNReal.ofReal (w - s ^ 2 / 4) + ENNReal.ofReal (s ^ 2 / 4) := by
      rw [← hsplit]
      exact le_trans (add_le_add le_rfl hT_sum) hsum_le
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hfin

lemma volume_band_rect_horiz {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (x₀ y₀ : ℝ) :
    volume (Band ∩ (Set.Icc x₀ (x₀ + 1) ×ˢ Set.Icc y₀ (y₀ + h))) ≤
      ENNReal.ofReal (h - (max 0 (1 + h - Real.sqrt 2)) ^ 2 / 4) := by
  have himg :
      (fun p : ℝ × ℝ => (-p.2, -p.1)) '' (Band ∩ (Set.Icc x₀ (x₀ + 1) ×ˢ Set.Icc y₀ (y₀ + h))) =
      Band ∩ (Set.Icc (-(y₀ + h)) (-(y₀ + h) + h) ×ˢ Set.Icc (-(x₀ + 1)) (-(x₀ + 1) + 1)) := by
    ext ⟨u, v⟩
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Band, Set.mem_ofPred_eq,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨⟨hb1, hb2⟩, ⟨ha1, ha2⟩, ⟨hc1, hc2⟩⟩, rfl, rfl⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hb1, hb2⟩, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      exact ⟨-v, -u,
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by ring, by ring⟩
  rw [← volume_reflectNegSwap_image, himg]
  exact volume_band_rect_vert hh0 hh1 (-(y₀ + h)) (-(x₀ + 1))

private lemma slab_tradeoff_le {d : ℝ} (hd0 : 0 ≤ d) :
    2 * (d - (max 0 (1 + d - Real.sqrt 2)) ^ 2 / 4) + Real.sqrt 2 * (1 - d) ≤
      2 * Real.sqrt 2 - 1 := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases h : 1 + d - Real.sqrt 2 ≤ 0
  · rw [max_eq_left h]
    have h2 : (2 - Real.sqrt 2) * d ≤ (2 - Real.sqrt 2) * (Real.sqrt 2 - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by nlinarith [Real.sqrt_nonneg 2])
    nlinarith [Real.sqrt_nonneg 2]
  · push Not at h
    rw [max_eq_right h.le]
    nlinarith [sq_nonneg (1 - d)]

private lemma unit_square_band_le (x₀ y₀ : ℝ) :
    volume (Band ∩ (Set.Icc x₀ (x₀ + 1) ×ˢ Set.Icc y₀ (y₀ + 1))) ≤
      ENNReal.ofReal (Real.sqrt 2 - 1 / 2) := by
  have h := volume_band_rect_vert (w := 1) (by norm_num) le_rfl x₀ y₀
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hmax : max (0 : ℝ) (1 + 1 - Real.sqrt 2) = 2 - Real.sqrt 2 := by
    rw [show (1 : ℝ) + 1 - Real.sqrt 2 = 2 - Real.sqrt 2 by ring, max_eq_right (by linarith)]
  have heq : 1 - (max (0 : ℝ) (1 + 1 - Real.sqrt 2)) ^ 2 / 4 = Real.sqrt 2 - 1 / 2 := by
    rw [hmax]; nlinarith
  rwa [heq] at h

theorem volume_triple_intersection_le (a b : ℝ × ℝ) :
    volume (Band ∩ L1 a ∩ L2 b) ≤ ENNReal.ofReal (2 * Real.sqrt 2 - 1) := by
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_le : Real.sqrt 2 ≤ 2 * Real.sqrt 2 - 1 := by linarith
  by_cases hx : a.1 ≤ b.1
  · by_cases hne : b.1 ≤ a.1 + 1
    · have hsub : Band ∩ L1 a ∩ L2 b ⊆ Band ∩ (Set.Icc b.1 (a.1 + 1) ×ˢ Set.univ) :=
        fun p ⟨⟨hB, h1⟩, h2⟩ => ⟨hB, ⟨h2.1, h1.1⟩, trivial⟩
      calc volume (Band ∩ L1 a ∩ L2 b)
          ≤ volume (Band ∩ (Set.Icc b.1 (a.1 + 1) ×ˢ Set.univ)) := measure_mono hsub
        _ ≤ ENNReal.ofReal (Real.sqrt 2 * (a.1 + 1 - b.1)) := volume_band_vert_strip
        _ ≤ ENNReal.ofReal (2 * Real.sqrt 2 - 1) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [Real.sqrt_nonneg 2])
    · have hemp : Band ∩ L1 a ∩ L2 b = ∅ := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, h1⟩, h2⟩; linarith [h1.1, h2.1]
      rw [hemp, measure_empty]; exact zero_le
  push Not at hx
  by_cases hy : b.2 ≤ a.2
  · by_cases hne : a.2 ≤ b.2 + 1
    · have hsub : Band ∩ L1 a ∩ L2 b ⊆ Band ∩ (Set.univ ×ˢ Set.Icc a.2 (b.2 + 1)) :=
        fun p ⟨⟨hB, h1⟩, h2⟩ => ⟨hB, trivial, ⟨h1.2.1, h2.2.1⟩⟩
      calc volume (Band ∩ L1 a ∩ L2 b)
          ≤ volume (Band ∩ (Set.univ ×ˢ Set.Icc a.2 (b.2 + 1))) := measure_mono hsub
        _ ≤ ENNReal.ofReal (Real.sqrt 2 * (b.2 + 1 - a.2)) := volume_band_horiz_strip
        _ ≤ ENNReal.ofReal (2 * Real.sqrt 2 - 1) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [Real.sqrt_nonneg 2])
    · have hemp : Band ∩ L1 a ∩ L2 b = ∅ := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, h1⟩, h2⟩; linarith [h1.2.1, h2.2.1]
      rw [hemp, measure_empty]; exact zero_le
  push Not at hy
  set dx : ℝ := a.1 - b.1
  set dy : ℝ := b.2 - a.2
  let Q₁ : Set (ℝ × ℝ) := Set.Icc a.1 (a.1 + 1) ×ˢ Set.Icc b.2 (b.2 + 1)
  let Q₂ : Set (ℝ × ℝ) := Set.Icc b.1 (b.1 + 1) ×ˢ Set.Icc a.2 (a.2 + 1)
  by_cases hsq_case : (dx ≤ 1 ∧ dy ≤ 1) ∨ (1 < dx ∧ 1 < dy)
  · have hsub : Band ∩ L1 a ∩ L2 b ⊆ (Band ∩ Q₁) ∪ (Band ∩ Q₂) := by
      rintro p ⟨⟨hB, h1x, h1y, h1or⟩, h2x, h2y, h2or⟩
      rcases h1or with h1v | h1h
      · rcases h2or with h2v | h2h
        ·
          rcases hsq_case with ⟨_, hdy1⟩ | ⟨hdx1, _⟩
          · by_cases hp : b.2 ≤ p.2
            · exact Or.inl ⟨hB, ⟨h1v, h1x⟩, ⟨hp, h2y⟩⟩
            · exact Or.inr ⟨hB, ⟨h2x, h2v⟩, ⟨h1y, by linarith⟩⟩
          · exfalso; linarith
        · exact Or.inl ⟨hB, ⟨h1v, h1x⟩, ⟨h2h, h2y⟩⟩
      · rcases h2or with h2v | h2h
        · exact Or.inr ⟨hB, ⟨h2x, h2v⟩, ⟨h1y, h1h⟩⟩
        ·
          rcases hsq_case with ⟨hdx1, _⟩ | ⟨_, hdy1⟩
          · by_cases hp : a.1 ≤ p.1
            · exact Or.inl ⟨hB, ⟨hp, h1x⟩, ⟨h2h, h2y⟩⟩
            · exact Or.inr ⟨hB, ⟨h2x, by linarith⟩, ⟨h1y, h1h⟩⟩
          · exfalso; linarith
    calc volume (Band ∩ L1 a ∩ L2 b)
        ≤ volume ((Band ∩ Q₁) ∪ (Band ∩ Q₂)) := measure_mono hsub
      _ ≤ volume (Band ∩ Q₁) + volume (Band ∩ Q₂) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.sqrt 2 - 1 / 2) + ENNReal.ofReal (Real.sqrt 2 - 1 / 2) :=
          add_le_add (unit_square_band_le a.1 b.2) (unit_square_band_le b.1 a.2)
      _ = ENNReal.ofReal (2 * Real.sqrt 2 - 1) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  by_cases hv_case : dx ≤ 1
  · have hdy1 : 1 < dy := by
      by_contra h; exact hsq_case (Or.inl ⟨hv_case, not_lt.mp h⟩)
    let S_L : Set (ℝ × ℝ) := Set.Icc b.1 (b.1 + dx) ×ˢ Set.Icc a.2 (a.2 + 1)
    let S_M : Set (ℝ × ℝ) := Set.Icc a.1 (b.1 + 1) ×ˢ Set.univ
    let S_R : Set (ℝ × ℝ) := Set.Icc (b.1 + 1) (b.1 + 1 + dx) ×ˢ Set.Icc b.2 (b.2 + 1)
    have hsub : Band ∩ L1 a ∩ L2 b ⊆ (Band ∩ S_L) ∪ (Band ∩ S_M) ∪ (Band ∩ S_R) := by
      rintro p ⟨⟨hB, h1x, h1y, h1or⟩, h2x, h2y, h2or⟩
      by_cases hp1 : p.1 < a.1
      · have h1h : p.2 ≤ a.2 + 1 := h1or.resolve_left (not_le.mpr hp1)
        exact Or.inl (Or.inl ⟨hB, ⟨h2x, by linarith⟩, ⟨h1y, h1h⟩⟩)
      · by_cases hp2 : p.1 ≤ b.1 + 1
        · exact Or.inl (Or.inr ⟨hB, ⟨not_lt.mp hp1, hp2⟩, trivial⟩)
        · have h2h : b.2 ≤ p.2 := h2or.resolve_left hp2
          exact Or.inr ⟨hB, ⟨le_of_not_ge hp2, by linarith⟩, ⟨h2h, h2y⟩⟩
    have hdx0 : 0 ≤ dx := by linarith
    have hrem : 0 ≤ dx - (max 0 (1 + dx - Real.sqrt 2)) ^ 2 / 4 := by
      by_cases h : 1 + dx - Real.sqrt 2 ≤ 0
      · rw [max_eq_left h]; linarith
      · push Not at h; rw [max_eq_right h.le]; nlinarith [Real.sqrt_nonneg 2]
    calc volume (Band ∩ L1 a ∩ L2 b)
        ≤ volume ((Band ∩ S_L) ∪ (Band ∩ S_M) ∪ (Band ∩ S_R)) := measure_mono hsub
      _ ≤ volume ((Band ∩ S_L) ∪ (Band ∩ S_M)) + volume (Band ∩ S_R) := measure_union_le _ _
      _ ≤ (volume (Band ∩ S_L) + volume (Band ∩ S_M)) + volume (Band ∩ S_R) :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ (ENNReal.ofReal (dx - (max 0 (1 + dx - Real.sqrt 2)) ^ 2 / 4) +
           ENNReal.ofReal (Real.sqrt 2 * (b.1 + 1 - a.1))) +
          ENNReal.ofReal (dx - (max 0 (1 + dx - Real.sqrt 2)) ^ 2 / 4) :=
          add_le_add (add_le_add (volume_band_rect_vert hdx0 hv_case b.1 a.2)
            volume_band_vert_strip) (volume_band_rect_vert hdx0 hv_case (b.1 + 1) b.2)
      _ = ENNReal.ofReal (2 * (dx - (max 0 (1 + dx - Real.sqrt 2)) ^ 2 / 4) + Real.sqrt 2 * (1 - dx)) := by
          rw [show b.1 + 1 - a.1 = 1 - dx by dsimp only [dx]; ring,
              ← ENNReal.ofReal_add hrem (by positivity),
              ← ENNReal.ofReal_add (by positivity) hrem]
          congr 1; ring
      _ ≤ ENNReal.ofReal (2 * Real.sqrt 2 - 1) :=
          ENNReal.ofReal_le_ofReal (slab_tradeoff_le hdx0)
  · have hdx1 : 1 < dx := not_le.mp hv_case
    have hdy1 : dy ≤ 1 := by
      by_contra h; exact hsq_case (Or.inr ⟨hdx1, not_le.mp h⟩)
    let S_B : Set (ℝ × ℝ) := Set.Icc b.1 (b.1 + 1) ×ˢ Set.Icc a.2 (a.2 + dy)
    let S_M : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc b.2 (a.2 + 1)
    let S_T : Set (ℝ × ℝ) := Set.Icc a.1 (a.1 + 1) ×ˢ Set.Icc (a.2 + 1) (a.2 + 1 + dy)
    have hsub : Band ∩ L1 a ∩ L2 b ⊆ (Band ∩ S_B) ∪ (Band ∩ S_M) ∪ (Band ∩ S_T) := by
      rintro p ⟨⟨hB, h1x, h1y, h1or⟩, h2x, h2y, h2or⟩
      by_cases hp1 : p.2 < b.2
      · have h2v : p.1 ≤ b.1 + 1 := h2or.resolve_right (not_le.mpr hp1)
        exact Or.inl (Or.inl ⟨hB, ⟨h2x, h2v⟩, ⟨h1y, by linarith⟩⟩)
      · by_cases hp2 : p.2 ≤ a.2 + 1
        · exact Or.inl (Or.inr ⟨hB, trivial, ⟨not_lt.mp hp1, hp2⟩⟩)
        · have h1v : a.1 ≤ p.1 := h1or.resolve_right hp2
          exact Or.inr ⟨hB, ⟨h1v, h1x⟩, ⟨le_of_not_ge hp2, by linarith⟩⟩
    have hdy0 : 0 ≤ dy := by linarith
    have hrem : 0 ≤ dy - (max 0 (1 + dy - Real.sqrt 2)) ^ 2 / 4 := by
      by_cases h : 1 + dy - Real.sqrt 2 ≤ 0
      · rw [max_eq_left h]; linarith
      · push Not at h; rw [max_eq_right h.le]; nlinarith [Real.sqrt_nonneg 2]
    calc volume (Band ∩ L1 a ∩ L2 b)
        ≤ volume ((Band ∩ S_B) ∪ (Band ∩ S_M) ∪ (Band ∩ S_T)) := measure_mono hsub
      _ ≤ volume ((Band ∩ S_B) ∪ (Band ∩ S_M)) + volume (Band ∩ S_T) := measure_union_le _ _
      _ ≤ (volume (Band ∩ S_B) + volume (Band ∩ S_M)) + volume (Band ∩ S_T) :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ (ENNReal.ofReal (dy - (max 0 (1 + dy - Real.sqrt 2)) ^ 2 / 4) +
           ENNReal.ofReal (Real.sqrt 2 * (a.2 + 1 - b.2))) +
          ENNReal.ofReal (dy - (max 0 (1 + dy - Real.sqrt 2)) ^ 2 / 4) :=
          add_le_add (add_le_add (volume_band_rect_horiz hdy0 hdy1 b.1 a.2)
            volume_band_horiz_strip) (volume_band_rect_horiz hdy0 hdy1 a.1 (a.2 + 1))
      _ = ENNReal.ofReal (2 * (dy - (max 0 (1 + dy - Real.sqrt 2)) ^ 2 / 4) + Real.sqrt 2 * (1 - dy)) := by
          rw [show a.2 + 1 - b.2 = 1 - dy by dsimp only [dy]; ring,
              ← ENNReal.ofReal_add hrem (by positivity),
              ← ENNReal.ofReal_add (by positivity) hrem]
          congr 1; ring
      _ ≤ ENNReal.ofReal (2 * Real.sqrt 2 - 1) :=
          ENNReal.ofReal_le_ofReal (slab_tradeoff_le hdy0)

end C41b
