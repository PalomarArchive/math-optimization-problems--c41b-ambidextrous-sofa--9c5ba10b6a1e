module

public import C41b.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic


@[expose] public section

namespace C41b

open MeasureTheory

def HStrip : Set (ℝ × ℝ) := { p | 0 ≤ p.2 ∧ p.2 ≤ 1 }

def VStrip : Set (ℝ × ℝ) := { p | 0 ≤ p.1 ∧ p.1 ≤ 1 }

def Band : Set (ℝ × ℝ) := { p | 0 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ Real.sqrt 2 }

lemma rot2_add (α β : ℝ) (p : ℝ × ℝ) : rot2 α (rot2 β p) = rot2 (α + β) p := by
  ext <;> simp only [rot2, Real.cos_add, Real.sin_add] <;> ring

lemma rot2_zero (p : ℝ × ℝ) : rot2 0 p = p := by
  ext <;> simp [rot2]

lemma rot2_add_vec (θ : ℝ) (p q : ℝ × ℝ) : rot2 θ (p + q) = rot2 θ p + rot2 θ q := by
  ext <;> simp only [rot2, Prod.fst_add, Prod.snd_add] <;> ring

lemma sqDist_rigidMotion (θ : ℝ) (v p q : ℝ × ℝ) :
    sqDist (rigidMotion θ v p) (rigidMotion θ v q) = sqDist p q := by
  unfold sqDist rigidMotion rot2
  simp only [Prod.fst_add, Prod.snd_add]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc (p.1 * Real.cos θ - p.2 * Real.sin θ + v.1 - (q.1 * Real.cos θ - q.2 * Real.sin θ + v.1)) ^ 2 +
       (p.1 * Real.sin θ + p.2 * Real.cos θ + v.2 - (q.1 * Real.sin θ + q.2 * Real.cos θ + v.2)) ^ 2
      = ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by rw [hsc, mul_one]

noncomputable def rot2Lin (θ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := rot2 θ
  map_add' p q := rot2_add_vec θ p q
  map_smul' r p := by
    ext <;> simp only [rot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

private instance instIsAddHaarMeasureProdReal :
    (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))

private def prodFin2Equiv : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' r p := by ext i; fin_cases i <;> rfl
  left_inv p := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

private noncomputable def stdBasis2 : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).map prodFin2Equiv.symm

private lemma stdBasis2_zero : stdBasis2 0 = (1, 0) := by
  simp only [stdBasis2, Module.Basis.map_apply, Pi.basisFun_apply]
  have h : prodFin2Equiv.symm (Pi.single 0 (1 : ℝ)) =
      ((Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0, (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 1) := rfl
  rw [h]; simp

private lemma stdBasis2_one : stdBasis2 1 = (0, 1) := by
  simp only [stdBasis2, Module.Basis.map_apply, Pi.basisFun_apply]
  have h : prodFin2Equiv.symm (Pi.single 1 (1 : ℝ)) =
      ((Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 0, (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 1) := rfl
  rw [h]; simp

private lemma stdBasis2_repr_zero (p : ℝ × ℝ) : stdBasis2.repr p 0 = p.1 := by
  change prodFin2Equiv p 0 = p.1; rfl

private lemma stdBasis2_repr_one (p : ℝ × ℝ) : stdBasis2.repr p 1 = p.2 := by
  change prodFin2Equiv p 1 = p.2; rfl

private lemma det_rot2Lin (θ : ℝ) : LinearMap.det (rot2Lin θ) = 1 := by
  rw [← LinearMap.det_toMatrix stdBasis2]
  rw [Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix stdBasis2 stdBasis2 (rot2Lin θ) 0 0 = Real.cos θ := by
    simp [LinearMap.toMatrix_apply, stdBasis2_zero, stdBasis2_repr_zero, rot2Lin, rot2]
  have h01 : LinearMap.toMatrix stdBasis2 stdBasis2 (rot2Lin θ) 0 1 = -Real.sin θ := by
    simp [LinearMap.toMatrix_apply, stdBasis2_one, stdBasis2_repr_zero, rot2Lin, rot2]
  have h10 : LinearMap.toMatrix stdBasis2 stdBasis2 (rot2Lin θ) 1 0 = Real.sin θ := by
    simp [LinearMap.toMatrix_apply, stdBasis2_zero, stdBasis2_repr_one, rot2Lin, rot2]
  have h11 : LinearMap.toMatrix stdBasis2 stdBasis2 (rot2Lin θ) 1 1 = Real.cos θ := by
    simp [LinearMap.toMatrix_apply, stdBasis2_one, stdBasis2_repr_one, rot2Lin, rot2]
  rw [h00, h01, h10, h11]
  have hsc := Real.cos_sq_add_sin_sq θ
  linarith [sq (Real.cos θ), sq (Real.sin θ)]

lemma volume_rot2_image (θ : ℝ) (s : Set (ℝ × ℝ)) : volume (rot2 θ '' s) = volume s := by
  have h := MeasureTheory.Measure.addHaar_image_linearMap (μ := (volume : Measure (ℝ × ℝ))) (rot2Lin θ) s
  rw [det_rot2Lin θ, abs_one, ENNReal.ofReal_one, one_mul] at h
  exact h

lemma volume_add_right_image (v : ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    volume ((· + v) '' s) = volume s := by
  have heq : (· + v) '' s = (· + (-v)) ⁻¹' s := by
    ext p
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨q, hq, rfl⟩; simpa using hq
    · intro hp; exact ⟨p + (-v), hp, by simp⟩
  rw [heq]
  exact MeasureTheory.measure_preimage_add_right volume (-v) s

lemma volume_rigidMotion_image (θ : ℝ) (v : ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    volume (rigidMotion θ v '' s) = volume s := by
  have heq : rigidMotion θ v '' s = (· + v) '' (rot2 θ '' s) :=
    Set.image_comp (· + v) (rot2 θ) s
  rw [heq, volume_add_right_image, volume_rot2_image]

def reflectNegSwapLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (-p.2, -p.1)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp

private lemma det_reflectNegSwapLin : LinearMap.det reflectNegSwapLin = -1 := by
  rw [← LinearMap.det_toMatrix stdBasis2, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix stdBasis2 stdBasis2 reflectNegSwapLin 0 0 = 0 := by
    simp [LinearMap.toMatrix_apply, stdBasis2_zero, stdBasis2_repr_zero, reflectNegSwapLin]
  have h01 : LinearMap.toMatrix stdBasis2 stdBasis2 reflectNegSwapLin 0 1 = -1 := by
    simp [LinearMap.toMatrix_apply, stdBasis2_one, stdBasis2_repr_zero, reflectNegSwapLin]
  have h10 : LinearMap.toMatrix stdBasis2 stdBasis2 reflectNegSwapLin 1 0 = -1 := by
    simp [LinearMap.toMatrix_apply, stdBasis2_zero, stdBasis2_repr_one, reflectNegSwapLin]
  have h11 : LinearMap.toMatrix stdBasis2 stdBasis2 reflectNegSwapLin 1 1 = 0 := by
    simp [LinearMap.toMatrix_apply, stdBasis2_one, stdBasis2_repr_one, reflectNegSwapLin]
  rw [h00, h01, h10, h11]; ring

lemma volume_reflectNegSwap_image (s : Set (ℝ × ℝ)) :
    volume ((fun p : ℝ × ℝ => (-p.2, -p.1)) '' s) = volume s := by
  have h := MeasureTheory.Measure.addHaar_image_linearMap (μ := (volume : Measure (ℝ × ℝ)))
    reflectNegSwapLin s
  rw [det_reflectNegSwapLin, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at h
  exact h

def neg2Lin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (-p.1, -p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp

lemma volume_neg2_image (s : Set (ℝ × ℝ)) :
    volume ((fun p : ℝ × ℝ => (-p.1, -p.2)) '' s) = volume s := by
  have h : (fun p : ℝ × ℝ => (-p.1, -p.2)) = rot2 Real.pi := by
    funext p; ext <;> simp [rot2, Real.cos_pi, Real.sin_pi]
  rw [h]; exact volume_rot2_image Real.pi s

def reflectYLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, -p.2)
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' r p := by ext <;> simp

private lemma det_reflectYLin : LinearMap.det reflectYLin = -1 := by
  rw [← LinearMap.det_toMatrix stdBasis2, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix stdBasis2 stdBasis2 reflectYLin 0 0 = 1 := by
    simp [LinearMap.toMatrix_apply, stdBasis2_zero, stdBasis2_repr_zero, reflectYLin]
  have h01 : LinearMap.toMatrix stdBasis2 stdBasis2 reflectYLin 0 1 = 0 := by
    simp [LinearMap.toMatrix_apply, stdBasis2_one, stdBasis2_repr_zero, reflectYLin]
  have h10 : LinearMap.toMatrix stdBasis2 stdBasis2 reflectYLin 1 0 = 0 := by
    simp [LinearMap.toMatrix_apply, stdBasis2_zero, stdBasis2_repr_one, reflectYLin]
  have h11 : LinearMap.toMatrix stdBasis2 stdBasis2 reflectYLin 1 1 = -1 := by
    simp [LinearMap.toMatrix_apply, stdBasis2_one, stdBasis2_repr_one, reflectYLin]
  rw [h00, h01, h10, h11]; ring

lemma volume_reflectY_image (s : Set (ℝ × ℝ)) :
    volume ((fun p : ℝ × ℝ => (p.1, -p.2)) '' s) = volume s := by
  have h := MeasureTheory.Measure.addHaar_image_linearMap (μ := (volume : Measure (ℝ × ℝ)))
    reflectYLin s
  rw [det_reflectYLin, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at h
  exact h

lemma volume_reflectX_image (s : Set (ℝ × ℝ)) :
    volume ((fun p : ℝ × ℝ => (-p.1, p.2)) '' s) = volume s := by
  have h : (fun p : ℝ × ℝ => (-p.1, p.2)) '' s =
      (fun p : ℝ × ℝ => (-p.1, -p.2)) '' ((fun p : ℝ × ℝ => (p.1, -p.2)) '' s) := by
    ext ⟨x, y⟩; simp
  rw [h, volume_neg2_image, volume_reflectY_image]

lemma volume_le_of_horiz_slices {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    {y₀ y₁ L : ℝ} (hL : 0 ≤ L)
    (hY : ∀ p ∈ A, y₀ ≤ p.2 ∧ p.2 ≤ y₁)
    (hX : ∀ y ∈ Set.Icc y₀ y₁, ∃ x₀ : ℝ, { x | (x, y) ∈ A } ⊆ Set.Icc x₀ (x₀ + L)) :
    volume A ≤ ENNReal.ofReal (L * (y₁ - y₀)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hA]
  calc ∫⁻ y, volume ((fun x => (x, y)) ⁻¹' A)
      ≤ ∫⁻ y, (Set.Icc y₀ y₁).indicator (fun _ => ENNReal.ofReal L) y := by
        refine lintegral_mono fun y => ?_
        by_cases hyI : y ∈ Set.Icc y₀ y₁
        · rw [Set.indicator_of_mem hyI]
          obtain ⟨x₀, hx₀⟩ := hX y hyI
          calc volume ((fun x => (x, y)) ⁻¹' A)
              ≤ volume (Set.Icc x₀ (x₀ + L)) := measure_mono hx₀
            _ = ENNReal.ofReal (x₀ + L - x₀) := Real.volume_Icc
            _ = ENNReal.ofReal L := by ring_nf
        · rw [Set.indicator_of_notMem hyI]
          have hempty : ((fun x => (x, y)) ⁻¹' A) = ∅ := by
            ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hx; exact hyI (hY (x, y) hx)
          rw [hempty, measure_empty]
    _ = ENNReal.ofReal L * volume (Set.Icc y₀ y₁) :=
        lintegral_indicator_const measurableSet_Icc _
    _ = ENNReal.ofReal L * ENNReal.ofReal (y₁ - y₀) := by rw [Real.volume_Icc]
    _ = ENNReal.ofReal (L * (y₁ - y₀)) := (ENNReal.ofReal_mul hL).symm

lemma volume_le_of_vert_slices {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    {x₀ x₁ L : ℝ} (hL : 0 ≤ L)
    (hX : ∀ p ∈ A, x₀ ≤ p.1 ∧ p.1 ≤ x₁)
    (hY : ∀ x ∈ Set.Icc x₀ x₁, ∃ y₀ : ℝ, { y | (x, y) ∈ A } ⊆ Set.Icc y₀ (y₀ + L)) :
    volume A ≤ ENNReal.ofReal (L * (x₁ - x₀)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hA]
  calc ∫⁻ x, volume (Prod.mk x ⁻¹' A)
      ≤ ∫⁻ x, (Set.Icc x₀ x₁).indicator (fun _ => ENNReal.ofReal L) x := by
        refine lintegral_mono fun x => ?_
        by_cases hxI : x ∈ Set.Icc x₀ x₁
        · rw [Set.indicator_of_mem hxI]
          obtain ⟨y₀, hy₀⟩ := hY x hxI
          calc volume (Prod.mk x ⁻¹' A)
              ≤ volume (Set.Icc y₀ (y₀ + L)) := measure_mono hy₀
            _ = ENNReal.ofReal (y₀ + L - y₀) := Real.volume_Icc
            _ = ENNReal.ofReal L := by ring_nf
        · rw [Set.indicator_of_notMem hxI]
          have hempty : (Prod.mk x ⁻¹' A) = ∅ := by
            ext y; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hy; exact hxI (hX (x, y) hy)
          rw [hempty, measure_empty]
    _ = ENNReal.ofReal L * volume (Set.Icc x₀ x₁) :=
        lintegral_indicator_const measurableSet_Icc _
    _ = ENNReal.ofReal L * ENNReal.ofReal (x₁ - x₀) := by rw [Real.volume_Icc]
    _ = ENNReal.ofReal (L * (x₁ - x₀)) := (ENNReal.ofReal_mul hL).symm

def openTri (a : ℝ) : Set (ℝ × ℝ) := { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < a }

lemma volume_openTri_ge {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (a ^ 2 / 2) ≤ volume (openTri a) := by
  let diag : Set (ℝ × ℝ) := { p | p.1 + p.2 = a }
  have hdiag_meas : MeasurableSet diag :=
    isClosed_eq (continuous_fst.add continuous_snd) continuous_const |>.measurableSet
  have hdiag_zero : volume diag = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hdiag_meas]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' diag) = 0 := by
      intro x
      have heq : Prod.mk x ⁻¹' diag = {a - x} := by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, diag, Set.mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [heq, Real.volume_singleton]
    simp [hslice]
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => (a - p.1, a - p.2)
  have hφ_vol : volume (φ '' openTri a) = volume (openTri a) := by
    have heq : φ '' openTri a = (· + (a, a)) '' ((fun p : ℝ × ℝ => (-p.1, -p.2)) '' openTri a) := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, φ, Prod.mk.injEq, Prod.exists, Prod.mk_add_mk]
      constructor
      · rintro ⟨u, v, huv, rfl, rfl⟩
        exact ⟨-u, -v, ⟨u, v, huv, rfl, rfl⟩, by ring, by ring⟩
      · rintro ⟨u, v, ⟨u', v', huv, rfl, rfl⟩, rfl, rfl⟩
        exact ⟨u', v', huv, by ring, by ring⟩
    rw [heq, volume_add_right_image, volume_neg2_image]
  have hsub : (Set.Icc (0 : ℝ) a ×ˢ Set.Icc (0 : ℝ) a) ⊆
      openTri a ∪ diag ∪ (φ '' openTri a) := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hxa⟩, ⟨hy0, hya⟩⟩
    rcases lt_trichotomy (x + y) a with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hx0, hy0, hlt⟩)
    · exact Or.inl (Or.inr heq)
    · refine Or.inr ⟨(a - x, a - y), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
      ext <;> simp [φ]
  have hsq : volume (Set.Icc (0 : ℝ) a ×ˢ Set.Icc (0 : ℝ) a) = ENNReal.ofReal (a ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
        ← ENNReal.ofReal_mul ha, sq]
  have hle : ENNReal.ofReal (a ^ 2) ≤ volume (openTri a) + volume (openTri a) := by
    calc ENNReal.ofReal (a ^ 2)
        = volume (Set.Icc (0 : ℝ) a ×ˢ Set.Icc (0 : ℝ) a) := hsq.symm
      _ ≤ volume (openTri a ∪ diag ∪ (φ '' openTri a)) := measure_mono hsub
      _ ≤ volume (openTri a ∪ diag) + volume (φ '' openTri a) := measure_union_le _ _
      _ ≤ (volume (openTri a) + volume diag) + volume (φ '' openTri a) :=
          add_le_add (measure_union_le _ _) le_rfl
      _ = volume (openTri a) + volume (openTri a) := by rw [hdiag_zero, add_zero, hφ_vol]
  have h2 : ENNReal.ofReal (a ^ 2) = ENNReal.ofReal (a ^ 2 / 2) + ENNReal.ofReal (a ^ 2 / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  rw [h2] at hle
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hle (ENNReal.add_lt_add hlt hlt)

lemma volume_HStrip_inter_preimage_VStrip {θ : ℝ} (hcos : Real.cos θ ≠ 0) (v : ℝ × ℝ) :
    volume (HStrip ∩ rigidMotion θ v ⁻¹' VStrip) ≤ ENNReal.ofReal (1 / |Real.cos θ|) := by
  have hmeas : MeasurableSet (HStrip ∩ rigidMotion θ v ⁻¹' VStrip) := by
    have hH : MeasurableSet HStrip :=
      (isClosed_le continuous_const continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd continuous_const).measurableSet
    have hV : MeasurableSet VStrip :=
      (isClosed_le continuous_const continuous_fst).measurableSet.inter
      (isClosed_le continuous_fst continuous_const).measurableSet
    have hcont : Continuous (rigidMotion θ v) := by
      unfold rigidMotion rot2
      exact (Continuous.prodMk
        ((continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const))
        ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))).add continuous_const
    exact hH.inter (hV.preimage hcont.measurable)
  have hpos : 0 < |Real.cos θ| := abs_pos.mpr hcos
  have hL : 0 ≤ 1 / |Real.cos θ| := by positivity
  have hbound := volume_le_of_horiz_slices hmeas (y₀ := 0) (y₁ := 1) (L := 1 / |Real.cos θ|)
    hL (fun p hp => hp.1) (by
      intro y _
      by_cases hc : 0 < Real.cos θ
      · refine ⟨(y * Real.sin θ - v.1) / Real.cos θ, fun x hx => ?_⟩
        rcases hx with ⟨_, h0, h1⟩
        simp only [rigidMotion, rot2, Prod.fst_add] at h0 h1
        rw [abs_of_pos hc]
        constructor
        · rw [div_le_iff₀ hc]; linarith
        · rw [show (y * Real.sin θ - v.1) / Real.cos θ + 1 / Real.cos θ =
              (y * Real.sin θ - v.1 + 1) / Real.cos θ by ring, le_div_iff₀ hc]; linarith
      · have hcneg : Real.cos θ < 0 := lt_of_le_of_ne (not_lt.mp hc) hcos
        have hnc : 0 < -Real.cos θ := by linarith
        refine ⟨(1 - v.1 + y * Real.sin θ) / Real.cos θ, fun x hx => ?_⟩
        rcases hx with ⟨_, h0, h1⟩
        simp only [rigidMotion, rot2, Prod.fst_add] at h0 h1
        rw [abs_of_neg hcneg]
        constructor
        · rw [show (1 - v.1 + y * Real.sin θ) / Real.cos θ =
              (v.1 - y * Real.sin θ - 1) / (-Real.cos θ) by field_simp [hcos]; ring,
              div_le_iff₀ hnc]; linarith
        · rw [show (1 - v.1 + y * Real.sin θ) / Real.cos θ + 1 / -Real.cos θ =
              (v.1 - y * Real.sin θ) / (-Real.cos θ) by field_simp [hcos, hnc.ne']; ring,
              le_div_iff₀ hnc]; linarith)
  simpa using hbound

lemma volume_HStrip_inter_preimage_HShift {θ M : ℝ} (hsin : Real.sin θ ≠ 0) (v : ℝ × ℝ) :
    volume (HStrip ∩ rigidMotion θ v ⁻¹' { p | M ≤ p.2 ∧ p.2 ≤ M + 1 }) ≤
      ENNReal.ofReal (1 / |Real.sin θ|) := by
  have hmeas : MeasurableSet (HStrip ∩ rigidMotion θ v ⁻¹' { p | M ≤ p.2 ∧ p.2 ≤ M + 1 }) := by
    have hH : MeasurableSet HStrip :=
      (isClosed_le continuous_const continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd continuous_const).measurableSet
    have hM : MeasurableSet { p : ℝ × ℝ | M ≤ p.2 ∧ p.2 ≤ M + 1 } :=
      (isClosed_le continuous_const continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd continuous_const).measurableSet
    have hcont : Continuous (rigidMotion θ v) := by
      unfold rigidMotion rot2
      exact (Continuous.prodMk
        ((continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const))
        ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))).add continuous_const
    exact hH.inter (hM.preimage hcont.measurable)
  have hL : 0 ≤ 1 / |Real.sin θ| := by positivity
  have hbound := volume_le_of_horiz_slices hmeas (y₀ := 0) (y₁ := 1) (L := 1 / |Real.sin θ|)
    hL (fun p hp => hp.1) (by
      intro y _
      by_cases hs : 0 < Real.sin θ
      · refine ⟨(M - v.2 - y * Real.cos θ) / Real.sin θ, fun x hx => ?_⟩
        rcases hx with ⟨_, h0, h1⟩
        simp only [rigidMotion, rot2, Prod.snd_add] at h0 h1
        rw [abs_of_pos hs]
        constructor
        · rw [div_le_iff₀ hs]; linarith
        · rw [show (M - v.2 - y * Real.cos θ) / Real.sin θ + 1 / Real.sin θ =
              (M + 1 - v.2 - y * Real.cos θ) / Real.sin θ by ring, le_div_iff₀ hs]; linarith
      · have hsneg : Real.sin θ < 0 := lt_of_le_of_ne (not_lt.mp hs) hsin
        have hns : 0 < -Real.sin θ := by linarith
        refine ⟨(M + 1 - v.2 - y * Real.cos θ) / Real.sin θ, fun x hx => ?_⟩
        rcases hx with ⟨_, h0, h1⟩
        simp only [rigidMotion, rot2, Prod.snd_add] at h0 h1
        rw [abs_of_neg hsneg]
        constructor
        · rw [show (M + 1 - v.2 - y * Real.cos θ) / Real.sin θ =
              (v.2 + y * Real.cos θ - (M + 1)) / (-Real.sin θ) by field_simp [hsin]; ring,
              div_le_iff₀ hns]; linarith
        · rw [show (M + 1 - v.2 - y * Real.cos θ) / Real.sin θ + 1 / -Real.sin θ =
              (v.2 + y * Real.cos θ - M) / (-Real.sin θ) by field_simp [hsin, hns.ne']; ring,
              le_div_iff₀ hns]; linarith)
  simpa using hbound

private lemma zcorridor_diag_slice {M s : ℝ} (hM : 0 ≤ M) :
    ∃ c₀ : ℝ, ∀ p ∈ ZCorridor M, p.1 + p.2 = s → c₀ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ c₀ + 2 := by
  by_cases h1 : s ≤ 1
  · refine ⟨s - 2, fun p hp hs => ?_⟩
    have hy0 : 0 ≤ p.2 := by
      rcases hp with (⟨_, h, _⟩ | ⟨_, _, h, _⟩) | ⟨_, h, _⟩
      · exact h
      · exact h
      · linarith
    have hy1 : p.2 ≤ 1 := by
      rcases hp with (⟨_, _, h⟩ | ⟨hx0, _, _, _⟩) | ⟨hx0, _, _⟩
      · exact h
      · linarith
      · linarith
    constructor <;> linarith
  · by_cases h2 : s < M + 1
    · refine ⟨-s, fun p hp hs => ?_⟩
      have hx0 : 0 ≤ p.1 := by
        rcases hp with (⟨_, _, hy1⟩ | ⟨h, _, _, _⟩) | ⟨h, _, _⟩
        · linarith
        · exact h
        · exact h
      have hx1 : p.1 ≤ 1 := by
        rcases hp with (⟨h, _, _⟩ | ⟨_, h, _, _⟩) | ⟨_, hyM, _⟩
        · exact h
        · exact h
        · linarith
      constructor <;> linarith
    · refine ⟨s - 2 * M - 2, fun p hp hs => ?_⟩
      have hyM : M ≤ p.2 := by
        rcases hp with (⟨hx1, _, _⟩ | ⟨_, hx1, _, _⟩) | ⟨_, h, _⟩
        · linarith
        · linarith
        · exact h
      have hyM1 : p.2 ≤ M + 1 := by
        rcases hp with (⟨_, _, hy1⟩ | ⟨_, _, _, h⟩) | ⟨_, _, h⟩
        · linarith
        · exact h
        · exact h
      constructor <;> linarith

private lemma measurableSet_ZCorridor (M : ℝ) : MeasurableSet (ZCorridor M) := by
  unfold ZCorridor EntryArm MidArm ExitArm
  have h1 : MeasurableSet { p : ℝ × ℝ | p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 } :=
    (isClosed_le continuous_fst continuous_const).measurableSet.inter
      ((isClosed_le continuous_const continuous_snd).measurableSet.inter
       (isClosed_le continuous_snd continuous_const).measurableSet)
  have h2 : MeasurableSet { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ M + 1 } :=
    (isClosed_le continuous_const continuous_fst).measurableSet.inter
      ((isClosed_le continuous_fst continuous_const).measurableSet.inter
       ((isClosed_le continuous_const continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd continuous_const).measurableSet))
  have h3 : MeasurableSet { p : ℝ × ℝ | 0 ≤ p.1 ∧ M ≤ p.2 ∧ p.2 ≤ M + 1 } :=
    (isClosed_le continuous_const continuous_fst).measurableSet.inter
      ((isClosed_le continuous_const continuous_snd).measurableSet.inter
       (isClosed_le continuous_snd continuous_const).measurableSet)
  exact (h1.union h2).union h3

lemma volume_HStrip_inter_preimage_ZCorridor_diag {θ M : ℝ} (hM : 0 ≤ M)
    (hθ : θ = -(Real.pi / 4) ∨ θ = 3 * Real.pi / 4) (v : ℝ × ℝ) :
    volume (HStrip ∩ rigidMotion θ v ⁻¹' ZCorridor M) ≤ ENNReal.ofReal (Real.sqrt 2) := by
  have hmeas : MeasurableSet (HStrip ∩ rigidMotion θ v ⁻¹' ZCorridor M) := by
    have hH : MeasurableSet HStrip :=
      (isClosed_le continuous_const continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd continuous_const).measurableSet
    have hcont : Continuous (rigidMotion θ v) := by
      unfold rigidMotion rot2
      exact (Continuous.prodMk
        ((continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const))
        ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))).add continuous_const
    exact hH.inter ((measurableSet_ZCorridor M).preimage hcont.measurable)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hbound := volume_le_of_horiz_slices hmeas (y₀ := 0) (y₁ := 1) (L := Real.sqrt 2)
    hs2_pos.le (fun p hp => hp.1) (by
      intro y _
      rcases hθ with rfl | rfl
      · have hcos : Real.cos (-(Real.pi / 4)) = Real.sqrt 2 / 2 := by rw [Real.cos_neg, Real.cos_pi_div_four]
        have hsin : Real.sin (-(Real.pi / 4)) = -(Real.sqrt 2 / 2) := by rw [Real.sin_neg, Real.sin_pi_div_four]
        let s : ℝ := Real.sqrt 2 * y + v.1 + v.2
        obtain ⟨c₀, hc₀⟩ := zcorridor_diag_slice (M := M) (s := s) hM
        refine ⟨(c₀ - (v.1 - v.2)) / Real.sqrt 2, fun x hx => ?_⟩
        have hZ : rigidMotion (-(Real.pi / 4)) v (x, y) ∈ ZCorridor M := hx.2
        have hsum : (rigidMotion (-(Real.pi / 4)) v (x, y)).1 +
            (rigidMotion (-(Real.pi / 4)) v (x, y)).2 = s := by
          simp only [rigidMotion, rot2, hcos, hsin, Prod.fst_add, Prod.snd_add, s]; ring
        have hdiff : (rigidMotion (-(Real.pi / 4)) v (x, y)).1 -
            (rigidMotion (-(Real.pi / 4)) v (x, y)).2 = Real.sqrt 2 * x + (v.1 - v.2) := by
          simp only [rigidMotion, rot2, hcos, hsin, Prod.fst_add, Prod.snd_add]; ring
        obtain ⟨hlo, hhi⟩ := hc₀ _ hZ hsum
        rw [hdiff] at hlo hhi
        constructor
        · rw [div_le_iff₀ hs2_pos]; linarith
        · rw [show (c₀ - (v.1 - v.2)) / Real.sqrt 2 + Real.sqrt 2 =
              (c₀ + 2 - (v.1 - v.2)) / Real.sqrt 2 by
                field_simp [hs2_pos.ne']; linarith [hs2_sq],
              le_div_iff₀ hs2_pos]; linarith
      · have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
          rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
        have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
          rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
        let s : ℝ := -(Real.sqrt 2 * y) + v.1 + v.2
        obtain ⟨c₀, hc₀⟩ := zcorridor_diag_slice (M := M) (s := s) hM
        refine ⟨((v.1 - v.2) - (c₀ + 2)) / Real.sqrt 2, fun x hx => ?_⟩
        have hZ : rigidMotion (3 * Real.pi / 4) v (x, y) ∈ ZCorridor M := hx.2
        have hsum : (rigidMotion (3 * Real.pi / 4) v (x, y)).1 +
            (rigidMotion (3 * Real.pi / 4) v (x, y)).2 = s := by
          simp only [rigidMotion, rot2, hcos, hsin, Prod.fst_add, Prod.snd_add, s]; ring
        have hdiff : (rigidMotion (3 * Real.pi / 4) v (x, y)).1 -
            (rigidMotion (3 * Real.pi / 4) v (x, y)).2 = -(Real.sqrt 2 * x) + (v.1 - v.2) := by
          simp only [rigidMotion, rot2, hcos, hsin, Prod.fst_add, Prod.snd_add]; ring
        obtain ⟨hlo, hhi⟩ := hc₀ _ hZ hsum
        rw [hdiff] at hlo hhi
        constructor
        · rw [div_le_iff₀ hs2_pos]; linarith
        · rw [show ((v.1 - v.2) - (c₀ + 2)) / Real.sqrt 2 + Real.sqrt 2 =
              ((v.1 - v.2) - c₀) / Real.sqrt 2 by
                field_simp [hs2_pos.ne']; linarith [hs2_sq],
              le_div_iff₀ hs2_pos]; linarith)
  simpa using hbound

end C41b
