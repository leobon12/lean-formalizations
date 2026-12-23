import NonposCharge.Defs.S12b
import NonposCharge.Proofs.S11CntV

/-!
# Proposition 12.3 (`prop:alllimits`), part A: the event `𝒩_{ε,A}` as a condition on the internal metrics in `𝐀`

`exists_farSet`: `𝒩_{ε,A}` is a universally measurable condition on `annPair D E`. The path is parametrized by length, and the conditions on the subpaths are closed or open.
`isFar_tilt`: a weight `e^{ξg}` with `|g| ≤ ε₁` takes `𝒩_{ε,A}` into `𝒩_{ε/2,A+1}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.All12
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Den NonposCharge.Proofs.Cnt

variable {d : ℕ}

/-- The parametrization by length. Each subpath of `P` is a subpath of `Q`. -/
theorem exists_param {D : ExtMetric (Space d)} {Q : ℝ → Space d} {a b : ℝ} (hQ : D.IsCurve Q a b) (hL : D.len Q a b ≠ ∞) :
    ∃ (P : ℝ → Space d) (l : ℝ), 0 ≤ l ∧ ENNReal.ofReal l = D.len Q a b ∧ P 0 = Q a ∧ P l = Q b ∧ D.IsCurve P 0 l ∧
      (∀ u v, 0 ≤ u → u ≤ v → v ≤ l → D.len P u v ≤ ENNReal.ofReal (v - u)) ∧
      ∀ u v, 0 ≤ u → u ≤ v → v ≤ l → ∃ s s', a ≤ s ∧ s ≤ s' ∧ s' ≤ b ∧ P u = Q s ∧ P v = Q s' ∧ D.len Q s s' = ENNReal.ofReal (v - u) := by
  obtain ⟨hab, hc⟩ := hQ
  have hL' : curveLength (D.pt ∘ Q) a b ≠ ∞ := hL
  have hf : BoundedVariationOn (D.pt ∘ Q) (Icc a b) := hL
  have hlb := hf.locallyBoundedVariationOn
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  obtain ⟨-, -, h0, h1, -⟩ := lengthParam_props hab hc hL' (mapsTo_univ _ _)
  have himg := variationOnFromTo_image_Icc hab hc hL'
  have hlip := lipschitzOnWith_lengthParam hab hc hL'
  have hP : ∀ t ∈ Icc a b, D.val (lengthParam (D.pt ∘ Q) a b (variationOnFromTo (D.pt ∘ Q) (Icc a b) a t)) = Q t := fun t ht =>
    congrArg D.val (lengthParam_variationOnFromTo hL' ht)
  refine ⟨D.val ∘ lengthParam (D.pt ∘ Q) a b, (D.len Q a b).toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hL, congrArg D.val h0, congrArg D.val h1,
    ⟨ENNReal.toReal_nonneg, hlip.continuousOn⟩, fun u v h2 h3 h4 => len_le_of_lip (hlip.mono (Icc_subset_Icc h2 h4)), fun u v h2 h3 h4 => ?_⟩
  obtain ⟨s, hs, hsu⟩ := himg.ge ⟨h2, h3.trans h4⟩
  obtain ⟨s', hs', hsv⟩ := himg.ge ⟨h2.trans h3, h4⟩
  have key : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → variationOnFromTo (D.pt ∘ Q) (Icc a b) a s = u → variationOnFromTo (D.pt ∘ Q) (Icc a b) a s' = v →
      D.len Q s s' = ENNReal.ofReal (v - u) := fun s hs s' hs' hss e1 e2 => by
    have h5 := variationOnFromTo.add hlb ha hs hs'
    rw [e1, e2, variationOnFromTo.eq_of_le _ _ hss] at h5
    have h6 : Icc a b ∩ Icc s s' = Icc s s' := inter_eq_right.2 (Icc_subset_Icc hs.1 hs'.2)
    rw [h6] at h5
    have h7 : D.len Q s s' ≠ ∞ := ne_top_of_le_ne_top hL (eVariationOn.mono _ (Icc_subset_Icc hs.1 hs'.2))
    rw [← ENNReal.ofReal_toReal h7]
    congr 1
    change (eVariationOn (D.pt ∘ Q) (Icc s s')).toReal = _
    linarith
  rcases le_total s s' with h | h
  · exact ⟨s, s', hs.1, h, hs'.2, by rw [← hP s hs, hsu]; rfl, by rw [← hP s' hs', hsv]; rfl, key s hs s' hs' h hsu hsv⟩
  · have h5 := variationOnFromTo.monotoneOn hlb ha hs' hs h
    rw [hsu, hsv] at h5
    obtain rfl : u = v := le_antisymm h3 h5
    exact ⟨s, s, hs.1, le_rfl, hs.2, by rw [← hP s hs, hsu]; rfl, by rw [← hP s hs, hsu]; rfl, key s hs s hs le_rfl hsu hsu⟩

/-- The pairs of endpoints in (12.1). -/
def EndP (x y : Space d) : Prop := (x ∈ cbox 0 5 ∧ y ∉ obox 0 7) ∨ (y ∈ cbox 0 5 ∧ x ∉ obox 0 7)

theorem isClosed_endP : IsClosed {q : Space d × Space d | EndP q.1 q.2} := by
  have h1 : IsClosed (cbox (0 : Space d) 5) := HigherDimLFPP.DGZ.isClosed_cbox _ _
  have h2 : IsClosed ((obox (0 : Space d) 7)ᶜ) := (HigherDimLFPP.DGZ.isOpen_obox _ _).isClosed_compl
  exact ((h1.preimage continuous_fst).inter (h2.preimage continuous_snd)).union ((h1.preimage continuous_snd).inter (h2.preimage continuous_fst))

/-- `𝒩_{ε,A}` for a path which is parametrized by length. The times are `θ l`, `θ ∈ [0,1]`. -/
def FarB (ε A : ℝ) (D E : ExtMetric (Space d)) (P : ℝ → Space d) (l : ℝ) : Prop :=
  0 ≤ l ∧ l ≤ A ∧ P 0 ∈ lsph 0 4 ∧ P l ∈ lsph 0 8 ∧ (∀ θ ∈ Icc (0 : ℝ) 1, P (θ * l) ∈ (ringR : Set (Space d))) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1, ∀ θ' ∈ Icc (0 : ℝ) 1, θ ≤ θ' → iA D P (θ * l) (θ' * l) ≤ ENNReal.ofReal (θ' * l - θ * l)) ∧
    ¬ ∃ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, q.1 ≤ q.2 ∧ EndP (P (q.1 * l)) (P (q.2 * l)) ∧
      intDist E ringU (P (q.1 * l)) (P (q.2 * l)) ≤ ENNReal.ofReal (q.2 * l - q.1 * l) + ENNReal.ofReal ε

theorem exists_theta {l u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ l) : ∃ θ ∈ Icc (0 : ℝ) 1, θ * l = u := by
  rcases (h0.trans h1).eq_or_lt with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [zero_mul]; linarith⟩
  · exact ⟨u / l, ⟨by positivity, (div_le_one h).2 h1⟩, div_mul_cancel₀ _ h.ne'⟩

theorem exists_theta₂ {l u v : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ v) (h2 : v ≤ l) : ∃ θ ∈ Icc (0 : ℝ) 1, ∃ θ' ∈ Icc (0 : ℝ) 1, θ ≤ θ' ∧ θ * l = u ∧ θ' * l = v := by
  obtain ⟨θ', h3, h4⟩ := exists_theta (h0.trans h1) h2
  obtain ⟨t, h5, h6⟩ := exists_theta h0 h1
  exact ⟨t * θ', ⟨mul_nonneg h5.1 h3.1, (mul_le_of_le_one_left h3.1 h5.2).trans h3.2⟩, θ', h3, mul_le_of_le_one_left h3.1 h5.2, by rw [mul_assoc, h4, h6], h4⟩

theorem isFar_iff {ε A : ℝ} (hA : 0 ≤ A) {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    IsFar ε A D E ↔ ∃ y : C(ℝ, Space d) × ℝ, FarB ε A D E y.1 y.2 := by
  constructor
  · rintro ⟨Q, a, b, hQ, hR, h4, h8, hlen, hfar⟩
    obtain ⟨P₀, l, hl, hl', e0, e1, hP₀, -, hsub₀⟩ := exists_param hQ (hlen.trans_lt ENNReal.ofReal_lt_top).ne
    obtain ⟨P, hP⟩ := exists_ext hl (isCurve_continuousOn hD hP₀)
    have hsub : ∀ u v, 0 ≤ u → u ≤ v → v ≤ l → ∃ s s', a ≤ s ∧ s ≤ s' ∧ s' ≤ b ∧ P u = Q s ∧ P v = Q s' ∧ D.len Q s s' = ENNReal.ofReal (v - u) := fun u v h1 h2 h3 => by
      rw [← hP ⟨h1, h2.trans h3⟩, ← hP ⟨h1.trans h2, h3⟩]; exact hsub₀ u v h1 h2 h3
    have hm : ∀ θ ∈ Icc (0 : ℝ) 1, 0 ≤ θ * l ∧ θ * l ≤ l := fun θ hθ => ⟨mul_nonneg hθ.1 hl, mul_le_of_le_one_left hl hθ.2⟩
    refine ⟨(P, l), hl, (ENNReal.ofReal_le_ofReal_iff hA).1 (hl'.trans_le hlen), ?_, ?_, fun θ hθ => ?_, fun θ hθ θ' hθ' hle => ?_, ?_⟩
    · change P 0 ∈ _; rw [← hP ⟨le_rfl, hl⟩, e0]; exact h4
    · change P l ∈ _; rw [← hP ⟨hl, le_rfl⟩, e1]; exact h8
    · obtain ⟨s, s', h1, h2, h3, h5, -⟩ := hsub _ _ (hm θ hθ).1 le_rfl (hm θ hθ).2
      change P _ ∈ _; rw [h5]; exact hR ⟨h1, h2.trans h3⟩
    · obtain ⟨s, s', h1, h2, h3, h5, h6, h7⟩ := hsub _ _ (hm θ hθ).1 (mul_le_mul_of_nonneg_right hle hl) (hm θ' hθ').2
      change intDist D annA (P _) (P _) ≤ _
      rw [h5, h6, ← h7]
      exact iA_le_len hQ (hR.mono_right ringR_sub_annA) h1 h2 h3
    · rintro ⟨⟨θ, θ'⟩, ⟨hθ, hθ'⟩, hle, hend, hno⟩
      obtain ⟨s, s', h1, h2, h3, h5, h6, h7⟩ := hsub _ _ (hm θ hθ).1 (mul_le_mul_of_nonneg_right hle hl) (hm θ' hθ').2
      dsimp only at hend hno
      rw [h5, h6] at hend hno
      rw [← h7] at hno
      exact absurd (hfar s s' h1 h2 h3 hend) (not_lt.2 hno)
  · rintro ⟨⟨P, l⟩, hl, hlA, h4, h8, hR, hi, hfar⟩
    dsimp only at hl hlA h4 h8 hR hi hfar
    have key : ∀ u v, 0 ≤ u → u ≤ v → v ≤ l → iA D P u v ≤ ENNReal.ofReal (v - u) := fun u v h1 h2 h3 => by
      obtain ⟨θ, hθ, θ', hθ', h5, rfl, rfl⟩ := exists_theta₂ h1 h2 h3
      exact hi θ hθ θ' hθ' h5
    obtain ⟨k1, k2⟩ := curve_of_iA hl key
    refine ⟨P, 0, l, k1, fun s hs => ?_, h4, h8, (k2 0 l le_rfl hl le_rfl).trans (ENNReal.ofReal_le_ofReal (by linarith)), fun s s' h1 h2 h3 hend => ?_⟩
    · obtain ⟨θ, hθ, rfl⟩ := exists_theta hs.1 hs.2
      exact hR θ hθ
    · refine (add_le_add_left (k2 s s' h1 h2 h3) _).trans_lt (not_le.1 fun hno => hfar ?_)
      obtain ⟨θ, hθ, θ', hθ', h5, rfl, rfl⟩ := exists_theta₂ h1 h2 h3
      exact ⟨(θ, θ'), ⟨hθ, hθ'⟩, h5, hend, hno⟩

/-- `𝒩_{ε,A}` is a universally measurable condition on the internal metrics in `𝐀`. -/
theorem exists_farSet (hd : 2 ≤ d) (ε : ℝ) {A : ℝ} (hA : 0 ≤ A) : ∃ S : Set (FamA d), IsUniversallyMeasurable S ∧
    ∀ D E, IsLocallyRegular D → IsLocallyRegular E → (annPair D E ∈ S ↔ IsFar ε A D E) := by
  let Y := C(ℝ, Space d) × ℝ
  let B : Set (RP d × Y) := {q | FarB ε A q.1.1.1 q.1.1.2 q.2.1 q.2.2}
  have hP : Continuous fun q : RP d × Y => q.2.1 := continuous_fst.comp continuous_snd
  have hl : Continuous fun q : RP d × Y => q.2.2 := continuous_snd.comp continuous_snd
  have hD := lsc_fix hd (T := RP d × Y) (D := fun q => q.1.1.1) (fun q => q.1.2.1) (continuous_famA_fst.comp continuous_fst) (Cor.isCompact_annA (d := d)).isClosed subset_rfl
  have hE := lsc_fix hd (T := RP d × Y) (D := fun q => q.1.1.2) (fun q => q.1.2.2) (continuous_famA_snd.comp continuous_fst) isCompact_ringU.isClosed ringU_subset_annA
  have hB : MeasurableSet B := by
    refine measurableSet_setOfPred.2 ?_
    refine (mp (isClosed_le continuous_const hl)).and ((mp (isClosed_le hl continuous_const)).and ((mp ((isCompact_lsph 0 4).isClosed.preimage (ev_const hP 0))).and
      ((mp ((isCompact_lsph 0 8).isClosed.preimage (ev_var hP hl))).and (Measurable.and ?_ (Measurable.and ?_ (Measurable.not ?_))))))
    · refine mp ?_
      have h : {q : RP d × Y | ∀ θ ∈ Icc (0 : ℝ) 1, q.2.1 (θ * q.2.2) ∈ (ringR : Set (Space d))} = ⋂ θ ∈ Icc (0 : ℝ) 1, {q | q.2.1 (θ * q.2.2) ∈ (ringR : Set (Space d))} := by ext; simp
      rw [h]
      exact isClosed_biInter fun θ _ => (isClosed_shell' 8 4).preimage (ev_var hP (continuous_const.mul hl))
    · refine mp ?_
      have h : {q : RP d × Y | ∀ θ ∈ Icc (0 : ℝ) 1, ∀ θ' ∈ Icc (0 : ℝ) 1, θ ≤ θ' → iA q.1.1.1 q.2.1 (θ * q.2.2) (θ' * q.2.2) ≤ ENNReal.ofReal (θ' * q.2.2 - θ * q.2.2)} =
          ⋂ θ ∈ Icc (0 : ℝ) 1, ⋂ θ' ∈ Icc (0 : ℝ) 1, ⋂ _ : θ ≤ θ', {q | iA q.1.1.1 q.2.1 (θ * q.2.2) (θ' * q.2.2) ≤ ENNReal.ofReal (θ' * q.2.2 - θ * q.2.2)} := by
        ext; simp only [mem_iInter]; exact Iff.rfl
      rw [h]
      refine isClosed_biInter fun θ _ => isClosed_biInter fun θ' _ => isClosed_iInter fun _ => ?_
      exact isClosed_lsc_le (hD.comp (g := fun q : RP d × Y => (q, q.2.1 (θ * q.2.2), q.2.1 (θ' * q.2.2))) (continuous_id.prodMk ((ev_var hP (continuous_const.mul hl)).prodMk (ev_var hP (continuous_const.mul hl)))))
        (ENNReal.continuous_ofReal.comp ((continuous_const.mul hl).sub (continuous_const.mul hl)))
    · refine mp ?_
      have hP' : Continuous fun r : (RP d × Y) × (ℝ × ℝ) => r.1.2.1 := hP.comp continuous_fst
      have hl' : Continuous fun r : (RP d × Y) × (ℝ × ℝ) => r.1.2.2 := hl.comp continuous_fst
      have t1 : Continuous fun r : (RP d × Y) × (ℝ × ℝ) => r.2.1 * r.1.2.2 := (continuous_fst.comp continuous_snd).mul hl'
      have t2 : Continuous fun r : (RP d × Y) × (ℝ × ℝ) => r.2.2 * r.1.2.2 := (continuous_snd.comp continuous_snd).mul hl'
      have e1 : Continuous fun r : (RP d × Y) × (ℝ × ℝ) => r.1.2.1 (r.2.1 * r.1.2.2) := ev_var hP' t1
      have e2 : Continuous fun r : (RP d × Y) × (ℝ × ℝ) => r.1.2.1 (r.2.2 * r.1.2.2) := ev_var hP' t2
      refine isClosed_ex_box (C := {r : (RP d × Y) × (ℝ × ℝ) | r.2.1 ≤ r.2.2 ∧ EndP (r.1.2.1 (r.2.1 * r.1.2.2)) (r.1.2.1 (r.2.2 * r.1.2.2)) ∧
        intDist r.1.1.1.2 ringU (r.1.2.1 (r.2.1 * r.1.2.2)) (r.1.2.1 (r.2.2 * r.1.2.2)) ≤ ENNReal.ofReal (r.2.2 * r.1.2.2 - r.2.1 * r.1.2.2) + ENNReal.ofReal ε}) ?_ (isCompact_Icc.prod isCompact_Icc)
      refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.and (isClosed_endP.preimage (e1.prodMk e2)) ?_)
      exact isClosed_lsc_le (hE.comp (g := fun r : (RP d × Y) × (ℝ × ℝ) => (r.1, r.1.2.1 (r.2.1 * r.1.2.2), r.1.2.1 (r.2.2 * r.1.2.2))) (continuous_fst.prodMk (e1.prodMk e2)))
        ((ENNReal.continuous_ofReal.comp (t2.sub t1)).add continuous_const)
  obtain ⟨S, hS, hSi⟩ := um_proj hB
  exact ⟨S, hS, fun D E hD hE => (hSi ⟨(D, E), hD, hE⟩).trans (isFar_iff hA hD).symm⟩

/-- The real inequality for the sets `𝓑`, `𝓑⁺`. -/
theorem tilt_arith₂ {ε a η s t e : ℝ} (hη : 0 ≤ η) (hε : ε ≤ 1) (ha : 1 ≤ a) (h : 8 * η * (a + 1) ≤ ε) (hs : 0 ≤ s) (h1 : Real.exp (-η) * s ≤ t) (h2 : t ≤ a)
    (h3 : t + ε < Real.exp η * e) : s ≤ a + 1 ∧ s + ε / 2 < e := by
  have hη1 : 16 * η ≤ 1 := by nlinarith
  have h4 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have h6 : (1 - η) * s ≤ t := (mul_le_mul_of_nonneg_right h4 hs).trans h1
  have h7 : s ≤ a + 1 := by nlinarith
  refine ⟨h7, ?_⟩
  have hε0 : 0 ≤ ε := le_trans (by positivity) h
  have ht0 : 0 ≤ t := le_trans (mul_nonneg (by linarith) hs) h6
  have h8 : Real.exp (-η) * (t + ε) < e := by
    have := mul_lt_mul_of_pos_left h3 (Real.exp_pos (-η))
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
  have h9 : (1 - η) * (t + ε) ≤ Real.exp (-η) * (t + ε) := mul_le_mul_of_nonneg_right h4 (by linarith)
  have h11 : η * t ≤ η * a := mul_le_mul_of_nonneg_left h2 hη
  have h12 : η * s ≤ η * (a + 1) := mul_le_mul_of_nonneg_left h7 hη
  have h13 : η * ε ≤ η * 1 := mul_le_mul_of_nonneg_left hε hη
  have h14 : η * 1 ≤ η * (a + 1) := mul_le_mul_of_nonneg_left (by linarith) hη
  nlinarith

/-- A weight `e^{ξg}` with `‖g‖_* ≤ ε₁` takes `𝓑` into `𝓑⁺`. -/
theorem isFar_tilt {ξ ε a ε₁ : ℝ} (hξ : 0 < ξ) (hε₁ : 0 ≤ ε₁) (hε : ε ≤ 1) (ha : 1 ≤ a) (h : 8 * (ξ * ε₁) * (a + 1) ≤ ε) {D E : ExtMetric (Space d)}
    (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) {g : Space d → ℝ} (hg : Continuous g) (hs : starNorm g ≤ ENNReal.ofReal ε₁)
    (hN : IsFar ε a (weylMet D fun x => Real.exp (ξ * g x)) (weylMet E fun x => Real.exp (ξ * g x))) : IsFar (ε / 2) (a + 1) D E := by
  have hw : Continuous fun x => Real.exp (ξ * g x) := Real.continuous_exp.comp (continuous_const.mul hg)
  have hpos : ∀ x, 0 < Real.exp (ξ * g x) := fun _ => Real.exp_pos _
  have hgb : ∀ x ∈ cbox (0 : Space d) 17, |g x| ≤ ε₁ := fun x hx =>
    (ENNReal.ofReal_le_ofReal_iff hε₁).1 (((le_max_left _ _).trans (le_iSup₂ (f := fun x (_ : x ∈ cbox (0 : Space d) 17) => max (ENNReal.ofReal |g x|) (ENNReal.ofReal ‖fderiv ℝ g x‖)) x hx)).trans hs)
  have hη : 0 ≤ ξ * ε₁ := by positivity
  have hε0 : 0 ≤ ε := le_trans (by positivity) h
  have hR : ∀ x ∈ (ringR : Set (Space d)), Real.exp (-(ξ * ε₁)) ≤ Real.exp (ξ * g x) := fun x hx => Real.exp_le_exp.2 (by
    have := (abs_le.1 (hgb x fun i => (hx.1 i).trans (by norm_num))).1
    nlinarith)
  have hU : ∀ x ∈ (ringU : Set (Space d)), Real.exp (ξ * g x) ≤ Real.exp (ξ * ε₁) := fun x hx => Real.exp_le_exp.2 (by
    have := (abs_le.1 (hgb x fun i => (hx.1 i).trans (by norm_num))).2
    nlinarith)
  obtain ⟨Q, s, t, hQ, hQR, h4, h8, hlen, hfar⟩ := hN
  have hfin : (weylMet D fun x => Real.exp (ξ * g x)).len Q s t ≠ ∞ := (hlen.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨hQ', hfin'⟩ := (weylMet_curve_iff hD hw hpos Q s t).1 ⟨hQ, hfin⟩
  -- lengths of the subpaths
  have hsub : ∀ u v, s ≤ u → u ≤ v → v ≤ t → D.len Q u v ≠ ∞ ∧ Real.exp (-(ξ * ε₁)) * (D.len Q u v).toReal ≤ ((weylMet D fun x => Real.exp (ξ * g x)).len Q u v).toReal ∧
      ((weylMet D fun x => Real.exp (ξ * g x)).len Q u v).toReal ≤ a := fun u v h1 h2 h3 => by
    have h5 : (weylMet D fun x => Real.exp (ξ * g x)).len Q u v ≤ ENNReal.ofReal a := (Bind.len_mono _ Q h1 h3).trans hlen
    have h6 : D.len Q u v ≠ ∞ := ne_top_of_le_ne_top hfin' (Bind.len_mono D Q h1 h3)
    refine ⟨h6, ?_, ENNReal.toReal_le_of_le_ofReal (by linarith) h5⟩
    have h7 : ENNReal.ofReal (Real.exp (-(ξ * ε₁))) * D.len Q u v ≤ (weylMet D fun x => Real.exp (ξ * g x)).len Q u v := by
      rw [weylMet_len_eq hD hw hpos (Bind.isCurve_sub hQ' h1 h2 h3)]
      exact ofReal_mul_curveLength_le_weightedLength h2 fun r hr => hR _ (hQR ⟨h1.trans hr.1, hr.2.trans h3⟩)
    have h8 := ENNReal.toReal_mono (h5.trans_lt ENNReal.ofReal_lt_top).ne h7
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h8
  have hη1 : 16 * (ξ * ε₁) ≤ 1 := by nlinarith
  refine ⟨Q, s, t, hQ', hQR, h4, h8, ?_, fun u v h1 h2 h3 hend => ?_⟩
  · obtain ⟨h5, h6, h7⟩ := hsub s t le_rfl hQ.1 le_rfl
    refine (ENNReal.le_ofReal_iff_toReal_le h5 (by linarith)).2 ?_
    have h9 : 1 - ξ * ε₁ ≤ Real.exp (-(ξ * ε₁)) := by linarith [Real.add_one_le_exp (-(ξ * ε₁))]
    have h10 := (mul_le_mul_of_nonneg_right h9 (ENNReal.toReal_nonneg (a := D.len Q s t))).trans (h6.trans h7)
    nlinarith
  · obtain ⟨h5, h6, h7⟩ := hsub u v h1 h2 h3
    have h9 := (hfar u v h1 h2 h3 hend).trans_le (intDist_weylMet_le_mul hE hw hpos (Real.exp_pos (ξ * ε₁)) hU _ _)
    rcases eq_or_ne (intDist E ringU (Q u) (Q v)) ∞ with he | he
    · rw [he]; exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 h5, ENNReal.ofReal_lt_top⟩
    have h10 : (weylMet D fun x => Real.exp (ξ * g x)).len Q u v ≠ ∞ := ((Bind.len_mono _ Q h1 h3).trans_lt (lt_top_iff_ne_top.2 hfin)).ne
    have h11 := (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).2 h9
    rw [ENNReal.toReal_add h10 (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hε0] at h11
    obtain ⟨-, h12⟩ := tilt_arith₂ hη hε ha h ENNReal.toReal_nonneg h6 h7 h11
    rw [← ENNReal.ofReal_toReal h5, ← ENNReal.ofReal_toReal he, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 h12

end NonposCharge.Proofs.All12
