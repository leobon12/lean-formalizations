import NonposCharge.Proofs.S11CntS
import NonposCharge.Proofs.S11Rpt

/-!
# Theorem 11.1 (`thm:rigidity`), part B: the event `𝒬_{δ,A}` as a condition on the internal metrics in `𝐀`

`nearExtremal_iff`: `𝒬_{δ,A}` in terms of internal distances. `exists_neSet`: it is a universally measurable condition on `annPair D E`. `nearExtremal_tilt`: the sets `𝓑`, `𝓑⁺` of Step 3.
`exists_consts`: the constants of Step 1.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Rig
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Den

variable {d : ℕ}

theorem isCompact_ringR : IsCompact (ringR : Set (Space d)) := (HigherDimLFPP.Osc.isCompact_box (0 : Space d) 8).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)

theorem nearExtremal_iff {δ a : ℝ} {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) :
    NearExtremal δ a D E ↔ ∃ q : Space d × Space d, (q.1 ∈ lsph 0 4 ∧ q.2 ∈ lsph 0 8) ∧ intDist D ringR q.1 q.2 ≤ ENNReal.ofReal a ∧
      intDist D ringR q.1 q.2 ≤ intDist E ringU q.1 q.2 + ENNReal.ofReal δ := by
  constructor
  · rintro ⟨Q, s, t, hQ, hR, h4, h8, h1, h2⟩
    exact ⟨(Q s, Q t), ⟨h4, h8⟩, (intDist_le_len hQ hR).trans h1, (intDist_le_len hQ hR).trans h2⟩
  · rintro ⟨⟨x, y⟩, ⟨h4, h8⟩, h1, h2⟩
    obtain ⟨P, s, t, hP, hR, rfl, rfl, hl⟩ := exists_geodesic_compact hD isCompact_ringR (h1.trans_lt ENNReal.ofReal_lt_top)
    exact ⟨P, s, t, hP, hR, h4, h8, hl.trans_le h1, hl.trans_le h2⟩

theorem exists_neSet (hd : 2 ≤ d) (δ a : ℝ) : ∃ S : Set (FamA d), IsUniversallyMeasurable S ∧
    ∀ D E, IsLocallyRegular D → IsLocallyRegular E → (annPair D E ∈ S ↔ NearExtremal δ a D E) := by
  let Y := Space d × Space d
  let B : Set (Cnt.RP d × Y) := {q | (q.2.1 ∈ lsph 0 4 ∧ q.2.2 ∈ lsph 0 8) ∧ intDist q.1.1.1 ringR q.2.1 q.2.2 ≤ ENNReal.ofReal a ∧
    intDist q.1.1.1 ringR q.2.1 q.2.2 ≤ intDist q.1.1.2 ringU q.2.1 q.2.2 + ENNReal.ofReal δ}
  have m1 : Measurable fun q : Cnt.RP d × Y => intDist q.1.1.1 ringR q.2.1 q.2.2 :=
    (Cnt.lsc_fix hd (T := Cnt.RP d) (D := fun s => s.1.1) (fun s => s.2.1) Cnt.continuous_famA_fst isCompact_ringR.isClosed Cnt.ringR_sub_annA).measurable
  have m2 : Measurable fun q : Cnt.RP d × Y => intDist q.1.1.2 ringU q.2.1 q.2.2 :=
    (Cnt.lsc_fix hd (T := Cnt.RP d) (D := fun s => s.1.2) (fun s => s.2.2) Cnt.continuous_famA_snd Cnt.isCompact_ringU.isClosed Cnt.ringU_subset_annA).measurable
  have hB : MeasurableSet B := by
    refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter (measurableSet_le m1 measurable_const) (measurableSet_le m1 (m2.add measurable_const)))
    · exact ((isCompact_lsph 0 4).isClosed.preimage (continuous_fst.comp continuous_snd)).measurableSet
    · exact ((isCompact_lsph 0 8).isClosed.preimage (continuous_snd.comp continuous_snd)).measurableSet
  obtain ⟨S, hS, hSi⟩ := Cnt.um_proj hB
  exact ⟨S, hS, fun D E hD hE => (hSi ⟨(D, E), hD, hE⟩).trans (nearExtremal_iff hD).symm⟩

/-- The real inequality in Step 3. -/
theorem tilt_arith {δ a η s t e : ℝ} (hη : 0 ≤ η) (hδ : δ ≤ 1) (ha : 1 ≤ a) (h : 4 * η * (a + 1) ≤ δ) (hs : 0 ≤ s) (h1 : Real.exp (-η) * s ≤ t) (h2 : t ≤ a)
    (h3 : t ≤ Real.exp η * e + δ) : s ≤ a + 1 ∧ s ≤ e + 2 * δ := by
  have hη1 : 8 * η ≤ 1 := by nlinarith
  have h4 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have h5 : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h6 : (1 - η) * s ≤ t := (mul_le_mul_of_nonneg_right h4 hs).trans h1
  have h7 : s ≤ a + 1 := by nlinarith
  refine ⟨h7, ?_⟩
  have h8 : Real.exp (-η) * t ≤ e + Real.exp (-η) * δ := by
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-η)).le
    rwa [mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
  have hδ0 : 0 ≤ δ := le_trans (by positivity) h
  have ht0 : 0 ≤ t := le_trans (mul_nonneg (by linarith) hs) h6
  have h9 : (1 - η) * t ≤ Real.exp (-η) * t := mul_le_mul_of_nonneg_right h4 ht0
  have h10 : Real.exp (-η) * δ ≤ δ := mul_le_of_le_one_left hδ0 h5
  have h11 : η * t ≤ η * a := mul_le_mul_of_nonneg_left h2 hη
  have h12 : η * s ≤ η * (a + 1) := mul_le_mul_of_nonneg_left h7 hη
  nlinarith

/-- Step 3: a weight `e^{ξg}` with `‖g‖_* ≤ ε₁` takes `𝓑` into `𝓑⁺`. -/
theorem nearExtremal_tilt {ξ δ a ε₁ : ℝ} (hξ : 0 < ξ) (hε : 0 ≤ ε₁) (hδ : δ ≤ 1) (ha : 1 ≤ a) (h : 4 * (ξ * ε₁) * (a + 1) ≤ δ) {D E : ExtMetric (Space d)}
    (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) {g : Space d → ℝ} (hg : Continuous g) (hs : starNorm g ≤ ENNReal.ofReal ε₁)
    (hN : NearExtremal δ a (weylMet D fun x => Real.exp (ξ * g x)) (weylMet E fun x => Real.exp (ξ * g x))) : NearExtremal (2 * δ) (a + 1) D E := by
  have hw : Continuous fun x => Real.exp (ξ * g x) := Real.continuous_exp.comp (continuous_const.mul hg)
  have hpos : ∀ x, 0 < Real.exp (ξ * g x) := fun _ => Real.exp_pos _
  have hgb : ∀ x ∈ cbox (0 : Space d) 17, |g x| ≤ ε₁ := fun x hx =>
    (ENNReal.ofReal_le_ofReal_iff hε).1 (((le_max_left _ _).trans (le_iSup₂ (f := fun x (_ : x ∈ cbox (0 : Space d) 17) => max (ENNReal.ofReal |g x|) (ENNReal.ofReal ‖fderiv ℝ g x‖)) x hx)).trans hs)
  have hη : 0 ≤ ξ * ε₁ := by positivity
  have hδ0 : 0 ≤ δ := le_trans (by positivity) h
  have hR : ∀ x ∈ (ringR : Set (Space d)), Real.exp (-(ξ * ε₁)) ≤ Real.exp (ξ * g x) := fun x hx => Real.exp_le_exp.2 (by
    have := (abs_le.1 (hgb x fun i => (hx.1 i).trans (by norm_num))).1
    nlinarith)
  have hU : ∀ x ∈ (ringU : Set (Space d)), Real.exp (ξ * g x) ≤ Real.exp (ξ * ε₁) := fun x hx => Real.exp_le_exp.2 (by
    have := (abs_le.1 (hgb x fun i => (hx.1 i).trans (by norm_num))).2
    nlinarith)
  obtain ⟨⟨x, y⟩, hxy, h1, h2⟩ := (nearExtremal_iff (weylMet_isLocallyRegular hD hw hpos)).1 hN
  refine (nearExtremal_iff hD).2 ⟨(x, y), hxy, ?_⟩
  dsimp only at h1 h2 ⊢
  have h3 := mul_le_intDist_weylMet hD hw hpos hR x y
  have h4 := intDist_weylMet_le_mul hE hw hpos (Real.exp_pos (ξ * ε₁)) hU x y
  set t := intDist (weylMet D fun x => Real.exp (ξ * g x)) ringR x y
  set s := intDist D ringR x y
  set e' := intDist (weylMet E fun x => Real.exp (ξ * g x)) ringU x y
  set e := intDist E ringU x y
  have ht : t ≠ ∞ := (h1.trans_lt ENNReal.ofReal_lt_top).ne
  have hsf : s ≠ ∞ := fun h0 => by
    rw [h0, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at h3
    exact ht (top_le_iff.1 h3)
  have h5 : Real.exp (-(ξ * ε₁)) * s.toReal ≤ t.toReal := by
    have := ENNReal.toReal_mono ht h3
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have h6 : t.toReal ≤ a := ENNReal.toReal_le_of_le_ofReal (by linarith) h1
  rcases eq_or_ne e ∞ with he | he
  · refine ⟨?_, by rw [he, top_add]; exact le_top⟩
    have := (tilt_arith hη hδ ha h ENNReal.toReal_nonneg h5 h6 (e := t.toReal) (by
      have : t.toReal ≤ Real.exp (ξ * ε₁) * t.toReal := le_mul_of_one_le_left ENNReal.toReal_nonneg (Real.one_le_exp hη)
      linarith)).1
    exact (ENNReal.le_ofReal_iff_toReal_le hsf (by linarith)).2 this
  · have h7 : t.toReal ≤ Real.exp (ξ * ε₁) * e.toReal + δ := by
      have h8 := ENNReal.toReal_mono (by finiteness) (h2.trans (add_le_add_left h4 _))
      rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hδ0] at h8
    obtain ⟨h8, h9⟩ := tilt_arith hη hδ ha h ENNReal.toReal_nonneg h5 h6 h7
    refine ⟨(ENNReal.le_ofReal_iff_toReal_le hsf (by linarith)).2 h8, ?_⟩
    rw [← ENNReal.ofReal_toReal he, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
    exact (ENNReal.le_ofReal_iff_toReal_le hsf (add_nonneg ENNReal.toReal_nonneg (by linarith))).2 h9

/-- Step 1: the choice of `b` for small `δ`. -/
theorem exists_consts (C : ℝ) (b₀ : ℕ) : ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioo 0 δ₀, ∃ b : ℕ, 12 ≤ b ∧ C * √((b : ℝ) + b₀) / δ ≤ (2 : ℝ) ^ b ∧
    ∀ k ϑ : ℝ, 0 ≤ k → 0 < ϑ → δ ^ ((4 * k + 1) / ϑ) ≤ (2 : ℝ) ^ (-((k * ((b : ℝ) + b₀) + 1) / ϑ)) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 * |C|) (one_lt_two (α := ℝ))
  set M : ℕ := max m (b₀ + 4) with hM
  have hM1 : m ≤ M := le_max_left _ _
  have hM2 : b₀ + 4 ≤ M := le_max_right _ _
  refine ⟨(2 : ℝ) ^ (-(M : ℝ)), ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by
    have : (4 : ℝ) ≤ M := by exact_mod_cast (by omega : 4 ≤ M)
    linarith)⟩, fun δ hδ => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, δ = (2 : ℝ) ^ (-l) := ⟨-Real.logb 2 δ, by rw [neg_neg, Real.rpow_logb two_pos (by norm_num) hδ.1]⟩
  have hlM : (M : ℝ) ≤ l := by
    have := hδ.2
    rw [hl, Real.rpow_lt_rpow_left_iff one_lt_two] at this
    linarith
  have h4 : (b₀ : ℝ) + 4 ≤ l := le_trans (by exact_mod_cast hM2) hlM
  have hb0 : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ⌈3 * l⌉₊ := ⟨_, rfl⟩
  have hb1 : 3 * l ≤ b := hb ▸ Nat.le_ceil _
  have hb2 : (b : ℝ) < 3 * l + 1 := hb ▸ Nat.ceil_lt_add_one (by linarith)
  have hL : (b : ℝ) + b₀ ≤ 4 * l := by linarith
  refine ⟨b, by exact_mod_cast (by linarith : (12 : ℝ) ≤ b), ?_, fun k ϑ hk hϑ => ?_⟩
  · have e1 : √((b : ℝ) + b₀) ≤ 4 * l := by
      refine Real.sqrt_le_left (by linarith) |>.2 (hL.trans ?_) 
      nlinarith
    have e2 : l ≤ (2 : ℝ) ^ l := by
      have h1 := Real.add_one_le_exp (l * Real.log 2)
      have h2 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := l) (by linarith)
      norm_num at h2; linarith
    have e3 : 4 * |C| ≤ (2 : ℝ) ^ l := by
      refine hm.le.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (le_trans (by exact_mod_cast hM1) hlM)
    have e4 : (2 : ℝ) ^ (3 * l) = (2 : ℝ) ^ l * (2 : ℝ) ^ l * (2 : ℝ) ^ l := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
    have hp : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    rw [hl, Real.rpow_neg two_pos.le, div_inv_eq_mul]
    calc C * √((b : ℝ) + b₀) * (2 : ℝ) ^ l ≤ |C| * (4 * (2 : ℝ) ^ l) * (2 : ℝ) ^ l := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) (by linarith) (Real.sqrt_nonneg _) (abs_nonneg C)) hp.le
      _ = 4 * |C| * ((2 : ℝ) ^ l * (2 : ℝ) ^ l) := by ring
      _ ≤ (2 : ℝ) ^ l * ((2 : ℝ) ^ l * (2 : ℝ) ^ l) := mul_le_mul_of_nonneg_right e3 (by positivity)
      _ = (2 : ℝ) ^ (3 * l) := by rw [e4]; ring
      _ ≤ (2 : ℝ) ^ (b : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hb1
      _ = (2 : ℝ) ^ b := Real.rpow_natCast _ _
  · rw [hl, ← Real.rpow_mul two_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [neg_mul, neg_le_neg_iff, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hϑ.le
    nlinarith [mul_le_mul_of_nonneg_left hL hk]

end NonposCharge.Proofs.Rig
