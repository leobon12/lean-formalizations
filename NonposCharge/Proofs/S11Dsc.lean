import NonposCharge.Proofs.S11DscA
import NonposCharge.Proofs.S11Ext
import NonposCharge.Proofs.S11BindBasic
import NonposCharge.Proofs.S10SavA
import NonposCharge.Proofs.S04LawCube

/-!
# Lemma 11.16 (`lem:discrete`), discretization

`discrete_det`: on the event `WinGood` the property of Lemma 11.16 holds. For points `y₁ ∈ B₁`, `y₂ ∈ B₂` an `E`-geodesic of `𝖴` is cut at a time with `|P|_∞ = 6`, and `half` is applied to the first part and to the
reversed second part; so the order of the two times `s''`, `s̃` of the text is clear. The target `near_extremal_discretization` is the statement of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox isClosed_cbox isOpen_obox)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

namespace Dsc

open Ext

theorem exists_supD_eq (hd : 0 < d) {P : ℝ → Space d} {u v c : ℝ} (huv : u ≤ v) (hP : ContinuousOn P (Icc u v)) (h1 : supD 0 (P u) ≤ c)
    (h2 : c ≤ supD 0 (P v)) : ∃ t ∈ Icc u v, supD 0 (P t) = c :=
  intermediate_value_Icc huv ((continuous_of_lip (supD_lip hd 0)).comp_continuousOn hP) ⟨h1, h2⟩

theorem supD_far (hd : 0 < d) {x y : Space d} {r : ℝ} (hr : 0 < r) (h : r ≤ |supD 0 x - supD 0 y|) : y ∉ obox x r := fun hy => by
  have h1 := (supD_lt_iff hr).2 hy
  have h2 := supD_lip hd 0 x y _ ((supD_le_iff (supD_nonneg x y)).1 le_rfl)
  linarith

theorem gridCube_near {s : ℝ} {v : Zd d} {x y : Space d} (hx : x ∈ gridCube s v) (hy : y ∈ gridCube s v) : y ∈ cbox x ((2 : ℝ) ^ (-s)) := fun i => by
  have h1 := hx i
  have h2 := hy i
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem gridCube_shell (hd : 0 < d) {s c a b : ℝ} {v : Zd d} {x : Space d} (hx : x ∈ gridCube s v) (hc : supD 0 x = c) (ha : 0 < a)
    (h1 : a + (2 : ℝ) ^ (-s) ≤ c) (h2 : c + (2 : ℝ) ^ (-s) ≤ b) : gridCube s v ⊆ cbox (0 : Space d) b \ obox 0 a := fun y hy => by
  have h3 := abs_le.1 (supD_lip hd 0 x y _ (gridCube_near hx hy))
  rw [hc] at h3
  have h4 := tpos (-s)
  exact (mem_shell_S11Fin ha (by linarith)).2 ⟨by linarith [h3.2], by linarith [h3.1]⟩

theorem ringR_sub_ringU : (ringR : Set (Space d)) ⊆ ringU := fun _ hx =>
  ⟨cbox_mono 0 (by norm_num) hx.1, fun h => hx.2 fun i => (h i).trans (by norm_num)⟩

theorem isCompact_ringU : IsCompact (ringU : Set (Space d)) := (HigherDimLFPP.Osc.isCompact_box (0 : Space d) 9).diff (isOpen_obox _ _)

theorem lengthParam_prefix {E : ExtMetric (Space d)} {P : ℝ → Space d} {e T : ℝ} (hP : IsLengthParam E P e) (h0 : 0 ≤ T) (hT : T ≤ e) :
    IsLengthParam E P T :=
  ⟨⟨h0, hP.1.2.mono (Icc_subset_Icc le_rfl hT)⟩, fun s s' h1 h2 h3 => hP.2 s s' h1 h2 (h3.trans hT)⟩

theorem lengthParam_reverse {E : ExtMetric (Space d)} {P : ℝ → Space d} {e T : ℝ} (hP : IsLengthParam E P e) (h0 : 0 ≤ T) (hT : T ≤ e) :
    IsLengthParam E (fun s => P (e - s)) (e - T) := by
  refine ⟨⟨sub_nonneg.2 hT, hP.1.2.comp (f := fun s : ℝ => e - s) (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩, fun s s' h1 h2 h3 => ?_⟩
  have h := curveLength_comp_of_continuousOn_antitoneOn (E.pt ∘ P) (φ := fun u => e - u) h2 (by fun_prop) (fun x _ y _ hxy => by simp only; linarith)
  refine Eq.trans h ((hP.2 (e - s') (e - s) (by linarith) (by linarith) (by linarith)).trans ?_)
  congr 1; ring

variable [NeZero d] {ξ : ℝ} {O : Type*}

/-- **Lemma 11.16** for one window. -/
theorem discrete_det (hd : 3 ≤ d) (hξ : 0 < ξ) (K : NoiseKernel d) (A : ScaleData d O) (L : ℕ) {γ AQ b₂ θ₁ : ℝ} (hγ : 1 ≤ γ) (hAQ : 1 ≤ AQ)
    (hb₂ : 0 < b₂) (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1) :
    ∃ m₀ : ℕ, ∀ (ω : O) (V : A.Field K ω) (p : C(Space d, ℝ) × Triple d) (m : ℕ) (Ac : ℝ), m₀ ≤ m → WinGood V ξ γ L m p →
      V.ExtremalPaths ξ γ AQ L Ac θ₁ b₂ m p → V.DiscretePaths ξ γ AQ θ₁ m p := by
  have hd0 : 0 < d := by omega
  obtain ⟨hθ0, hθ1⟩ := hθ₁
  obtain ⟨C, m₁, hC, hhalf⟩ := half hd hξ K A L hγ hAQ hb₂
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge (Real.logb 2 (1 + 2 * C) / (1 / 2 * θ₁))
  refine ⟨max 25 (max m₁ m₂), fun ω V p m Ac hm hp hext Q l hQ hQR hQ0 hQl hlA hnear => ?_⟩
  have hm25 : 25 ≤ m := (le_max_left _ _).trans hm
  have hm25' : (25 : ℝ) ≤ m := by exact_mod_cast hm25
  have hm1 : m₁ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hsmall1 : (2 : ℝ) ^ (4 - (m : ℝ)) ≤ 1 / 16 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith : 4 - (m : ℝ) ≤ ((-4 : ℤ) : ℝ))).trans ?_
    rw [Real.rpow_intCast]; norm_num
  have hsmall2 : (2 : ℝ) ^ (-(5 * (m : ℝ))) ≤ 1 / 16 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans hsmall1
  set w := (2 : ℝ) ^ (-(θ₁ * m)) with hw
  set δ := (2 : ℝ) ^ (-(6 * γ * m)) with hδ
  set ε := (2 : ℝ) ^ (-(1 / 2 * θ₁ * m)) with hε
  have herr : 2 * C * w + δ ≤ ε := by
    have h1 : δ ≤ w := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h2 : 1 + 2 * C ≤ (2 : ℝ) ^ (1 / 2 * θ₁ * m) := by
      have h3 := hm₂.trans (Nat.cast_le.2 (((le_max_right _ _).trans (le_max_right _ _)).trans hm))
      rw [div_le_iff₀ (by positivity)] at h3
      rw [← Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
      linarith
    have h4 : (2 : ℝ) ^ (1 / 2 * θ₁ * m) * w = ε := by
      rw [hw, hε, ← Real.rpow_add (by norm_num)]; congr 1; ring
    have h5 := mul_le_mul_of_nonneg_right h2 (tpos (-(θ₁ * m))).le
    rw [← hw, h4] at h5
    linarith
  have hQU : MapsTo Q (Icc 0 l) ringU := hQR.mono_right ringR_sub_ringU
  have hQc := continuousOn_of_isCurve hp.regular_D hQ.1
  have hl0 : 0 ≤ l := hQ.1.1
  have n0 : supD 0 (Q 0) = 4 := le_antisymm ((supD_le_iff (by norm_num)).2 hQ0.1) (not_lt.1 fun h => hQ0.2 ((supD_lt_iff (by norm_num)).1 h))
  have nl : supD 0 (Q l) = 8 := le_antisymm ((supD_le_iff (by norm_num)).2 hQl.1) (not_lt.1 fun h => hQl.2 ((supD_lt_iff (by norm_num)).1 h))
  obtain ⟨t₂, ht₂, n2⟩ := exists_supD_eq hd0 (c := 7.5) hl0 hQc (by rw [n0]; norm_num) (by rw [nl]; norm_num)
  obtain ⟨t₁, ht₁, n1⟩ := exists_supD_eq hd0 (c := 4.5) ht₂.1 (hQc.mono (Icc_subset_Icc le_rfl ht₂.2)) (by rw [n0]; norm_num) (by rw [n2]; norm_num)
  have ht₁l : t₁ ≤ l := ht₁.2.trans ht₂.2
  have hne : ∀ {s s' : ℝ}, supD 0 (Q s) ≠ supD 0 (Q s') → s ≠ s' := fun h h' => h (by rw [h'])
  have ht₁' : t₁ ∈ Ioo 0 l := ⟨lt_of_le_of_ne ht₁.1 (hne (by rw [n0, n1]; norm_num)), lt_of_le_of_ne ht₁l (hne (by rw [n1, nl]; norm_num))⟩
  have ht₂' : t₂ ∈ Ioo 0 l := ⟨lt_of_le_of_ne ht₂.1 (hne (by rw [n0, n2]; norm_num)), lt_of_le_of_ne ht₂.2 (hne (by rw [n2, nl]; norm_num))⟩
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ (4 - (m : ℝ)) := tpos _
  have hfar : ∀ {x y : Space d} {a b : ℝ}, supD 0 x = a → supD 0 y = b → 1 / 16 ≤ |a - b| → y ∉ obox x ((2 : ℝ) ^ (4 - (m : ℝ))) := fun hx hy h =>
    supD_far hd0 hr0 (by rw [hx, hy]; exact hsmall1.trans h)
  obtain ⟨v₁, hv₁⟩ := exists_mem_gridCube (5 * (m : ℝ)) (Q t₁)
  obtain ⟨v₂, hv₂⟩ := exists_mem_gridCube (5 * (m : ℝ)) (Q t₂)
  have hDt : intSetDist (V.winD ξ p) ringU (gridCube (5 * m) v₁) (gridCube (5 * m) v₂) ≤ ENNReal.ofReal (t₂ - t₁) :=
    (iInf₂_le (Q t₁) hv₁).trans ((iInf₂_le (Q t₂) hv₂).trans (time_le hQ hQU ht₁.1 ht₁.2 ht₂.2))
  refine ⟨v₁, v₂, gridCube_shell hd0 hv₁ n1 (by norm_num) (by linarith) (by linarith), gridCube_shell hd0 hv₂ n2 (by norm_num) (by linarith) (by linarith),
    hDt.trans (ENNReal.ofReal_le_ofReal (by linarith [ht₁.1, ht₂.2])), hDt.trans ?_⟩
  rw [← tsub_le_iff_right]
  refine le_iInf₂ fun y₁ hy₁ => le_iInf₂ fun y₂ hy₂ => ?_
  rw [tsub_le_iff_right]
  by_cases hbig : ENNReal.ofReal (t₂ - t₁) ≤ intDist (V.winE ξ p) ringU y₁ y₂
  · exact hbig.trans le_self_add
  have hlt := not_le.1 hbig
  have k1 := abs_le.1 (supD_lip hd0 0 _ _ _ (gridCube_near hv₁ hy₁))
  have k2 := abs_le.1 (supD_lip hd0 0 _ _ _ (gridCube_near hv₂ hy₂))
  rw [n1] at k1
  rw [n2] at k2
  have k1' : supD 0 y₁ ≤ 6 := by linarith [k1.1]
  have k2' : 6 < supD 0 y₂ := by linarith [k2.2]
  obtain ⟨P, e, hG, hPU, hP0, hPe, he⟩ := Sav.exists_geodesic hp.regular_E isCompact_ringU (x := y₁) (y := y₂)
    (fun h => by rw [h] at k1'; linarith) (hlt.trans_le le_top)
  have hP : IsLengthParam (V.winE ξ p) P e := ⟨hG.curve, hG.len⟩
  rw [← he] at hlt ⊢
  have he0 : 0 ≤ e := hG.pos.le
  have heA : e ≤ AQ := by
    have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg he0).1 hlt
    linarith [ht₁.1, ht₂.2]
  obtain ⟨T, hT, nT⟩ := exists_supD_eq hd0 (c := 6) he0 (continuousOn_of_isCurve hp.regular_E hP.1) (by rw [hP0]; exact k1') (by rw [hPe]; exact k2'.le)
  obtain ⟨s₁, hs₁, h1⟩ := hhalf ω V p m Ac θ₁ hm1 hp hext Q l hQ hQU hlA hnear t₁ ht₁' ((supD_le_iff (by norm_num)).1 (by rw [n1]; norm_num))
    (fun h => by have := (supD_lt_iff (by norm_num)).2 h; rw [n1] at this; norm_num at this) (hfar n1 n0 (by norm_num)) (hfar n1 nl (by norm_num [abs_of_neg]))
    P T (lengthParam_prefix hP hT.1 hT.2) (hPU.mono_left (Icc_subset_Icc le_rfl hT.2)) (hT.2.trans heA) (by rw [hP0]; exact gridCube_near hv₁ hy₁)
    (hfar n1 nT (by norm_num [abs_of_neg]))
  obtain ⟨s₂, hs₂, h2⟩ := hhalf ω V p m Ac θ₁ hm1 hp hext Q l hQ hQU hlA hnear t₂ ht₂' ((supD_le_iff (by norm_num)).1 (by rw [n2]; norm_num))
    (fun h => by have := (supD_lt_iff (by norm_num)).2 h; rw [n2] at this; norm_num at this) (hfar n2 n0 (by norm_num)) (hfar n2 nl (by norm_num [abs_of_neg]))
    (fun s => P (e - s)) (e - T) (lengthParam_reverse hP hT.1 hT.2) (fun s hs => hPU ⟨by linarith [hs.2, hT.1], by linarith [hs.1]⟩) (by linarith [hT.1])
    (by rw [sub_zero, hPe]; exact gridCube_near hv₂ hy₂) (by rw [sub_sub_cancel]; exact hfar n2 nT (by norm_num))
  have hw0 : 0 ≤ C * w := mul_nonneg hC (tpos _).le
  have q1 : 0 ≤ s₁ := hs₁.1
  have q2 : 0 ≤ s₂ := hs₂.1
  have q3 : s₁ ≤ e - s₂ := by linarith [hs₁.2, hs₂.2]
  have g1 := intDist_le_time hp.le hQ hQU le_rfl ht₁.1 ht₁l
  have g2 := intDist_le_time hp.le hQ hQU ht₂.1 ht₂.2 le_rfl
  have g3 := time_le hP hPU q1 q3 (by linarith)
  have h2' : intDist (V.winE ξ p) ringU (P (e - s₂)) (Q t₂) ≤ ENNReal.ofReal (C * w + s₂) := (internalEDist_comm _ _ _).trans_le h2
  have hsum : ENNReal.ofReal (l - δ) ≤ ENNReal.ofReal ((t₁ - 0) + (C * w + s₁) + (e - s₂ - s₁) + (C * w + s₂) + (l - t₂)) := by
    rw [ENNReal.ofReal_add (by linarith [ht₁.1]) (by linarith [ht₂.2]), ENNReal.ofReal_add (by linarith [ht₁.1]) (by linarith),
      ENNReal.ofReal_add (by linarith [ht₁.1]) (by linarith), ENNReal.ofReal_add (by linarith [ht₁.1]) (by linarith)]
    have tri := fun a b c => Bind.intDist_triangle (V.winE ξ p) ringU a b c
    exact hnear.trans ((tri _ (Q t₂) _).trans (add_le_add ((tri _ (P (e - s₂)) _).trans (add_le_add ((tri _ (P s₁) _).trans
      (add_le_add ((tri _ (Q t₁) _).trans (add_le_add g1 h1)) g3)) h2')) g2))
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith [ht₁.1, ht₂.2])] at hsum
  rw [← ENNReal.ofReal_add he0 (tpos _).le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Dsc

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} [MeasurableSpace O] {A : ScaleData d O} {Pi : Measure O}

/-- **Lemma 11.16** (`lem:discrete`), discretization. -/
theorem near_extremal_discretization (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi)
    {C₇ : ℝ} (hC₇ : IsWindowExponent K ξ A Pi C₇) {B AQ : ℝ} (hB : 1 ≤ B) (hAQ : 1 ≤ AQ) :
    ∃ (L : ℕ) (Ac θ₁ b₂ : ℝ) (m₀ : ℕ), ExtremalBound K ξ A Pi C₇ B AQ L Ac θ₁ b₂ m₀ ∧
      ∃ m₀' : ℕ, m₀ ≤ m₀' ∧ DiscreteBound K ξ A Pi C₇ B AQ θ₁ m₀' := by
  obtain ⟨L, m₁, hL, h⟩ := Ext.window_good hd hξ hq hS hN hC₇ hB
  have hγ : 1 ≤ C₇ * √B := one_le_mul_of_one_le_of_one_le hC₇.1 (Real.one_le_sqrt.2 hB)
  obtain ⟨Ac, θ₁, b₂, m₂, hAc, hθ, hb, h'⟩ := Ext.extremal_det hd hξ K A L hγ hAQ
  obtain ⟨m₃, h''⟩ := Dsc.discrete_det hd hξ K A L hγ hAQ hb.1 hθ
  refine ⟨L, Ac, θ₁, b₂, max m₁ m₂, ⟨hL, hAc, hθ, hb, ?_⟩, max (max m₁ m₂) m₃, le_max_left _ _, ?_⟩
  · filter_upwards [h] with ω hω V b m hm
    have hsub : {p | ¬ V.ExtremalPaths ξ (C₇ * √B) AQ L Ac θ₁ b₂ m p} ⊆ {p | ¬ Ext.WinGood V ξ (C₇ * √B) L m p} := fun p hp hg =>
      hp (h' ω V p m ((le_max_right _ _).trans hm) hg)
    exact (measure_mono hsub).trans (hω V b m ((le_max_left _ _).trans hm))
  · filter_upwards [h] with ω hω V b m hm
    have hm' := (le_max_left _ _).trans hm
    have hsub : {p | ¬ V.DiscretePaths ξ (C₇ * √B) AQ θ₁ m p} ⊆ {p | ¬ Ext.WinGood V ξ (C₇ * √B) L m p} := fun p hp hg =>
      hp (h'' ω V p m Ac ((le_max_right _ _).trans hm) hg (h' ω V p m ((le_max_right _ _).trans hm') hg))
    exact (measure_mono hsub).trans (hω V b m ((le_max_left _ _).trans hm'))

end NonposCharge.Proofs
