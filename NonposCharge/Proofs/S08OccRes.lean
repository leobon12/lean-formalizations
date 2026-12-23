import NonposCharge.Proofs.S08OccGeo
import NonposCharge.Proofs.S08OccCut
import NonposCharge.Proofs.S08Arm
import NonposCharge.Proofs.S05Cor
import NonposCharge.Proofs.S02Path
import NonposCharge.Proofs.S03Env
import NonposCharge.Proofs.S09LocPoly
import NonposCharge.Proofs.S11ProfRoutes
import NonposCharge.Checks.S05

/-!
# Proposition 8.2 (`prop:occupation`), part 6: Step 1 in unit scale

If the good depth is at most `Λ` and the coarse levels up to `Λ` are bounded, then the annulus `{W < |x|_∞ < 4W}` is good (`AnnGood`) with constant `ρ₀ R_N`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (IsPcwC1Path segPath concatPath polygonPath)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Occ

variable {d : ℕ}

theorem image_concat {γ γ' : ℝ → Space d} (h : γ 1 = γ' 0) : concatPath γ γ' '' Icc 0 1 = γ '' Icc 0 1 ∪ γ' '' Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [concatPath]
    split_ifs with h1
    · exact Or.inl ⟨_, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [concatPath, ite_eq_left (by linarith [ht.2])]
      congr 1; ring
    · rcases ht.1.eq_or_lt with h0 | h0
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [concatPath, ite_eq_left le_rfl, ← h0, ← h]
        congr 1; norm_num
      · refine ⟨(t + 1) / 2, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        rw [concatPath, ite_eq_right (by linarith)]
        congr 1; ring

theorem image_seg (x y : Space d) : segPath x y '' Icc 0 1 = segment ℝ x y := by
  rw [segment_eq_image_lineMap]
  refine image_congr fun t _ => ?_
  rw [AffineMap.lineMap_apply_module', HigherDimLFPP.segPath, add_comm]

theorem wl_eq_pLen (ξ : ℝ) (f : Space d → ℝ) (Q : ℝ → Space d) : weightedLength ξ f Q = pLen ξ f Q univ := by
  rw [weightedLength_eq_lenDensity, pLen, preimage_univ, inter_univ]

/-- The image of a polygonal path is a finite union of segments, and its length is at most the length of the path. -/
theorem poly_image (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) (N : ℕ) : ∀ p : ℕ → Space d,
    SegU (polygonPath p N '' Icc 0 1) ∧ eLen ξ f (polygonPath p N '' Icc 0 1) ≤ weightedLength ξ f (polygonPath p N) := by
  have hseg : ∀ x y : Space d, SegU (segPath x y '' Icc 0 1) ∧ eLen ξ f (segPath x y '' Icc 0 1) ≤ weightedLength ξ f (segPath x y) := fun x y => by
    rw [image_seg, wl_eq_pLen, pLen_segPath ξ f x y MeasurableSet.univ, inter_univ]
    exact ⟨segU_segment _ _, le_rfl⟩
  induction N with
  | zero => exact fun p => hseg _ _
  | succ N ih =>
    intro p
    obtain ⟨h1, h2⟩ := hseg (p 0) (p 1)
    obtain ⟨h3, h4⟩ := ih fun i => p (i + 1)
    have hs := HigherDimLFPP.isPcwC1Path_segPath (p 0) (p 1)
    have hr := HigherDimLFPP.isPcwC1Path_polygonPath (fun i => p (i + 1)) N
    rw [show polygonPath p (N + 1) = concatPath (segPath (p 0) (p 1)) (polygonPath (fun i => p (i + 1)) N) from rfl,
      image_concat (by rw [hs.target, hr.source]), wl_eq_pLen, pLen_concat ξ hf hs hr MeasurableSet.univ, ← wl_eq_pLen, ← wl_eq_pLen]
    exact ⟨h1.union h3, (lintegral_union_le _ _ _).trans (add_le_add h2 h4)⟩

variable [NeZero d]

/-- **Step 1 in unit scale.** -/
theorem core_good (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {W : ℝ} (hW : 1 ≤ W) {P₀ : Polynomial ℝ}
    (hP₀ : IsRoutePoly d P₀) (K₀ C₁ : ℝ) :
    ∃ (C₀ : ℝ) (m₀ : ℕ), C₁ ≤ C₀ ∧ ∀ (Λ : ℕ) (s₀ : ℝ), 0 ≤ s₀ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ) (η : ℝ),
        IsUpperProfile S ξ (range ((↑) : ℕ → ℝ≥0)) K₀ (S.envProfile ξ η) → (∀ n : ℕ, S.rho ξ (S.envProfile ξ η) n ≤ S.envR ξ η n) →
        ∀ N : ℕ, ∀ᵐ ω ∂P, X.depth ⟨geoA (by omega) hW, C₀, P₀, m₀, S.envProfile ξ η⟩ (N : ℝ≥0) ω ≤ Λ →
          (∀ l : ℕ, l ≤ Λ → ∀ x : Space d, 3 / 2 * W < supD 0 x → supD 0 x < 7 / 2 * W → |S.H 0 l x ω| ≤ s₀) →
          AnnGood ξ (fun x => S.H 0 (N : ℝ) x ω) 0 W (ρ₀ * S.envR ξ η N) := by
  set G := geoA (show 2 ≤ d by omega) hW with hG
  obtain ⟨C₂, hC₂, hcore⟩ := core_graph.{_, 0} (K := K) hd hξ hq G K₀ hP₀
  have hC₀ : 0 < max C₁ C₂ := lt_max_of_lt_right hC₂
  obtain ⟨c₁, m₁, hc₁, hcore⟩ := hcore _ (le_max_right C₁ C₂)
  obtain ⟨m₂, hlev⟩ := level_inequality (K := K) hd hξ hq G K₀ hP₀ hC₀
  obtain ⟨Ca, m₃, hCa, harm⟩ := arm_attachment (K := K) hd hξ hq G K₀ hP₀ hC₀
  refine ⟨max C₁ C₂, max m₁ (max m₂ m₃), le_max_left _ _, fun Λ s₀ hs₀ => ?_⟩
  obtain ⟨Cr, hCr, hrat⟩ := (normalizer_lower_ratio.{0, 0, _} hd K hξ).2.2 (Λ : ℝ≥0)
  set κ : ℝ := (2 : ℝ) ^ (-((Λ : ℝ) / 100)) * Cr⁻¹ * Real.exp (-(ξ * s₀)) * (W - 1 / 8) with hκ
  have hW' : 0 < W - 1 / 8 := by linarith
  have hκ0 : 0 < κ := by positivity
  set Y : ℝ := (2 : ℝ) ^ (c₁ * Λ) * Real.exp (ξ * s₀) with hY
  have hY0 : 0 < Y := by positivity
  refine ⟨Y * (κ⁻¹ * 5 ^ d) + 2 * (Ca / (W - 1 / 8)), by positivity, fun {Ω} _ {P} {S} X η hprof hrho N => ?_⟩
  have hN : (N : ℝ≥0) ∈ range ((↑) : ℕ → ℝ≥0) := ⟨N, rfl⟩
  filter_upwards [(hcore _ (le_max_left _ _)).1 X _ _ hprof _ hN, hlev _ ((le_max_left _ _).trans (le_max_right _ _)) X _ _ hprof _ hN,
    harm _ ((le_max_right _ _).trans (le_max_right _ _)) X _ _ hprof _ hN] with ω h1 h2 h3 hdep hbd
  set D : DepthParam d := ⟨G, max C₁ C₂, P₀, max m₁ (max m₂ m₃), S.envProfile ξ η⟩ with hD
  obtain ⟨M, hM, -, hMN⟩ := X.depth_mem D N ω (hdep.trans_lt (ENat.natCast_lt_top _))
  have hMΛ : M ≤ Λ := by rw [hM] at hdep; exact_mod_cast hdep
  have hMN' : M ≤ N := by exact_mod_cast hMN
  obtain ⟨-, hgood⟩ := goodLevel_of_depth_le X D N ω hM.le hMN
  have hR1 := S.one_le_envR ξ η N
  have hf : Continuous (S.sharp (N : ℝ≥0) ω) := (S.sharp _ ω).continuous
  have hfe : (fun x => S.H 0 (N : ℝ) x ω) = S.sharp (N : ℝ≥0) ω := by funext x; simp
  rw [hfe]
  have hdom : G.dom ⊆ ann 0 W := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- the vertices `v_M(x)`
  have hv := fun x => ((hP₀.component (X.labels D N ω) M G.isBounded_dom (by simpa [MeshPoints.labels] using hMN') hgood.1).2 x)
  choose v hv using hv
  obtain ⟨n, Q', p, p', hQ', hconn, hpt, hlen⟩ := h1 M hM v fun x _ => hv x
  set G₀ := ⋃ i, Q' i '' Icc 0 1 with hG₀
  have hG₀dom : G₀ ⊆ G.dom := iUnion_subset fun i => (hQ' i).2.image_subset
  have hsegi : ∀ i, SegU (Q' i '' Icc 0 1) ∧ eLen ξ (S.sharp (N : ℝ≥0) ω) (Q' i '' Icc 0 1) ≤ weightedLength ξ (S.sharp (N : ℝ≥0) ω) (Q' i) := fun i => by
    obtain ⟨k, q, -, -, hq⟩ := (hQ' i).1
    rw [hq]
    exact poly_image ξ hf k q
  have hG₀seg : SegU G₀ := by
    have := SegU.biUnion Finset.univ (A := fun i => Q' i '' Icc 0 1) fun i _ => (hsegi i).1
    simpa [hG₀] using this
  have hG₀len : eLen ξ (S.sharp (N : ℝ≥0) ω) G₀ ≤ ENNReal.ofReal (Y * S.envR ξ η N * S.a ξ N) := by
    calc _ ≤ ∑' i, eLen ξ (S.sharp (N : ℝ≥0) ω) (Q' i '' Icc 0 1) := lintegral_iUnion_le _ _
      _ = ∑ i, eLen ξ (S.sharp (N : ℝ≥0) ω) (Q' i '' Icc 0 1) := tsum_fintype _
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hsegi i).2
      _ ≤ _ := hlen
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : S.envProfile ξ η (N : ℝ≥0) = S.envR ξ η N * S.envC ξ η N := envProfile_nat S ξ η N
        have e2 : X.coreY D c₁ N ω ≤ Y := by
          have e3 : (X.depth D N ω).toNat = M := by rw [hM]; rfl
          rw [MeshPoints.coreY, e3]
          refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left (by exact_mod_cast hMΛ) hc₁.le))
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hξ.le)) (Real.exp_pos _).le (by positivity)
          refine csSup_le (G.isConnected_dom.nonempty.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          exact hbd M hMΛ x hx.1 hx.2
        rw [e1]
        have e4 := envC_le_a S ξ η N
        have e5 := S.envC_pos hξ η N
        calc _ ≤ Y * (S.envR ξ η N * S.a ξ N) :=
              mul_le_mul e2 (mul_le_mul_of_nonneg_left e4 (by linarith)) (by positivity) hY0.le
          _ = _ := by ring
  refine ⟨G₀, hconn, hG₀seg, hG₀dom.trans hdom, fun Q q q' hQ hQm hq hq' => ?_⟩
  set w := weightedLength ξ (S.sharp (N : ℝ≥0) ω) Q with hw
  have hwt : w ≠ ∞ := by rw [hw, wl_eq_pLen, pLen_eq ξ hf hQ]; exact ENNReal.ofReal_ne_top
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨x, hx⟩ := exists_section (continuous_supD (0 : Space d)) (fun u v r h => supD_lip (by omega) 0 u v r fun i => by rw [abs_sub_comm]; exact h i) hQ.continuousOn
    (ϱ := 1 / 16) (a := 2 * W + 1 / 16) (b := 3 * W - 1 / 16) (by norm_num) (by linarith) (by rw [hQ.source, hq]; linarith) (by rw [hQ.target, hq']; linarith)
  have hxc : ∀ τ ∈ Icc (2 * W + 1 / 16) (3 * W - 1 / 16), x τ ∈ G.core := fun τ hτ => by
    obtain ⟨s, hs, hs'⟩ := hx.mem τ hτ
    rw [← hs']
    exact (mem_shell_S11Fin (by linarith) (by linarith)).2 (hQm hs)
  -- the level inequality
  have hlow : ENNReal.ofReal (κ * S.a ξ N) ≤ 5 ^ d * w := by
    have h4 := h2 (supD 0) Q q q' _ _ x hQ hx (fun τ hτ => G.core_subset (hxc τ hτ)) M hM.le hMN
    refine le_trans ?_ h4
    have e1 : ENNReal.ofReal (κ * S.a ξ N) = ∫⁻ _ in Icc (2 * W + 1 / 16) (3 * W - 1 / 16),
        ENNReal.ofReal ((2 : ℝ) ^ (-((Λ : ℝ) / 100)) * Cr⁻¹ * Real.exp (-(ξ * s₀)) * S.a ξ N) := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by have := (S.a_pos hξ N).le; positivity)]
      congr 1
      rw [hκ]; ring
    rw [e1]
    refine setLIntegral_mono' measurableSet_Icc fun τ hτ => ENNReal.ofReal_le_ofReal ?_
    have e2 := (hrat S ((N : ℝ≥0) - M) M (by exact_mod_cast hMΛ)).2
    rw [tsub_add_cancel_of_le hMN] at e2
    have e3 := S.a_pos hξ ((N : ℝ≥0) - M)
    rw [div_le_iff₀ e3] at e2
    have e4 : Cr⁻¹ * S.a ξ N ≤ S.a ξ ((N : ℝ≥0) - M) := by
      rw [inv_mul_le_iff₀ hCr]; exact e2
    have e5 := hG ▸ G.core_subset (hxc τ hτ)
    have e6 := (abs_le.1 (hbd M hMΛ (x τ) e5.1 e5.2)).1
    have e7 : Real.exp (-(ξ * s₀)) ≤ Real.exp (ξ * S.H 0 M (x τ) ω) := Real.exp_le_exp.2 (by nlinarith)
    have e8 : (2 : ℝ) ^ (-((Λ : ℝ) / 100)) ≤ (2 : ℝ) ^ (-((M : ℝ) / 100)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by have : (M : ℝ) ≤ Λ := by exact_mod_cast hMΛ
                                                      linarith)
    have e9 := (S.a_pos hξ N).le
    calc _ = (2 : ℝ) ^ (-((Λ : ℝ) / 100)) * (Cr⁻¹ * S.a ξ N) * Real.exp (-(ξ * s₀)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul e8 e4 (by positivity) (by positivity)) e7 (Real.exp_pos _).le (by positivity)
  have hw0 : 0 < w := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at hlow
    exact absurd hlow (not_le.2 (ENNReal.ofReal_pos.2 (mul_pos hκ0 (S.a_pos hξ N))))
  constructor
  · refine hG₀len.trans ?_
    have e1 : ENNReal.ofReal (S.a ξ N) ≤ ENNReal.ofReal (κ⁻¹ * 5 ^ d) * w := by
      have h8 : ENNReal.ofReal (S.a ξ N) = ENNReal.ofReal κ⁻¹ * ENNReal.ofReal (κ * S.a ξ N) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hκ0.le), inv_mul_cancel_left₀ hκ0.ne']
      have h9 : ENNReal.ofReal (κ⁻¹ * 5 ^ d) = ENNReal.ofReal κ⁻¹ * 5 ^ d := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hκ0.le), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      rw [h8, h9]
      exact (mul_le_mul_right hlow _).trans_eq (mul_assoc _ _ _).symm
    rw [ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right e1 _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : 0 ≤ 2 * (Ca / (W - 1 / 8)) * S.envR ξ η N := by positivity
    nlinarith [this]
  · obtain ⟨τ, hτ, h5⟩ := h3 (supD 0) Q q q' _ _ x (by linarith) hQ hx hxc M hM.le hMN v fun y _ => hv y
    have hxd := G.core_subset (hxc τ hτ)
    set y := X.pt N M (v (x τ)) ω with hy
    have hyG : y ∈ G₀ := hpt _ (hxc τ hτ)
    have e1 : ENNReal.ofReal (Ca / ((3 * W - 1 / 16) - (2 * W + 1 / 16)) * S.rho ξ (S.envProfile ξ η) N * (2 : ℝ) ^ (-(9 / 10) * (M : ℝ))) * w <
        ENNReal.ofReal (2 * (Ca / (W - 1 / 8)) * S.envR ξ η N) * w := by
      refine ENNReal.mul_lt_mul_left hw0.ne' hwt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
      have e2 : (2 : ℝ) ^ (-(9 / 10) * (M : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by have : (0 : ℝ) ≤ M := M.cast_nonneg
                                                                                                           linarith)
      have e3 := hrho N
      have e4 : 0 < Ca / (W - 1 / 8) := by positivity
      rw [show (3 * W - 1 / 16) - (2 * W + 1 / 16) = W - 1 / 8 by ring]
      calc _ ≤ Ca / (W - 1 / 8) * S.envR ξ η N * 1 := by gcongr
        _ < _ := by nlinarith [mul_pos e4 (one_pos.trans_le hR1)]
    have h6 := h5.trans_lt e1
    rw [(polygonal_paths_suffice.{0} hd hξ (Or.inl G.isOpen_dom)).1 _ hf.continuousOn _ hxd _ (hG₀dom hyG)] at h6
    obtain ⟨r, hr, h7⟩ := by simpa only [iInf_lt_iff, exists_prop] using h6
    have hrP := HigherDimLFPP.isPcwC1Path_ratPoly (x τ) y r
    obtain ⟨s1, s2⟩ := poly_image ξ hf (r.1 + 1) (HigherDimLFPP.ratVert (x τ) y r)
    refine ⟨HigherDimLFPP.ratPoly (x τ) y r '' Icc 0 1, (isConnected_Icc zero_le_one).image _ hrP.continuousOn, s1,
      hr.2.image_subset.trans hdom, ⟨y, ⟨1, right_mem_Icc.2 zero_le_one, hrP.target⟩, hyG⟩, ?_, ?_⟩
    · obtain ⟨s, hs, hs'⟩ := hx.mem τ hτ
      exact ⟨s, hs, 0, h01, by rw [hrP.source, hs']⟩
    · refine s2.trans (h7.le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
      have : 0 ≤ Y * (κ⁻¹ * 5 ^ d) * S.envR ξ η N := by positivity
      nlinarith [this]

end NonposCharge.Proofs.Occ
