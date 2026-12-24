import AlmostSureLFPP.RwsCut

/-!
# C7: the cutoff metrics are a component of the rows

`isCpt_cut`: for cutoffs `o n` with radii `ρ n`, normalizers `a n > 0` and depths `t n → ∞` with `ρ n · 2^{-t n} → 0` the metrics `T_{t n - j}/a_{t n - j}` with the ratios `a_{t n - j}/a_{t n}` are a component in the sense of `IsCpt`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLQGMetric (addFun ofCont affineComp affinePt)
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim
open scoped NNReal ENNReal

namespace AlmostSureLFPP.Rws
variable {d : ℕ}

theorem continuous_pathFam {ψ : ℝ} (hψ : 0 ≤ ψ) : Continuous fun f : C(Space d, ℝ) => (pathMet ψ f).fam := by
  have h := continuous_dMet_fam (d := d) 1 hψ
  simpa only [Nor.smulMet_one] using h

theorem fam_congr {ψ : ℝ} (hψ : 0 ≤ ψ) {f g : C(Space d, ℝ)} (F : Polycube d) (h : ∀ x ∈ (F : Set (Space d)), f x = g x) : (pathMet ψ f).fam F = (pathMet ψ g).fam F := by
  refine Appendix.EpigraphFun.ext fun p => ?_
  rw [← Nor.smulMet_one (pathMet ψ f), ← Nor.smulMet_one (pathMet ψ g), fam_smul_pathMet, fam_smul_pathMet]
  exact congrArg _ (le_antisymm (internal_pathMet_mono hψ (fun x hx => (h x hx).le) p) (internal_pathMet_mono hψ (fun x hx => (h x hx).ge) p))

/-- the metric of a cutoff field with the normalizer `a` -/
theorem zoom_path {ψ : ℝ} (hψ : 0 < ψ) {a₀ a₁ : ℝ} (h0 : 0 < a₀) (h1 : 0 < a₁) (φ g : C(Space d, ℝ)) (z : Space d) (j : ℕ) :
    zoomMet ψ (toPos a₁ * (toPos a₀)⁻¹) g z j (pathMet ψ (nfld ψ a₀ φ)) = pathMet ψ (nfld ψ a₁ ((φ - g).comp (af z j))) := by
  have e1 : (fun x => Real.exp (-ψ * g x)) = fun x => Real.exp (ψ * (-g) x) := funext fun x => by rw [ContinuousMap.neg_apply]; congr 1; ring
  have e2 : ∀ x, (nfld ψ a₀ φ + -g : C(Space d, ℝ)) (z + ((twoPow (-(j : ℝ)) : PosReal) : ℝ) • x) = nfld ψ a₀ ((φ - g).comp (af z j)) x := fun x => by
    change φ (z + (2 : ℝ) ^ (-(j : ℝ)) • x) - Real.log a₀ / ψ + -g (z + (2 : ℝ) ^ (-(j : ℝ)) • x) = (φ (z + (2 : ℝ) ^ (-(j : ℝ)) • x) - g (z + (2 : ℝ) ^ (-(j : ℝ)) • x)) - Real.log a₀ / ψ
    ring
  rw [zoomMet, e1, ← pathMet_add, Apx.affMet_pathMet ψ _ _ _ _ z e2]
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [smulMet_apply, pathMet_nfld hψ h0, pathMet_nfld hψ h1, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt (Subtype.prop (twoPow (j : ℝ) * (toPos a₁ * (toPos a₀)⁻¹)⁻¹ * twoPow (-(j : ℝ)) : PosReal)))]
  congr 2
  change (2 : ℝ) ^ (j : ℝ) * ((toPos a₁ : ℝ) * (toPos a₀ : ℝ)⁻¹)⁻¹ * (2 : ℝ) ^ (-(j : ℝ)) * a₀⁻¹ = a₁⁻¹
  rw [coe_toPos h0, coe_toPos h1, Real.rpow_neg two_pos.le]
  have : (0 : ℝ) < (2 : ℝ) ^ (j : ℝ) := Real.rpow_pos_of_pos two_pos _
  field_simp

/-- a smooth `v` with compact support in `(0,∞) × ℝ^d` vanishes at small scales -/
theorem vanish (v : TestNoise d) : ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-t) → v.toFun p = 0 := by
  have hc : IsCompact (Prod.fst '' tsupport v.toFun) := v.compact.isCompact.image continuous_fst
  rcases (Prod.fst '' tsupport v.toFun).eq_empty_or_nonempty with h | h
  · refine ⟨0, fun t _ p _ => image_eq_zero_of_notMem_tsupport fun hp => ?_⟩
    have : p.1 ∈ Prod.fst '' tsupport v.toFun := ⟨p, hp, rfl⟩
    rw [h] at this; exact this
  · obtain ⟨m, ⟨p₀, hp₀, rfl⟩, hm⟩ := hc.exists_isLeast h
    have h0 : 0 < p₀.1 := (v.support hp₀).1
    refine ⟨-Real.logb 2 (p₀.1 / 2), fun t ht p hp => image_eq_zero_of_notMem_tsupport fun h' => ?_⟩
    have h1 : p₀.1 ≤ p.1 := hm ⟨p, h', rfl⟩
    have h2 : (2 : ℝ) ^ (-t) ≤ p₀.1 / 2 := by
      calc (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ Real.logb 2 (p₀.1 / 2) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = _ := Real.rpow_logb two_pos (by norm_num) (by positivity)
    linarith

variable [NeZero d] {K : NoiseKernel d} {γ : Measure (Noise d)} {S₀ : Setup K γ}

/-- the cutoff metrics -/
def cE (S₀ : Setup K γ) (θ : Bool) (ψ : ℝ) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (t : ℕ → ℝ≥0) (n j : ℕ) (w : Noise d) : ExtMetric (Space d) :=
  pathMet ψ (nfld ψ (a n (dep (t n - j : ℝ≥0))) (finF S₀ θ (o n) (t n - j) w))

/-- the ratios of the normalizers -/
def cK (a : ℕ → Scale → ℝ) (t : ℕ → ℝ≥0) (n j : ℕ) : PosReal := toPos (a n (dep (t n - j : ℝ≥0))) * (toPos (a n (dep (t n))))⁻¹

theorem cE_zero (θ : Bool) (ψ : ℝ) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (w : Noise d) :
    cE S₀ θ ψ o a t n 0 w = pathMet ψ (nfld ψ (a n (dep (t n))) (finF S₀ θ (o n) (t n) w)) := by
  have h : t n - ((0 : ℕ) : ℝ≥0) = t n := by rw [Nat.cast_zero, tsub_zero]
  rw [cE, h]

omit [NeZero d] in
theorem continuous_nfld (ψ a : ℝ) : Continuous (nfld ψ a : C(Space d, ℝ) → C(Space d, ℝ)) := continuous_id.sub continuous_const

theorem cE_local (hd : 3 ≤ d) (θ : Bool) {ψ : ℝ} (hψ : 0 < ψ) {o : Option (Mollifier d)} {ρ : ℝ} (ho : Rad o ρ) (b : ℝ) (κ : PosReal) {R : ℝ} (hR : IsKernelRadius K R) {U : Set (Space d)} (j : ℕ) {t : ℝ≥0} (hjt : (j : ℝ≥0) ≤ t)
    (F : Polycube d) {δ : ℝ} (hδ : 0 < δ) (hF : Metric.cthickening δ (F : Set (Space d)) ⊆ U) (ht : (2 : ℝ) ^ (-(t : ℝ)) * ρ ≤ δ / 2) :
    Measurable[noiseBlockSigma γ S₀.W (noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))] fun w => (weylMet (pathMet ψ (nfld ψ b (finF S₀ θ o t w))) (ew (wt ψ j κ (mo o t (S₀.sharp j w))))).fam F := by
  obtain ⟨χ, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed (Metric.isOpen_thickening (δ := δ / 2) (E := (F : Set (Space d)))).isClosed_compl F.isCompact.isClosed
    (Set.disjoint_left.2 fun x hx hx' => hx (Metric.self_subset_thickening (half_pos hδ) _ hx'))
  let c : ℝ := ψ⁻¹ * Real.log ((twoPow (j : ℝ) * κ⁻¹ : PosReal) : ℝ) - Real.log b / ψ
  let g : Noise d → C(Space d, ℝ) := fun w => χ * (finF S₀ θ o t w - mo o t (S₀.sharp j w))
  have hg : Measurable[noiseBlockSigma γ S₀.W (noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))] g := by
    refine (@ContinuousMap.measurable_iff_eval (Space d) ℝ _ _ _ _ _ _ _ _ (Noise d) (noiseBlockSigma γ S₀.W _) _).2 fun x => ?_
    by_cases hx : x ∈ Metric.thickening (δ / 2) (F : Set (Space d))
    · have hxU : ∀ y, dist y x ≤ δ / 2 → y ∈ U := fun y hy => hF <| by
        obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hx
        exact Metric.mem_cthickening_of_dist_le y z δ _ hz (by linarith [dist_triangle y x z])
      exact Measurable.const_mul (fin_local hd S₀ θ ho hR j hjt x (hxU x (by rw [dist_self]; positivity)) fun y hy => hxU y (hy.trans ht)) (χ x)
    · have h2 : χ x = 0 := h0 hx
      have h3 : (fun w => g w x) = fun _ => 0 := funext fun w => by change χ x * _ = 0; rw [h2, zero_mul]
      rw [h3]; exact @measurable_const _ _ _ (_) _
  have hc : Continuous fun f : C(Space d, ℝ) => (pathMet ψ (f + ContinuousMap.const _ c)).fam := (continuous_pathFam hψ.le).comp (continuous_id.add continuous_const)
  have hm := ((measurable_pi_apply F).comp hc.measurable).comp hg
  have e : (fun w => (weylMet (pathMet ψ (nfld ψ b (finF S₀ θ o t w))) (ew (wt ψ j κ (mo o t (S₀.sharp j w))))).fam F) = fun w => (pathMet ψ (g w + ContinuousMap.const _ c)).fam F := funext fun w => by
    have h2 := pathMet_add ψ (nfld ψ b (finF S₀ θ o t w)) (shC ψ j κ (mo o t (S₀.sharp j w)))
    refine (congrArg (fun D : ExtMetric (Space d) => D.fam F) h2.symm).trans (fam_congr hψ.le F fun x hx => ?_)
    have h3 : χ x = 1 := h1 hx
    change (finF S₀ θ o t w x - Real.log b / ψ) + (-(mo o t (S₀.sharp j w) x) + ψ⁻¹ * Real.log ((twoPow (j : ℝ) * κ⁻¹ : PosReal) : ℝ)) = χ x * (finF S₀ θ o t w x - mo o t (S₀.sharp j w) x) + (ψ⁻¹ * Real.log ((twoPow (j : ℝ) * κ⁻¹ : PosReal) : ℝ) - Real.log b / ψ)
    rw [h3]; ring
  rw [e]; exact hm

theorem isCpt_cut (hd : 3 ≤ d) (hW : S₀.W = fun v w => w v) (θ : Bool) {ψ : ℝ} (hψ : 0 < ψ) {o : ℕ → Option (Mollifier d)} {a : ℕ → Scale → ℝ} (ha : ∀ n ε, 0 < a n ε) {ρ : ℕ → ℝ} (ho : ∀ n, Rad (o n) (ρ n)) {t : ℕ → ℝ≥0}
    (ht : Tendsto t atTop atTop) (hρ : Tendsto (fun n => (2 : ℝ) ^ (-(t n : ℝ)) * ρ n) atTop (𝓝 0)) : IsCpt S₀ ψ (cE S₀ θ ψ o a t) (cK a t) where
  reg _ _ _ := pathMet_isLocallyRegular _ _
  low n j := ((continuous_pathFam hψ.le).comp (continuous_nfld ψ _)).measurable.comp (fin_low S₀ θ (o n) (t n - j))
  shift v := by
    obtain ⟨T, hT⟩ := vanish v
    refine ⟨fun n => mo (o n) (t n) (TC v K), mo_tendsto ho hρ _, ?_⟩
    filter_upwards [(NNReal.tendsto_coe_atTop.2 ht).eventually_ge_atTop T] with n hn
    filter_upwards [fin_shift hW θ (o n) v (hT _ hn)] with w h
    rw [cE_zero, cE_zero, h]
    have e : nfld ψ (a n (dep (t n))) (finF S₀ θ (o n) (t n) w + mo (o n) (t n) (TC v K)) = nfld ψ (a n (dep (t n))) (finF S₀ θ (o n) (t n) w) + mo (o n) (t n) (TC v K) := by
      rw [nfld, nfld]; abel
    rw [e, pathMet_add]; rfl
  zoom j := by
    have hj : ∀ᶠ n in atTop, (j : ℝ≥0) ≤ t n := ht.eventually_ge_atTop _
    refine ⟨fun n w => mo (o n) (t n) (S₀.sharp j w), fun n => (measurable_mo _ _).comp (S₀.measurable_sharp _), Eventually.of_forall fun w => mo_tendsto ho hρ _, fun z _ => ?_, fun R hR U hU _ F hF => ?_⟩
    · filter_upwards [hj] with n hn
      filter_upwards [fin_sim hd hW θ (o n) z j hn] with w h
      rw [cE_zero, cK, zoom_path hψ (ha _ _) (ha _ _), cE, h]
    · obtain ⟨δ, hδ, hFδ⟩ := F.isCompact.exists_cthickening_subset_open hU hF
      filter_upwards [hj, hρ.eventually (gt_mem_nhds (half_pos hδ))] with n hn h1
      simp only [cE_zero]
      exact cE_local hd θ hψ (ho n) _ _ hR j hn F hδ hFδ h1.le

end AlmostSureLFPP.Rws
