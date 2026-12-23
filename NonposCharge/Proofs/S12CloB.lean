import NonposCharge.Proofs.S12CloA
import NonposCharge.Proofs.S10LocB
import NonposCharge.Proofs.S10SysA
import NonposCharge.Proofs.S04LawSand

/-!
# Lemma 12.2 (`lem:close`), second part: the limit argument for one outcome

`SwLim D X`: the internal metrics of `D_k` converge to a family in `𝒦(X)`, that is, `D_k → X` in the sense of (10.2).
`path_close` (Steps 2-4 of the text): if `D_k → X` and `E_k → X`, most labels are certified for `(D_k,E_k)`, and `P_k` are `D_k`-paths of bounded length from near `x` to near `y`, then for large `k` there is a subpath
from near `x` to near `y` whose length is, up to `δ`, at least the `E_k`-distance of its endpoints. The text takes a limit of the paths `P_k`; here only the lower bound `SwLim.lower` for the distances is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Clo12
open S10Loc

variable {d : ℕ}

/-- `D_k → X` for the internal metrics on polycubes. -/
def SwLim (D : ℕ → ExtMetric (Space d)) (X : ExtMetric (Space d)) : Prop :=
  ∃ M ∈ sandwichSet X, ∀ F, Tendsto (fun k => (D k).fam F) atTop (𝓝 (M F))

variable {D E : ℕ → ExtMetric (Space d)} {X : ExtMetric (Space d)}

theorem SwLim.comp (h : SwLim D X) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : SwLim (fun k => D (φ k)) X :=
  let ⟨M, hM, h⟩ := h
  ⟨M, hM, fun F => (h F).comp hφ⟩

theorem SwLim.up (h : SwLim D X) (hD : ∀ k, IsLocallyRegular (D k)) (hX : IsLocallyRegular X) {V : Set (Space d)} (hV : IsCompact V)
    (hVc : IsConnected V) {u v : ℕ → Space d} {x y : Space d} (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) {c : ℝ≥0∞} (hc : c < ∞)
    (hle : ∀ k, intDist (D k) V (u k) (v k) ≤ c) : intDist X V x y ≤ c := by
  obtain ⟨M, hM, hlim⟩ := h
  rw [← Sys.outD_famO isOpen_univ hX hV hVc (subset_univ V)]
  refine iSup₂_le fun F hF => ?_
  have hVF : V ⊆ (F.1 : Set (Space d)) := hF.trans interior_subset
  have h1 : ev M F.1 x y ≤ c := ev_le_of_filter hD hlim le_rfl hu hv hc fun c' hc' => Eventually.of_forall fun k =>
    (Bind.intDist_anti _ hVF _ _).trans ((hle k).trans hc'.le)
  obtain ⟨hx0, hy0⟩ := ev_mem (h1.trans_lt hc)
  rw [Sys.evF, dite_eq_left ⟨hx0, hy0⟩]
  refine (hX.fam_apply F.1 _).le.trans ((hM.1 F.1 _).trans ?_)
  rwa [← ev_eq]

/-- A lower bound for the distances of points near `x` and `y`, by a diagonal sequence. -/
theorem SwLim.lower (h : SwLim D X) (hD : ∀ k, IsLocallyRegular (D k)) (hX : IsLocallyRegular X) {V : Set (Space d)} (hV : IsCompact V)
    (hVc : IsConnected V) {x y : Space d} {c : ℝ≥0∞} (hc : c < intDist X V x y) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ p ∈ cbox x r, ∀ q ∈ cbox y r, c < intDist (D k) V p q := by
  by_contra! hcon
  have h1 : ∀ n : ℕ, ∃ᶠ k in atTop, ∃ p ∈ cbox x (1 / ((n : ℝ) + 1)), ∃ q ∈ cbox y (1 / ((n : ℝ) + 1)), intDist (D k) V p q ≤ c := fun n => by
    have h2 := hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    refine h2.mono fun k hk => ?_
    exact hk
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  choose p hp q hq hpq using h2
  have hlim : ∀ (z : Space d) (w : ℕ → Space d), (∀ n : ℕ, w n ∈ cbox z (1 / ((n : ℝ) + 1))) → Tendsto w atTop (𝓝 z) := fun z w hw => by
    have h3 : Tendsto (fun n => (WithLp.ofLp (w n) : Fin d → ℝ)) atTop (𝓝 (WithLp.ofLp z)) := by
      refine tendsto_pi_nhds.2 fun i => tendsto_iff_dist_tendsto_zero.2 ?_
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa [Real.dist_eq] using hw n i) tendsto_one_div_add_atTop_nhds_zero_nat
    exact ((PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).tendsto (WithLp.ofLp z)).comp h3
  exact absurd ((h.comp hφ.tendsto_atTop).up (fun k => hD _) hX hV hVc (hlim x p hp) (hlim y q hq) (hc.trans_le le_top) hpq) (not_le.2 hc)

/-- Recovery sequences in an open neighborhood. -/
theorem SwLim.recover (h : SwLim D X) (hD : ∀ k, IsLocallyRegular (D k)) {V U : Set (Space d)} (hV : IsCompact V) (hVc : IsConnected V)
    (hU : IsOpen U) (hVU : V ⊆ U) {x y : Space d} {c : ℝ≥0∞} (hc : intDist X V x y < c) :
    ∃ u v : ℕ → Space d, Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 y) ∧ ∀ᶠ k in atTop, intDist (D k) U (u k) (v k) < c := by
  obtain ⟨M, hM, hlim⟩ := h
  obtain ⟨F₀, h1, h2, h3⟩ := exists_polycube hV hVc hU hVU
  obtain ⟨F, h4, h5, -⟩ := exists_polycube F₀.isCompact h3 hU h2
  obtain ⟨hx, hy⟩ := intDist_mem (hc.trans_le le_top)
  have hx0 : x ∈ F₀.1 := interior_subset (h1 hx)
  have hy0 : y ∈ F₀.1 := interior_subset (h1 hy)
  have h6 : ev M F x y < c := by
    refine lt_of_le_of_lt ?_ hc
    refine le_trans ?_ (Bind.intDist_anti X (h1.trans interior_subset) x y)
    refine le_trans (le_of_eq ?_) (hM.2 F F₀ h4 (⟨x, hx0⟩, ⟨y, hy0⟩))
    exact ev_eq M (F := F) (⟨x, interior_subset (h4 hx0)⟩, ⟨y, interior_subset (h4 hy0)⟩)
  obtain ⟨u, v, hu, hv, h7⟩ := apr_ev hD hlim (h6.trans_le le_top)
  exact ⟨u, v, hu, hv, (h7 c h6).mono fun k hk => (Bind.intDist_anti _ h5 _ _).trans_lt hk⟩

theorem intDist_le_len_minmax {Y : ExtMetric (Space d)} {U : Set (Space d)} {P : ℝ → Space d} {a b s t : ℝ} (h : Y.IsCurve P a b)
    (hU : MapsTo P (Icc a b) U) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : intDist Y U (P s) (P t) ≤ Y.len P (min s t) (max s t) := by
  rcases le_total s t with hst | hst
  · rw [min_eq_left hst, max_eq_right hst]
    exact NonposCharge.Proofs.intDist_le_len (Bind.isCurve_sub h hs.1 hst ht.2) (hU.mono_left (Icc_subset_Icc hs.1 ht.2))
  · rw [min_eq_right hst, max_eq_left hst, Bind.intDist_comm]
    exact NonposCharge.Proofs.intDist_le_len (Bind.isCurve_sub h ht.1 hst hs.2) (hU.mono_left (Icc_subset_Icc ht.1 hs.2))

theorem path_close (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L J₀ : ℕ) (hDX : SwLim D X) (hEX : SwLim E X)
    (hD : ∀ k, IsLocallyRegular (D k)) (hE : ∀ k, IsLocallyRegular (E k)) (hX : IsLocallyRegular X)
    {κ κ' : ℕ → ℕ → PosReal} {f : ℕ → ℕ → Space d → ℝ} (hf : ∀ k l, Continuous (f k l))
    (hκ : ∀ j, Tendsto (fun k => (κ' k j : ℝ) / κ k j) atTop (𝓝 1)) {V U₀ U : Set (Space d)} (hV : IsCompact V) (hVc : IsConnected V)
    (hU₀ : IsOpen U₀) (hVU : V ⊆ U₀) (hU : U₀ ⊆ U) (hV20 : V ⊆ cbox 0 20)
    (hcert : ∀ k, ∀ J : ℕ, J₀ ≤ J → ∀ x ∈ cbox (0 : Space d) 20,
      (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q (κ k) (κ' k) (f k) (D k) (E k) L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 4 * J)
    {P : ℕ → ℝ → Space d} {a b : ℕ → ℝ} (hP : ∀ k, (D k).IsCurve (P k) (a k) (b k)) (hPV : ∀ k, MapsTo (P k) (Icc (a k) (b k)) V)
    {A : ℝ} (hA : 0 ≤ A) (hlen : ∀ k, (D k).len (P k) (a k) (b k) ≤ ENNReal.ofReal A) {x y : Space d} (hxy : x ≠ y)
    (hx : Tendsto (fun k => P k (a k)) atTop (𝓝 x)) (hy : Tendsto (fun k => P k (b k)) atTop (𝓝 y)) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∀ᶠ k in atTop, ∃ s ∈ Icc (a k) (b k), ∃ s' ∈ Icc (a k) (b k), P k s ∈ cbox x r ∧ P k s' ∈ cbox y r ∧
      intDist (E k) U (P k s) (P k s') ≤ (D k).len (P k) (min s s') (max s s') + ENNReal.ofReal δ := by
  have hma : ∀ k, a k ∈ Icc (a k) (b k) := fun k => left_mem_Icc.2 (hP k).1
  have hmb : ∀ k, b k ∈ Icc (a k) (b k) := fun k => right_mem_Icc.2 (hP k).1
  have hxV : x ∈ V := hV.isClosed.mem_of_tendsto hx (Eventually.of_forall fun k => hPV k (hma k))
  have hyV : y ∈ V := hV.isClosed.mem_of_tendsto hy (Eventually.of_forall fun k => hPV k (hmb k))
  set c := intDist X V x y with hc
  have hcA : c ≤ ENNReal.ofReal A := hDX.up hD hX hV hVc hx hy ENNReal.ofReal_lt_top fun k =>
    (NonposCharge.Proofs.intDist_le_len (hP k) (hPV k)).trans (hlen k)
  have hctop : c ≠ ∞ := (hcA.trans_lt ENNReal.ofReal_lt_top).ne
  have hc0 : c ≠ 0 := fun h => hxy ((X.eq_zero_iff x y).1 (le_antisymm ((le_intDist X V x y).trans h.le) zero_le))
  set e := ENNReal.ofReal (δ / 4) with he
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have he4 : e + e + e + e = ENNReal.ofReal δ := by
    rw [he, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  obtain ⟨r₁, hr₁, hlow⟩ := hDX.lower hD hX hV hVc (ENNReal.sub_lt_self hctop hc0 he0)
  obtain ⟨u, v, hu, hv, hrec⟩ := hEX.recover hE hV hVc hU₀ hVU (ENNReal.lt_add_right hctop he0)
  obtain ⟨r₂, hr₂, hyx⟩ := exists_notMem_obox hxy.symm
  obtain ⟨r₃, hr₃, hsub₃⟩ := exists_supNhd_sub hV hU₀ hVU
  set ρ := min (min r r₁) (min (r₂ / 2) r₃) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hr hr₁) (lt_min (half_pos hr₂) hr₃)
  have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ2 : ρ < r₂ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₂)
  have hρ3 : ρ ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hball : ∀ z ∈ V, cbox z ρ ⊆ U := fun z hz p hp => hU (hsub₃ ⟨z, hz, Bind.cbox_le hp hρ3⟩)
  obtain ⟨Kc, hKc, hj⟩ := join_paths₂ hd hξ q L
  have hpow : Tendsto (fun i : ℕ => 9 * (2 : ℝ) ^ (-(i : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ => (2 : ℝ) ^ (-(i : ℝ))) atTop (𝓝 0) := by
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).congr fun i => ?_
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    simpa using h1.const_mul (9 : ℝ)
  have hdiv : Tendsto (fun J : ℕ => Kc * (12 / (J : ℝ)) * (A + (A + δ / 4))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (12 : ℝ)).const_mul Kc).mul_const (A + (A + δ / 4))
  obtain ⟨J, ⟨h1, h2⟩, h3, h4⟩ := (((hpow.eventually (gt_mem_nhds hρ0)).and (hdiv.eventually (gt_mem_nhds (show 0 < δ / 4 by positivity)))).and
    ((eventually_ge_atTop J₀).and (eventually_ge_atTop 2))).exists
  have hη : (0 : ℝ) < (2 : ℝ) ^ (-(2 * J : ℝ)) := by positivity
  have hκ2 : ∀ᶠ k in atTop, ∀ j, J ≤ j → j ≤ 2 * J → (κ' k j : ℝ) / κ k j ≤ 2 := by
    have : ∀ᶠ k in atTop, ∀ j ∈ Finset.Icc J (2 * J), (κ' k j : ℝ) / κ k j ≤ 2 := (Finset.eventually_all _).2 fun j _ =>
      ((hκ j).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun k hk => hk.le
    exact this.mono fun k hk j h1 h2 => hk j (Finset.mem_Icc.2 ⟨h1, h2⟩)
  have hcx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have hcy : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
  have hxy' : x ∉ obox y r₂ := fun h => hyx (Bind.obox_symm h)
  filter_upwards [hlow, hrec, hκ2, eventually_mem_cbox hx hη, eventually_mem_cbox hy hη, eventually_mem_cbox hu hη, eventually_mem_cbox hv hη,
    eventually_notMem_obox hcx hy hyx hρ2, eventually_notMem_obox hcy hx hxy' hρ2, eventually_notMem_obox hcx hv hyx hρ2,
    eventually_notMem_obox hcy hu hxy' hρ2] with k g1 g2 g3 m1 m2 m3 m4 m5 m6 m7 m8
  obtain ⟨l, P', hl, hP'U, e0, e1, hl', hlip⟩ := exists_unit_path g2
  have hlip' := lip_iff.2 hlip
  have hP' : (E k).IsCurve P' 0 l := ⟨hl, hlip'.continuousOn⟩
  have hlen' : (E k).len P' 0 l ≤ c + e := by
    have := len_le_of_lip hlip'
    rw [sub_zero] at this
    exact this.trans hl'.le
  have hL : (D k).len (P k) (a k) (b k) ≠ ∞ := ((hlen k).trans_lt ENNReal.ofReal_lt_top).ne
  have hL' : (E k).len P' 0 l ≠ ∞ := (hlen'.trans_lt (ENNReal.add_lt_top.2 ⟨hctop.lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have m0 : (0 : ℝ) ∈ Icc 0 l := left_mem_Icc.2 hl
  have ml : l ∈ Icc 0 l := right_mem_Icc.2 hl
  have hsmall : ENNReal.ofReal (Kc * (12 / J)) * ((D k).len (P k) (a k) (b k) + (E k).len P' 0 l) ≤ e := by
    have k1 : (D k).len (P k) (a k) (b k) + (E k).len P' 0 l ≤ ENNReal.ofReal (A + (A + δ / 4)) := by
      rw [ENNReal.ofReal_add hA (by positivity), ENNReal.ofReal_add hA (by positivity)]
      exact add_le_add (hlen k) (hlen'.trans (add_le_add hcA le_rfl))
    refine (mul_le_mul' le_rfl k1).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2.le
  obtain ⟨s, hs, t, ht, hst⟩ := hj J h4 (κ k) (κ' k) (f k) (D k) (E k) (hf k) (hD k) (hE k) g3 x (hcert k J h3 x (hV20 hxV)) ρ h1.le
    (P k) P' (a k) (b k) 0 l (hP k) hL hP' hL' ⟨_, hma k, m1⟩ ⟨_, hmb k, m5⟩ ⟨0, m0, e0 ▸ m3⟩ ⟨l, ml, e1 ▸ m7⟩
  obtain ⟨s', hs', t', ht', hst'⟩ := hj J h4 (κ k) (κ' k) (f k) (D k) (E k) (hf k) (hD k) (hE k) g3 y (hcert k J h3 y (hV20 hyV)) ρ h1.le
    (P k) P' (a k) (b k) 0 l (hP k) hL hP' hL' ⟨_, hmb k, m2⟩ ⟨_, hma k, m6⟩ ⟨l, ml, e1 ▸ m4⟩ ⟨0, m0, e0 ▸ m8⟩
  have n1 := hst.trans hsmall
  have n2 := hst'.trans hsmall
  have hetop : e < ∞ := ENNReal.ofReal_lt_top
  have q1 := (intDist_mem (n1.trans_lt hetop)).1
  have q2 := (intDist_mem (n2.trans_lt hetop)).1
  refine ⟨s, hs, s', hs', Bind.cbox_le q1 hρr, Bind.cbox_le q2 hρr, ?_⟩
  have n3 : c ≤ (D k).len (P k) (min s s') (max s s') + e := by
    have := (g1 _ (Bind.cbox_le q1 hρ1) _ (Bind.cbox_le q2 hρ1)).le.trans (intDist_le_len_minmax (hP k) (hPV k) hs hs')
    exact tsub_le_iff_right.1 this
  calc intDist (E k) U (P k s) (P k s')
      ≤ intDist (E k) U (P k s) (P' t) + (intDist (E k) U (P' t) (P' t') + intDist (E k) U (P' t') (P k s')) :=
        (Bind.intDist_triangle _ _ _ (P' t) _).trans (add_le_add le_rfl (Bind.intDist_triangle _ _ _ _ _))
    _ ≤ e + ((c + e) + e) := by
        refine add_le_add ((Bind.intDist_anti _ (hball x hxV) _ _).trans n1) (add_le_add ?_ ?_)
        · exact (Bind.intDist_le_len_sub hP' (hP'U.mono_right hU) ht ht').trans hlen'
        · rw [Bind.intDist_comm]; exact (Bind.intDist_anti _ (hball y hyV) _ _).trans n2
    _ ≤ e + (((D k).len (P k) (min s s') (max s s') + e + e) + e) := by gcongr
    _ = (D k).len (P k) (min s s') (max s s') + (e + e + e + e) := by ring
    _ = _ := by rw [he4]

end NonposCharge.Proofs.Clo12
