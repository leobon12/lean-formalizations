import AllChargeCovariance.CloSw
import NonposCharge.Proofs.S12CloD

/-!
# One-sided form of the limit argument

Near the boundary of the window the pulled-back metrics `M_k` do not converge to `X`, but only the LOWER direction is needed for them: `Up D X` says that a bound for `D_k(u_k, v_k; V)`, `u_k → x`, `v_k → y`,
passes to `X(x, y; V)`, along every subsequence. `path_close` and `not_far` are the statements of `NonposCharge` (`S12CloB`, `S12CloC`) with `Up D X` in place of `SwLim D X`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace AllChargeCovariance.Den
open NonposCharge.Proofs.S10Loc
open NonposCharge.Proofs.Clo12 hiding path_close not_far continuous_affE

variable {d : ℕ} {D E : ℕ → ExtMetric (Space d)} {X : ExtMetric (Space d)}

/-- Upper bounds for `D_k(·,·;V)` pass to `X(·,·;V)`. -/
def Up (D : ℕ → ExtMetric (Space d)) (X : ExtMetric (Space d)) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ {V : Set (Space d)}, IsCompact V → IsConnected V → ∀ {u v : ℕ → Space d} {x y : Space d}, Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y) →
    ∀ {c : ℝ≥0∞}, c < ∞ → (∀ k, intDist (D (φ k)) V (u k) (v k) ≤ c) → intDist X V x y ≤ c

theorem Up.comp (h : Up D X) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Up (fun k => D (φ k)) X := fun χ hχ _ hV hVc _ _ _ _ hu hv _ hc hle =>
  h (φ ∘ χ) (hφ.comp hχ) hV hVc hu hv hc hle

/-- A lower bound for the distances of points near `x` and `y`, by a diagonal sequence. -/
theorem Up.lower (h : Up D X) {V : Set (Space d)} (hV : IsCompact V)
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
  exact absurd (h φ hφ.tendsto_atTop hV hVc (hlim x p hp) (hlim y q hq) (hc.trans_le le_top) hpq) (not_le.2 hc)

theorem path_close (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L J₀ : ℕ) (hDX : Up D X) (hEX : SwLim E X)
    (hD : ∀ k, IsLocallyRegular (D k)) (hE : ∀ k, IsLocallyRegular (E k))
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
  have hcA : c ≤ ENNReal.ofReal A := hDX id tendsto_id hV hVc hx hy ENNReal.ofReal_lt_top fun k =>
    (NonposCharge.Proofs.intDist_le_len (hP k) (hPV k)).trans (hlen k)
  have hctop : c ≠ ∞ := (hcA.trans_lt ENNReal.ofReal_lt_top).ne
  have hc0 : c ≠ 0 := fun h => hxy ((X.eq_zero_iff x y).1 (le_antisymm ((le_intDist X V x y).trans h.le) zero_le))
  set e := ENNReal.ofReal (δ / 4) with he
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have he4 : e + e + e + e = ENNReal.ofReal δ := by
    rw [he, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  obtain ⟨r₁, hr₁, hlow⟩ := hDX.lower hV hVc (ENNReal.sub_lt_self hctop hc0 he0)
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

theorem not_far (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L J₀ : ℕ) {D E : ℕ → ExtMetric (Space d)} {X : ExtMetric (Space d)}
    (hDX : Up D X) (hEX : SwLim E X)
    (hD : ∀ k, IsLocallyRegular (D k)) (hE : ∀ k, IsLocallyRegular (E k))
    {κ κ' : ℕ → ℕ → PosReal} {κ₀ : ℕ → PosReal} {f : ℕ → ℕ → Space d → ℝ} (hf : ∀ k l, Continuous (f k l))
    (hκ : ∀ j, Tendsto (fun k => κ k j) atTop (𝓝 (κ₀ j))) (hκ' : ∀ j, Tendsto (fun k => κ' k j) atTop (𝓝 (κ₀ j)))
    (hcert : ∀ k, ∀ J : ℕ, J₀ ≤ J → ∀ x ∈ cbox (0 : Space d) 20,
      (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q (κ k) (κ' k) (f k) (D k) (E k) L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 4 * J)
    {b : ℕ} {m : ℝ} (hm : ∀ k, |f k b 0| ≤ m) {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε)
    (hfar : ∀ k, IsFar ε A (labelMet ξ (κ k) (f k) (D k) 0 b) (labelMet ξ (κ' k) (f k) (E k) 0 b)) : False := by
  obtain ⟨⟨S, hS, hSk⟩, -⟩ := unit_bounds hξ (hκ b) hm
  obtain ⟨-, S', hS', hSk'⟩ := unit_bounds hξ (hκ' b) hm
  choose Q a c hQ hQR hQa hQc hlen hfar using hfar
  set r : PosReal := twoPow (-(b : ℝ)) with hr
  have hr0 : (0 : ℝ) < r := r.2
  have hr1 : (r : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  have hma : ∀ k, a k ∈ Icc (a k) (c k) := fun k => left_mem_Icc.2 (hQ k).1
  have hmc : ∀ k, c k ∈ Icc (a k) (c k) := fun k => right_mem_Icc.2 (hQ k).1
  have hRc : IsCompact (ringR : Set (Space d)) := (NonposCharge.isCompact_cbox (0 : Space d) 8).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)
  -- the lengths
  have hl : ∀ k s s', (D k).len (affE r 0 ∘ Q k) s s' =
      ENNReal.ofReal (unitAt ξ (κ k) (f k) 0 b) * (labelMet ξ (κ k) (f k) (D k) 0 b).len (Q k) s s' := fun k s s' => by
    rw [labelMet, affMet_len, ← mul_assoc, ← Nor.ofReal_mul, mul_inv_cancel, Positive.val_one, ENNReal.ofReal_one, one_mul]
  have hA0 : 0 ≤ S * A := by positivity
  have hlenA : ∀ k, (D k).len (affE r 0 ∘ Q k) (a k) (c k) ≤ ENNReal.ofReal (S * A) := fun k => by
    rw [hl, ENNReal.ofReal_mul hS.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hSk k)) (hlen k)
  -- limits of the endpoints
  obtain ⟨⟨x, y⟩, -, φ, hφ, hxy⟩ := (hRc.prod hRc).tendsto_subseq (x := fun k => (Q k (a k), Q k (c k))) fun k =>
    ⟨hQR k (hma k), hQR k (hmc k)⟩
  have hx : Tendsto (fun k => Q (φ k) (a (φ k))) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hxy
  have hy : Tendsto (fun k => Q (φ k) (c (φ k))) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hxy
  have hx4 : x ∈ cbox (0 : Space d) 4 := (HigherDimLFPP.DGZ.isClosed_cbox _ _).mem_of_tendsto hx (Eventually.of_forall fun k => (hQa _).1)
  have hy8 : y ∉ obox (0 : Space d) 8 :=
    (HigherDimLFPP.DGZ.isOpen_obox (0 : Space d) 8).isClosed_compl.mem_of_tendsto hy (Eventually.of_forall fun k => (hQc _).2)
  have hne : affE r 0 x ≠ affE r 0 y := fun h => hy8 ((affE r 0).injective h ▸ fun i => (hx4 i).trans_lt (by norm_num))
  have hφt := hφ.tendsto_atTop
  have hrat : ∀ j, Tendsto (fun k => (κ' (φ k) j : ℝ) / κ (φ k) j) atTop (𝓝 1) := fun j => by
    have h1 := ((continuous_subtype_val.tendsto _).comp ((hκ' j).comp hφt)).div ((continuous_subtype_val.tendsto _).comp ((hκ j).comp hφt)) (κ₀ j).2.ne'
    rwa [div_self (κ₀ j).2.ne'] at h1
  have hrat' : Tendsto (fun k => (κ (φ k) b : ℝ) / κ' (φ k) b) atTop (𝓝 1) := by
    have h1 := ((continuous_subtype_val.tendsto _).comp ((hκ b).comp hφt)).div ((continuous_subtype_val.tendsto _).comp ((hκ' b).comp hφt)) (κ₀ b).2.ne'
    rwa [div_self (κ₀ b).2.ne'] at h1
  have hsub1 : (ringR : Set (Space d)) ⊆ obox 0 9 \ cbox 0 3 := fun p hp =>
    ⟨fun i => (hp.1 i).trans_lt (by norm_num), fun h => hp.2 fun i => (h i).trans_lt (by norm_num)⟩
  have hsub2 : (obox 0 9 \ cbox 0 3 : Set (Space d)) ⊆ ringU := fun p hp =>
    ⟨fun i => (hp.1 i).le, fun h => hp.2 fun i => (h i).le⟩
  have key := path_close hd hξ q L J₀ (hDX.comp hφt) (hEX.comp hφt) (fun k => hD _) (fun k => hE _) (κ := fun k => κ (φ k)) (κ' := fun k => κ' (φ k))
    (f := fun k => f (φ k)) (fun k => hf _) hrat (V := affE r 0 '' ringR) (U₀ := affE r 0 '' (obox 0 9 \ cbox 0 3)) (U := affE r 0 '' ringU)
    (hRc.image (continuous_affE r 0)) ((isConnected_shell_S11Fin (by omega) (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 8)).image _ (continuous_affE r 0).continuousOn)
    (isOpen_image_affE r 0 ((HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (HigherDimLFPP.DGZ.isClosed_cbox _ _))) (image_mono hsub1) (image_mono hsub2)
    (by
      rintro _ ⟨p, hp, rfl⟩
      have h1 : affE r 0 p ∈ cbox (0 : Space d) (8 * r) := affE_mem_cbox.2 hp.1
      exact Bind.cbox_le h1 (by linarith))
    (fun k => hcert _) (P := fun k => affE r 0 ∘ Q (φ k)) (a := fun k => a (φ k)) (b := fun k => c (φ k))
    (fun k => isCurve_of_affMet (hQ _)) (fun k t ht => ⟨_, hQR _ ht, rfl⟩) hA0 (fun k => hlenA _) hne
    (((continuous_affE r 0).tendsto x).comp hx) (((continuous_affE r 0).tendsto y).comp hy) (δ := ε * S' / 2) (by positivity) hr0
  obtain ⟨k, ⟨s, hs, s', hs', hsx, hsy, hle⟩, hratk⟩ := (key.and (hrat'.eventually (gt_mem_nhds (show 1 < 1 + ε / (2 * A) by
    have : 0 < ε / (2 * A) := by positivity
    linarith)))).exists
  set n := φ k with hn
  -- the endpoints
  have near : ∀ p z : Space d, affE r 0 p ∈ cbox (affE r 0 z) r → p ∈ cbox z 1 := fun p z h i => by
    have h1 := h i
    rw [affE_coord, affE_coord, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hr0] at h1
    exact le_of_mul_le_mul_left (by linarith) hr0
  have h5 : Q n s ∈ cbox (0 : Space d) 5 := Bind.cbox_le (Bind.cbox_trans (near _ _ hsx) hx4) (by norm_num)
  have h7 : Q n s' ∉ obox (0 : Space d) 7 := Bind.notMem_obox_of_near (near _ _ hsy) hy8 (by norm_num)
  have hfar' : (labelMet ξ (κ n) (f n) (D n) 0 b).len (Q n) (min s s') (max s s') + ENNReal.ofReal ε <
      intDist (labelMet ξ (κ' n) (f n) (E n) 0 b) ringU (Q n s) (Q n s') := by
    rcases le_total s s' with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact hfar n s s' hs.1 h hs'.2 (Or.inl ⟨h5, h7⟩)
    · rw [min_eq_right h, max_eq_left h, Bind.intDist_comm]
      exact hfar n s' s hs'.1 h hs.2 (Or.inr ⟨h5, h7⟩)
  set ℓ := (labelMet ξ (κ n) (f n) (D n) 0 b).len (Q n) (min s s') (max s s') with hℓ
  have hℓA : ℓ ≤ ENNReal.ofReal A := (Bind.len_mono _ _ (le_min hs.1 hs'.1) (max_le hs.2 hs'.2)).trans (hlen n)
  have hle' : intDist (E n) (affE r 0 '' ringU) (affE r 0 (Q n s)) (affE r 0 (Q n s')) ≤
      ENNReal.ofReal (unitAt ξ (κ n) (f n) 0 b) * ℓ + ENNReal.ofReal (ε * S' / 2) := by
    rw [← hl]; exact hle
  rw [labelMet, affMet_intDist] at hfar'
  have h8 := hfar'.trans_le (mul_le_mul' le_rfl hle')
  lift ℓ to ℝ≥0 using (hℓA.trans_lt ENNReal.ofReal_lt_top).ne with t
  have htA : (t : ℝ) ≤ A := by
    rw [← ENNReal.ofReal_coe_nnreal] at hℓA
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hℓA
  set u : PosReal := unitAt ξ (κ n) (f n) 0 b with hu
  set u' : PosReal := unitAt ξ (κ' n) (f n) 0 b with hu'
  have hu0 : (0 : ℝ) < u := u.2
  have hu0' : (0 : ℝ) < u' := u'.2
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hu0.le, ← ENNReal.ofReal_add t.coe_nonneg hε.le,
    ← ENNReal.ofReal_add (mul_nonneg hu0.le t.coe_nonneg) (by positivity), ← ENNReal.ofReal_mul (u'⁻¹).2.le, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg t.coe_nonneg hε.le),
    Positive.coe_inv] at h8
  have e1 : (u : ℝ) = κ n b / κ' n b * u' := by
    have k1 := (κ n b).2.ne'; have k2 := (κ' n b).2.ne'
    rw [hu, hu']
    simp only [unitAt, Positive.val_mul]
    field_simp
  have e2 : (u' : ℝ)⁻¹ * (u * t + ε * S' / 2) = κ n b / κ' n b * t + (u' : ℝ)⁻¹ * S' * (ε / 2) := by
    rw [e1]; field_simp
  rw [e2] at h8
  have e3 : (u' : ℝ)⁻¹ * S' ≤ 1 := by
    rw [inv_mul_le_iff₀ hu0', mul_one]; exact hSk' n
  have e4 : (κ n b : ℝ) / κ' n b * t ≤ (1 + ε / (2 * A)) * t := mul_le_mul_of_nonneg_right hratk.le t.2
  have e5 : ε / (2 * A) * t ≤ ε / 2 := by
    calc ε / (2 * A) * t ≤ ε / (2 * A) * A := mul_le_mul_of_nonneg_left htA (by positivity)
      _ = ε / 2 := by field_simp
  have e6 : (u' : ℝ)⁻¹ * S' * (ε / 2) ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right e3 (by positivity)
  linarith

end AllChargeCovariance.Den
