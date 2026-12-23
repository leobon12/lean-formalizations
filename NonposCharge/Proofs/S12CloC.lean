import NonposCharge.Proofs.S12CloB
import NonposCharge.Proofs.S11MarA
import NonposCharge.Checks.S12

/-!
# Lemma 12.2 (`lem:close`), third part: no far pairs in the limit

`not_far`: if `D_k → X`, `E_k → X`, `κ_j`, `κ'_j` have the same limits, most labels are certified and `H_b(0)` is bounded, then the pairs `(D̂_k^{0,b}, Ê_k^{0,b})` are not all in `𝒩_{ε,A}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Clo12
open S10Loc

variable {d : ℕ}

theorem continuous_affE (r : PosReal) (z : Space d) : Continuous (affE r z) :=
  continuous_const.add (continuous_id.const_smul (r : ℝ))

theorem isOpen_image_affE (r : PosReal) (z : Space d) {U : Set (Space d)} (hU : IsOpen U) : IsOpen (affE r z '' U) := by
  rw [Equiv.image_eq_preimage_symm]
  refine hU.preimage ?_
  change Continuous fun y : Space d => (r : ℝ)⁻¹ • (y - z)
  fun_prop

/-- Bounds for the units. -/
theorem unit_bounds {ξ : ℝ} (hξ : 0 < ξ) {κ : ℕ → ℕ → PosReal} {κ₀ : PosReal} {b : ℕ} (hκ : Tendsto (fun k => κ k b) atTop (𝓝 κ₀))
    {f : ℕ → ℕ → Space d → ℝ} {m : ℝ} (hm : ∀ k, |f k b 0| ≤ m) :
    (∃ S : ℝ, 0 < S ∧ ∀ k, (unitAt ξ (κ k) (f k) 0 b : ℝ) ≤ S) ∧ ∃ S : ℝ, 0 < S ∧ ∀ k, S ≤ (unitAt ξ (κ k) (f k) 0 b : ℝ) := by
  have h1 : Tendsto (fun k => ((κ k b : PosReal) : ℝ)) atTop (𝓝 κ₀) := (continuous_subtype_val.tendsto _).comp hκ
  have h2 := h1.inv₀ κ₀.2.ne'
  obtain ⟨M, hM⟩ := h1.bddAbove_range
  obtain ⟨M', hM'⟩ := h2.bddAbove_range
  have hM1 : ∀ k, (κ k b : ℝ) ≤ M := fun k => hM ⟨k, rfl⟩
  have hM2 : ∀ k, (κ k b : ℝ)⁻¹ ≤ M' := fun k => hM' ⟨k, rfl⟩
  have hM0 : 0 < M := (κ 0 b).2.trans_le (hM1 0)
  have hM0' : 0 < M' := (inv_pos.2 (κ 0 b).2).trans_le (hM2 0)
  have h2b : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℝ)) := by positivity
  have hu : ∀ k, (unitAt ξ (κ k) (f k) 0 b : ℝ) = (2 : ℝ) ^ (-(b : ℝ)) * κ k b * Real.exp (ξ * f k b 0) := fun k => rfl
  refine ⟨⟨(2 : ℝ) ^ (-(b : ℝ)) * M * Real.exp (ξ * m), by positivity, fun k => ?_⟩,
    ⟨(2 : ℝ) ^ (-(b : ℝ)) * M'⁻¹ * Real.exp (ξ * -m), by positivity, fun k => ?_⟩⟩
  · rw [hu]
    have := (abs_le.1 (hm k)).2
    have h3 := (κ k b).2
    gcongr
    exact hM1 k
  · rw [hu]
    have := (abs_le.1 (hm k)).1
    have h3 : M'⁻¹ ≤ κ k b := inv_le_of_inv_le₀ (κ k b).2 (hM2 k)
    have h4 := (κ k b).2
    gcongr

theorem not_far (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L J₀ : ℕ) {D E : ℕ → ExtMetric (Space d)} {X : ExtMetric (Space d)}
    (hDX : SwLim D X) (hEX : SwLim E X)
    (hD : ∀ k, IsLocallyRegular (D k)) (hE : ∀ k, IsLocallyRegular (E k)) (hX : IsLocallyRegular X)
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
  have hRc : IsCompact (ringR : Set (Space d)) := (isCompact_cbox (0 : Space d) 8).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)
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
  have key := path_close hd hξ q L J₀ (hDX.comp hφt) (hEX.comp hφt) (fun k => hD _) (fun k => hE _) hX (κ := fun k => κ (φ k)) (κ' := fun k => κ' (φ k))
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

end NonposCharge.Proofs.Clo12
