import AlmostSureLFPP.MixCore

/-!
# Step B4, tools: connected shells, mesh points, one good level in the original coordinates

`tauEv_of`: the conclusion of B4 for one pair of metrics, with all constants; `good_near`: if not all levels are bad at the mesh points, there is a good shell near every point of `A_1(0)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Mix
open Skel
variable {d : ℕ}

/-! ### Sets -/

theorem isConnected_ann (hd : 2 ≤ d) {α β : ℝ} (hα : 0 ≤ α) (h : α < β) : IsConnected {x : Space d | α < sup 0 x ∧ sup 0 x < β} := by
  have h1 : 1 < Module.rank ℝ (Fin d → ℝ) := by rw [rank_fin_fun]; exact_mod_cast hd
  have h2 : IsConnected (Ioo α β ×ˢ Metric.sphere (0 : Fin d → ℝ) 1) := (isConnected_Ioo h).prod (isConnected_sphere h1 0 zero_le_one)
  have h3 : Continuous fun p : ℝ × (Fin d → ℝ) => (WithLp.toLp 2 (p.1 • p.2) : Space d) := (PiLp.continuous_toLp 2 _).comp (continuous_fst.smul continuous_snd)
  convert h2.image _ h3.continuousOn using 1
  ext x
  have hs : ∀ y : Space d, sup 0 y = ‖(WithLp.ofLp y : Fin d → ℝ)‖ := fun y => by unfold sup; congr 1; funext i; simp
  constructor
  · rintro ⟨h4, h5⟩
    have h6 : 0 < sup 0 x := hα.trans_lt h4
    refine ⟨(sup 0 x, (sup 0 x)⁻¹ • WithLp.ofLp x), ⟨⟨h4, h5⟩, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg h6.le, ← hs, inv_mul_cancel₀ h6.ne']
    · simp only [smul_smul, mul_inv_cancel₀ h6.ne', one_smul]
  · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    have h6 : sup 0 (WithLp.toLp 2 (t • u) : Space d) = t := by
      rw [hs, WithLp.ofLp_toLp, norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_of_nonneg (hα.trans ht.1.le)]
    exact ⟨by rw [h6]; exact ht.1, by rw [h6]; exact ht.2⟩

theorem isConnected_buf (hd : 2 ≤ d) : IsConnected (buf (0 : Space d) 1) := by
  convert isConnected_ann (d := d) hd (α := 3 / 4) (β := 9 / 4) (by norm_num) (by norm_num) using 1
  ext x; rw [mem_buf_iff one_pos]; simp

theorem isConnected_bufS (hd : 2 ≤ d) : IsConnected (bufS d) := by
  convert isConnected_ann (d := d) hd (α := 1 / 4) (β := 9 / 4) (by norm_num) (by norm_num) using 1
  ext x; exact mem_bufS_iff

theorem isOpen_bufS : IsOpen (bufS d) := (HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (isCompact_cbox _ _).isClosed

theorem halfPt_mem (hd : 2 ≤ d) : halfPt d ∈ bufS d := by
  refine mem_bufS_iff.2 ⟨?_, sup_halfPt.trans_lt (by norm_num)⟩
  have := norm_le_pi_norm (fun i => halfPt d i - (0 : Space d) i) ⟨0, by omega⟩
  refine lt_of_lt_of_le ?_ this
  simp [halfPt]; norm_num

/-- a mesh point close to a given point -/
theorem exists_mesh (m : ℕ) (x : Space d) : ∃ z ∈ mesh d m, sup z x ≤ (2 : ℝ) ^ (-(m : ℝ)) / 200 := by
  set h : ℝ := (2 : ℝ) ^ (-(m : ℝ)) / 100 with hh
  have h0 : 0 < h := by positivity
  refine ⟨WithLp.toLp 2 fun i => round (x i / h) * h, ⟨fun i => round (x i / h), fun i => rfl⟩, (mem_cbox_iff (by positivity)).1 fun i => ?_⟩
  have h1 := abs_sub_round (x i / h)
  have h2 : x i - round (x i / h) * h = (x i / h - round (x i / h)) * h := by field_simp
  change |x i - round (x i / h) * h| ≤ _
  rw [h2, abs_mul, abs_of_pos h0]
  have : (2 : ℝ) ^ (-(m : ℝ)) / 200 = 1 / 2 * h := by rw [hh]; ring
  rw [this]
  gcongr

/-! ### A good level in the original coordinates -/

theorem mixed_mono_ratio {F G : ExtMetric (Space d)} {z : Space d} {r κ κ' C ρ : ℝ} (h : MixedContact F G κ z r C ρ) (hκ : κ ≤ κ') : MixedContact F G κ' z r C ρ := fun _ _ _ _ _ _ h1 h2 =>
  (h _ _ _ _ _ _ h1 h2).trans (by gcongr)

/-- the package at the level `j`, without the units -/
theorem of_at {ψ q v Λ' κ : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (hv : 0 ≤ v) {D T : ExtMetric (Space d)} {z : Space d} {j : ℕ} (h : (Tst.pkg Λ').At ψ q a v D T z j) (h1 : kap ψ q a v j ≤ κ) (h2 : (kap ψ q a v j)⁻¹ ≤ κ) :
    Contact D z (rad j) Λ' ∧ Contact T z (rad j) Λ' ∧ MixedContact D T κ z (rad j) Λ' (gap (v / 2)) ∧ MixedContact T D κ z (rad j) Λ' (gap (v / 2)) := by
  obtain ⟨c, h⟩ := h
  have h : PkgEv (affMet (uD ψ q j c)⁻¹ (rad j) z D) (affMet (uT ψ a v j c)⁻¹ (rad j) z T) Λ' (gap (v - j)) := h
  have e0 : affE (rad j) z 0 = z := by simp [affE_apply]
  have hg : (rad j : ℝ) * gap (v - j) ≤ gap (v / 2) := gap_level.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  have hD : (0 : ℝ) < uD ψ q j c := (uD ψ q j c).2
  have hT : (0 : ℝ) < uT ψ a v j c := (uT ψ a v j c).2
  have hk := uT_div_uD (ψ := ψ) (q := q) (v := v) (c := c) ha j
  have e1 : (((uT ψ a v j c)⁻¹ : PosReal) : ℝ) / ((uD ψ q j c)⁻¹ : PosReal) * kap ψ q a v j = 1 := by
    rw [← hk, Positive.coe_inv, Positive.coe_inv]; field_simp
  have e2 : (((uD ψ q j c)⁻¹ : PosReal) : ℝ) / ((uT ψ a v j c)⁻¹ : PosReal) * (kap ψ q a v j)⁻¹ = 1 := by
    rw [← hk, Positive.coe_inv, Positive.coe_inv]; field_simp
  have c1 := contact_aff.1 h.half_D.contact
  have c2 := contact_aff.1 h.half_T.contact
  have c3 := h.toT
  have c4 := h.toD
  rw [← e1] at c3
  rw [← e2] at c4
  have c3 := mixedContact_aff.1 c3
  have c4 := mixedContact_aff.1 c4
  rw [e0, mul_one] at c1 c2
  rw [e0, e1, mul_one] at c3
  rw [e0, e2, mul_one] at c4
  exact ⟨c1, c2, mixed_mono_ratio (c3.mono le_rfl hg) h1, mixed_mono_ratio (c4.mono le_rfl hg) h2⟩

/-- the ratios at the levels `j ≤ m` are bounded above and below, if the units are -/
theorem kap_bound {ψ q v A₁ : ℝ} {a : Scale → ℝ} (hA : 1 ≤ A₁) {j m : ℕ} (hj : j ≤ m) (h1 : A₁⁻¹ * (2 : ℝ) ^ (-(A₁ * j)) ≤ sT a v j) (h2 : sT a v j ≤ A₁ * (2 : ℝ) ^ (A₁ * j)) :
    kap ψ q a v j ≤ A₁ * (2 : ℝ) ^ (A₁ * m) * (2 : ℝ) ^ (|ψ * q| * m) ∧ (kap ψ q a v j)⁻¹ ≤ A₁ * (2 : ℝ) ^ (A₁ * m) * (2 : ℝ) ^ (|ψ * q| * m) := by
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hr : (0 : ℝ) < rad j := (rad j).2
  have e : kap ψ q a v j = (2 : ℝ) ^ (ψ * q * j) * sT a v j := by
    have e1 : (rad j : ℝ) ^ (-(ψ * q)) = (2 : ℝ) ^ (ψ * q * j) := by
      change ((2 : ℝ) ^ (-(j : ℝ))) ^ (-(ψ * q)) = _
      rw [← Real.rpow_mul two_pos.le]; congr 1; ring
    rw [kap, sT, ← e1, sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]; ring
  have p1 : (2 : ℝ) ^ (A₁ * j) ≤ (2 : ℝ) ^ (A₁ * m) := Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
  have p2 : (2 : ℝ) ^ (ψ * q * j) ≤ (2 : ℝ) ^ (|ψ * q| * m) := Real.rpow_le_rpow_of_exponent_le one_le_two ((mul_le_mul_of_nonneg_right (le_abs_self _) hj0).trans (by gcongr))
  have p3 : ((2 : ℝ) ^ (ψ * q * j))⁻¹ ≤ (2 : ℝ) ^ (|ψ * q| * m) := by
    rw [← Real.rpow_neg two_pos.le, ← neg_mul]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two ((mul_le_mul_of_nonneg_right (neg_le_abs _) hj0).trans (by gcongr))
  have hs : 0 < sT a v j := lt_of_lt_of_le (by positivity) h1
  have p4 : (sT a v j)⁻¹ ≤ A₁ * (2 : ℝ) ^ (A₁ * j) := by
    have := inv_anti₀ (by positivity) h1
    rwa [mul_inv, inv_inv, Real.rpow_neg two_pos.le, inv_inv] at this
  rw [e]
  constructor
  · rw [mul_comm]; gcongr; exact h2.trans (by gcongr)
  · rw [mul_inv, mul_comm]; gcongr; exact p4.trans (by gcongr)

theorem eucCont_pathMet (ψ : ℝ) (φ : C(Space d, ℝ)) : EucCont (pathMet ψ φ) := fun _ _ _ hP _ => (S11.continuous_contExtMetric_val _).comp_continuousOn hP.2

/-! ### The theorem -/

/-- the deterministic conclusion, with all constants -/
theorem tauEv_of {D T : ExtMetric (Space d)} (hD : EucCont D) (hT : EucCont T) {K : ℕ} (hK : 0 < K) {r₀ κ C ρ H₀ H τ : ℝ} (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hH₀ : 0 ≤ H₀) (hκ : 0 ≤ κ)
    (hs : ∀ x ∈ shl (0 : Space d) 1, ∃ (z : Space d) (r : ℝ), r₀ ≤ r ∧ 18 * K * r ≤ 1 ∧ sup z x ≤ r / 20 ∧ Contact D z r C ∧ Contact T z r C ∧ MixedContact D T κ z r C ρ ∧ MixedContact T D κ z r C ρ)
    (h1 : ∀ x ∈ shl (0 : Space d) 1, ∀ y ∈ shl (0 : Space d) 1, intSetDist D (buf 0 1) (cbox x (r₀ / 4)) (cbox y (r₀ / 4)) ≤ ENNReal.ofReal H₀ ∧ intSetDist T (buf 0 1) (cbox x (r₀ / 4)) (cbox y (r₀ / 4)) ≤ ENNReal.ofReal H₀)
    (h2 : ∀ y ∈ shl (0 : Space d) 1, intSetDist D (bufS d) (cbox (halfPt d) (r₀ / 4)) (cbox y (r₀ / 4)) ≤ ENNReal.ofReal H₀ ∧ intSetDist T (bufS d) (cbox (halfPt d) (r₀ / 4)) (cbox y (r₀ / 4)) ≤ ENNReal.ofReal H₀)
    (hH : (1 + 2 * C) * (H₀ + 1) + C * κ ≤ H) (hτ : C ≤ τ * K) : TauEv D T H τ ρ := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hCκ : 0 ≤ C * κ := mul_nonneg hC hκ
  have hH1 : (1 + 2 * C) * (H₀ + 1) ≤ H := by linarith
  have hH2 : C * κ ≤ H * K := by
    have : 0 ≤ (1 + 2 * C) * (H₀ + 1) := by positivity
    nlinarith
  have hη : 4 * (r₀ / 4) ≤ r₀ := by linarith
  have hη0 : 0 ≤ r₀ / 4 := by positivity
  have hdd : Shells D D K r₀ 1 C 0 := fun x hx => by obtain ⟨z, r, g1, g2, g3, g4, -⟩ := hs x hx; exact ⟨z, r, g1, g2, g3, g4, g4.mixed le_rfl⟩
  have htt : Shells T T K r₀ 1 C 0 := fun x hx => by obtain ⟨z, r, g1, g2, g3, -, g4, -⟩ := hs x hx; exact ⟨z, r, g1, g2, g3, g4, g4.mixed le_rfl⟩
  have hdt : Shells D T K r₀ κ C ρ := fun x hx => by obtain ⟨z, r, g1, g2, g3, -, g4, g5, -⟩ := hs x hx; exact ⟨z, r, g1, g2, g3, g4, g5⟩
  have htd : Shells T D K r₀ κ C ρ := fun x hx => by obtain ⟨z, r, g1, g2, g3, g4, -, -, g5⟩ := hs x hx; exact ⟨z, r, g1, g2, g3, g4, g5⟩
  exact
    { dd := tau_of hD hD hK hr₀ hC hη0 hη hH₀ hdd (fun x hx y hy => (h1 x hx y hy).1) hH1 hτ (by linarith)
      tt := tau_of hT hT hK hr₀ hC hη0 hη hH₀ htt (fun x hx y hy => (h1 x hx y hy).2) hH1 hτ (by linarith)
      dt := tau_of hD hT hK hr₀ hC hη0 hη hH₀ hdt (fun x hx y hy => (h1 x hx y hy).2) hH1 hτ hH2
      td := tau_of hT hD hK hr₀ hC hη0 hη hH₀ htd (fun x hx y hy => (h1 x hx y hy).1) hH1 hτ hH2
      sdt := start_of hD hT hK hr₀ hC hη0 hη hH₀ hdt (fun y hy => (h2 y hy).2) hH1 hH2
      std := start_of hT hD hK hr₀ hC hη0 hη hH₀ htd (fun y hy => (h2 y hy).1) hH1 hH2 }

/-- the levels `[m, 2m]` are deep and many enough -/
theorem exists_level (K : ℕ) (C p : ℝ) (hp : 0 < p) : ∃ m : ℕ, 1 ≤ m ∧ 18 * K * (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 ∧ C * (2 : ℝ) ^ (-(1 * ((2 * m : ℕ) : ℝ))) ≤ p := by
  have h0 : Tendsto (fun m : ℕ => (2 : ℝ) ^ (-(m : ℝ))) atTop (𝓝 0) := (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun m : ℕ => 18 * (K : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) atTop (𝓝 0) := by simpa using h0.const_mul (18 * (K : ℝ))
  have h2 : Tendsto (fun m : ℕ => C * (2 : ℝ) ^ (-(1 * ((2 * m : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' two_pos
    have h4 := (h0.comp h3).const_mul C
    rw [mul_zero] at h4
    exact h4.congr fun m => by simp only [Function.comp_apply, one_mul]
  obtain ⟨m, h3, h4, h5⟩ := ((eventually_ge_atTop 1).and ((h1.eventually (Iic_mem_nhds one_pos)).and (h2.eventually (Iic_mem_nhds hp)))).exists
  exact ⟨m, h3, h4, h5⟩

/-- if at every mesh point at most half of the levels `[m, 2m]` are bad, there is a good shell near every point -/
theorem good_near {ψ q v A₁ Λ' : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (hv : 0 ≤ v) (hA : 1 ≤ A₁) {D T : ExtMetric (Space d)} {K m : ℕ} (hK : 18 * K * (2 : ℝ) ^ (-(m : ℝ)) ≤ 1)
    (hun : ∀ j : ℕ, j ≤ 2 * m → A₁⁻¹ * (2 : ℝ) ^ (-(A₁ * j)) ≤ sT a v j ∧ sT a v j ≤ A₁ * (2 : ℝ) ^ (A₁ * j))
    (hc : ∀ z ∈ mesh d (2 * m) ∩ cbox 0 3, ({j | j ∈ Finset.Icc m (2 * m) ∧ ¬ (Tst.pkg Λ').At ψ q a v D T z j}.ncard : ℝ) ≤ 1 / 2 * (Finset.Icc m (2 * m)).card) :
    ∀ x ∈ shl (0 : Space d) 1, ∃ (z : Space d) (r : ℝ), (2 : ℝ) ^ (-((2 * m : ℕ) : ℝ)) ≤ r ∧ 18 * K * r ≤ 1 ∧ sup z x ≤ r / 20 ∧ Contact D z r Λ' ∧ Contact T z r Λ' ∧
      MixedContact D T (A₁ * (2 : ℝ) ^ (A₁ * ((2 * m : ℕ) : ℝ)) * (2 : ℝ) ^ (|ψ * q| * ((2 * m : ℕ) : ℝ))) z r Λ' (gap (v / 2)) ∧
      MixedContact T D (A₁ * (2 : ℝ) ^ (A₁ * ((2 * m : ℕ) : ℝ)) * (2 : ℝ) ^ (|ψ * q| * ((2 * m : ℕ) : ℝ))) z r Λ' (gap (v / 2)) := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ := exists_mesh (2 * m) x
  have hx2 := (mem_shl_iff one_pos).1 hx
  have hr1 : (2 : ℝ) ^ (-((2 * m : ℕ) : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg _))
  have hz3 : z ∈ cbox 0 3 := (mem_cbox_iff (by norm_num)).2 (by
    have t1 := sup_triangle z x 0
    have t2 := sup_comm x z
    linarith [hx2.2])
  have hbad := hc z ⟨hz, hz3⟩
  have hcard : (Finset.Icc m (2 * m)).card = m + 1 := by rw [Nat.card_Icc]; omega
  obtain ⟨j, hj, hgood⟩ : ∃ j ∈ Finset.Icc m (2 * m), (Tst.pkg Λ').At ψ q a v D T z j := by
    by_contra! hno
    have hset : {j | j ∈ Finset.Icc m (2 * m) ∧ ¬ (Tst.pkg Λ').At ψ q a v D T z j} = (Finset.Icc m (2 * m) : Finset ℕ) := by
      ext j; exact ⟨fun h => h.1, fun h => ⟨h, hno j h⟩⟩
    rw [hset, ncard_coe_finset, hcard] at hbad
    push_cast at hbad
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hj' := Finset.mem_Icc.1 hj
  have hu := hun j hj'.2
  have hkb := kap_bound (ψ := ψ) (q := q) hA hj'.2 hu.1 hu.2
  obtain ⟨c1, c2, c3, c4⟩ := of_at ha hv hgood hkb.1 hkb.2
  have r1 : (2 : ℝ) ^ (-((2 * m : ℕ) : ℝ)) ≤ rad j := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hj'.2))
  have r2 : (rad j : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hj'.1))
  have hr : (0 : ℝ) < rad j := (rad j).2
  exact ⟨z, rad j, r1, le_trans (by gcongr) hK, by linarith, c1, c2, c3, c4⟩

end AlmostSureLFPP.Mix
