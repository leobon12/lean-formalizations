import NonposCharge.Proofs.S10CrtA

/-!
# Proposition 10.5 (`prop:canonsystem`), part `PartCert`

Certificates with margins at the label `(0,b)` pass to the limit. `connect_limit`, `cubes_limit`, `coarse_limit` are (C3), (C4), (C5) for one metric; `part_cert` is the target.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Crt
open S10Can S10Loc

variable {d : ℕ}

private theorem p2 (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos two_pos _

theorem isCompact_of_cubeUnion {l : ℕ} {T : Set (Space d)} (hT : IsCubeUnion l T) {r : ℝ} (hr : 0 ≤ r) (h : supNhd T r ⊆ annA) : IsCompact T := by
  obtain ⟨F, rfl⟩ := hT
  exact Cor.isCompact_annA.of_isClosed_subset (F.finite_toSet.isClosed_biUnion fun _ _ => isClosed_gridCube _ _) ((subset_supNhd _ hr).trans h)

/-- The right side of (C3) and (C4). -/
theorem tendsto_rhs (B : ℝ≥0∞) (L : ℕ) {u v : ℕ → ℝ≥0∞} {u₀ v₀ : ℝ≥0∞} (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k => B + L * (u k + v k)) atTop (𝓝 (B + L * (u₀ + v₀))) :=
  tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (hu.add hv) (Or.inr (ENNReal.natCast_ne_top L)))

section Limit

variable {ξ q : ℝ} {L b : ℕ} {κ : ℕ → ℕ → PosReal} {κ₀ : ℕ → PosReal} {f : ℕ → ℕ → C(Space d, ℝ)} {f₀ : ℕ → C(Space d, ℝ)}
  {E : ℕ → ExtMetric (Space d)} {E₀ : ExtMetric (Space d)} {n : ℕ → ℕ}
  (hκ : Tendsto (fun k => κ k b) atTop (𝓝 (κ₀ b))) (hf : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (f₀ i)))
  (hg : GRec ξ q (fun k => labelEta (fun i => (f k i : Space d → ℝ)) 0 b) (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b))
  (hE : EpiLim E E₀) (hn : Tendsto n atTop atTop)
  (hc : ∀ k, LabelCertifiedM ξ q (κ k) (κ k) (fun i => (f k i : Space d → ℝ)) (E k) (E k) L (n k) 0 b)

include hn in
theorem crt_level_le (l : ℕ) : ∀ᶠ k in atTop, (l : ℕ∞) ≤ (n k : ℕ∞) :=
  (hn.eventually (eventually_ge_atTop l)).mono fun _ h => by exact_mod_cast h

include hκ hf hE in
/-- The upper bounds at the label `(0,b)`. -/
theorem label_up {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {V : Set (Space d)} (hV : IsCompact V) (hVc : IsConnected V) {x y : ℕ → Space d} {x₀ y₀ : Space d} {c : ℕ → ℝ≥0∞} {c₀ : ℝ≥0∞}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) (hc : Tendsto c atTop (𝓝 c₀))
    (h : ∀ᶠ k in atTop, intDist (labelMet ξ (κ (φ k)) (fun i => (f (φ k) i : Space d → ℝ)) (E (φ k)) 0 b) V (x k) (y k) ≤ c k) :
    intDist (labelMet ξ κ₀ (fun i => (f₀ i : Space d → ℝ)) E₀ 0 b) V x₀ y₀ ≤ c₀ :=
  lab_up hE (s := fun k => unitAt ξ (κ k) (fun i => (f k i : Space d → ℝ)) 0 b) (tendsto_unit hf hκ) _ _ hφ hV hVc hx hy hc h.frequently

include hκ hf hg hE hn hc in
/-- (C3) -/
theorem connect_limit {l : ℕ} (hl : L ≤ l) {T : Set (Space d)} (hT : IsCubeUnion l T) (hTc : IsConnected T)
    (hTA : supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA) {x y : Space d} (hx : x ∈ T) (hy : y ∈ T) :
    intDist (labelMet ξ κ₀ (fun i => (f₀ i : Space d → ℝ)) E₀ 0 b) (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) x y ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * (gFun ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) ⊤ l x +
        gFun ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) ⊤ l y) := by
  obtain ⟨X, u, hX, hu⟩ := recover hf hg x
  obtain ⟨Y, v, hY, hv⟩ := recover hf hg y
  have hh : (0 : ℝ) ≤ 1 / 2 * (2 : ℝ) ^ (-(l : ℝ) / 2) := by linarith [p2 (-(l : ℝ) / 2)]
  refine (intDist_anti _ (supNhd_mono T (by linarith [p2 (-(l : ℝ) / 2)] : 1 / 2 * (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ _)) x y).trans ?_
  refine label_up hκ hf hE strictMono_id (Bind.isCompact_supNhd (isCompact_of_cubeUnion hT (p2 _).le hTA) _) (Apx.isConnected_supNhd hTc hh) hX hY
    (tendsto_rhs _ L (hu l).1 (hv l).1) ?_
  filter_upwards [crt_level_le hn l, eventually_mem_cbox hX (p2 (-(l : ℝ))), eventually_mem_cbox hY (p2 (-(l : ℝ)))] with k h1 h2 h3
  exact ((hc k).connect l hl h1 T hT hTc hTA _ ⟨x, hx, h2⟩ _ ⟨y, hy, h3⟩).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add ((hu l).2 k _) ((hv l).2 k _))))

include hκ hf hE hn hc in
/-- (C5) -/
theorem coarse_limit {l : ℕ} (hl : L ≤ l) {T : Set (Space d)} (hT : IsCubeUnion l T) (hTc : IsConnected T)
    (hTA : supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA) {x y : Space d} (hx : x ∈ T) (hy : y ∈ T) :
    intSetDist (labelMet ξ κ₀ (fun i => (f₀ i : Space d → ℝ)) E₀ 0 b) (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) (cbox x ((2 : ℝ) ^ (-(l : ℝ) / 2)))
      (cbox y ((2 : ℝ) ^ (-(l : ℝ) / 2))) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) := by
  set ρ : ℝ := (2 : ℝ) ^ (-(l : ℝ) / 2) with hρ
  have hρ0 : 0 < ρ := p2 _
  have hh : (0 : ℝ) ≤ 1 / 2 * ρ := by linarith
  set B : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) with hB
  have h1 : ∀ k : ℕ, ∃ p : Space d × Space d, p ∈ cbox x (1 / 2 * ρ) ×ˢ cbox y (1 / 2 * ρ) ∧ ((l : ℕ∞) ≤ (n k : ℕ∞) →
      intDist (labelMet ξ (κ k) (fun i => (f k i : Space d → ℝ)) (E k) 0 b) (supNhd T (1 / 2 * ρ)) p.1 p.2 ≤ B + ((k : ℝ≥0∞) + 1)⁻¹) := fun k => by
    by_cases hk : (l : ℕ∞) ≤ (n k : ℕ∞)
    · have h2 := (hc k).coarse l hl hk T hT hTc hTA x (subset_supNhd T (p2 _).le hx) y (subset_supNhd T (p2 _).le hy)
      have h3 := h2.trans_lt (ENNReal.lt_add_right (ENNReal.ofReal_ne_top (r := (2 : ℝ) ^ ((L : ℝ) * l)))
        (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)))
      simp only [intSetDist, iInf_lt_iff] at h3
      obtain ⟨a, ha, a', ha', h4⟩ := h3
      exact ⟨(a, a'), ⟨ha, ha'⟩, fun _ => h4.le⟩
    · exact ⟨(x, y), ⟨Bind.self_mem_cbox x hh, Bind.self_mem_cbox y hh⟩, fun h => absurd h hk⟩
  choose p hp hp' using h1
  obtain ⟨p₀, hp₀, φ, hφ, hlim⟩ := ((Sys.isCompact_cbox x (1 / 2 * ρ)).prod (Sys.isCompact_cbox y (1 / 2 * ρ))).tendsto_subseq hp
  have hle : 1 / 2 * ρ ≤ ρ := by linarith
  refine (iInf₂_le p₀.1 (cbox_mono x hle hp₀.1)).trans ((iInf₂_le p₀.2 (cbox_mono y hle hp₀.2)).trans ?_)
  refine (intDist_anti _ (supNhd_mono T hle) _ _).trans ?_
  have hz : Tendsto (fun k : ℕ => B + ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 B) := by
    have h5 : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      simpa only [Nat.cast_add, Nat.cast_one] using this
    simpa only [add_zero] using tendsto_const_nhds (x := B) |>.add h5
  refine label_up hκ hf hE hφ (Bind.isCompact_supNhd (isCompact_of_cubeUnion hT (p2 _).le hTA) _) (Apx.isConnected_supNhd hTc hh)
    ((continuous_fst.tendsto p₀).comp hlim) ((continuous_snd.tendsto p₀).comp hlim) (hz.comp hφ.tendsto_atTop) ?_
  filter_upwards [hφ.tendsto_atTop.eventually (crt_level_le hn l)] with k hk
  exact hp' (φ k) hk

include hκ hf hg hE hn hc in
/-- (C4) -/
theorem cubes_limit {l j : ℕ} (hl : L ≤ l) (hlj : l ≤ j) {r : ℝ} {v : Space d} (hr : (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ r)
    (hrA : cbox v (r + (2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA) {x y : Space d} (hx : x ∈ cbox v r) (hy : y ∈ cbox v r) :
    ∃ x' ∈ cbox v r, ∃ y' ∈ cbox v r,
      intDist (labelMet ξ κ₀ (fun i => (f₀ i : Space d → ℝ)) E₀ 0 b) (cbox x ((2 : ℝ) ^ (-(j : ℝ) / 2))) x x' ≤
        L * gFun ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) ⊤ j x ∧
      intDist (labelMet ξ κ₀ (fun i => (f₀ i : Space d → ℝ)) E₀ 0 b) (cbox y ((2 : ℝ) ^ (-(j : ℝ) / 2))) y y' ≤
        L * gFun ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) ⊤ j y ∧
      intDist (labelMet ξ κ₀ (fun i => (f₀ i : Space d → ℝ)) E₀ 0 b) (cbox v (r - (2 : ℝ) ^ (5 - (j : ℝ)))) x' y' ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * (gFun ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) ⊤ l x +
          gFun ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) ⊤ l y) := by
  obtain ⟨X, u, hX, hu⟩ := recover hf hg x
  obtain ⟨Y, w, hY, hw⟩ := recover hf hg y
  set ρ : ℝ := (2 : ℝ) ^ (-(j : ℝ) / 2) with hρ
  have hρ0 : 0 < ρ := p2 _
  set B : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) with hB
  let G : ℕ → Prop := fun k => (j : ℕ∞) ≤ (n k : ℕ∞) ∧ X k ∈ cbox x ((2 : ℝ) ^ (-(j : ℝ))) ∧ Y k ∈ cbox y ((2 : ℝ) ^ (-(j : ℝ)))
  have hG : ∀ᶠ k in atTop, G k := (crt_level_le hn j).and ((eventually_mem_cbox hX (p2 _)).and (eventually_mem_cbox hY (p2 _)))
  have h1 : ∀ k : ℕ, ∃ p : Space d × Space d, p ∈ cbox v r ×ˢ cbox v r ∧ (G k →
      intDist (labelMet ξ (κ k) (fun i => (f k i : Space d → ℝ)) (E k) 0 b) (cbox (X k) (1 / 2 * ρ)) (X k) p.1 ≤ L * u j k ∧
      intDist (labelMet ξ (κ k) (fun i => (f k i : Space d → ℝ)) (E k) 0 b) (cbox (Y k) (1 / 2 * ρ)) (Y k) p.2 ≤ L * w j k ∧
      intDist (labelMet ξ (κ k) (fun i => (f k i : Space d → ℝ)) (E k) 0 b) (cbox v (r - (2 : ℝ) ^ (6 - (j : ℝ)))) p.1 p.2 ≤ B + L * (u l k + w l k)) := fun k => by
    by_cases hk : G k
    · obtain ⟨a, ha, a', ha', h2, h3, h4⟩ := (hc k).cubes l j hl hlj hk.1 r v hr hrA (X k) (Bind.cbox_le (Bind.cbox_trans hk.2.1 hx) (add_comm _ _).le)
        (Y k) (Bind.cbox_le (Bind.cbox_trans hk.2.2 hy) (add_comm _ _).le)
      exact ⟨(a, a'), ⟨ha, ha'⟩, fun _ => ⟨h2.trans (mul_le_mul' le_rfl ((hu j).2 k _)), h3.trans (mul_le_mul' le_rfl ((hw j).2 k _)),
        h4.trans (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add ((hu l).2 k _) ((hw l).2 k _))))⟩⟩
    · exact ⟨(x, y), ⟨hx, hy⟩, fun h => absurd h hk⟩
  choose p hp hp' using h1
  obtain ⟨p₀, hp₀, φ, hφ, hlim⟩ := ((Sys.isCompact_cbox v r).prod (Sys.isCompact_cbox v r)).tendsto_subseq hp
  have hφt := hφ.tendsto_atTop
  have hl1 : Tendsto (fun k => (p (φ k)).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hlim
  have hl2 : Tendsto (fun k => (p (φ k)).2) atTop (𝓝 p₀.2) := (continuous_snd.tendsto p₀).comp hlim
  have hLt : (L : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top L
  -- the bounds in the small cubes, for cubes of radius `3ρ/4`
  have near : ∀ {Z Z' : ℕ → Space d} {z z' : Space d} {a : ℕ → ℝ≥0∞} {a₀ : ℝ≥0∞}, Tendsto Z atTop (𝓝 z) → Tendsto Z' atTop (𝓝 z') → Tendsto a atTop (𝓝 a₀) →
      (∀ᶠ k in atTop, intDist (labelMet ξ (κ (φ k)) (fun i => (f (φ k) i : Space d → ℝ)) (E (φ k)) 0 b) (cbox (Z k) (1 / 2 * ρ)) (Z k) (Z' k) ≤ a k) →
      intDist (labelMet ξ κ₀ (fun i => (f₀ i : Space d → ℝ)) E₀ 0 b) (cbox z ρ) z z' ≤ a₀ := fun {Z Z' z z' a a₀} hZ hZ' ha h => by
    refine (intDist_anti _ (cbox_mono z (by linarith : 3 / 4 * ρ ≤ ρ)) _ _).trans ?_
    refine label_up hκ hf hE hφ (Sys.isCompact_cbox z _) (Sys.isConnected_cbox z (by linarith)) hZ hZ' ha ?_
    filter_upwards [h, eventually_mem_cbox hZ (by linarith : 0 < 1 / 4 * ρ)] with k h2 h3
    exact (intDist_anti _ (Bind.cbox_sub_cbox h3 (by linarith)) _ _).trans h2
  have hGφ := hφt.eventually hG
  refine ⟨p₀.1, hp₀.1, p₀.2, hp₀.2, near (hX.comp hφt) hl1 (ENNReal.Tendsto.const_mul ((hu j).1.comp hφt) (Or.inr hLt)) (hGφ.mono fun k hk => (hp' _ hk).1),
    near (hY.comp hφt) hl2 (ENNReal.Tendsto.const_mul ((hw j).1.comp hφt) (Or.inr hLt)) (hGφ.mono fun k hk => (hp' _ hk).2.1), ?_⟩
  have hrhs := tendsto_rhs B L ((hu l).1.comp hφt) ((hw l).1.comp hφt)
  rcases eq_top_or_lt_top (B + L * (gFun ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) ⊤ l x + gFun ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) ⊤ l y)) with h0 | h0
  · rw [h0]; exact le_top
  have h56 : r - (2 : ℝ) ^ (6 - (j : ℝ)) ≤ r - (2 : ℝ) ^ (5 - (j : ℝ)) :=
    sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) _
  -- the inner cube is not empty, since the distances are finite
  obtain ⟨k, hk, hk'⟩ := (hGφ.and (hrhs.eventually (gt_mem_nhds h0))).exists
  have hne : (cbox v (r - (2 : ℝ) ^ (6 - (j : ℝ)))).Nonempty := ⟨_, (intDist_mem ((hp' _ hk).2.2.trans_lt hk')).1⟩
  refine (intDist_anti _ (cbox_mono v h56) _ _).trans ?_
  exact label_up hκ hf hE hφ (Sys.isCompact_cbox v _) ((convex_cbox v _).isConnected hne) hl1 hl2 hrhs (hGφ.mono fun k hk => (hp' _ hk).2.2)

end Limit

end NonposCharge.Proofs.S10Crt

namespace NonposCharge.Proofs.S10Can
open S10Crt S10Loc

/-- **Part `PartCert`** of Proposition 10.5: the certificates with margins pass to the limit. -/
theorem part_cert {d : ℕ} {ξ : ℝ} : PartCert d ξ := by
  intro _ _ q L b κ κ' κ₀ κ₀' f f₀ D E D₀ E₀ n n' hκ hκ' hf hg _ _ _ _ hD hE hn hn' hcD hcE
  have low : ∀ {κ : ℕ → ℕ → PosReal} {κ₀ : ℕ → PosReal} {D : ℕ → ExtMetric (Space d)} {D₀ : ExtMetric (Space d)} {n : ℕ → ℕ},
      Tendsto (fun k => κ k b) atTop (𝓝 (κ₀ b)) → EpiLim D D₀ → Tendsto n atTop atTop →
      (∀ k, LabelCertifiedM ξ q (κ k) (κ k) (fun i => f k i) (D k) (D k) L (n k) 0 b) → ∀ l : ℕ, L ≤ l → ∀ x ∈ annA, ∀ y ∈ annA, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
        ENNReal.ofReal ((L : ℝ)⁻¹ * uFun ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) l x) ≤ intDist (labelMet ξ κ₀ (fun i => (f₀ i : Space d → ℝ)) D₀ 0 b) annA x y :=
    fun {κ κ₀ D D₀ n} hκ hD hn hc l hl x hx y _ hxy => (lower_limit hf hκ hD ((crt_level_le hn l).mono fun k hk x hx y hy => (hc k).lower l hl hk _ (Or.inl rfl) x hx y hy)
      x hx.1 y hxy).trans (le_intDist _ _ _ _)
  exact {
    one_le := (hcD 0).one_le
    bound := fun i hi x hx => le_of_tendsto (tendsto_labelEta hf b i tendsto_const_nhds).abs (Eventually.of_forall fun k => (hcD k).bound i hi x (annA_subset hx))
    lower := fun l hl _ X hX x hx y hy hxy => by
      rcases hX with rfl | rfl
      · exact low hκ hD hn hcD l hl x hx y hy hxy
      · exact low hκ' hE hn' hcE l hl x hx y hy hxy
    connect := fun l hl _ T hT hTc hTA x hx y hy => connect_limit hκ' hf hg hE hn' hcE hl hT hTc hTA hx hy
    cubes := fun l j hl hlj _ r v hr hrA x hx y hy => cubes_limit hκ' hf hg hE hn' hcE hl hlj hr hrA hx hy
    coarse := fun l hl _ T hT hTc hTA x hx y hy => coarse_limit hκ' hf hE hn' hcE hl hT hTc hTA hx hy }

end NonposCharge.Proofs.S10Can
