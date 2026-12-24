import AlmostSureLFPP.FstExit

/-!
# Step J2, part 2: one step of the induction, and the theorem

Stage: a time `s` and a point `y` within `ρ` of `P(s)` with `G`-distance `< 2HKL + (2HK/θ) len_F P[a,s]` from a fixed start point `p₀`, in `M_{10R₀}(P)`. While `P(b)` is not close to `P(s)`, a shell which is balanced for the rest of `P`
and for the `G`-curve from `y` to `p₀` gives a later stage: the `G`-curve loses `≥ θ len_G A`, the join costs `≤ τ len_G A + 2HK len_F P'`, and `P` advances by `≥ θ len_F P'` and by `≥ μ_F`. So `C = 2H(1 + 1/θ)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Fst
variable {d : ℕ}

theorem exists_of_intSetDist_lt {F : ExtMetric (Space d)} {U A B : Set (Space d)} {c : ℝ≥0∞} (h : intSetDist F U A B < c) : ∃ x ∈ A, ∃ y ∈ B, intDist F U x y < c := by
  simp only [intSetDist, iInf_lt_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, hx, y, hy, h⟩

theorem halfPt_near (z : Space d) {R : ℝ} (hR : 0 ≤ R) : z + R • halfPt d ∈ cbox z (R / 2) := fun i => by
  have h : (z + R • halfPt d) i - z i = R * (if i.1 = 0 then 1 / 2 else 0) := by simp [halfPt]
  rw [h]
  split_ifs
  · rw [abs_of_nonneg (by positivity)]; linarith
  · simp; linarith

/-- **One step.** -/
theorem step {F G : ExtMetric (Space d)} (hF : EucCont F) (hG : EucCont G) {P : ℝ → Space d} {s b : ℝ} {U : Set (Space d)} (hP : FinCurve F U P s b) {θ τ ρ r₀ c B μF μG : ℝ} {n : ℕ} (hθ : 0 < θ) (hθ1 : θ < 1) (hτ0 : 0 ≤ τ) (hτ : τ ≤ θ)
    (hρ : ρ ≤ r₀ / 20) (hr₀ : 0 < r₀) (hc : 0 < c) (hμF : 0 < μF) (hμG : 0 < μG)
    (hwF : ∀ (Q : ℝ → Space d) (s t : ℝ), FinCurve F U Q s t → Wide Q s t (r₀ / 2) → ENNReal.ofReal μF ≤ F.len Q s t)
    (hwG : ∀ (Q : ℝ → Space d) (s t : ℝ), FinCurve G U Q s t → Wide Q s t (r₀ / 2) → ENNReal.ofReal μG ≤ G.len Q s t)
    (hnF : (F.len P s b).toReal ≤ μF * θ⁻¹ ^ n) (hnG : B ≤ μG * θ⁻¹ ^ n) {z : Space d} (hz : z ∈ cbox (P s) (r₀ / 20)) {S : Finset ℝ} (hcard : 2 * n + 1 ≤ S.card)
    (hS : ∀ r ∈ S, r₀ ≤ r ∧ JoinAt F G z r ρ τ c ∧ obox z (9 / 4 * r) ⊆ U) (hsep : ∀ r ∈ S, ∀ r' ∈ S, r < r' → 100 * r ≤ r') {p₀ y : Space d} (hb : ∀ r ∈ S, P b ∉ obox z (2 * r)) (hp : ∀ r ∈ S, p₀ ∉ obox z (2 * r))
    (hy : y ∈ cbox (P s) ρ) (hd : intDist G U y p₀ < ENNReal.ofReal B) :
    ∃ s' ∈ Icc s b, ∃ y' ∈ cbox (P s') ρ, μF ≤ (F.len P s s').toReal ∧ intDist G U y' p₀ < ENNReal.ofReal (B + 2 * c / θ * (F.len P s s').toReal) := by
  classical
  obtain ⟨l, R, hl, hRU, hR0, hRl, hlB, hlip⟩ := exists_unit_path hd
  have hlB : l < B := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl).1 hlB
  have hRlip : LipschitzOnWith 1 (G.pt ∘ R) (Icc 0 l) := lip_iff.2 hlip
  have hRc : G.IsCurve R 0 l := ⟨hl, hRlip.continuousOn⟩
  have hRlen : G.len R 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip hRlip
  have hRfin : G.len R 0 l ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRlen
  have hRlen' : (G.len R 0 l).toReal ≤ l := ENNReal.toReal_le_of_le_ofReal hl hRlen
  obtain ⟨B₁, hB₁, h₁⟩ := balanced hF hP.curve hP.finite hθ hθ1 hμF hr₀ (fun i => (cbox_comm hz i).trans (by linarith)) (fun r hr => (hS r hr).1) hsep hb
    (fun t ht hw => hwF P s t ⟨Bind.isCurve_sub hP.curve le_rfl ht.1 ht.2, ne_top_of_le_ne_top hP.finite (Bind.len_mono F P le_rfl ht.2), fun x hx => hP.mapsTo ⟨hx.1, hx.2.trans ht.2⟩⟩ hw) hnF
  obtain ⟨B₂, hB₂, h₂⟩ := balanced hG hRc hRfin hθ hθ1 hμG hr₀ (z := z) (hR0 ▸ cbox_tri hy (cbox_comm hz) (by linarith)) (fun r hr => (hS r hr).1) hsep (fun r hr => hRl ▸ hp r hr)
    (fun t ht hw => hwG R 0 t ⟨Bind.isCurve_sub hRc le_rfl ht.1 ht.2, ne_top_of_le_ne_top hRfin (Bind.len_mono G R le_rfl ht.2), fun x hx => hRU ⟨hx.1, hx.2.trans ht.2⟩⟩ hw) (hRlen'.trans (hlB.le.trans hnG))
  obtain ⟨r, hr, hrB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) (lt_of_le_of_lt (Finset.card_union_le _ _) (by omega))
  rw [Finset.mem_union, not_or] at hrB
  obtain ⟨u, v, hu, huv, hv, hA, hbal, hμ⟩ := h₁ r hr hrB.1
  obtain ⟨u', v', hu', huv', hv', hA', hbal', -⟩ := h₂ r hr hrB.2
  obtain ⟨-, hJ, hUr⟩ := hS r hr
  have hfF : ∀ {x x'}, s ≤ x → x' ≤ b → F.len P x x' ≠ ∞ := fun h h' => ne_top_of_le_ne_top hP.finite (Bind.len_mono F P h h')
  have hfG : ∀ {x x'}, 0 ≤ x → x' ≤ l → G.len R x x' ≠ ∞ := fun h h' => ne_top_of_le_ne_top hRfin (Bind.len_mono G R h h')
  have h3 : (F.len P s u).toReal ≤ (F.len P s v).toReal := ENNReal.toReal_mono (hfF le_rfl hv) (Bind.len_mono F P le_rfl huv)
  have h4 : intSetDist G (buf z r) (tr R u' v') (nb ρ (tr P u v)) < ENNReal.ofReal (τ * (G.len R 0 v').toReal + 2 * c * (F.len P s v).toReal) := by
    refine (hJ P u v R u' v' hA hA').trans_lt ?_
    have h5 : ENNReal.ofReal τ * G.len R u' v' + ENNReal.ofReal c * F.len P u v ≤ ENNReal.ofReal (τ * (G.len R 0 v').toReal + c * (F.len P s v).toReal) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hτ0, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal (hfG le_rfl hv'), ENNReal.ofReal_toReal (hfF le_rfl hv)]
      gcongr
      · exact Bind.len_mono G R hu' le_rfl
      · exact Bind.len_mono F P hu le_rfl
    refine h5.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_)
    have : 0 < c * (F.len P s v).toReal := mul_pos hc (by linarith)
    linarith
  obtain ⟨_, ⟨w, hw, rfl⟩, y', ⟨_, ⟨s', hs', rfl⟩, hy'⟩, h6⟩ := exists_of_intSetDist_lt h4
  have hs1 : s ≤ s' := hu.trans hs'.1
  have hs2 : s' ≤ b := hs'.2.trans hv
  have hw0 : 0 ≤ w := hu'.trans hw.1
  have hwl : w ≤ l := hw.2.trans hv'
  have h7 : (F.len P s u).toReal ≤ (F.len P s s').toReal := ENNReal.toReal_mono (hfF le_rfl hs2) (Bind.len_mono F P le_rfl hs'.1)
  refine ⟨s', ⟨hs1, hs2⟩, y', hy', hμ.trans h7, ?_⟩
  have h8 : intDist G U y' (R w) < ENNReal.ofReal (τ * (G.len R 0 v').toReal + 2 * c * (F.len P s v).toReal) := by
    rw [Bind.intDist_comm]
    exact (Bind.intDist_anti G (sdiff_subset.trans hUr) _ _).trans_lt h6
  have h9 : intDist G U (R w) p₀ ≤ ENNReal.ofReal (l - (G.len R 0 u').toReal) := by
    rw [← hRl]
    refine (Proofs.intDist_le_len (Bind.isCurve_sub hRc hw0 hwl le_rfl) (hRU.mono_left (Icc_subset_Icc_left hw0))).trans ?_
    rw [← ENNReal.ofReal_toReal (hfG hw0 le_rfl)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h10 := congrArg ENNReal.toReal (G.len_add R hw0 hwl)
    rw [ENNReal.toReal_add (hfG le_rfl hwl) (hfG hw0 le_rfl)] at h10
    have h11 : (G.len R 0 u').toReal ≤ (G.len R 0 w).toReal := ENNReal.toReal_mono (hfG le_rfl hwl) (Bind.len_mono G R le_rfl hw.1)
    linarith
  have h12 : (G.len R 0 u').toReal ≤ l := (ENNReal.toReal_mono hRfin (Bind.len_mono G R le_rfl (huv'.trans hv'))).trans hRlen'
  have h13 : 2 * c * (F.len P s v).toReal ≤ 2 * c / θ * (F.len P s s').toReal := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
    have : 2 * c * (θ * (F.len P s v).toReal) ≤ 2 * c * (F.len P s s').toReal := by gcongr; exact hbal.trans h7
    linarith
  refine ((Bind.intDist_triangle G U y' (R w) p₀).trans (add_le_add h8.le h9)).trans_lt ?_
  rw [← ENNReal.ofReal_add (by positivity) (by linarith)]
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg (by positivity) (by linarith))).2 ?_
  have h14 : τ * (G.len R 0 v').toReal ≤ θ * (G.len R 0 v').toReal := by gcongr
  linarith

/-- **Step J2 (first comparison)**, with `C = 2H(1 + 1/θ)`. -/
theorem main : Skel.StJ2 d := by
  intro _ θ H hθ hθ1 hH
  refine ⟨2 * H * (1 + 1 / θ), by positivity, ?_⟩
  intro F G hF hG P a b hP K τ ρ r₀ r₁ R₀ μF μG n hK hτ0 hτ hρ0 hρ hr₀ hr01 hR hμF hμG hwF hwG hnF hnG hJ hSt
  have hab := hP.curve.1
  have hR₀ : 0 < R₀ := by linarith
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hbm : b ∈ Icc a b := right_mem_Icc.2 hab
  by_cases hfar : P b ∈ cbox (P a) (10 * R₀)
  · refine ⟨fun _ => P a, 0, 0, ⟨le_rfl, continuousOn_const⟩, fun i => by simp; linarith, cbox_comm hfar, ?_, by simp⟩
    rintro _ ⟨t, -, rfl⟩
    exact self_subset_nb (by linarith) _ (mem_image_of_mem _ ha)
  set U := nb (10 * R₀) (tr P a b) with hU
  have hPU : FinCurve F U P a b := ⟨hP.curve, hP.finite, fun t ht => self_subset_nb (by linarith) _ (mem_image_of_mem _ ht)⟩
  have hsubU : ∀ {s : ℝ}, s ∈ Icc a b → ∀ {x : Space d}, x ∈ cbox (P s) (10 * R₀) → x ∈ U := fun hs _ hx => ⟨_, mem_image_of_mem _ hs, hx⟩
  set L := (F.len P a b).toReal with hLdef
  have hL : F.len P a b = ENNReal.ofReal L := (ENNReal.ofReal_toReal hP.finite).symm
  have hLμ : μF ≤ L := (ENNReal.ofReal_le_iff_le_toReal hP.finite).1 (hwF P a b hPU ⟨a, ha, b, hbm, fun h => hfar fun i => (h i).le.trans (by linarith)⟩)
  have hLpos : 0 < L := hμF.trans_le hLμ
  have hfin : ∀ {x x'}, a ≤ x → x' ≤ b → F.len P x x' ≠ ∞ := fun h h' => ne_top_of_le_ne_top hP.finite (Bind.len_mono F P h h')
  have hleL : ∀ {x x'}, a ≤ x → x' ≤ b → (F.len P x x').toReal ≤ L := fun h h' => ENNReal.toReal_mono hP.finite (Bind.len_mono F P h h')
  have hc : 0 < H * K := by positivity
  -- the start
  obtain ⟨z₀, hz₀, hst⟩ := hSt
  obtain ⟨u₀, v₀, hu₀, huv₀, hv₀, hA₀, hout⟩ := last_arm hF hP.curve hP.finite hR₀ ha (z := z₀) (fun i => (cbox_comm hz₀ i).trans (by linarith))
    fun h => hfar (cbox_tri (r := 2 * R₀) (fun i => (h i).le) hz₀ (by linarith))
  have h1 : intSetDist G (obox z₀ (9 / 4 * R₀)) (cbox (z₀ + R₀ • halfPt d) (R₀ / 8)) (nb ρ (tr P u₀ v₀)) < ENNReal.ofReal (2 * (H * K) * L) := by
    refine (hst P u₀ v₀ hA₀).trans_lt ?_
    rw [← ENNReal.ofReal_toReal (hfin hu₀ hv₀), ← ENNReal.ofReal_mul hc.le]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_
    have h2 : H * K * (F.len P u₀ v₀).toReal ≤ H * K * L := by gcongr; exact hleL hu₀ hv₀
    have h3 : 0 < H * K * L := by positivity
    linarith
  obtain ⟨p₀, hp₀, y₀, ⟨_, ⟨s₀, hs₀, rfl⟩, hy₀⟩, h2⟩ := exists_of_intSetDist_lt h1
  have hpz : p₀ ∈ cbox z₀ (5 / 8 * R₀) := cbox_tri hp₀ (halfPt_near z₀ hR₀.le) (by linarith)
  have hoU : obox z₀ (9 / 4 * R₀) ⊆ U := fun x hx => hsubU ha (cbox_tri (r := 9 / 4 * R₀) (fun i => (hx i).le) hz₀ (by linarith))
  -- the stages
  let bd : ℝ → ℝ := fun s => 2 * (H * K) * L + 2 * (H * K) / θ * (F.len P a s).toReal
  have hbd : ∀ s ≤ b, bd s ≤ 2 * H * (1 + 1 / θ) * K * L := fun s hs => by
    have h3 : 2 * (H * K) / θ * (F.len P a s).toReal ≤ 2 * (H * K) / θ * L := by gcongr; exact hleL le_rfl hs
    have h4 : 2 * H * (1 + 1 / θ) * K * L = 2 * (H * K) * L + 2 * (H * K) / θ * L := by ring
    simp only [bd]; linarith
  have key : ∀ m : ℕ, Partner G P a b (10 * R₀) (ENNReal.ofReal (2 * H * (1 + 1 / θ) * K) * F.len P a b) ∨
      ∃ s ∈ Icc u₀ b, ∃ y ∈ cbox (P s) ρ, m * μF ≤ (F.len P a s).toReal ∧ intDist G U y p₀ < ENNReal.ofReal (bd s) := by
    intro m
    induction m with
    | zero =>
      refine Or.inr ⟨s₀, ⟨hs₀.1, hs₀.2.trans hv₀⟩, y₀, hy₀, by simp, ?_⟩
      rw [Bind.intDist_comm]
      refine ((Bind.intDist_anti G hoU _ _).trans_lt h2).trans_le (ENNReal.ofReal_le_ofReal ?_)
      have : 0 ≤ 2 * (H * K) / θ * (F.len P a s₀).toReal := by positivity
      simp only [bd]; linarith
    | succ m ih =>
      rcases ih with ih | ⟨s, hs, y, hy, hm, hd⟩
      · exact Or.inl ih
      have hsa : a ≤ s := hu₀.trans hs.1
      have hs' : s ∈ Icc a b := ⟨hsa, hs.2⟩
      by_cases hclose : P b ∈ cbox (P s) (4 * r₁)
      · left
        rw [Bind.intDist_comm] at hd
        obtain ⟨l, R, hl, hRU, hR0, hRl, hlB, hlip⟩ := exists_unit_path hd
        have hRlip : LipschitzOnWith 1 (G.pt ∘ R) (Icc 0 l) := lip_iff.2 hlip
        refine ⟨R, 0, l, ⟨hl, hRlip.continuousOn⟩, ?_, ?_, ?_, ?_⟩
        · rw [hR0]; exact cbox_tri hpz hz₀ (by linarith)
        · rw [hRl]; exact cbox_tri hy (cbox_comm hclose) (by linarith)
        · rintro _ ⟨t, ht, rfl⟩; exact hRU ht
        · rw [hL, ← ENNReal.ofReal_mul (by positivity)]
          refine (len_le_of_lip hRlip).trans ?_
          rw [sub_zero]
          exact hlB.le.trans (ENNReal.ofReal_le_ofReal (hbd s hs.2))
      · right
        obtain ⟨z, hz, S, hcard, hS, hsep⟩ := hJ s hs'
        have hpo : ∀ r ∈ S, p₀ ∉ obox z (2 * r) := fun r hr h => hout s hs fun i => by
          have h3 := abs_add_le (p₀ i - z i) (z i - P s i)
          have h4 := abs_add_le (P s i - p₀ i) (p₀ i - z₀ i)
          rw [sub_add_sub_cancel] at h3 h4
          rw [abs_sub_comm (p₀ i) (P s i)] at h3
          linarith [hz i, h i, hpz i, (hS r hr).2.1]
        obtain ⟨s', hs1, y', hy', hμ', hd'⟩ := step hF hG (P := P) (s := s) (b := b) (U := U) (p₀ := p₀) (B := bd s) (n := n)
          ⟨Bind.isCurve_sub hP.curve hsa hs.2 le_rfl, hfin hsa le_rfl, fun t ht => hPU.mapsTo ⟨hsa.trans ht.1, ht.2⟩⟩ hθ hθ1 hτ0 (hτ.trans (by linarith)) hρ hr₀ hc hμF hμG hwF hwG
          ((hleL hsa le_rfl).trans hnF) ((hbd s hs.2).trans hnG) hz hcard
          (fun r hr => ⟨(hS r hr).1, (hS r hr).2.2, fun x hx => hsubU hs' (cbox_tri (r := 9 / 4 * r) (fun i => (hx i).le) hz (by linarith [(hS r hr).2.1]))⟩) hsep
          (fun r hr h => hclose (cbox_tri (r := 2 * r) (fun i => (h i).le) hz (by linarith [(hS r hr).2.1])))
          hpo hy hd
        have h5 := congrArg ENNReal.toReal (F.len_add P hsa hs1.1)
        rw [ENNReal.toReal_add (hfin le_rfl hs.2) (hfin hsa hs1.2)] at h5
        refine ⟨s', ⟨hs.1.trans hs1.1, hs1.2⟩, y', hy', by push_cast; linarith, ?_⟩
        have h6 : bd s' = bd s + 2 * (H * K) / θ * (F.len P s s').toReal := by simp only [bd]; rw [← h5]; ring
        rw [h6]; exact hd'
  obtain ⟨m, hm⟩ := exists_nat_gt (L / μF)
  rcases key m with h | ⟨s, hs, y, -, h, -⟩
  · exact h
  · rw [div_lt_iff₀ hμF] at hm
    exact absurd (h.trans (hleL le_rfl hs.2)) (not_le.2 hm)

end AlmostSureLFPP.Fst
