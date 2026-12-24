import AlmostSureLFPP.SkelVocC
import AlmostSureLFPP.LczReg
import AlmostSureLFPP.JonMain
import NonposCharge.Proofs.S12CloB
import AlmostSureLFPP.RwsDet
import NonposCharge.Proofs.S10NorA

/-!
# Step C9, second part: local limits and partners of curves

If `A_k → X` and `B_k → X` for the internal metrics on polycubes (`Clo12.SwLim`), then for large `k` every `A_k`-curve in `Q_R` of length `≤ M` has a `B_k`-partner in `Q_{R'}` with the same ends up to `ρ`: `LC (A_k) (B_k) R R' M ρ` (`lc_of_swLim`), for `R < R'`; `LCon F G R M ρ` is `LC F G R (R+4) M ρ`.
`LC.weight`: the same after a change of the weights. `loc_of_dirs`: comparison for a dense family of weights gives comparison for all weights.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open NonposCharge.Proofs.Clo12 (SwLim)
open scoped ENNReal

namespace AlmostSureLFPP.Avg
variable {d : ℕ}

theorem isConnected_cbox {R : ℝ} (hR : 0 ≤ R) : IsConnected (cbox (0 : Space d) R) := by
  have h : Convex ℝ (cbox (0 : Space d) R) := fun x hx y hy a b ha hb hab i => by
    have h1 := hx i; have h2 := hy i
    simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    calc |a * x i + b * y i| ≤ a * |x i| + b * |y i| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ ≤ a * R + b * R := by gcongr
      _ = R := by rw [← add_mul, hab, one_mul]
  exact h.isConnected ⟨0, fun i => by simpa using hR⟩

theorem ev_cbox {u : ℕ → Space d} {x : Space d} (hu : Tendsto u atTop (𝓝 x)) {r : ℝ} (hr : 0 < r) : ∀ᶠ k in atTop, x ∈ cbox (u k) r ∧ u k ∈ cbox x r := by
  filter_upwards [hu.eventually ((HigherDimLFPP.DGZ.isOpen_obox x r).mem_nhds fun i => by simpa using hr)] with k hk
  exact ⟨fun i => by rw [abs_sub_comm]; exact (hk i).le, fun i => (hk i).le⟩

/-- `Skel.LCon` with a free cube for the partners -/
def LC (F G : ExtMetric (Space d)) (R R' M ρ : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), FinCurve F (cbox 0 R) P a b → F.len P a b ≤ ENNReal.ofReal M → ∃ (Q : ℝ → Space d) (a' b' : ℝ), FinCurve G (cbox 0 R') Q a' b' ∧ Q a' ∈ cbox (P a) ρ ∧ Q b' ∈ cbox (P b) ρ ∧
    G.len Q a' b' ≤ ENNReal.ofReal (1 + ρ) * F.len P a b + ENNReal.ofReal ρ

theorem LC.mono {F G : ExtMetric (Space d)} {R₁ R R' R₁' M₁ M ρ ρ₁ : ℝ} (h : LC F G R R' M ρ) (h1 : R₁ ≤ R) (h2 : R' ≤ R₁') (h3 : M₁ ≤ M) (h4 : ρ ≤ ρ₁) : LC F G R₁ R₁' M₁ ρ₁ := fun P a b hP hl => by
  obtain ⟨Q, a', b', hQ, ha, hb, hlen⟩ := h P a b ⟨hP.1, hP.2, fun t ht i => (hP.3 ht i).trans h1⟩ (hl.trans (ENNReal.ofReal_le_ofReal h3))
  exact ⟨Q, a', b', ⟨hQ.1, hQ.2, fun t ht i => (hQ.3 ht i).trans h2⟩, fun i => (ha i).trans h4, fun i => (hb i).trans h4, hlen.trans (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _) (ENNReal.ofReal_le_ofReal h4))⟩

/-- **local limits give partners** -/
theorem lc_of_swLim {A B : ℕ → ExtMetric (Space d)} {X : ExtMetric (Space d)} (hA : SwLim A X) (hB : SwLim B X) (hAr : ∀ k, IsLocallyRegular (A k)) (hBr : ∀ k, IsLocallyRegular (B k)) (hX : IsLocallyRegular X)
    {R R' : ℝ} (hRR : R < R') (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ k in atTop, LC (A k) (B k) R R' M ρ := by
  by_contra hcon
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  have h2 : ∀ k, ∃ (P : ℝ → Space d) (a b : ℝ), FinCurve (A (φ k)) (cbox 0 R) P a b ∧ (A (φ k)).len P a b ≤ ENNReal.ofReal M ∧ ¬ ∃ (Q : ℝ → Space d) (a' b' : ℝ), FinCurve (B (φ k)) (cbox 0 R') Q a' b' ∧ Q a' ∈ cbox (P a) ρ ∧ Q b' ∈ cbox (P b) ρ ∧
      (B (φ k)).len Q a' b' ≤ ENNReal.ofReal (1 + ρ) * (A (φ k)).len P a b + ENNReal.ofReal ρ := fun k => by
    have := h1 k; unfold LC at this; push Not at this
    obtain ⟨P, a, b, h3, h4, h5⟩ := this
    exact ⟨P, a, b, h3, h4, fun ⟨Q, a', b', h6, h7, h8, h9⟩ => absurd h9 (not_le.2 (h5 Q a' b' h6 h7 h8))⟩
  choose P a b hP hl hno using h2
  have hab : ∀ k, a k ≤ b k := fun k => (hP k).curve.1
  have hK := isCompact_cbox (0 : Space d) R
  obtain ⟨⟨x, y, ℓ⟩, ⟨hx, hy, hℓ⟩, r, hr, hlim⟩ := (hK.prod (hK.prod (isCompact_Icc (a := (0 : ℝ≥0∞)) (b := ENNReal.ofReal M)))).tendsto_subseq (x := fun k => (P k (a k), P k (b k), (A (φ k)).len (P k) (a k) (b k)))
    fun k => ⟨(hP k).mapsTo ⟨le_rfl, hab k⟩, (hP k).mapsTo ⟨hab k, le_rfl⟩, zero_le, hl k⟩
  have hu : Tendsto (fun k => P (r k) (a (r k))) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
  have hv : Tendsto (fun k => P (r k) (b (r k))) atTop (𝓝 y) := ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hL : Tendsto (fun k => (A (φ (r k))).len (P (r k)) (a (r k)) (b (r k))) atTop (𝓝 ℓ) := ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hℓt : ℓ < ∞ := hℓ.2.trans_lt ENNReal.ofReal_lt_top
  have hR : 0 ≤ R ∨ d = 0 := by
    by_cases hd : d = 0
    · exact .inr hd
    · left
      have := hx ⟨0, Nat.pos_of_ne_zero hd⟩
      exact (abs_nonneg _).trans this
  have hconn : IsConnected (cbox (0 : Space d) R) := by
    rcases hR with hR | rfl
    · exact isConnected_cbox hR
    · have : cbox (0 : Space 0) R = univ := eq_univ_of_forall fun x i => i.elim0
      rw [this]; exact ⟨⟨0, trivial⟩, by rw [Subsingleton.eq_univ_of_nonempty (s := ({0} : Set (Space 0))) (singleton_nonempty _) |>.symm]; exact isPreconnected_singleton⟩
  have hφr : Tendsto (fun k => φ (r k)) atTop atTop := hφ.tendsto_atTop.comp hr.tendsto_atTop
  have h3 : intDist X (cbox 0 R) x y ≤ ℓ := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    rcases eq_or_ne c ∞ with rfl | hc'
    · exact le_top
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds hc))
    have hs := tendsto_add_atTop_nat N
    refine (hA.comp (hφr.comp hs)).up (fun _ => hAr _) hX hK hconn (hu.comp hs) (hv.comp hs) (lt_top_iff_ne_top.2 hc') fun k => ?_
    exact (NonposCharge.intDist_le_len (hP _).curve (hP _).mapsTo).trans (hN (k + N) (by omega)).le
  have h4 : intDist X (cbox 0 R) x y < ℓ + ENNReal.ofReal (ρ / 2) := h3.trans_lt (ENNReal.lt_add_right hℓt.ne (ENNReal.ofReal_pos.2 (by positivity)).ne')
  obtain ⟨u', v', hu', hv', h5⟩ := (hB.comp hφr).recover (fun _ => hBr _) hK hconn (HigherDimLFPP.DGZ.isOpen_obox (0 : Space d) R') (fun z hz i => (hz i).trans_lt (by linarith)) h4
  have h6 : ∀ᶠ k in atTop, ℓ < (A (φ (r k))).len (P (r k)) (a (r k)) (b (r k)) + ENNReal.ofReal (ρ / 2) := by
    refine (hL.add_const _).eventually (lt_mem_nhds (ENNReal.lt_add_right hℓt.ne (ENNReal.ofReal_pos.2 (by positivity)).ne'))
  have hρ2 : 0 < ρ / 2 := by positivity
  obtain ⟨k, h7, h8, h9, h10, h11, h12⟩ := (h5.and (h6.and ((ev_cbox hu hρ2).and ((ev_cbox hv hρ2).and ((ev_cbox hu' hρ2).and (ev_cbox hv' hρ2)))))).exists
  obtain ⟨Q, s, t, h13, h15, h16, h14, h17⟩ := Jon.exists_curve h7
  refine hno (r k) ⟨Q, s, t, ⟨h13, h17.ne_top, fun w hw i => (h14 (mem_image_of_mem _ hw) i).le⟩, ?_, ?_, ?_⟩
  · intro i
    rw [h15]
    have e1 := h9.1 i; have e2 := h11.2 i
    calc |u' k i - P (r k) (a (r k)) i| ≤ |u' k i - x i| + |x i - P (r k) (a (r k)) i| := abs_sub_le _ _ _
      _ ≤ ρ := by linarith
  · intro i
    rw [h16]
    have e1 := h10.1 i; have e2 := h12.2 i
    calc |v' k i - P (r k) (b (r k)) i| ≤ |v' k i - y i| + |y i - P (r k) (b (r k)) i| := abs_sub_le _ _ _
      _ ≤ ρ := by linarith
  · refine h17.le.trans ((add_le_add_left h8.le _).trans ?_)
    rw [add_assoc, ← ENNReal.ofReal_add hρ2.le hρ2.le, add_halves]
    refine add_le_add_left ?_ _
    calc _ = 1 * (A (φ (r k))).len (P (r k)) (a (r k)) (b (r k)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)) _

/-- limits of families are limits in the sense of `SwLim` -/
theorem swLim_of_fam {E : ℕ → ExtMetric (Space d)} {M : FamLSC d} (hE : ∀ k, IsLocallyRegular (E k)) (hM : Tendsto (fun k => (E k).fam) atTop (𝓝 M)) (hL : Rws.LimO M) : SwLim E (famMet M) := by
  have hM' := tendsto_pi_nhds.1 hM
  refine ⟨M, ⟨fun F p => ?_, fun F F₀ hF p => ?_⟩, hM'⟩
  · rw [hL.out F p]
    refine iSup₂_le fun F' hF' => ?_
    have h := Rws.ev_anti hE hM' (hF'.trans interior_subset) (p.1 : Space d) p.2
    rw [S10Loc.ev_eq] at h
    exact (le_of_eq (S10Loc.ev_eq M (F := F') (⟨p.1, interior_subset (hF' p.1.2)⟩, ⟨p.2, interior_subset (hF' p.2.2)⟩)).symm).trans h
  · rw [hL.out F₀ p]; exact le_iSup₂_of_le (f := fun (F' : Polycube d) (h : F₀.Inside F') => M F' (⟨p.1, interior_subset (h p.1.2)⟩, ⟨p.2, interior_subset (h p.2.2)⟩)) F hF le_rfl

theorem swLim_smul {A : ℕ → ExtMetric (Space d)} {X : ExtMetric (Space d)} (h : SwLim A X) (c : PosReal) : SwLim (fun k => smulMet c (A k)) (smulMet c X) := by
  obtain ⟨M, hM, hlim⟩ := h
  refine ⟨fun F => Nor.smulLSC c (M F), ⟨fun F p => ?_, fun F F₀ hF p => ?_⟩, fun F => ?_⟩
  · rw [Apx.intDist_smulMet]; exact mul_le_mul_right (hM.1 F p) _
  · rw [Apx.intDist_smulMet]; exact mul_le_mul_right (hM.2 F F₀ hF p) _
  · simp only [Nor.fam_smulMet]
    exact ((Nor.continuous_smulLSC F.1).tendsto (c, M F)).comp (tendsto_const_nhds.prodMk_nhds (hlim F))

/-! ### Weights -/

open Lcz (W)

theorem LC.weight {ψ : ℝ} (hψ : 0 < ψ) {A B : ExtMetric (Space d)} (hA : IsLocallyRegular A) (hB : IsLocallyRegular B) {u w : C(Space d, ℝ)} {R R' M ρ η ρ₁ : ℝ} (hRR : R ≤ R') (hρ : 0 ≤ ρ) (hu : ∀ x ∈ cbox 0 R', |u x| ≤ η) (hw : ∀ x ∈ cbox 0 R', |w x| ≤ η)
    (h : LC A B R R' (Real.exp (ψ * η) * M) ρ) (h1 : Real.exp (ψ * η) * (1 + ρ) * Real.exp (ψ * η) ≤ 1 + ρ₁) (h2 : Real.exp (ψ * η) * ρ ≤ ρ₁) (h3 : ρ ≤ ρ₁) : LC (W ψ A u) (W ψ B w) R R' M ρ₁ := fun P a b hP hl => by
  have hE := Real.exp_pos (ψ * η)
  obtain ⟨k1, k2⟩ := Lcz.len_change (η := η) hψ hA u 0 hP fun x hx => by
    have := (abs_le.1 (hu x fun i => (hx i).trans hRR)).1
    rw [ContinuousMap.zero_apply]; linarith
  rw [Lcz.W_zero hA] at k1 k2
  obtain ⟨Q, a', b', hQ, ha, hb, hlen⟩ := h P a b k1 (k2.trans (by rw [ENNReal.ofReal_mul hE.le]; exact mul_le_mul_right hl _))
  rw [← Lcz.W_zero (ψ := ψ) hB] at hQ hlen
  obtain ⟨k3, k4⟩ := Lcz.len_change (η := η) hψ hB 0 w hQ fun x hx => by
    have := (abs_le.1 (hw x hx)).2
    rw [ContinuousMap.zero_apply]; linarith
  refine ⟨Q, a', b', k3, fun i => (ha i).trans h3, fun i => (hb i).trans h3, k4.trans ((mul_le_mul_right hlen _).trans ?_)⟩
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_right (mul_le_mul_right k2 _) _).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hE.le, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _
  · rw [← ENNReal.ofReal_mul hE.le]; exact ENNReal.ofReal_le_ofReal h2

theorem exists_eta (ψ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ η : ℝ, 0 < η ∧ Real.exp (ψ * (3 * η)) * (1 + η) * Real.exp (ψ * (3 * η)) ≤ 1 + ρ ∧ Real.exp (ψ * (3 * η)) * η ≤ ρ ∧ η ≤ ρ := by
  have h1 : Tendsto (fun η : ℝ => Real.exp (ψ * (3 * η)) * (1 + η) * Real.exp (ψ * (3 * η))) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun η : ℝ => Real.exp (ψ * (3 * η)) * (1 + η) * Real.exp (ψ * (3 * η)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun η : ℝ => Real.exp (ψ * (3 * η)) * η) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => Real.exp (ψ * (3 * η)) * η := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨η, h3, h4, h5⟩ := ((h1.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ρ by linarith))).and ((h2.eventually (gt_mem_nhds hρ)).and (Ioc_mem_nhdsGT hρ))).exists
  exact ⟨η, h5.1, h3.le, h4.le, h5.2⟩

/-- **from a dense family of weights to all weights** -/
theorem loc_of_dirs [NeZero d] {ψ : ℝ} (hψ : 0 < ψ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {φ G : ℕ → C(Space d, ℝ)} {G₀ : C(Space d, ℝ)} (hG : Tendsto G atTop (𝓝 G₀)) {f : ℕ → C(Space d, ℝ)} (hf : IsDir f) {F : ℕ → ℕ → C(Space d, ℝ)}
    (hF : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ x, |F i k x - f i x| ≤ η)
    (H : ∀ i N m n : ℕ, ∀ᶠ k in atTop, LC (pathMet ψ (φ k + F i k)) (W ψ D (f i)) N (N + 1) m (1 / ((n : ℝ) + 1)) ∧ LC (W ψ D (f i)) (pathMet ψ (φ k + F i k)) N (N + 1) m (1 / ((n : ℝ) + 1)))
    (g : C(Space d, ℝ)) (R M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ k in atTop, LCon (pathMet ψ (φ k + G k + g)) (W ψ D (G₀ + g)) R M ρ ∧ LCon (W ψ D (G₀ + g)) (pathMet ψ (φ k + G k + g)) R M ρ := by
  rcases lt_or_ge R 0 with hR | hR
  · have hno : ∀ {F G : ExtMetric (Space d)}, LCon F G R M ρ := fun {F G} P a b hP _ => absurd ((abs_nonneg _).trans (hP.3 ⟨le_rfl, hP.1.1⟩ (0 : Fin d))) (not_le.2 hR)
    exact Eventually.of_forall fun _ => ⟨hno, hno⟩
  obtain ⟨η, hη, e1, e2, e3⟩ := exists_eta ψ hρ
  obtain ⟨m, hm⟩ := exists_nat_ge (Real.exp (ψ * (3 * η)) * M)
  obtain ⟨N₁, hN1, hN2⟩ : ∃ N₁ : ℕ, R ≤ N₁ ∧ (N₁ : ℝ) + 1 ≤ R + 4 := ⟨⌈R⌉₊, Nat.le_ceil R, by linarith [Nat.ceil_lt_add_one hR]⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  obtain ⟨i, hi⟩ := hf (G₀ + g) (R + 4) η hη
  have hGk : ∀ᶠ k in atTop, ∀ x ∈ cbox (0 : Space d) (R + 4), |G k x - G₀ x| ≤ η := by
    have h1 := Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hG (cbox 0 (R + 4)) (isCompact_cbox _ _)) η hη
    exact h1.mono fun k hk x hx => by have := hk x hx; rw [dist_comm, Real.dist_eq] at this; exact this.le
  have hη3 : η ≤ 3 * η := by linarith
  have hrR : IsLocallyRegular (W ψ D (f i)) := Lcz.W_reg hD _
  have hbD : ∀ x ∈ cbox (0 : Space d) (R + 4), |(G₀ + g - f i) x| ≤ 3 * η := fun x hx => by
    have := hi x hx
    rw [abs_sub_comm] at this
    exact this.trans hη3
  filter_upwards [H i N₁ m n, hGk, hF i η hη] with k hk h1 h2
  have hbT : ∀ x ∈ cbox (0 : Space d) (R + 4), |(G k + g - F i k) x| ≤ 3 * η := fun x hx => by
    have a1 := h1 x hx; have a2 := h2 x; have a3 := hi x hx
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply] at a3 ⊢
    rw [abs_le] at *
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have eT : pathMet ψ (φ k + G k + g) = W ψ (pathMet ψ (φ k + F i k)) (G k + g - F i k) := by
    rw [← Lcz.pathMet_W]; congr 1; abel
  rw [eT, Lcz.W_change hD (f i) (G₀ + g)]
  have hrT : IsLocallyRegular (pathMet ψ (φ k + F i k)) := pathMet_isLocallyRegular _ _
  exact ⟨LC.weight hψ hrT hrR (by linarith) hη.le hbT hbD (hk.1.mono hN1 hN2 hm hn.le) e1 e2 e3, LC.weight hψ hrR hrT (by linarith) hη.le hbD hbT (hk.2.mono hN1 hN2 hm hn.le) e1 e2 e3⟩

end AlmostSureLFPP.Avg
