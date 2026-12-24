import AlmostSureLFPP.JonMain
import AlmostSureLFPP.StpDet
import AlmostSureLFPP.OrtCurve
import NonposCharge.Proofs.S09LocB

/-!
# Step D3, `d = 2`, part 3: tools for one realization

* `link`: two curves which cross the good shells around `z` are `Linked`.
* `chain`: five curves, consecutive ones linked.
* `exists_nice`: an almost optimal curve from `x` to `y` whose short pieces at both ends leave the ends.
* `endpart`: from the exact point `z` a curve of the cutoff metric to the partner of a short piece.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pdi
variable {d : ℕ}

theorem rad_pos (j : ℕ) : (0 : ℝ) < rad j := (rad j).2

/-- **two curves which cross the good shells around `z`** -/
theorem link {G : ExtMetric (Space d)} (hG : EucCont G) {C : ℝ} {N : ℕ} {z : Space d} {S : Finset ℕ} {ρi ρo : ℝ} {U : Set (Space d)} (hS : 2 * N ≤ S.card)
    (h : ∀ j ∈ S, ρi ≤ rad j ∧ 2 * (rad j : ℝ) ≤ ρo ∧ buf z (rad j) ⊆ U ∧ Contact G z (rad j) C) {P Q : ℝ → Space d} {a b a' b' : ℝ} (hP : G.IsCurve P a b) (hPl : G.len P a b ≠ ∞) (hQ : G.IsCurve Q a' b') (hQl : G.len Q a' b' ≠ ∞)
    (hP1 : ∃ t ∈ Icc a b, P t ∈ cbox z ρi) (hP2 : ∃ t ∈ Icc a b, P t ∉ obox z ρo) (hQ1 : ∃ t ∈ Icc a' b', Q t ∈ cbox z ρi) (hQ2 : ∃ t ∈ Icc a' b', Q t ∉ obox z ρo) : Linked G C N U P a b Q a' b' := by
  obtain ⟨g, hg, hg2⟩ := Stp.pick hS
  refine ⟨fun _ => z, fun i => rad (g i), fun i => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h _ (hg i)
    have hin : ∀ x, x ∈ cbox z ρi → x ∈ cbox z (rad (g i)) := fun x hx k => (hx k).trans h1
    have hout : ∀ x, x ∉ obox z ρo → x ∉ obox z (2 * rad (g i)) := fun x hx hx' => hx fun k => (hx' k).trans_le h2
    exact ⟨rad_pos _, h3, h4, Stp.hasArm_of hG hP hPl (rad_pos _) (hP1.imp fun t ht => ⟨ht.1, hin _ ht.2⟩) (hP2.imp fun t ht => ⟨ht.1, hout _ ht.2⟩),
      Stp.hasArm_of hG hQ hQl (rad_pos _) (hQ1.imp fun t ht => ⟨ht.1, hin _ ht.2⟩) (hQ2.imp fun t ht => ⟨ht.1, hout _ ht.2⟩)⟩
  · intro i k hik
    rcases lt_or_gt_of_ne hik with h1 | h1
    · exact Stp.disjoint_levels z (hg2 i k h1)
    · exact (Stp.disjoint_levels z (hg2 k i h1)).symm

/-- the chain of five curves -/
theorem chain {G : ExtMetric (Space d)} {C η : ℝ} {N : ℕ} {U : Set (Space d)} (hN : 0 < N) (hC : 0 ≤ C) (hη : 0 < η) {P₀ P₁ P₂ P₃ P₄ : ℝ → Space d} {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (h0 : FinCurve G U P₀ a₀ b₀) (h1 : FinCurve G U P₁ a₁ b₁) (h2 : FinCurve G U P₂ a₂ b₂) (h3 : FinCurve G U P₃ a₃ b₃) (h4 : FinCurve G U P₄ a₄ b₄)
    (l0 : Linked G C N U P₀ a₀ b₀ P₁ a₁ b₁) (l1 : Linked G C N U P₁ a₁ b₁ P₂ a₂ b₂) (l2 : Linked G C N U P₂ a₂ b₂ P₃ a₃ b₃) (l3 : Linked G C N U P₃ a₃ b₃ P₄ a₄ b₄) :
    NonposCharge.intDist G U (P₀ a₀) (P₄ b₄) ≤ ENNReal.ofReal (1 + 2 * C / N) * (G.len P₀ a₀ b₀ + G.len P₁ a₁ b₁ + G.len P₂ a₂ b₂ + G.len P₃ a₃ b₃ + G.len P₄ a₄ b₄) + ENNReal.ofReal η := by
  let P : ℕ → ℝ → Space d := fun i => match i with | 0 => P₀ | 1 => P₁ | 2 => P₂ | 3 => P₃ | _ => P₄
  let a : ℕ → ℝ := fun i => match i with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | _ => a₄
  let b : ℕ → ℝ := fun i => match i with | 0 => b₀ | 1 => b₁ | 2 => b₂ | 3 => b₃ | _ => b₄
  have hall : ∀ i ≤ 4, FinCurve G U (P i) (a i) (b i) := fun i hi => by
    interval_cases i
    exacts [h0, h1, h2, h3, h4]
  obtain ⟨Q, s, t, hQ, e1, e2, htr, hl⟩ := Jon.main_b G C η N 4 U P a b hN hC hη (fun i hi => ⟨(hall i hi).curve, (hall i hi).finite⟩) fun i hi => by
    interval_cases i
    exacts [l0, l1, l2, l3]
  have hQU : MapsTo Q (Icc s t) U := fun u hu => by
    rcases htr (mem_image_of_mem Q hu) with h | h
    · exact h
    · simp only [mem_iUnion] at h
      obtain ⟨i, hi, τ, hτ, e⟩ := h
      exact e ▸ (hall i (by simpa [Nat.lt_succ_iff] using hi)).mapsTo hτ
  have hs : ∑ i ∈ Finset.range (4 + 1), G.len (P i) (a i) (b i) = G.len P₀ a₀ b₀ + G.len P₁ a₁ b₁ + G.len P₂ a₂ b₂ + G.len P₃ a₃ b₃ + G.len P₄ a₄ b₄ := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; rfl
  rw [hs] at hl
  have h5 := NonposCharge.Proofs.intDist_le_len hQ hQU
  rw [e1, e2] at h5
  exact h5.trans hl

/-- **an almost optimal curve which leaves its ends at once** -/
theorem exists_nice {D : ExtMetric (Space d)} (hD : EucCont D) {U : Set (Space d)} {x y : Space d} (hxy : x ≠ y) {c : ℝ≥0∞} (h : NonposCharge.intDist D U x y < c) :
    ∃ (P : ℝ → Space d) (a b : ℝ), FinCurve D U P a b ∧ P a = x ∧ P b = y ∧ D.len P a b ≤ c ∧
      ∀ l : ℝ, 0 < l → (∃ t ∈ Icc a b, D.len P a t ≤ ENNReal.ofReal l ∧ P t ≠ x) ∧ ∃ t ∈ Icc a b, D.len P t b ≤ ENNReal.ofReal l ∧ P t ≠ y := by
  obtain ⟨l, P, hl, hU, h0, h1, hc, hlip⟩ := NonposCharge.Proofs.exists_unit_path h
  have hL := NonposCharge.Proofs.lip_iff.2 hlip
  have hcu : D.IsCurve P 0 l := ⟨hl, hL.continuousOn⟩
  have hlen : ∀ s t : ℝ, 0 ≤ s → t ≤ l → D.len P s t ≤ ENNReal.ofReal (t - s) := fun s t hs ht => NonposCharge.Proofs.len_le_of_lip (hL.mono (Icc_subset_Icc hs ht))
  have hPc : ContinuousOn P (Icc 0 l) := hD P 0 l hcu (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlen 0 l le_rfl le_rfl))
  obtain ⟨a, ha, hax, hal⟩ := NonposCharge.Proofs.Bind.exists_last hPc (C := {x}) isClosed_singleton ⟨0, ⟨le_rfl, hl⟩, h0⟩
  have hax : P a = x := hax
  obtain ⟨b, hb, hby, hbf⟩ := NonposCharge.Proofs.Bind.exists_first (hPc.mono (Icc_subset_Icc ha.1 le_rfl)) (C := {y}) isClosed_singleton ⟨l, ⟨ha.2, le_rfl⟩, h1⟩
  have hby : P b = y := hby
  have hab : a < b := lt_of_le_of_ne hb.1 fun e => hxy (by rw [← hax, ← hby, e])
  have hsub : D.IsCurve P a b := NonposCharge.Proofs.Bind.isCurve_sub hcu ha.1 hb.1 hb.2
  refine ⟨P, a, b, ⟨hsub, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlen a b ha.1 hb.2), hU.mono_left (Icc_subset_Icc ha.1 hb.2)⟩, hax, hby,
    (hlen a b ha.1 hb.2).trans ((ENNReal.ofReal_le_ofReal (by linarith [ha.1, hb.2])).trans hc.le), fun s hs => ⟨?_, ?_⟩⟩
  · have h2 : a < min (a + s) b := lt_min (by linarith) hab
    refine ⟨min (a + s) b, ⟨h2.le, min_le_right _ _⟩, (hlen _ _ ha.1 ((min_le_right _ _).trans hb.2)).trans (ENNReal.ofReal_le_ofReal (by linarith [min_le_left (a + s) b])), ?_⟩
    exact hal _ ⟨h2, (min_le_right _ _).trans hb.2⟩
  · have h2 : max (b - s) a < b := max_lt (by linarith) hab
    refine ⟨max (b - s) a, ⟨le_max_right _ _, h2.le⟩, (hlen _ _ (ha.1.trans (le_max_right _ _)) hb.2).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left (b - s) a])), ?_⟩
    exact hbf _ ⟨le_max_right _ _, h2⟩

/-- many levels `j` of `[(m-1)/2, m]` with contact at `(z, 2^{-j})` -/
def Win (T : ExtMetric (Space d)) (C : ℝ) (z : Space d) (m : ℕ) : Prop := ∃ S : Finset ℕ, m ≤ 4 * S.card ∧ ∀ j ∈ S, m ≤ 2 * j + 1 ∧ j ≤ m ∧ Contact T z (rad j) C

theorem finCurve_reverse {G : ExtMetric (Space d)} {U : Set (Space d)} {P : ℝ → Space d} {a b : ℝ} (h : FinCurve G U P a b) : FinCurve G U (fun u => P (a + b - u)) a b ∧ G.len (fun u => P (a + b - u)) a b = G.len P a b := by
  have e : G.len (fun u => P (a + b - u)) a b = G.len P a b := by
    rw [NonposCharge.Proofs.Bind.len_reverse' G P (a + b) h.curve.1]; congr 1 <;> ring
  exact ⟨⟨NonposCharge.Proofs.Bind.isCurve_reverse h.curve, by rw [e]; exact h.finite, fun u hu => h.mapsTo ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩, e⟩

/-- the points of `nb δ (tr P)` are not much closer to `z` than those of `P` -/
theorem notMem_of_near {x y z : Space d} {ρ δ : ℝ} (hρ : 0 < ρ) (hx : x ∈ cbox y δ) (hδ : 0 ≤ δ) (hδρ : δ ≤ ρ) (hy : 2 * ρ ≤ Ort.sup z y) : x ∉ obox z ρ := fun h => by
  have h1 := (Ort.mem_obox_iff hρ).1 h
  have h2 := (Ort.mem_cbox_iff hδ).1 hx
  have h3 := Ort.sup_triangle y x z
  rw [Ort.sup_comm x y] at h3
  linarith

/-- **the end at `z`**: `A` starts at the exact point, `B` is a partner of the short piece `P` -/
theorem endpart {T D : ExtMetric (Space d)} (hT : EucCont T) {U : Set (Space d)} {C C₀ : ℝ} {N : ℕ} {z y : Space d} {ρ δ r l₁ l₂ : ℝ} {S : Finset ℕ} (hC₀ : 0 ≤ C₀) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hδρ : δ ≤ ρ) (hr : 0 < r) (hl₁ : 0 < l₁)
    (hrU : obox z r ⊆ U) (hA : NonposCharge.intDist T (obox z r) z y < ENNReal.ofReal l₁) (hy : r / 2 ≤ Ort.sup z y) (hpart : AllPart D T 2 1 C₀ δ) {P : ℝ → Space d} {a b : ℝ} (hP : FinCurve D (cbox 0 2) P a b) (hPz : P a = z) (hPb : 2 * ρ ≤ Ort.sup z (P b))
    (hl₂ : 0 ≤ l₂) (hl₂1 : l₂ ≤ 1) (hPl : D.len P a b ≤ ENNReal.ofReal l₂) (hPU : nb δ (tr P a b) ⊆ U) (hS : 2 * N ≤ S.card) (h : ∀ j ∈ S, δ ≤ rad j ∧ 2 * (rad j : ℝ) ≤ min ρ (r / 2) ∧ buf z (rad j) ⊆ U ∧ Contact T z (rad j) C) :
    ∃ (A B : ℝ → Space d) (s t s' t' : ℝ), FinCurve T U A s t ∧ FinCurve T U B s' t' ∧ A s = z ∧ Linked T C N U A s t B s' t' ∧ Linked T C N U B s' t' (fun u => A (s + t - u)) s t ∧
      T.len A s t + T.len B s' t' ≤ ENNReal.ofReal (l₁ + C₀ * l₂) ∧ B s' ∈ cbox z δ ∧ B t' ∉ obox z ρ := by
  obtain ⟨A, s, t, hAc, hAs, hAt, hAU, hAl⟩ := Jon.exists_curve hA
  obtain ⟨B, s', t', hBc, hB1, hB2, hB3, hB4⟩ := hpart P a b hP (hPl.trans (ENNReal.ofReal_le_ofReal hl₂1))
  have hBl : T.len B s' t' ≤ ENNReal.ofReal (C₀ * l₂) := hB4.trans ((mul_le_mul_right hPl _).trans (ENNReal.ofReal_mul hC₀).ge)
  have hAf : FinCurve T U A s t := ⟨hAc, (hAl.trans ENNReal.ofReal_lt_top).ne, fun u hu => hrU (hAU (mem_image_of_mem A hu))⟩
  have hBf : FinCurve T U B s' t' := ⟨hBc, (hBl.trans_lt ENNReal.ofReal_lt_top).ne, fun u hu => hPU (hB3 (mem_image_of_mem B hu))⟩
  rw [hPz] at hB1
  have hBt : B t' ∉ obox z ρ := notMem_of_near hρ hB2 hδ hδρ hPb
  have hρo : 0 < min ρ (r / 2) := lt_min hρ (by linarith)
  have q1 : ∃ u ∈ Icc s t, A u ∈ cbox z δ := ⟨s, ⟨le_rfl, hAc.1⟩, by rw [hAs]; exact fun i => by simpa using hδ⟩
  have q2 : ∃ u ∈ Icc s t, A u ∉ obox z (min ρ (r / 2)) := ⟨t, ⟨hAc.1, le_rfl⟩, by
    rw [hAt, Ort.mem_obox_iff hρo, not_lt]; exact (min_le_right _ _).trans hy⟩
  have q3 : ∃ u ∈ Icc s' t', B u ∈ cbox z δ := ⟨s', ⟨le_rfl, hBc.1⟩, hB1⟩
  have q4 : ∃ u ∈ Icc s' t', B u ∉ obox z (min ρ (r / 2)) := ⟨t', ⟨hBc.1, le_rfl⟩, fun h' => hBt fun i => (h' i).trans_le (min_le_left _ _)⟩
  obtain ⟨hR, -⟩ := finCurve_reverse hAf
  have refl : ∀ p : Space d → Prop, (∃ u ∈ Icc s t, p (A u)) → ∃ u ∈ Icc s t, p (A (s + t - u)) := fun p ⟨u, hu, hp⟩ => ⟨s + t - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by rwa [sub_sub_cancel]⟩
  refine ⟨A, B, s, t, s', t', hAf, hBf, hAs, link hT hS h hAc hAf.finite hBc hBf.finite q1 q2 q3 q4, link hT hS h hBc hBf.finite hR.curve hR.finite q3 q4 (refl (· ∈ cbox z δ) q1) (refl (· ∉ obox z (min ρ (r / 2))) q2), ?_, hB1, hBt⟩
  rw [ENNReal.ofReal_add hl₁.le (by positivity)]
  exact add_le_add hAl.le hBl

end AlmostSureLFPP.Pdi
