import AlmostSureLFPP.LczReg
import AlmostSureLFPP.JonMain
import AlmostSureLFPP.LocMain
import AlmostSureLFPP.ShlMain
import NonposCharge.Proofs.S11CntU
import NonposCharge.Proofs.S11BindContact

/-!
# Step C12, first part: `e^{ψf}·E` is lower semicontinuous for every continuous `f`

`E` is only comparable to `D`, and the convergence is known for bounded weights. `lsc_all`: if `D` has contact with one constant in arbitrarily small shells around every point (`Small`), and `e^{ψf}·D` is lsc for the continuous `f` in question (Weyl axiom of `D`), then `e^{ψf}·E` is lsc on all pairs.
Proof: near-minimal `E_f`-curves for `(x_n,y_n)` are joined to short curves at `x` and at `y` through `N` small shells.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Rul
open Skel Lcz
variable {d : ℕ} {ψ : ℝ}

/-- contact with the constant `C` in arbitrarily small shells around every point -/
def Small (F : ExtMetric (Space d)) (C : ℝ) : Prop := ∀ (x : Space d) (ε : ℝ), 0 < ε → ∃ (z : Space d) (r : ℝ), 0 < r ∧ r < ε ∧ x ∈ cbox z (r / 4) ∧ Contact F z r C

/-- two comparable metrics -/
def Cmp (C : ℝ) (F G : ExtMetric (Space d)) : Prop := ∀ x y, G (x, y) ≤ ENNReal.ofReal C * F (x, y) ∧ F (x, y) ≤ ENNReal.ofReal C * G (x, y)

theorem curve_of_le {F G : ExtMetric (Space d)} {C : ℝ} (h : ∀ x y, G (x, y) ≤ ENNReal.ofReal C * F (x, y)) {P : ℝ → Space d} {a b : ℝ} (hP : F.IsCurve P a b) : G.IsCurve P a b := by
  refine ⟨hP.1, fun t ht => EMetric.tendsto_nhds.2 fun ε hε => ?_⟩
  have h1 : Tendsto (fun s => ENNReal.ofReal C * edist ((F.pt ∘ P) s) ((F.pt ∘ P) t)) (𝓝[Icc a b] t) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (tendsto_iff_edist_tendsto_0.1 (hP.2 t ht)) (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with s hs
  exact (h _ _).trans_lt hs

theorem len_of_le {F G : ExtMetric (Space d)} {C : ℝ} (h : ∀ x y, G (x, y) ≤ ENNReal.ofReal C * F (x, y)) (P : ℝ → Space d) (a b : ℝ) : G.len P a b ≤ ENNReal.ofReal C * F.len P a b := by
  refine iSup_le fun p => ?_
  have h1 : ∀ i ∈ Finset.range p.1, edist ((G.pt ∘ P) (p.2.1 (i + 1))) ((G.pt ∘ P) (p.2.1 i)) ≤ ENNReal.ofReal C * edist ((F.pt ∘ P) (p.2.1 (i + 1))) ((F.pt ∘ P) (p.2.1 i)) := fun i _ => h _ _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  exact eVariationOn.sum_le p.2.2.1 p.2.2.2

theorem Cmp.symm {C : ℝ} {F G : ExtMetric (Space d)} (h : Cmp C F G) : Cmp C G F := fun x y => ⟨(h x y).2, (h x y).1⟩

/-- finite curves of comparable metrics -/
theorem Cmp.fin {C : ℝ} {F G : ExtMetric (Space d)} (h : Cmp C F G) {P : ℝ → Space d} {a b : ℝ} (hP : F.IsCurve P a b) (hL : F.len P a b ≠ ∞) : G.IsCurve P a b ∧ G.len P a b ≠ ∞ :=
  ⟨curve_of_le (fun x y => (h x y).1) hP, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL) (len_of_le (fun x y => (h x y).1) P a b)⟩

theorem contact_cmp {C K : ℝ} (hK : 0 < K) (hC : 0 ≤ C) {F G : ExtMetric (Space d)} (h : Cmp K F G) {z : Space d} {r : ℝ} (hF : Contact F z r C) : Contact G z r (K * C * K) := by
  intro P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂
  have k : ∀ {P : ℝ → Space d} {a b : ℝ}, IsArm G z r P a b → IsArm F z r P a b := fun hP => ⟨⟨(h.symm.fin hP.curve hP.finite).1, (h.symm.fin hP.curve hP.finite).2, hP.mapsTo⟩, hP.left, hP.right⟩
  have h0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK).ne'
  have h3 : intSetDist G (buf z r) (tr P₁ a₁ b₁) (tr P₂ a₂ b₂) ≤ ENNReal.ofReal K * intSetDist F (buf z r) (tr P₁ a₁ b₁) (tr P₂ a₂ b₂) := by
    simp only [NonposCharge.intSetDist, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
    exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => S10Cmp.intDist_le_mul hK (fun x y => (h x y).1) _ x y
  refine h3.trans ((mul_le_mul' le_rfl ((hF _ _ _ _ _ _ (k h₁) (k h₂)).trans (mul_le_mul' le_rfl (add_le_add (len_of_le (fun x y => (h x y).2) _ _ _) (len_of_le (fun x y => (h x y).2) _ _ _))))).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK.le]
  ring

/-- a weight which is bounded on the big cube keeps contact in the shell -/
theorem contact_W_local (hψ : 0 < ψ) {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {g : C(Space d, ℝ)} {B : ℝ} {z : Space d} {r C : ℝ} (hr : 0 < r) (hg : ∀ x ∈ cbox z (9 / 4 * r), |g x| ≤ B) (hC : 0 ≤ C) (h : Contact E z r C) :
    Contact (W ψ E g) z r (Real.exp (ψ * B) * (C * Real.exp (ψ * B))) := by
  have key : ∀ (P : ℝ → Space d) (a b : ℝ), IsArm (W ψ E g) z r P a b → IsArm E z r P a b ∧ E.len P a b ≤ ENNReal.ofReal (Real.exp (ψ * B)) * (W ψ E g).len P a b := fun P a b hP => by
    have h1 := len_change hψ hE g 0 hP.toFinCurve (η := B) fun x hx => by
      have := (abs_le.1 (hg x fun i => (hx.1 i).trans (by linarith))).1
      rw [ContinuousMap.zero_apply]; linarith
    rw [W_zero hE] at h1
    exact ⟨⟨h1.1, hP.left, hP.right⟩, h1.2⟩
  intro P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂
  obtain ⟨k1, k2⟩ := key _ _ _ h₁
  obtain ⟨k3, k4⟩ := key _ _ _ h₂
  have h3 := intSetDist_weylMet_le_mul hE (continuous_expW ψ g) (expW_pos ψ g) (U := buf z r) (A := tr P₁ a₁ b₁) (A' := tr P₂ a₂ b₂) (Real.exp_pos (ψ * B))
    fun x hx => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.1 (hg x fun i => (hx.1 i).le)).2 hψ.le)
  refine h3.trans ((mul_le_mul' le_rfl ((h _ _ _ _ _ _ k1 k3).trans (mul_le_mul' le_rfl (add_le_add k2 k4)))).trans_eq ?_)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hC]
  ring

variable {E : ExtMetric (Space d)}

/-- a curve from the inside of a shell to its outside contains an arm -/
theorem hasArm_out (hE : IsLocallyRegular E) {S : Set (Space d)} {P : ℝ → Space d} {a b r : ℝ} {z : Space d} (hP : FinCurve E S P a b) (hr : 0 < r) (ha : P a ∈ cbox z r) (hb : P b ∉ obox z (2 * r)) : HasArm E z r P a b := by
  obtain ⟨s, t, h1, h2, h3, h4, h5, h6⟩ := Cnt.exists_out_arm (isCurve_continuousOn hE hP.1) hP.1.1 hr (by linarith : r < 2 * r) ha hb
  exact ⟨s, t, h1, h2.le, h3, .inl ⟨⟨Bind.isCurve_sub hP.1 h1 h2.le h3, ne_top_of_le_ne_top hP.2 (Bind.len_mono E P h1 h3), h4⟩, h5, h6⟩⟩

/-- the same for a curve from the outside to the inside -/
theorem hasArm_in (hE : IsLocallyRegular E) {S : Set (Space d)} {P : ℝ → Space d} {a b r : ℝ} {z : Space d} (hP : FinCurve E S P a b) (hr : 0 < r) (hb : P b ∈ cbox z r) (ha : P a ∉ obox z (2 * r)) : HasArm E z r P a b := by
  have hR := Bind.isCurve_reverse hP.1
  obtain ⟨s, t, h1, h2, h3, h4, h5, h6⟩ := Cnt.exists_out_arm (isCurve_continuousOn hE hR) hP.1.1 hr (by linarith : r < 2 * r) (by simpa using hb) (by simpa using ha)
  have e : ∀ u, P (a + b - t + (a + b - s) - u) = P (a + b - (u + (s + t) - (a + b))) := fun u => by congr 1; ring
  have h7 : a + b - t ≤ a + b - s := by linarith
  have hc := Bind.isCurve_sub hP.1 (by linarith : a ≤ a + b - t) h7 (by linarith : a + b - s ≤ b)
  refine ⟨a + b - t, a + b - s, by linarith, h7, by linarith, .inr ⟨⟨Bind.isCurve_reverse hc, ?_, fun u hu => ?_⟩, ?_, ?_⟩⟩
  · rw [ExtMetric.len_reverse E P h7]
    exact ne_top_of_le_ne_top hP.2 (Bind.len_mono E P (by linarith) (by linarith))
  · rw [e]; exact h4 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [show a + b - t + (a + b - s) - (a + b - t) = a + b - s by ring]; exact h5
  · rw [show a + b - t + (a + b - s) - (a + b - s) = a + b - t by ring]; exact h6

/-- **shells around a point**: `N` of them with disjoint buffers, all of them separate a neighbourhood of `x` from the outside of `Q_δ(x)`. -/
theorem exists_shells {F : ExtMetric (Space d)} {C : ℝ} (hF : Small F C) (x : Space d) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ (z : Fin N → Space d) (r : Fin N → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < r i ∧ r i < δ ∧ Contact F (z i) (r i) C ∧ cbox x c ⊆ cbox (z i) (r i) ∧ obox (z i) (2 * r i) ⊆ obox x δ ∧ cbox (z i) (9 / 4 * r i) ⊆ cbox x δ) ∧ Pairwise fun i k => Disjoint (buf (z i) (r i)) (buf (z k) (r k)) := by
  -- the inductive construction; all later shells are in the hole of the earlier ones
  suffices H : ∀ N : ℕ, ∃ (z : ℕ → Space d) (r : ℕ → ℝ) (c : ℝ), 0 < c ∧ (∀ i < N, 0 < r i ∧ r i < δ ∧ Contact F (z i) (r i) C ∧ cbox x c ⊆ cbox (z i) (r i / 2) ∧ cbox (z i) (9 / 4 * r i) ⊆ cbox x (δ * (3 / 4))) ∧
      ∀ i < N, ∀ k < N, i ≠ k → Disjoint (buf (z i) (r i)) (buf (z k) (r k)) by
    obtain ⟨z, r, c, hc, h1, h2⟩ := H N
    refine ⟨fun i => z i, fun i => r i, c, hc, fun i => ?_, fun i k hik => h2 i i.2 k k.2 fun h => hik (Fin.ext h)⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := h1 i i.2
    refine ⟨a1, a2, a3, fun y hy j => (a4 hy j).trans (by linarith), fun y hy j => (a5 (fun k => ?_) j).trans_lt (by linarith), fun y hy j => (a5 hy j).trans (by linarith)⟩
    exact (hy k).le.trans (by linarith)
  intro N
  induction N with
  | zero => exact ⟨fun _ => 0, fun _ => 1, 1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨z, r, c, hc, h1, h2⟩ := ih
    obtain ⟨w, s, hs, hs', hw, hC⟩ := hF x (min c δ / 4) (by positivity)
    have hsc : 4 * s < c := by have := min_le_left c δ; linarith
    have hsδ : 4 * s < δ := by have := min_le_right c δ; linarith
    -- the new shell is in the cube of radius `c`
    have hin : cbox w (9 / 4 * s) ⊆ cbox x (5 / 2 * s) := fun y hy j => by
      have a1 := abs_le.1 (hy j); have a2 := abs_le.1 (hw j)
      exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
    have hdis : ∀ i < N, Disjoint (buf (z i) (r i)) (buf w s) := fun i hi => disjoint_left.2 fun y hy hy' => by
      obtain ⟨b1, -, -, b4, -⟩ := h1 i hi
      have h3 := b4 (fun j => (hin (fun k => (hy'.1 k).le) j).trans (by linarith))
      exact hy.2 fun j => (h3 j).trans (by linarith)
    refine ⟨fun i => if i < N then z i else w, fun i => if i < N then r i else s, min c (s / 4), by positivity, fun i hi => ?_, fun i hi k hk hik => ?_⟩
    · by_cases h : i < N
      · simp only [h, ite_true]
        obtain ⟨b1, b2, b3, b4, b5⟩ := h1 i h
        exact ⟨b1, b2, b3, fun y hy => b4 fun j => (hy j).trans (min_le_left _ _), b5⟩
      · simp only [h, ite_false]
        refine ⟨hs, by linarith, hC, fun y hy j => ?_, fun y hy j => (hin hy j).trans (by linarith)⟩
        have a1 := abs_le.1 ((hy j).trans (min_le_right _ _)); have a2 := abs_le.1 (hw j)
        exact abs_le.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
    · by_cases h : i < N <;> by_cases h' : k < N <;> simp only [h, h', ite_true, ite_false]
      · exact h2 i h k h' hik
      · exact hdis i h
      · exact (hdis k h').symm
      · omega

/-- a point close to `x` for the metric, but different from `x` -/
theorem exists_close (hE : E.IsLength) {x y : Space d} (hxy : x ≠ y) (hfin : E (x, y) ≠ ∞) {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ x', x' ≠ x ∧ E (x, x') < δ := by
  obtain ⟨l, Q, hQ, h0, h1, -⟩ := Loc.exists_curve_lt hE (lt_top_iff_ne_top.2 hfin)
  have hl : 0 ≤ l := hQ.1
  have hc : ContinuousOn (fun t => E (x, Q t)) (Icc 0 l) := (continuous_const.edist continuous_id : Continuous fun q : E.Space => edist (E.pt x) q).comp_continuousOn hQ.2
  have hpos : 0 < E (x, y) := pos_iff_ne_zero.2 fun h => hxy ((E.eq_zero_iff x y).1 h)
  have hm : 0 < min (δ / 2) (E (x, y)) := lt_min (ENNReal.half_pos hδ.ne') hpos
  obtain ⟨v, hv0, hv⟩ := exists_between (lt_min hδ hpos)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hl hc (show v ∈ Icc (E (x, Q 0)) (E (x, Q l)) by
    rw [h0, h1, E.self x]; exact ⟨hv0.le, (hv.trans_le (min_le_right _ _)).le⟩)
  refine ⟨Q t, fun h => ?_, ?_⟩
  · have ht' : E (x, Q t) = v := ht
    rw [h, E.self x] at ht'; exact hv0.ne ht'
  · exact lt_of_eq_of_lt ht (hv.trans_le (min_le_left _ _))

theorem exists_obox {x x' : Space d} (h : x' ≠ x) : ∃ δ : ℝ, 0 < δ ∧ x' ∉ obox x δ := by
  by_contra hcon
  push Not at hcon
  refine h (PiLp.ext fun i => ?_)
  by_contra hne
  have h1 : 0 < |x' i - x i| := abs_pos.2 (sub_ne_zero.2 hne)
  exact lt_irrefl _ (hcon _ h1 i)

theorem cbox_mem_nhds (x : Space d) {c : ℝ} (hc : 0 < c) : cbox x c ∈ 𝓝 x :=
  mem_of_superset ((HigherDimLFPP.DGZ.isOpen_obox x c).mem_nhds fun i => by simpa using hc) fun _ hy i => (hy i).le

/-- **lower semicontinuity at a pair at finite distance**, for a length metric with contact in small shells -/
theorem le_of_frequently (hreg : IsLocallyRegular E) (hlen : E.IsLength) {C : ℝ} (hC : 0 ≤ C) {x y : Space d} (hx : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ N : ℕ, ∃ (z : Fin N → Space d) (r : Fin N → ℝ) (c : ℝ), 0 < c ∧
      (∀ i, 0 < r i ∧ Contact E (z i) (r i) C ∧ cbox x c ⊆ cbox (z i) (r i) ∧ obox (z i) (2 * r i) ⊆ obox x δ) ∧ Pairwise fun i k => Disjoint (buf (z i) (r i)) (buf (z k) (r k)))
    (hy : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ N : ℕ, ∃ (z : Fin N → Space d) (r : Fin N → ℝ) (c : ℝ), 0 < c ∧
      (∀ i, 0 < r i ∧ Contact E (z i) (r i) C ∧ cbox y c ⊆ cbox (z i) (r i) ∧ obox (z i) (2 * r i) ⊆ obox y δ) ∧ Pairwise fun i k => Disjoint (buf (z i) (r i)) (buf (z k) (r k)))
    (hxy : x ≠ y) (hfin : E (x, y) ≠ ∞) {c : ℝ≥0∞} (h : ∃ᶠ p in 𝓝 (x, y), E p < c) : E (x, y) ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hctop
  · exact le_top
  obtain ⟨δx, hδx, Hx⟩ := hx
  obtain ⟨δy, hδy, Hy⟩ := hy
  -- the estimate with `N` shells and an error `η`
  have key : ∀ (N : ℕ) (η : ℝ), 0 < N → 0 < η → E (x, y) ≤ ENNReal.ofReal (1 + 2 * C / N) * (ENNReal.ofReal η + c + ENNReal.ofReal η) + ENNReal.ofReal η := fun N η hN hη => by
    have hη' : 0 < ENNReal.ofReal η := ENNReal.ofReal_pos.2 hη
    obtain ⟨x', hx', hxl⟩ := exists_close hlen hxy hfin hη'
    obtain ⟨y', hy', hyl⟩ := exists_close hlen hxy.symm (by rwa [E.comm]) hη'
    rw [E.comm] at hyl
    obtain ⟨lx, Qx, hQx, hx0, hx1, hxL⟩ := Loc.exists_curve_lt hlen hxl
    obtain ⟨ly, Qy, hQy, hy0, hy1, hyL⟩ := Loc.exists_curve_lt hlen hyl
    obtain ⟨d1, hd1, hd1'⟩ := exists_obox hx'
    obtain ⟨d2, hd2, hd2'⟩ := exists_obox hy'
    obtain ⟨d3, hd3, hd3'⟩ := exists_obox hxy.symm
    obtain ⟨d4, hd4, hd4'⟩ := exists_obox hxy
    have half : ∀ {u v : Space d} {δ δ' : ℝ}, v ∉ obox u δ' → 0 < δ' → δ ≤ δ' / 2 → ∀ᶠ w in 𝓝 v, w ∉ obox u δ := fun {u v δ δ'} h1 h2 h3 => by
      filter_upwards [cbox_mem_nhds v (half_pos h2)] with w hw hcon
      refine h1 fun i => ?_
      have a1 := abs_le.1 (hw i); have a2 := abs_lt.1 (hcon i)
      exact abs_lt.2 ⟨by linarith [a1.2, a2.1], by linarith [a1.1, a2.2]⟩
    set δ := min (min d1 (d3 / 2)) (δx / 2) with hδ
    set δ' := min (min d2 (d4 / 2)) (δy / 2) with hδ'
    have hδ0 : 0 < δ := by positivity
    have hδ0' : 0 < δ' := by positivity
    obtain ⟨z, r, e, he, hz, hzd⟩ := Hx δ hδ0 ((min_le_right _ _).trans_lt (by linarith)) N
    obtain ⟨z', r', e', he', hz', hzd'⟩ := Hy δ' hδ0' ((min_le_right _ _).trans_lt (by linarith)) N
    have ev : ∀ᶠ p : Space d × Space d in 𝓝 (x, y), (p.1 ∈ cbox x e ∧ p.2 ∉ obox x δ) ∧ (p.2 ∈ cbox y e' ∧ p.1 ∉ obox y δ') := by
      have t1 : Tendsto Prod.fst (𝓝 (x, y)) (𝓝 x) := continuous_fst.tendsto _
      have t2 : Tendsto Prod.snd (𝓝 (x, y)) (𝓝 y) := continuous_snd.tendsto _
      exact ((t1.eventually (cbox_mem_nhds x he)).and (t2.eventually (half hd3' hd3 ((min_le_left _ _).trans (min_le_right _ _))))).and
        ((t2.eventually (cbox_mem_nhds y he')).and (t1.eventually (half hd4' hd4 ((min_le_left _ _).trans (min_le_right _ _)))))
    obtain ⟨p, hp, ⟨p1, p2⟩, p3, p4⟩ := (h.and_eventually ev).exists
    obtain ⟨l, P, hP, hP0, hP1, hPL⟩ := Loc.exists_curve_lt hlen (show E (p.1, p.2) < c from hp)
    have fx : FinCurve E univ Qx 0 lx := ⟨hQx, hxL.ne_top, mapsTo_univ _ _⟩
    have fy : FinCurve E univ Qy 0 ly := ⟨hQy, hyL.ne_top, mapsTo_univ _ _⟩
    have fp : FinCurve E univ P 0 l := ⟨hP, hPL.ne_top, mapsTo_univ _ _⟩
    have big : ∀ {u v : Space d} {a b : ℝ}, a ≤ b → v ∉ obox u b → v ∉ obox u a := fun h1 h2 h3 => h2 fun i => (h3 i).trans_le h1
    obtain ⟨Q, s, t, hQ, hs, ht, -, hL⟩ := Jon.main_b E C η N 2 univ (fun i => if i = 0 then Qx else if i = 1 then P else Qy) (fun _ => 0) (fun i => if i = 0 then lx else if i = 1 then l else ly) hN hC hη
      (fun i hi => by
        interval_cases i
        · exact ⟨fx.1, fx.2⟩
        · exact ⟨fp.1, fp.2⟩
        · exact ⟨fy.1, fy.2⟩)
      (fun i hi => by
        interval_cases i
        · change Linked E C N univ Qx 0 lx P 0 l
          refine ⟨z, r, fun k => ⟨(hz k).1, subset_univ _, (hz k).2.1, ?_, ?_⟩, hzd⟩
          · refine hasArm_out hreg fx (hz k).1 ((hz k).2.2.1 ?_) fun hcon => ?_
            · rw [hx0]; exact fun i => by simpa using he.le
            · have h1 := (hz k).2.2.2 hcon
              rw [hx1] at h1
              exact big ((min_le_left _ _).trans (min_le_left _ _)) hd1' h1
          · refine hasArm_out hreg fp (hz k).1 ((hz k).2.2.1 (by rw [hP0]; exact p1)) fun hcon => ?_
            have h1 := (hz k).2.2.2 hcon
            rw [hP1] at h1; exact p2 h1
        · change Linked E C N univ P 0 l Qy 0 ly
          refine ⟨z', r', fun k => ⟨(hz' k).1, subset_univ _, (hz' k).2.1, ?_, ?_⟩, hzd'⟩
          · refine hasArm_in hreg fp (hz' k).1 ((hz' k).2.2.1 (by rw [hP1]; exact p3)) fun hcon => ?_
            have h1 := (hz' k).2.2.2 hcon
            rw [hP0] at h1; exact p4 h1
          · refine hasArm_in hreg fy (hz' k).1 ((hz' k).2.2.1 ?_) fun hcon => ?_
            · rw [hy1]; exact fun i => by simpa using he'.le
            · have h1 := (hz' k).2.2.2 hcon
              rw [hy0] at h1
              exact big ((min_le_left _ _).trans (min_le_left _ _)) hd2' h1)
    have e1 : Q s = x := hs.trans hx0
    have e2 : Q t = y := ht.trans hy1
    rw [← e1, ← e2]
    refine (E.le_len Q hQ.1).trans (hL.trans ?_)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ite_true, one_ne_zero, ite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    gcongr
  -- the limits
  have h1 : ∀ η : ℝ, 0 < η → E (x, y) ≤ (ENNReal.ofReal η + c + ENNReal.ofReal η) + ENNReal.ofReal η := fun η hη => by
    have t1 : Tendsto (fun N : ℕ => ENNReal.ofReal (1 + 2 * C / N) * (ENNReal.ofReal η + c + ENNReal.ofReal η) + ENNReal.ofReal η) atTop (𝓝 (ENNReal.ofReal (1 + 0) * (ENNReal.ofReal η + c + ENNReal.ofReal η) + ENNReal.ofReal η)) := by
      refine (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ((tendsto_const_div_atTop_nhds_zero_nat (2 * C)).const_add 1)) (Or.inr ?_)).add_const _
      exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hctop⟩, ENNReal.ofReal_ne_top⟩
    rw [add_zero, ENNReal.ofReal_one, one_mul] at t1
    exact ge_of_tendsto t1 ((eventually_gt_atTop 0).mono fun N hN => key N η hN hη)
  have t2 : Tendsto (fun η : ℝ => (ENNReal.ofReal η + c + ENNReal.ofReal η) + ENNReal.ofReal η) (𝓝[>] 0) (𝓝 ((0 + c + 0) + 0)) := by
    have h0 : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [ENNReal.ofReal_zero] at this
    exact ((h0.add_const c).add h0).add h0
  simp only [zero_add, add_zero] at t2
  exact ge_of_tendsto t2 (eventually_mem_nhdsWithin.mono fun η hη => h1 η hη)

theorem W_cmp {K : ℝ} (hK : 0 < K) {F G : ExtMetric (Space d)} (hF : IsLocallyRegular F) (hG : IsLocallyRegular G) (h : Cmp K F G) (f : C(Space d, ℝ)) : Cmp K (W ψ F f) (W ψ G f) := by
  have key : ∀ {F G : ExtMetric (Space d)}, IsLocallyRegular F → IsLocallyRegular G → (∀ x y, G (x, y) ≤ ENNReal.ofReal K * F (x, y)) → ∀ x y, W ψ G f (x, y) ≤ ENNReal.ofReal K * W ψ F f (x, y) := fun {F G} hF hG h x y => by
    let c : PosReal := ⟨K, hK⟩
    have h1 := Nor.weylMet_mono (Nor.isLocallyRegular_smulMet hF c) hG (fun x y => by rw [smulMet_apply]; exact h x y) (continuous_expW ψ f) (expW_pos ψ f) x y
    rw [Nor.weylMet_smulMet, smulMet_apply] at h1
    exact h1
  exact fun x y => ⟨key hF hG (fun x y => (h x y).1) x y, key hG hF (fun x y => (h x y).2) x y⟩

/-- **`e^{ψf}·E` is lsc for every continuous `f`.** -/
theorem lsc_all (hψ : 0 < ψ) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 < K) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hsm : Small D C) (hE : IsLocallyRegular E) (hcmp : Cmp K D E) (f : C(Space d, ℝ))
    (hl : LowerSemicontinuous fun p => W ψ D f p) : LowerSemicontinuous fun p => W ψ E f p := by
  have hreg : IsLocallyRegular (W ψ E f) := W_reg hE f
  have hcf := W_cmp (ψ := ψ) hK hD hE hcmp f
  rintro ⟨x, y⟩ c hc
  by_contra hcon
  obtain ⟨c', hc1, hc2⟩ := exists_between (show c < W ψ E f (x, y) from hc)
  have hfr : ∃ᶠ p in 𝓝 (x, y), W ψ E f p < c' := (not_eventually.1 hcon).mono fun p hp => (not_lt.1 hp).trans_lt hc1
  have hxy : x ≠ y := fun h => by subst h; rw [(W ψ E f).self x] at hc2; exact not_lt_bot hc2
  have hD1 : W ψ D f (x, y) ≤ ENNReal.ofReal K * c' := by
    refine le_of_not_gt fun h => ?_
    obtain ⟨p, h1, h2⟩ := (hfr.and_eventually (hl (x, y) _ h)).exists
    exact absurd (h2.trans_le ((hcf p.1 p.2).2)) (not_lt.2 (mul_le_mul' le_rfl h1.le))
  have hfin : W ψ E f (x, y) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc2.ne_top) hD1)) (hcf x y).1
  obtain ⟨B, hB⟩ := ((NonposCharge.isCompact_cbox x 1).union (NonposCharge.isCompact_cbox y 1)).exists_bound_of_continuousOn f.continuous.continuousOn
  have hsh : ∀ u : Space d, cbox u 1 ⊆ cbox x 1 ∪ cbox y 1 → ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ N : ℕ, ∃ (z : Fin N → Space d) (r : Fin N → ℝ) (c : ℝ), 0 < c ∧
      (∀ i, 0 < r i ∧ Contact (W ψ E f) (z i) (r i) (Real.exp (ψ * B) * (K * C * K * Real.exp (ψ * B))) ∧ cbox u c ⊆ cbox (z i) (r i) ∧ obox (z i) (2 * r i) ⊆ obox u δ) ∧ Pairwise fun i k => Disjoint (buf (z i) (r i)) (buf (z k) (r k)) := fun u hu => by
    refine ⟨1, one_pos, fun δ h1 h2 N => ?_⟩
    obtain ⟨z, r, c, h3, h4, h5⟩ := exists_shells hsm u h1 N
    refine ⟨z, r, c, h3, fun i => ?_, h5⟩
    obtain ⟨a1, -, a3, a4, a5, a6⟩ := h4 i
    exact ⟨a1, contact_W_local hψ hE a1 (fun v hv => hB v (hu fun j => (a6 hv j).trans h2.le)) (by positivity) (contact_cmp hK hC hcmp a3), a4, a5⟩
  exact absurd (le_of_frequently hreg hreg.isLength (by positivity) (hsh x subset_union_left) (hsh y subset_union_right) hxy hfin hfr) (not_le.2 hc2)

end AlmostSureLFPP.Rul
