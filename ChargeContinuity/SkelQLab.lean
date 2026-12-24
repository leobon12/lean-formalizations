import ChargeContinuity.SkelQ
import ChargeContinuity.SkelRDef
import ChargeContinuity.A6Defs
import ChargeContinuity.A7Main

/-!
# From `StQ10` to Section 7: `TwoEnt` gives the labels `IsLab`, `IsQList` gives `IsList`

* `isVis_of_isQGeo`: a path which is a geodesic for `W·M` between its points in `𝒱`, parametrized by its length, is a visiting path for every weight which is equal to `W` on `𝒱`.
* `isLab_of_twoEnt`: the unit of `E` disappears: if `s_s(z,r) ≤ (1+v) s_t(z,r)` then `(1+12v)(1+v) ≤ 1+14v` for `v < 1/100`.
* `exists_isList`: the list as a set of continuous functions.

For `StR2`: the hypothesis `𝔇 F = e^{tF}·𝔇 0` holds almost surely for all `F` which vanish off the shell (`OffShell`) at once, by the Weyl clause; `R2.labS_of` gives the label under this weaker hypothesis. The metrics are locally regular by `A7.ae_reg`; the ratio of the units is a matter of `|t-s| n ≤ cv` (last clause of `StR2`), with `|log s_s/s_t| ≤ |χ(t)-χ(s)| log(1/r) + |t-s| |m_{z,r}|`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist weylMet)
open scoped ENNReal NNReal

namespace ChargeContinuity.Skel

variable {d : ℕ}

theorem wdist_mono_set (M : ExtMetric (Space d)) (w : Space d → ℝ) {U V : Set (Space d)} (h : U ⊆ V) (x y : Space d) : wdist M w V x y ≤ wdist M w U x y :=
  le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => iInf₂_le_of_le P u <| iInf₂_le_of_le v hP <| iInf₂_le_of_le (hm.mono_right h) h0 <| iInf_le_of_le h1 le_rfl

/-- parametrization by length -/
structure IsClock (M' : ExtMetric (Space d)) (Q R : ℝ → Space d) (a b L : ℝ) (σ : ℝ → ℝ) : Prop where
  le : a ≤ b
  mono : MonotoneOn σ (Icc a b)
  image : σ '' Icc a b = Icc 0 L
  eq : ∀ τ ∈ Icc a b, Q τ = R (σ τ)
  len : ∀ τ ∈ Icc a b, ∀ τ' ∈ Icc a b, τ ≤ τ' → M'.len Q τ τ' = ENNReal.ofReal (σ τ' - σ τ)
  cont : ContinuousOn Q (Icc a b)

theorem isVis_of_isQGeo {M : ExtMetric (Space d)} (hM : Tkt.Reg M) {W w : Space d → ℝ} (hW : Continuous W) (hpos : ∀ x, 0 < W x) {z : Space d} {r : ℝ} (hw : EqOn w W (insp z r)) {Q : ℝ → Space d} {a b : ℝ}
    (hQ : IsQGeo (weylMet M W) (insp z r) 1 Q a b) (h0 : 5 * r ≤ ‖Q a - z‖) (h1 : 5 * r ≤ ‖Q b - z‖) : ∃ (R : ℝ → Space d) (L : ℝ) (σ : ℝ → ℝ), IsVis M w z r R 0 L ∧ IsClock (weylMet M W) Q R a b L σ := by
  have hreg := hM.weyl hW hpos
  obtain ⟨R, σ, hR, hσ, himg, -, -, heq, hlen, hR0, hR1, -⟩ := A7.exists_arclength hQ.curve hQ.finite (mapsTo_univ _ _)
  refine ⟨R, _, σ, ⟨ENNReal.toReal_nonneg, NonposCharge.Proofs.isCurve_continuousOn hreg hR.isCurve, by rwa [hR0], by rwa [hR1], fun s s' h2 h3 h4 hm => ?_, fun s s' h2 h3 h4 hs hs' => ?_⟩,
    ⟨hQ.curve.1, hσ, himg, heq, hlen, NonposCharge.Proofs.isCurve_continuousOn hreg hQ.curve⟩⟩
  · have e := hR.3 s s' h2 h3 h4
    have hc := (Tkt.weylMet_curve (P := R) hM hW hpos).1 ⟨⟨h3, hR.isCurve.2.mono (Icc_subset_Icc h2 h4)⟩, by rw [e]; exact ENNReal.ofReal_ne_top⟩
    rw [wlen, dite_eq_left ⟨hc.1, hc.2⟩, ← e, Tkt.len_weylMet hM hW hpos hc.1 hc.2]
    exact NonposCharge.Proofs.Cnt.arcIntegral_congr hc.1 hc.2 fun u hu => hw (hm hu)
  · rcases h3.eq_or_lt with rfl | h3
    · simp
    obtain ⟨τ, hτ, rfl⟩ := himg.ge ⟨h2, h3.le.trans h4⟩
    obtain ⟨τ', hτ', rfl⟩ := himg.ge ⟨h2.trans h3.le, h4⟩
    have hlt : τ ≤ τ' := le_of_not_gt fun h => not_le.2 h3 (hσ hτ' hτ h.le)
    rw [← heq τ hτ] at hs ⊢
    rw [← heq τ' hτ'] at hs' ⊢
    have h5 := hQ.bound τ τ' hτ.1 hlt hτ'.2 hs hs'
    rwa [hlen τ hτ τ' hτ' hlt, ENNReal.ofReal_one, one_mul, ← A6.wdist_eq_intDist hM hW hpos hw] at h5

namespace IsClock
variable {M' : ExtMetric (Space d)} {Q R : ℝ → Space d} {a b L : ℝ} {σ : ℝ → ℝ}

theorem visits_eq (h : IsClock M' Q R a b L σ) (F : Set (Space d)) : visits R 0 L F = σ '' visits Q a b F := by
  ext x
  constructor
  · rintro ⟨hx, hF⟩
    obtain ⟨τ, hτ, rfl⟩ := h.image.ge hx
    exact ⟨τ, ⟨hτ, by rwa [h.eq τ hτ]⟩, rfl⟩
  · rintro ⟨τ, ⟨hτ, hF⟩, rfl⟩
    exact ⟨h.image.le ⟨τ, hτ, rfl⟩, by rwa [← h.eq τ hτ]⟩

theorem fst_lst (h : IsClock M' Q R a b L σ) {F : Set (Space d)} (hF : IsClosed F) (hne : (visits Q a b F).Nonempty) :
    sInf (visits Q a b F) ∈ Icc a b ∧ sSup (visits Q a b F) ∈ Icc a b ∧ sInf (visits Q a b F) ≤ sSup (visits Q a b F) ∧ fstV R 0 L F = σ (sInf (visits Q a b F)) ∧ lstV R 0 L F = σ (sSup (visits Q a b F)) := by
  have hc : IsCompact (visits Q a b F) := isCompact_Icc.of_isClosed_subset (h.cont.preimage_isClosed_of_isClosed isClosed_Icc hF) fun τ hτ => hτ.1
  have h1 := hc.isLeast_sInf hne
  have h2 := hc.isGreatest_sSup hne
  refine ⟨h1.1.1, h2.1.1, h1.2 h2.1, ?_, ?_⟩
  · rw [fstV, h.visits_eq]
    exact IsLeast.csInf_eq ⟨⟨_, h1.1, rfl⟩, by rintro _ ⟨τ, hτ, rfl⟩; exact h.mono h1.1.1 hτ.1 (h1.2 hτ)⟩
  · rw [lstV, h.visits_eq]
    exact IsGreatest.csSup_eq ⟨⟨_, h2.1, rfl⟩, by rintro _ ⟨τ, hτ, rfl⟩; exact h.mono hτ.1 h2.1.1 (h2.2 hτ)⟩

theorem spn_eq (h : IsClock M' Q R a b L σ) {F : Set (Space d)} (hF : IsClosed F) (hne : (visits Q a b F).Nonempty) : spn M' Q a b F = ENNReal.ofReal (lstV R 0 L F - fstV R 0 L F) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.fst_lst hF hne
  rw [spn, ite_eq_left hne, h4, h5, h.len _ h1 _ h2 h3]

theorem spanLe (h : IsClock M' Q R a b L σ) {z : Space d} {r A : ℝ} (hA : 0 ≤ A) (hs : spn M' Q a b (Metric.closedBall z (5 * r)) ≤ ENNReal.ofReal A) : SpanLe R 0 L z r A := by
  intro s hs1 s' hs2
  have hne : (visits Q a b (Metric.closedBall z (5 * r))).Nonempty := by
    rw [h.visits_eq] at hs1; exact hs1.imp fun _ h => h.1
  rw [h.spn_eq Metric.isClosed_closedBall hne, ENNReal.ofReal_le_ofReal_iff hA] at hs
  have hb : BddAbove (visits R 0 L (Metric.closedBall z (5 * r))) := ⟨L, fun _ h => h.1.2⟩
  have hb' : BddBelow (visits R 0 L (Metric.closedBall z (5 * r))) := ⟨0, fun _ h => h.1.1⟩
  have h3 : s' ≤ lstV R 0 L (Metric.closedBall z (5 * r)) := le_csSup hb hs2
  have h4 : fstV R 0 L (Metric.closedBall z (5 * r)) ≤ s := csInf_le hb' hs1
  linarith

/-- times on the old path, in the same order -/
theorem exists_inv (h : IsClock M' Q R a b L σ) : ∃ ρ : ℝ → ℝ, (∀ x ∈ Icc 0 L, ρ x ∈ Icc a b ∧ σ (ρ x) = x ∧ Q (ρ x) = R x) ∧ (∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y → ρ x ≤ ρ y) ∧
    (∀ x ∈ Icc 0 L, ∀ τ ∈ Icc a b, (τ ≤ ρ x → σ τ ≤ x) ∧ (ρ x ≤ τ → x ≤ σ τ)) := by
  have h1 : ∀ x, ∃ τ, x ∈ Icc 0 L → τ ∈ Icc a b ∧ σ τ = x := fun x => by
    by_cases hx : x ∈ Icc 0 L
    · obtain ⟨τ, hτ, h2⟩ := h.image.ge hx; exact ⟨τ, fun _ => ⟨hτ, h2⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose ρ hρ using h1
  refine ⟨ρ, fun x hx => ⟨(hρ x hx).1, (hρ x hx).2, by rw [h.eq _ (hρ x hx).1, (hρ x hx).2]⟩, fun x hx y hy hxy => ?_, fun x hx τ hτ => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
  · rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    · refine le_of_not_gt fun h2 => not_le.2 hxy ?_
      have := h.mono (hρ y hy).1 (hρ x hx).1 h2.le
      rwa [(hρ y hy).2, (hρ x hx).2] at this
  · have := h.mono hτ (hρ x hx).1 h2; rwa [(hρ x hx).2] at this
  · have := h.mono (hρ x hx).1 hτ h2; rwa [(hρ x hx).2] at this

end IsClock

theorem intDist_le_wdist {M : ExtMetric (Space d)} (hM : Tkt.Reg M) {W w : Space d → ℝ} (hW : Continuous W) (hpos : ∀ x, 0 < W x) {z : Space d} {r : ℝ} (hr : 0 < r) (hw : EqOn w W (insp z r)) (x y : Space d) : intDist (weylMet M W) (insR z r) x y ≤ wdist M w (inspC z r) x y := by
  rw [show intDist (weylMet M W) (insR z r) x y = wdist M w (insp z r) x y from (A6.wdist_eq_intDist hM hW hpos hw x y).symm]
  exact wdist_mono_set M w (inspC_subset z hr) x y

/-- **`TwoEnt` gives a label.** `𝔇 F = e^{tF}·𝔇 0`, `𝔈 F = e^{sF}·𝔈 0`; `P` a geodesic of `𝔇 0` for comparisons in `𝒱`, of span `≤ A₀ s_t`, which meets `B̄(z,r/1000)`. -/
theorem isLab_of_twoEnt {𝔇 𝔈 : C(Space d, ℝ) → ExtMetric (Space d)} {t s v g₀ bv A₀ uM uN : ℝ} {z : Space d} {r : ℝ} {𝓛 : Finset (Space d → ℝ)} (hD : Tkt.Reg (𝔇 0)) (hE : Tkt.Reg (𝔈 0))
    (hDw : ∀ F : C(Space d, ℝ), 𝔇 F = weylMet (𝔇 0) fun x => Real.exp (t * F x)) (hEw : ∀ F : C(Space d, ℝ), 𝔈 F = weylMet (𝔈 0) fun x => Real.exp (s * F x))
    (hr : 0 < r) (hv : 0 < v) (hv1 : v < 1 / 100) (hg : 0 ≤ g₀) (hA : 0 ≤ A₀) (hM : 0 < uM) (hratio : uN ≤ (1 + v) * uM) (hc : ∀ f ∈ 𝓛, Continuous f) (h : TwoEnt (𝔇 0) (𝔈 0) t s 𝓛 z r uM uN A₀ g₀ bv v)
    {P : ℝ → Space d} {u₁ u₂ : ℝ} (hP : IsQGeo (𝔇 0) (insR z r) 1 P u₁ u₂) (h1 : 5 * r ≤ ‖P u₁ - z‖) (h2 : 5 * r ≤ ‖P u₂ - z‖) (hsp : spn (𝔇 0) P u₁ u₂ (Metric.closedBall z (5 * r)) ≤ ENNReal.ofReal (A₀ * uM))
    (hhit : (visits P u₁ u₂ (Metric.closedBall z (r / 1000))).Nonempty) : ∃ f : C(Space d, ℝ), ⇑f ∈ 𝓛 ∧ IsLab 𝔇 𝔈 v g₀ bv A₀ uM z r f P u₁ u₂ := by
  have hAu : 0 ≤ A₀ * uM := by positivity
  have e0 : 𝔇 0 = weylMet (𝔇 0) fun _ => 1 := by simpa using hDw 0
  rw [e0] at hP
  obtain ⟨R, L, σ, hR, hσ⟩ := isVis_of_isQGeo hD continuous_const (fun _ => one_pos) (w := fun _ => 1) (fun _ _ => rfl) hP h1 h2
  rw [← e0] at hσ
  obtain ⟨τ, hτ, hτz⟩ := hhit
  obtain ⟨f, hf, g1, g2, g3⟩ := h R 0 L hR (hσ.spanLe hAu hsp) ⟨σ τ, hσ.image.le ⟨τ, hτ, rfl⟩, by rw [← hσ.eq τ hτ]; exact mem_closedBall_iff_norm.1 hτz⟩
  have hne : (visits P u₁ u₂ (Metric.closedBall z r)).Nonempty := ⟨τ, hτ, Metric.closedBall_subset_closedBall (by linarith) hτz⟩
  refine ⟨⟨f, hc f hf⟩, hf, ?_, fun f' hf' _ Q a b hQ k1 k2 hsQ => ?_⟩
  · obtain ⟨m1, m2, m3, m4, m5⟩ := hσ.fst_lst Metric.isClosed_closedBall hne
    rw [hσ.spn_eq Metric.isClosed_closedBall hne, hDw (plc _ z r)]
    rw [hσ.eq _ m1, hσ.eq _ m2, ← m4, ← m5]
    calc _ ≤ ENNReal.ofReal (lstV R 0 L (Metric.closedBall z r) - fstV R 0 L (Metric.closedBall z r) - 2 * g₀ * uM) + ENNReal.ofReal (2 * g₀ * uM) :=
          add_le_add ((intDist_le_wdist hD (((plc ⟨f, hc f hf⟩ z r).continuous.const_mul t).rexp) (fun _ => Real.exp_pos _) hr (fun _ _ => rfl) _ _).trans g1) le_rfl
      _ = _ := by rw [← ENNReal.ofReal_add (by linarith) (by positivity)]; congr 1; ring
  · set F : C(Space d, ℝ) := plc ⟨f, hc f hf⟩ z r + f' with hFdef
    have hFeq : ∀ x ∈ insp z r, F x = mvf f z r x := fun x hx => by
      have hx' : ‖x - z‖ < r * 12 := hx.2
      have : f' x = 0 := hf' x (mem_closedBall_iff_norm.2 (by linarith))
      rw [hFdef, ContinuousMap.add_apply, this, add_zero]; rfl
    have hw : ∀ u : ℝ, EqOn (ew u (mvf f z r)) (fun x => Real.exp (u * F x)) (insp z r) := fun u x hx => by dsimp only; rw [ew, hFeq x hx]
    rw [hDw F] at hQ hsQ ⊢
    obtain ⟨R', L', σ', hR', hσ'⟩ := isVis_of_isQGeo hD (by fun_prop) (fun _ => Real.exp_pos _) (hw t) hQ k1 k2
    obtain ⟨ρ, r1, r2, r3⟩ := hσ'.exists_inv
    refine (g3 R' 0 L' hR' (hσ'.spanLe hAu hsQ)).imp ?_ ?_
    · rintro ⟨α, α', l1, l2, l3, l4, l5, l6⟩
      have hα : α ∈ Icc 0 L' := ⟨l1, l2.trans l3⟩
      have hα' : α' ∈ Icc 0 L' := ⟨l1.trans l2, l3⟩
      have hle := r2 α hα α' hα' l2
      have hlen : (weylMet (𝔇 0) fun x => Real.exp (t * F x)).len Q (ρ α) (ρ α') = ENNReal.ofReal (α' - α) := by
        rw [hσ'.len _ (r1 α hα).1 _ (r1 α' hα').1 hle, (r1 α hα).2.1, (r1 α' hα').2.1]
      refine ⟨ρ α, ρ α', (r1 α hα).1.1, hle, (r1 α' hα').1.2, fun τ hτ => ?_, ?_, ?_⟩
      · have hτ' : τ ∈ Icc a b := ⟨(r1 α hα).1.1.trans hτ.1, hτ.2.trans (r1 α' hα').1.2⟩
        rw [hσ'.eq τ hτ']
        have := l4 (x := σ' τ) ⟨(r3 α hα τ hτ').2 hτ.1, (r3 α' hα' τ hτ').1 hτ.2⟩
        exact ⟨this.1, inspC_subset z hr this.2⟩
      · rw [hlen]; exact ENNReal.ofReal_le_ofReal l5
      · rw [hlen, hEw F, (r1 α hα).2.2, (r1 α' hα').2.2, ← ENNReal.ofReal_mul (by positivity)]
        refine ((intDist_le_wdist hE (by fun_prop) (fun _ => Real.exp_pos _) hr (hw s) _ _).trans l6).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by linarith)))
        have : uN / uM ≤ 1 + v := by rwa [div_le_iff₀ hM]
        calc (1 + 12 * v) * (uN / uM) ≤ (1 + 12 * v) * (1 + v) := mul_le_mul_of_nonneg_left this (by positivity)
          _ ≤ 1 + 14 * v := by nlinarith
    · rintro ⟨n, α, α', l1, l2, l3, l4, l5⟩
      have hL : (0 : ℝ) ≤ L' := hR'.le
      have mα : ∀ i, α i ∈ Icc 0 L' := fun i => ⟨(l2 i).1, (l2 i).2.1.trans (l2 i).2.2.1⟩
      have mα' : ∀ i, α' i ∈ Icc 0 L' := fun i => ⟨(l2 i).1.trans (l2 i).2.1, (l2 i).2.2.1⟩
      have cost : ∀ i, intDist (𝔇 0) (insR z r) (Q (ρ (α i))) (Q (ρ (α' i))) ≤ intDist (𝔇 0) (inspC z r) (R' (α i)) (R' (α' i)) := fun i => by
        rw [(r1 _ (mα i)).2.2, (r1 _ (mα' i)).2.2, ← wdist_one, ← wdist_one]
        exact wdist_mono_set _ _ (inspC_subset z hr) _ _
      have rest : ∀ τ ∈ Icc a b, (∀ i, τ ∉ Ioo (ρ (α i)) (ρ (α' i))) → 0 ≤ (plc ⟨f, hc f hf⟩ z r) (Q τ) := fun τ hτ hn => by
        have := l5 (σ' τ) (hσ'.image.le ⟨τ, hτ, rfl⟩) fun i hi => hn i ⟨lt_of_not_ge fun h => not_le.2 hi.1 ((r3 _ (mα i) τ hτ).1 h), lt_of_not_ge fun h => not_le.2 hi.2 ((r3 _ (mα' i) τ hτ).2 h)⟩
        rwa [← hσ'.eq τ hτ] at this
      have ab := hσ'.le
      interval_cases n
      · exact ⟨a, a, a, a, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, ab, by simp, .inl rfl, .inl rfl, fun τ hτ _ _ => rest τ hτ fun i => i.elim0⟩
      · refine ⟨ρ (α 0), ρ (α' 0), ρ (α' 0), ρ (α' 0), _, 0, (r1 _ (mα 0)).1.1, r2 _ (mα 0) _ (mα' 0) (l2 0).2.1, le_rfl, le_rfl, (r1 _ (mα' 0)).1.2, ?_, .inr (cost 0), .inl rfl, fun τ hτ h3 _ => rest τ hτ fun i => by rwa [Subsingleton.elim i 0]⟩
        rw [add_zero]; simpa using l4
      · refine ⟨ρ (α 0), ρ (α' 0), ρ (α 1), ρ (α' 1), _, _, (r1 _ (mα 0)).1.1, r2 _ (mα 0) _ (mα' 0) (l2 0).2.1, r2 _ (mα' 0) _ (mα 1) (l3 0 1 (by decide)), r2 _ (mα 1) _ (mα' 1) (l2 1).2.1, (r1 _ (mα' 1)).1.2, ?_, .inr (cost 0), .inr (cost 1), fun τ hτ h3 h4 => rest τ hτ fun i => ?_⟩
        · simpa using l4
        · fin_cases i
          exacts [h3, h4]

/-- **the list** in the words of Section 7: `lam = 1/Y`, `M = Y` -/
theorem exists_isList {a b Y : ℝ} {𝓛 : Finset (Space d → ℝ)} (h : IsQList a b Y 𝓛) : ∃ 𝓛' : Finset C(Space d, ℝ), (𝓛'.card : ℝ) ≤ Y ∧ IsList a b (1 / Y) Y 𝓛' ∧ ∀ f : C(Space d, ℝ), ⇑f ∈ 𝓛 → f ∈ 𝓛' := by
  have hinj : Function.Injective fun f : C(Space d, ℝ) => ⇑f := DFunLike.coe_injective
  refine ⟨𝓛.preimage (fun f : C(Space d, ℝ) => ⇑f) hinj.injOn, ?_, ⟨fun f hf x hx => ?_, fun f hf t ht x => ?_, fun f hf t ht x => ?_, fun f hf => ?_⟩, fun f hf => Finset.mem_preimage.2 hf⟩
  · refine le_trans ?_ h.card
    exact_mod_cast Finset.card_le_card_of_injOn (fun f : C(Space d, ℝ) => ⇑f) (fun f hf => Finset.mem_preimage.1 hf) hinj.injOn
  · have h1 := (h.shift _ (Finset.mem_preimage.1 hf)).supp (subset_tsupport _ hx)
    have h2 : 1 * (1 / 20) < ‖x - 0‖ ∧ ‖x - 0‖ < 1 * 1 := h1
    simpa using h2
  · rw [one_div]; exact (h.weight _ (Finset.mem_preimage.1 hf) t ht x).1
  · rw [one_div, inv_inv]; exact (h.weight _ (Finset.mem_preimage.1 hf) t ht x).2
  · exact (h.shift _ (Finset.mem_preimage.1 hf)).cm

/-- the region `𝒱` of Section 7, and the window of `StD6`: `Tst z i` may be an event of `StQ10` at `(z, r_i)` -/
theorem insR_eq (z : Space d) (r : ℝ) : insR z r = insp z r := rfl
theorem insp_eq_ann (z : Space d) (r : ℝ) : insp z r = HigherDimLQGMetric.ann z (1 / 200 * r) (12 * r) := by rw [mul_comm _ r, mul_comm _ r]; rfl

end ChargeContinuity.Skel
