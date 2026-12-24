import ChargeContinuity.A6Met
import ChargeContinuity.SkelSDef

/-!
# `StA6`, part 6: clause (c), equicontinuity and limits of the minimizing paths along `M_n → M`

* `modulus`: a path of constant speed `L ≤ B` for `w·D` satisfies `m (|P(s)-P(t)| ∧ 1)^{b₁} ≤ B |s-t|`; `equicontinuous`: one modulus for all metrics with the same `m`.
* `exists_uniform_limit`: Arzelà–Ascoli on `[0,1]` for sequences with one modulus in a compact set.
* `exists_limit_path`: paths `P n` for `M_n = (w·D_n)(·,·;U)` with bounded speeds which start in a compact subset of `U` have a uniformly convergent subsequence; the limit stays in a compact subset of `U` and is Lipschitz for every `F` with `F ≤ liminf M_n` (clause (L)).
* `limit_isCS`: if `F = (w·D)(·,·;U)`, the limit is a path of `D`, its `w`-length is at most the limit of the lengths, and it is minimizing if the `P n` are and the values at the ends converge.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open ChargeContinuity.Skel (IsPath wlen wdist IsBdyWeight IsMin EpiOn)
open scoped ENNReal NNReal

namespace ChargeContinuity.A6
variable {d : ℕ} {D : ExtMetric (Space d)} {U K : Set (Space d)} {w : Space d → ℝ} {s t p m b₁ L B : ℝ} {P Q : ℝ → Space d} {Pl : Set (Space d)}

/-- for `U ≠ ∅` the exponent `b₁` is positive: `D(x,x) = 0` -/
theorem b_pos (hb : 0 ≤ b₁) (hm : 0 < m) (hlow : LowB D U m b₁) (hne : U.Nonempty) : 0 < b₁ := by
  refine hb.lt_of_ne' fun h0 => ?_
  obtain ⟨x, hx⟩ := hne
  have h1 := hlow x hx x hx
  rw [D.self, h0, Real.rpow_zero, mul_one] at h1
  exact absurd (ENNReal.ofReal_pos.2 hm) (not_lt.2 h1)

/-- **the modulus of a path of constant speed** -/
theorem modulus (hD : Reg D) (hw : IsBdyWeight U w p Pl) (hlow : LowB D U m b₁) (hP : IsCS D w U P L) (hL : L ≤ B) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    m * min ‖P s - P t‖ 1 ^ b₁ ≤ B * |s - t| := by
  have h1 := (hlow _ (hP.mapsTo hs) _ (hP.mapsTo ht)).trans ((le_wdist hw.one_le _ _).trans (hP.wdist_le hD (bdy_cont hw) (bdy_pos hw) hs ht))
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hP.nonneg (abs_nonneg _))] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))

/-- **Equicontinuity, uniform in `D`**: `δ` depends on `m`, `b₁`, `B`, `ε` only. -/
theorem equicontinuous (hb : 0 < b₁) (hm : 0 < m) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : ExtMetric (Space d)) (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl : Set (Space d)), Reg D → IsBdyWeight U w p Pl → LowB D U m b₁ →
      ∀ (P : ℝ → Space d) (L : ℝ), IsCS D w U P L → L ≤ B → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| < δ → ‖P s - P t‖ < ε := by
  have h0 : 0 < m * min ε 1 ^ b₁ := mul_pos hm (Real.rpow_pos_of_pos (by positivity) _)
  have hB : 0 < |B| + 1 := by positivity
  refine ⟨m * min ε 1 ^ b₁ / (|B| + 1), by positivity, fun D U w p Pl hD hw hlow P L hP hL s hs t ht hst => ?_⟩
  by_contra hcon
  have h1 := modulus hD hw hlow hP (hL.trans ((le_abs_self B).trans (lt_add_one _).le)) hs ht
  rw [lt_div_iff₀ hB] at hst
  have h2 : m * min ε 1 ^ b₁ ≤ m * min ‖P s - P t‖ 1 ^ b₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (min_le_min_right _ (not_lt.1 hcon)) hb.le) hm.le
  linarith

/-! ### Arzelà–Ascoli on `[0,1]` -/

theorem exists_uniform_limit (hK : IsCompact K) {P : ℕ → ℝ → Space d} (hPK : ∀ n, MapsTo (P n) (Icc 0 1) K)
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| < δ → ‖P n s - P n t‖ < ε) :
    ∃ (φ : ℕ → ℕ) (Q : ℝ → Space d), StrictMono φ ∧ TendstoUniformlyOn (fun n => P (φ n)) Q atTop (Icc 0 1) ∧ MapsTo Q (Icc 0 1) K ∧ ContinuousOn Q (Icc 0 1) := by
  classical
  have hc : ∀ n, Continuous fun s : Icc (0 : ℝ) 1 => P n s := fun n => Metric.continuous_iff.2 fun s ε hε => by
    obtain ⟨δ, hδ, h⟩ := hmod ε hε
    exact ⟨δ, hδ, fun t hts => by rw [dist_eq_norm]; exact h n t t.2 s s.2 hts⟩
  let X := Icc (0 : ℝ) 1
  let F : ℕ → BoundedContinuousFunction X (Space d) := fun n => BoundedContinuousFunction.mkOfCompact ⟨fun s : X => P n s, hc n⟩
  have hA : Equicontinuous ((↑) : range F → X → Space d) := fun s => Metric.equicontinuousAt_iff.2 fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := hmod ε hε
    refine ⟨δ, hδ, fun t ht f => ?_⟩
    obtain ⟨n, hn⟩ := f.property
    rw [← hn, dist_eq_norm]
    exact h n s s.2 t t.2 (by rw [abs_sub_comm]; exact ht)
  have hcomp : IsCompact (closure (range F)) := BoundedContinuousFunction.arzela_ascoli K hK (range F) (by rintro f t ⟨n, rfl⟩; exact hPK n t.2) hA
  obtain ⟨q, -, φ, hφ, hq⟩ := hcomp.tendsto_subseq fun n => subset_closure (mem_range_self n)
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hq
  let Q : ℝ → Space d := fun s => q (projIcc 0 1 zero_le_one s)
  have hQ : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), Q s = q ⟨s, hs⟩ := fun s hs => by simp only [Q, projIcc_of_mem zero_le_one hs]
  have hlim : TendstoUniformlyOn (fun n => P (φ n)) Q atTop (Icc 0 1) := Metric.tendstoUniformlyOn_iff.2 fun ε hε => by
    filter_upwards [Metric.tendstoUniformly_iff.1 hu ε hε] with n hn s hs
    rw [hQ s hs]; exact hn ⟨s, hs⟩
  exact ⟨φ, Q, hφ, hlim, fun s hs => hK.isClosed.mem_of_tendsto (hlim.tendsto_at hs) (Eventually.of_forall fun n => hPK _ hs), (q.continuous.comp continuous_projIcc).continuousOn⟩

/-! ### Clause (c) -/

/-- **Clause (c).** `D_n` with the same `(U,w,p,b₁)` and the same `m`; `P n` paths of constant speed `L n ≤ B` for `w·D_n`, which meet the compact set `K ⊂ U`. A subsequence converges uniformly on `[0,1]`, the speeds converge, the limit is in a compact subset of `U`; and
for every function `F` which is a lower limit of `M_n = (w·D_n)(·,·;U)` over `U × U` (clause (L)): `F(Q(s),Q(t)) ≤ L₀ |s-t|`. -/
theorem exists_limit_path {Dn : ℕ → ExtMetric (Space d)} (h : ∀ n, Std (Dn n) U w p Pl m b₁) (hK : IsCompact K) (hKU : K ⊆ U) {P : ℕ → ℝ → Space d} {L : ℕ → ℝ}
    (hP : ∀ n, IsCS (Dn n) w U (P n) (L n)) (hL : ∀ n, L n ≤ B) (hPK : ∀ n, ∃ s ∈ Icc (0 : ℝ) 1, P n s ∈ K) :
    ∃ (φ : ℕ → ℕ) (Q : ℝ → Space d) (L₀ κ : ℝ), StrictMono φ ∧ 0 < κ ∧ L₀ ∈ Icc 0 B ∧ Tendsto (fun n => L (φ n)) atTop (𝓝 L₀) ∧ TendstoUniformlyOn (fun n => P (φ n)) Q atTop (Icc 0 1) ∧
      MapsTo Q (Icc 0 1) (core U κ) ∧ (∀ n, MapsTo (P n) (Icc 0 1) (core U κ)) ∧ ContinuousOn Q (Icc 0 1) ∧
      ∀ F : Space d → Space d → ℝ≥0∞, (∀ x ∈ U, ∀ y ∈ U, ∀ xn yn : ℕ → Space d, Tendsto xn atTop (𝓝 x) → Tendsto yn atTop (𝓝 y) → F x y ≤ liminf (fun n => wdist (Dn n) w U (xn n) (yn n)) atTop) →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F (Q s) (Q t) ≤ ENNReal.ofReal (L₀ * |s - t|) := by
  have hB : 0 ≤ B := (hP 0).nonneg.trans (hL 0)
  have hb : 0 < b₁ := b_pos (h 0).b_nonneg (h 0).m_pos (h 0).low ⟨_, (hP 0).mapsTo (left_mem_Icc.2 zero_le_one)⟩
  obtain ⟨κ, hκ, hc⟩ := exists_core_eq (M := B) (h 0).isOpen (h 0).weight (h 0).b_nonneg (h 0).lt hK hKU (h 0).m_pos hB
  have hcore : ∀ n, MapsTo (P n) (Icc 0 1) (core U κ) := fun n =>
    (hc (Dn n) (h n).reg (h n).low).1 (P n) 0 1 (hP n).toIsPath (hP n).mapsTo (by rw [(hP n).total]; exact ENNReal.ofReal_le_ofReal (hL n)) (hPK n)
  obtain ⟨L₀, hL₀, ψ, hψ, hψl⟩ := isCompact_Icc.tendsto_subseq (x := L) fun n => (⟨(hP n).nonneg, hL n⟩ : L n ∈ Icc 0 B)
  obtain ⟨φ, Q, hφ, hu, hQ, hQc⟩ := exists_uniform_limit (isCompact_core (h 0).bounded hκ) (P := fun n => P (ψ n)) (fun n => hcore _) fun ε hε => by
    obtain ⟨δ, hδ, h1⟩ := equicontinuous (d := d) hb (h 0).m_pos B hε
    exact ⟨δ, hδ, fun n s hs t ht hst => h1 (Dn (ψ n)) U w p Pl (h (ψ n)).reg (h (ψ n)).weight (h (ψ n)).low (P (ψ n)) (L (ψ n)) (hP (ψ n)) (hL (ψ n)) s hs t ht hst⟩
  refine ⟨ψ ∘ φ, Q, L₀, κ, hψ.comp hφ, hκ, hL₀, hψl.comp hφ.tendsto_atTop, hu, hQ, hcore, hQc, fun F hF s hs t ht => ?_⟩
  -- a sequence along the subsequence, filled up with its limit
  have hθ : StrictMono (ψ ∘ φ) := hψ.comp hφ
  have fill : ∀ (x : Space d) (z : ℕ → Space d), Tendsto z atTop (𝓝 x) → ∃ xn : ℕ → Space d, Tendsto xn atTop (𝓝 x) ∧ ∀ n, xn ((ψ ∘ φ) n) = z n := fun x z hz => by
    classical
    refine ⟨fun k => if hk : ∃ n, (ψ ∘ φ) n = k then z hk.choose else x, ?_, fun n => ?_⟩
    · refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hz ε hε
      refine ⟨(ψ ∘ φ) N, fun k hk => ?_⟩
      by_cases h1 : ∃ n, (ψ ∘ φ) n = k
      · simp only [dite_eq_left h1]
        exact hN _ (hθ.le_iff_le.1 (hk.trans_eq h1.choose_spec.symm))
      · simp only [dite_eq_right h1, dist_self]; exact hε
    · have h1 : ∃ k, (ψ ∘ φ) k = (ψ ∘ φ) n := ⟨n, rfl⟩
      simp only [dite_eq_left h1]
      rw [hθ.injective h1.choose_spec]
  obtain ⟨xn, hx, hx'⟩ := fill (Q s) _ (hu.tendsto_at hs)
  obtain ⟨yn, hy, hy'⟩ := fill (Q t) _ (hu.tendsto_at ht)
  refine (hF _ (core_subset hκ (hQ hs)) _ (core_subset hκ (hQ ht)) xn yn hx hy).trans ?_
  have h2 : Tendsto (fun n => ENNReal.ofReal (L ((ψ ∘ φ) n) * |s - t|)) atTop (𝓝 (ENNReal.ofReal (L₀ * |s - t|))) := ENNReal.tendsto_ofReal ((hψl.comp hφ.tendsto_atTop).mul_const _)
  rw [← h2.liminf_eq]
  have h3 : liminf (fun n => wdist (Dn n) w U (xn n) (yn n)) atTop ≤ liminf (fun n => wdist (Dn ((ψ ∘ φ) n)) w U (xn ((ψ ∘ φ) n)) (yn ((ψ ∘ φ) n))) atTop := by
    change _ ≤ liminf ((fun n => wdist (Dn n) w U (xn n) (yn n)) ∘ (ψ ∘ φ)) atTop
    rw [liminf_comp]
    exact liminf_le_liminf_of_le hθ.tendsto_atTop
  refine h3.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
  simp only [hx', hy']
  exact (hP (ψ (φ n))).wdist_le (h (ψ (φ n))).reg (h (ψ (φ n))).cont (h (ψ (φ n))).wpos hs ht

/-- a map `Q : [0,1] → U` which is `L`-Lipschitz for `(w·D)(·,·;U)` is a path of `D` of `w`-length at most `L` -/
theorem wlen_le_of_lip (h : Std D U w p Pl m b₁) (hQU : MapsTo Q (Icc 0 1) U) (hL : 0 ≤ L) (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, wdist D w U (Q s) (Q t) ≤ ENNReal.ofReal (L * |s - t|)) :
    IsPath D Q 0 1 ∧ wlen D w Q 0 1 ≤ ENNReal.ofReal L := by
  classical
  let R : ℝ → U := fun s => if hs : s ∈ Icc (0 : ℝ) 1 then ⟨Q s, hQU hs⟩ else ⟨Q 0, hQU (left_mem_Icc.2 zero_le_one)⟩
  have hR : ∀ s ∈ Icc (0 : ℝ) 1, (R s : Space d) = Q s := fun s hs => by simp only [R, dite_eq_left hs]
  have h1 : LipschitzOnWith L.toNNReal ((locMet h).toExtMetric.pt ∘ R) (Icc 0 1) := fun s hs t ht => by
    have h2 : (locMet h).toExtMetric (R s, R t) ≤ ENNReal.ofReal (L * |s - t|) := by rw [locMet_apply', hR s hs, hR t ht]; exact hlip s hs t ht
    refine h2.trans_eq ?_
    rw [ENNReal.ofReal_mul hL, edist_dist, Real.dist_eq]; rfl
  have h3 : (locMet h).toExtMetric.len R 0 1 ≤ ENNReal.ofReal L := by
    have h4 := h1.comp_eVariationOn_le (g := id) (s := Icc 0 1) (mapsTo_id _)
    rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at h4
    exact h4
  have h5 := isPath_of_locMet h ⟨zero_le_one, h1.continuousOn⟩ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3)
  have h6 : EqOn (fun s => (R s : Space d)) Q (Icc 0 1) := fun s hs => hR s hs
  have h7 : D.len Q 0 1 = D.len (fun s => (R s : Space d)) 0 1 := le_antisymm (len_mono_of _ _ fun s hs t ht => by rw [hR s hs, hR t ht]) (len_mono_of _ _ fun s hs t ht => by rw [hR s hs, hR t ht])
  have h8 : IsPath D Q 0 1 := ⟨⟨zero_le_one, h5.curve.2.congr fun s hs => congrArg D.pt (h6 hs).symm⟩, by rw [h7]; exact h5.finite⟩
  refine ⟨h8, le_trans (le_of_eq ?_) ((locMet_len h h5).symm.le.trans h3)⟩
  obtain ⟨w', c1, c2, c3⟩ := exists_ext_path h.reg h.cont h.wpos h8 hQU
  rw [wlen_eq_len h.reg c1 c2 h8 c3 le_rfl zero_le_one le_rfl, wlen_eq_len h.reg c1 c2 h5 (fun s hs => by simp only [hR s hs]; exact c3 s hs) le_rfl zero_le_one le_rfl]
  exact le_antisymm (len_mono_of _ _ fun s hs t ht => by rw [hR s hs, hR t ht]) (len_mono_of _ _ fun s hs t ht => by rw [hR s hs, hR t ht])

/-- **Clause (c) for `M_n → M`.** If `M = (w·D)(·,·;U)` is a lower limit of the `M_n`, and the `P n` are minimizing with `M_n`-values at the ends which are asymptotically at most the `M`-value of the limits of the ends (for example if they converge to it), then the limit path is
minimizing for `M`, and the values converge along the subsequence. -/
theorem exists_limit_min {Dn : ℕ → ExtMetric (Space d)} (h : ∀ n, Std (Dn n) U w p Pl m b₁) {m' : ℝ} (hD : Std D U w p Pl m' b₁) (hK : IsCompact K) (hKU : K ⊆ U) {P : ℕ → ℝ → Space d} {L : ℕ → ℝ}
    (hP : ∀ n, IsCS (Dn n) w U (P n) (L n)) (hL : ∀ n, L n ≤ B) (hPK : ∀ n, ∃ s ∈ Icc (0 : ℝ) 1, P n s ∈ K)
    (hlower : ∀ x ∈ U, ∀ y ∈ U, ∀ xn yn : ℕ → Space d, Tendsto xn atTop (𝓝 x) → Tendsto yn atTop (𝓝 y) → wdist D w U x y ≤ liminf (fun n => wdist (Dn n) w U (xn n) (yn n)) atTop) :
    ∃ (φ : ℕ → ℕ) (Q : ℝ → Space d) (L₀ : ℝ), StrictMono φ ∧ 0 ≤ L₀ ∧ Tendsto (fun n => L (φ n)) atTop (𝓝 L₀) ∧ TendstoUniformlyOn (fun n => P (φ n)) Q atTop (Icc 0 1) ∧
      IsPath D Q 0 1 ∧ MapsTo Q (Icc 0 1) U ∧ wlen D w Q 0 1 ≤ ENNReal.ofReal L₀ ∧
      (limsup (fun n => ENNReal.ofReal (L n)) atTop ≤ wdist D w U (Q 0) (Q 1) → IsMin D w U Q 0 1 ∧ IsCS D w U Q L₀) := by
  obtain ⟨φ, Q, L₀, κ, hφ, hκ, hL₀, hl, hu, hQ, -, -, hF⟩ := exists_limit_path h hK hKU hP hL hPK
  have hQU := hQ.mono_right (core_subset hκ)
  have hlip := hF _ hlower
  obtain ⟨h1, h2⟩ := wlen_le_of_lip hD hQU hL₀.1 hlip
  refine ⟨φ, Q, L₀, hφ, hL₀.1, hl, hu, h1, hQU, h2, fun hsup => ?_⟩
  have h3 : ENNReal.ofReal L₀ ≤ wdist D w U (Q 0) (Q 1) := by
    refine le_trans ?_ hsup
    rw [← (ENNReal.tendsto_ofReal hl).limsup_eq]
    change limsup ((fun n => ENNReal.ofReal (L n)) ∘ φ) atTop ≤ _
    rw [limsup_comp]
    exact limsup_le_limsup_of_le hφ.tendsto_atTop
  have h4 : IsMin D w U Q 0 1 := ⟨h1, hQU, le_antisymm (h2.trans h3) (wdist_le h1 hQU)⟩
  have h5 : wlen D w Q 0 1 = ENNReal.ofReal L₀ := le_antisymm h2 (h3.trans (wdist_le h1 hQU))
  refine ⟨h4, h1, hL₀.1, hQU, fun s t hs hst ht => ?_⟩
  -- each piece is at most its share, and the sum is the total
  have key : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → wlen D w Q s t ≤ ENNReal.ofReal (L₀ * (t - s)) := fun s t hs hst ht => by
    rw [(isMin_sub hD.reg hD.cont hD.wpos h4 hs hst ht).eq]
    refine (hlip s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩).trans_eq ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  refine le_antisymm (key s t hs hst ht) ?_
  have a1 := wlen_add hD.reg hD.cont hD.wpos h1 hQU le_rfl hs (hst.trans ht) le_rfl
  have a2 := wlen_add hD.reg hD.cont hD.wpos h1 hQU hs hst ht le_rfl
  have k1 := key 0 s le_rfl hs (hst.trans ht)
  have k2 := key t 1 (hs.trans hst) ht le_rfl
  have f := (wlen_lt_top hD.reg hD.cont (A7.isPath_sub h1 hs hst ht) (hQU.mono_left (Icc_subset_Icc hs ht))).ne
  rw [← ENNReal.ofReal_toReal f]
  refine ENNReal.ofReal_le_ofReal ?_
  have a3 : ENNReal.ofReal L₀ ≤ ENNReal.ofReal (L₀ * (s - 0) + ((wlen D w Q s t).toReal + L₀ * (1 - t))) := by
    rw [← h5, ← a1, ← a2, ENNReal.ofReal_add (mul_nonneg hL₀.1 (by linarith)) (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hL₀.1 (by linarith))),
      ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hL₀.1 (by linarith)), ENNReal.ofReal_toReal f]
    exact add_le_add k1 (add_le_add le_rfl k2)
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hL₀.1 (by linarith)) (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hL₀.1 (by linarith))))] at a3
  linarith

end ChargeContinuity.A6
