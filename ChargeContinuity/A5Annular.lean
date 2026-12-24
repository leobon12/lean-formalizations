import ChargeContinuity.A5Main

/-!
# `StA5`, part 8: the test "every quasigeodesic arc of a band is short for the second metric"

`ArcTest D E U S S₁ En En₁ K cap b`: for every `D`-path `P` in `S` with ends in `En`, `K`-quasigeodesic in the open set `U`, of length `≤ cap`, and every subarc in `S₁` with ends in `En₁`: `E(ends; U) ≤ b · len_D(subarc)`. This is the annular test (5.5) of the paper (`Skel.HTestAt`, see `A5Skel`).

* `not_arcTest_iff`: the test fails iff there is a code `(f, ℓ, s, t)` with `ArcRel`, a relation in terms of the internal distances `D(·,·;F_n)`, `E(·,·;F_n)`, `F_n = exh hU n ↑ U` compact, only; no lengths are left in it;
* `measurableSet_arcRel`: the relation is Borel for every record space `Y` on which these distances are jointly lsc functions;
* `arcTest_local`: if the records are measurable for a σ-algebra `m`, the test is a.s. equal to an event of `m`;
* `arcTest_local_codes`: the same if the elements `D(·,·;F_n)`, `E(·,·;F_n)` of `LSC(F_n × F_n)` are a.s. measurable for `m` (the form of `StA4`);
* `nullMeasurableSet_arcTest`: random metrics.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge StrongConfluence.Tkt
open scoped ENNReal unitInterval

namespace ChargeContinuity.A5

variable {d : ℕ}

/-- the general form of the annular test (5.5) -/
def ArcTest (D E : ExtMetric (Space d)) (U S S₁ : Set (Space d)) (En En₁ : Set (Space d × Space d)) (K cap b : ℝ≥0∞) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ), D.IsCurve P u v → D.len P u v ≠ ∞ → MapsTo P (Icc u v) S → (P u, P v) ∈ En →
    (∀ s t, u ≤ s → s ≤ t → t ≤ v → P s ∈ U → P t ∈ U → D.len P s t ≤ K * intDist D U (P s) (P t)) → D.len P u v ≤ cap →
      ∀ s t, u ≤ s → s ≤ t → t ≤ v → MapsTo P (Icc s t) S₁ → (P s, P t) ∈ En₁ → intDist E U (P s) (P t) ≤ b * D.len P s t

/-- the code `(f, ℓ, s, t)` violates the test; `g n = D(·,·;F_n)`, `g' n = E(·,·;F_n)`, `S ⊆ F_{n₀}` -/
structure ArcRel (S S₁ : Set (Space d)) (En En₁ : Set (Space d × Space d)) (K cap b : ℝ≥0∞) (n₀ : ℕ) (g g' : ℕ → Space d × Space d → ℝ≥0∞) (f : C(I, Space d)) (ℓ s t : ℝ) : Prop where
  nonneg : 0 ≤ ℓ
  le_cap : ENNReal.ofReal ℓ ≤ cap
  lip : ∀ u v : I, u ≤ v → g n₀ (f u, f v) ≤ ENNReal.ofReal (1 * (ℓ * (v - u)))
  mapsTo : ∀ r, f r ∈ S
  ends : (f 0, f 1) ∈ En
  quasi : ∀ u v : I, u ≤ v → f u ∈ univ → f v ∈ univ → ∀ n, ENNReal.ofReal (ℓ * (v - u)) ≤ K * g n (f u, f v)
  s_nonneg : 0 ≤ s
  s_le : s ≤ t
  t_le : t ≤ 1
  sub : ∀ r ∈ Icc s t, ext f r ∈ S₁
  sub_ends : (ext f s, ext f t) ∈ En₁
  lt : b * ENNReal.ofReal (ℓ * (t - s)) < ⨅ n, g' n (ext f s, ext f t)

section Det
variable {D E : ExtMetric (Space d)} {U S S₁ : Set (Space d)} {En En₁ : Set (Space d × Space d)} {K cap b : ℝ≥0∞} {n₀ : ℕ}

/-- only the upper bound for the speed is needed -/
theorem lip_of_le {f : C(I, Space d)} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : ∀ u v : I, u ≤ v → D (f u, f v) ≤ ENNReal.ofReal (ℓ * (v - u))) : LipschitzOnWith ℓ.toNNReal (D.pt ∘ ext f) (Icc 0 1) := by
  have h2 : ∀ u v : I, D (f u, f v) ≤ ENNReal.ofReal (ℓ * |(u : ℝ) - v|) := fun u v => by
    rcases le_total u v with huv | huv
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 huv))]; exact h u v huv
    · rw [D.comm, abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 huv))]; exact h v u huv
  intro s hs t ht
  have h1 := h2 ⟨s, hs⟩ ⟨t, ht⟩
  rw [ENNReal.ofReal_mul hℓ] at h1
  have e : ENNReal.ofReal |s - t| = edist s t := by rw [edist_dist, Real.dist_eq]
  simp only [e] at h1
  simp only [Function.comp_apply, ext, IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht]
  exact h1

theorem len_le_of_lip {P : ℝ → Space d} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : LipschitzOnWith ℓ.toNNReal (D.pt ∘ P) (Icc 0 1)) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) : D.len P s t ≤ ENNReal.ofReal (ℓ * (t - s)) := by
  have h1 := (h.mono (Icc_subset_Icc hs ht)).comp_eVariationOn_le (mapsTo_id (Icc s t))
  rw [eVariationOn_id_Icc] at h1
  rw [ENNReal.ofReal_mul hℓ]
  exact h1

/-- **The failure of the test is the existence of a code.** -/
theorem not_arcTest_iff (hD : Reg D) (hE : Reg E) (hU : IsOpen U) (hS : S ⊆ exh hU n₀) (hEn : ∀ p ∈ En, p.1 ≠ p.2) (hK : K ≠ ∞) :
    ¬ ArcTest D E U S S₁ En En₁ K cap b ↔ ∃ q : C(I, Space d) × (ℝ × (ℝ × ℝ)),
      ArcRel S S₁ En En₁ K cap b n₀ (fun n p => intDist D (exh hU n) p.1 p.2) (fun n p => intDist E (exh hU n) p.1 p.2) q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  constructor
  · intro h
    simp only [ArcTest, not_forall, not_le] at h
    obtain ⟨P, u, v, hP, hL, hPS, hend, hq, hcap, s, t, hus, hst, htv, hS₁, hend₁, hlt⟩ := h
    have huv : u < v := lt_of_le_of_ne hP.1 fun e => hEn _ hend (by rw [e])
    obtain ⟨f, φ, hf, hφ, him, hφu, hφv, hPf, hlen⟩ := exists_code hD huv hP hL
    have hsu : ∀ r : I, ∃ r' ∈ Icc u v, φ r' = r ∧ f r = P r' := fun r => by
      have h1 : (r : ℝ) ∈ φ '' Icc u v := him ▸ r.2
      obtain ⟨r', h2, h3⟩ := h1
      refine ⟨r', h2, h3, ?_⟩
      rw [hPf h2, Function.comp_apply, h3, ext, IccExtend_val]
    have hfS : ∀ r, f r ∈ S := fun r => by obtain ⟨r', h1, -, h2⟩ := hsu r; exact h2 ▸ hPS h1
    have hs : s ∈ Icc u v := ⟨hus, hst.trans htv⟩
    have ht : t ∈ Icc u v := ⟨hus.trans hst, htv⟩
    have hφI : ∀ r ∈ Icc u v, φ r ∈ Icc (0 : ℝ) 1 := fun r hr => him ▸ mem_image_of_mem φ hr
    refine ⟨(f, (D.len P u v).toReal, φ s, φ t), ENNReal.toReal_nonneg, ?_, fun a c hac => ?_, hfS, ?_, fun a c hac _ _ n => ?_, (hφI s hs).1, hφ hs ht hst, (hφI t ht).2, ?_, ?_, ?_⟩
    · rwa [ENNReal.ofReal_toReal hL]
    · have h1 := intDist_le_len' (D := D) (S := exh hU n₀) hf.isCurve (fun r hr => hS (by rw [ext, IccExtend_of_mem _ _ hr]; exact hfS _)) a.2.1 hac c.2.2
      rw [hf.len_eq a.2.1 hac c.2.2] at h1
      simpa only [ext, IccExtend_val, one_mul] using h1
    · have h0 := hPf (left_mem_Icc.2 huv.le)
      have h1 := hPf (right_mem_Icc.2 huv.le)
      simp only [Function.comp_apply, hφu, hφv, ext, IccExtend_left, IccExtend_right] at h0 h1
      rw [h0, h1] at hend
      exact hend
    · obtain ⟨a', ha, ha1, ha2⟩ := hsu a
      obtain ⟨c', hc, hc1, hc2⟩ := hsu c
      have key : ∀ a' c', a' ∈ Icc u v → c' ∈ Icc u v → a' ≤ c' → φ a' = a → φ c' = c → f a = P a' → f c = P c' →
          ENNReal.ofReal ((D.len P u v).toReal * (c - a)) ≤ K * intDist D (exh hU n) (f a) (f c) := fun a' c' ha hc h1 ha1 hc1 ha2 hc2 => by
        rw [← ha1, ← hc1, ← hlen a' c' ha.1 h1 hc.2, ha2, hc2]
        exact (hq a' c' ha.1 h1 hc.2 (exh_subset hU _ (hS (hPS ha))) (exh_subset hU _ (hS (hPS hc)))).trans (mul_le_mul' le_rfl (intDist_anti (exh_subset hU n) _ _))
      rcases le_or_gt a' c' with h1 | h1
      · exact key a' c' ha hc h1 ha1 hc1 ha2 hc2
      · have h2 : a = c := le_antisymm hac (Subtype.coe_le_coe.1 (by rw [← ha1, ← hc1]; exact hφ hc ha h1.le))
        subst h2
        exact key a' a' ha ha le_rfl ha1 ha1 ha2 ha2
    · intro r hr
      dsimp only at hr ⊢
      have h1 : r ∈ φ '' Icc u v := him ▸ ⟨(hφI s hs).1.trans hr.1, hr.2.trans (hφI t ht).2⟩
      obtain ⟨r', h2, rfl⟩ := h1
      rcases lt_or_ge r' s with h3 | h3
      · rw [le_antisymm (hφ h2 hs h3.le) hr.1, ← Function.comp_apply (f := ext f), ← hPf hs]; exact hS₁ ⟨le_rfl, hst⟩
      · rcases lt_or_ge t r' with h4 | h4
        · rw [le_antisymm hr.2 (hφ ht h2 h4.le), ← Function.comp_apply (f := ext f), ← hPf ht]; exact hS₁ ⟨hst, le_rfl⟩
        · rw [← Function.comp_apply (f := ext f), ← hPf h2]; exact hS₁ ⟨h3, h4⟩
    · have h1 := hPf hs; have h2 := hPf ht
      simp only [Function.comp_apply] at h1 h2
      rw [← h1, ← h2]; exact hend₁
    · have h1 := hPf hs; have h2 := hPf ht
      simp only [Function.comp_apply] at h1 h2
      simp only
      rw [← h1, ← h2, iInf_exh hU hE, ← hlen s t hus hst htv]
      exact hlt
  · rintro ⟨⟨f, ℓ, s, t⟩, h⟩ hT
    have hlip := lip_of_le (D := D) h.nonneg fun u v huv => le_intDist.trans ((h.lip u v huv).trans_eq (by rw [one_mul]))
    have hlen : ∀ {s t : ℝ}, 0 ≤ s → t ≤ 1 → D.len (ext f) s t ≤ ENNReal.ofReal (ℓ * (t - s)) := fun hs ht => len_le_of_lip h.nonneg hlip hs ht
    have h01 : D.len (ext f) 0 1 ≤ ENNReal.ofReal ℓ := (hlen le_rfl le_rfl).trans_eq (by rw [sub_zero, mul_one])
    have h1 := hT (ext f) 0 1 ⟨zero_le_one, hlip.continuousOn⟩ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h01) (fun r hr => by rw [ext, IccExtend_of_mem _ _ hr]; exact h.mapsTo _)
      (by simp only [ext, IccExtend_left, IccExtend_right]; exact h.ends) (fun a c ha hac hc _ _ => ?_) (h01.trans h.le_cap) s t h.s_nonneg h.s_le h.t_le (fun r hr => h.sub r hr) h.sub_ends
    · have h2 := h.lt
      simp only at h2
      rw [iInf_exh hU hE] at h2
      exact absurd (h1.trans (mul_le_mul' le_rfl (hlen h.s_nonneg h.t_le))) (not_le.2 h2)
    · refine (hlen ha hc).trans ?_
      have h2 := h.quasi ⟨a, ha, hac.trans hc⟩ ⟨c, ha.trans hac, hc⟩ hac trivial trivial
      rw [← iInf_exh hU hD]
      simp only [ext, IccExtend_of_mem _ _ (show a ∈ Icc (0 : ℝ) 1 from ⟨ha, hac.trans hc⟩), IccExtend_of_mem _ _ (show c ∈ Icc (0 : ℝ) 1 from ⟨ha.trans hac, hc⟩)]
      exact (forall_le_mul_exh_iff hU hD hK _ _ _).1 h2 |>.trans_eq (by rw [iInf_exh hU hD])

end Det

section Meas
variable {S S₁ : Set (Space d)} {En En₁ : Set (Space d × Space d)} {K cap b : ℝ≥0∞} {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The relation is Borel in the record and the code.** -/
theorem measurableSet_arcRel (hS : IsClosed S) (hS₁ : IsClosed S₁) (hEn : IsClosed En) (hEn₁ : IsClosed En₁) (hK : K ≠ ∞) (cap b : ℝ≥0∞) (n₀ : ℕ) {G G' : ℕ → Y × (Space d × Space d) → ℝ≥0∞}
    (hG : ∀ n, LowerSemicontinuous (G n)) (hG' : ∀ n, LowerSemicontinuous (G' n)) :
    MeasurableSet {q : Y × (C(I, Space d) × (ℝ × (ℝ × ℝ))) | ArcRel S S₁ En En₁ K cap b n₀ (fun n p => G n (q.1, p)) (fun n p => G' n (q.1, p)) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2} := by
  let Z := Y × (C(I, Space d) × (ℝ × (ℝ × ℝ)))
  have hy : Measurable fun q : Z => q.1 := measurable_fst
  have hf : Measurable fun q : Z => q.2.1 := by fun_prop
  have hℓ : Measurable fun q : Z => q.2.2.1 := by fun_prop
  have hs : Measurable fun q : Z => q.2.2.2.1 := by fun_prop
  have ht : Measurable fun q : Z => q.2.2.2.2 := by fun_prop
  have hr : Measurable fun q : Z => (q.1, (q.2.1, q.2.2.1)) := hy.prodMk (hf.prodMk hℓ)
  have hes := measurable_ext hf hs
  have het := measurable_ext hf ht
  have h1 : MeasurableSet {q : Z | 0 ≤ q.2.2.1} := measurableSet_le measurable_const hℓ
  have h2 : MeasurableSet {q : Z | ENNReal.ofReal q.2.2.1 ≤ cap} := measurableSet_le hℓ.ennreal_ofReal measurable_const
  have h3 := (isClosed_forall_le (hG n₀) 1).measurableSet.preimage hr
  have h4 := measurableSet_mapsTo_closed hS hf
  have h5 : MeasurableSet {q : Z | (q.2.1 0, q.2.1 1) ∈ En} := hEn.measurableSet.preimage (((continuous_eval_const 0).measurable.comp hf).prodMk ((continuous_eval_const 1).measurable.comp hf))
  have h6 := (measurableSet_forall_ge hG hK isClosed_univ).preimage hr
  have h7 : MeasurableSet {q : Z | 0 ≤ q.2.2.2.1} := measurableSet_le measurable_const hs
  have h8 : MeasurableSet {q : Z | q.2.2.2.1 ≤ q.2.2.2.2} := measurableSet_le hs ht
  have h9 : MeasurableSet {q : Z | q.2.2.2.2 ≤ 1} := measurableSet_le ht measurable_const
  have h10 := measurableSet_subarc_closed hS₁ hf hs ht
  have h11 : MeasurableSet {q : Z | (ext q.2.1 q.2.2.2.1, ext q.2.1 q.2.2.2.2) ∈ En₁} := hEn₁.measurableSet.preimage (hes.prodMk het)
  have h12 : MeasurableSet {q : Z | b * ENNReal.ofReal (q.2.2.1 * (q.2.2.2.2 - q.2.2.2.1)) < ⨅ n, G' n (q.1, (ext q.2.1 q.2.2.2.1, ext q.2.1 q.2.2.2.2))} :=
    measurableSet_lt (by fun_prop) (.iInf fun n => (hG' n).measurable.comp (hy.prodMk (hes.prodMk het)))
  have h := h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter (h8.inter (h9.inter (h10.inter (h11.inter h12))))))))))
  convert h using 1
  ext q
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

/-- **The test is local**: `Y ω` is a random record, a.s. equal to a record `Y'` which is measurable for `m`, and `D(·,·;F_n)`, `E(·,·;F_n)` are read off from it by jointly lsc functions. Then the test is a.s. equal to an event of `m`. -/
theorem arcTest_local {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {P : Measure Ω} [IsFiniteMeasure P] {D E : Ω → ExtMetric (Space d)} (hD : ∀ᵐ ω ∂P, Reg (D ω)) (hE : ∀ᵐ ω ∂P, Reg (E ω))
    {U : Set (Space d)} (hU : IsOpen U) (hSU : S ⊆ U) (hS : IsCompact S) (hS₁ : IsClosed S₁) (hEn : IsClosed En) (hne : ∀ p ∈ En, p.1 ≠ p.2) (hEn₁ : IsClosed En₁) (hK : K ≠ ∞) (cap b : ℝ≥0∞)
    {R R' : Ω → Y} (hR' : Measurable[m] R') (hRR : R =ᵐ[P] R') {G G' : ℕ → Y × (Space d × Space d) → ℝ≥0∞} (hG : ∀ n, LowerSemicontinuous (G n)) (hG' : ∀ n, LowerSemicontinuous (G' n))
    (hGD : ∀ᵐ ω ∂P, ∀ n p, G n (R ω, p) = intDist (D ω) (exh hU n) p.1 p.2) (hGE : ∀ᵐ ω ∂P, ∀ n p, G' n (R ω, p) = intDist (E ω) (exh hU n) p.1 p.2) :
    ∃ A : Set Ω, MeasurableSet[m] A ∧ ∀ᵐ ω ∂P, ArcTest (D ω) (E ω) U S S₁ En En₁ K cap b ↔ ω ∈ A := by
  obtain ⟨n₀, hn₀⟩ := exists_subset_exh hU hS hSU
  obtain ⟨A, hA, h⟩ := exists_measurableSet_sub hm hR' hRR (measurableSet_arcRel hS.isClosed hS₁ hEn hEn₁ hK cap b n₀ hG hG')
  refine ⟨Aᶜ, hA.compl, ?_⟩
  filter_upwards [h, hD, hE, hGD, hGE] with ω h1 h2 h3 h4 h5
  rw [mem_compl_iff, ← h1, ← not_iff_not, not_not, not_arcTest_iff h2 h3 hU hn₀ hne hK]
  simp only [h4, h5]

/-- **The test for random metrics is null-measurable.** -/
theorem nullMeasurableSet_arcTest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {D E : Ω → LSCMetric (Space d)} (hDm : AEMeasurable D P) (hEm : AEMeasurable E P)
    (hD : ∀ᵐ ω ∂P, Reg (D ω).toExtMetric) (hE : ∀ᵐ ω ∂P, Reg (E ω).toExtMetric) {U : Set (Space d)} (hU : IsOpen U) (hSU : S ⊆ U) (hS : IsCompact S) (hS₁ : IsClosed S₁) (hEn : IsClosed En)
    (hne : ∀ p ∈ En, p.1 ≠ p.2) (hEn₁ : IsClosed En₁) (hK : K ≠ ∞) (cap b : ℝ≥0∞) : NullMeasurableSet {ω | ArcTest (D ω).toExtMetric (E ω).toExtMetric U S S₁ En En₁ K cap b} P := by
  have hR : AEMeasurable (fun ω => (D ω, E ω)) P := hDm.prodMk hEm
  obtain ⟨A, hA, h⟩ := arcTest_local (Y := LSCMetric (Space d) × LSCMetric (Space d)) le_rfl hD hE hU hSU hS hS₁ hEn hne hEn₁ hK cap b hR.measurable_mk hR.ae_eq_mk
    (G := fun n q => intDist q.1.1.toExtMetric (exh hU n) q.2.1 q.2.2) (G' := fun n q => intDist q.1.2.toExtMetric (exh hU n) q.2.1 q.2.2)
    (fun n => (lsc_intDist_record (isCompact_exh hU n)).comp (g := fun q : (LSCMetric (Space d) × LSCMetric (Space d)) × (Space d × Space d) => (q.1.1, q.2)) (by fun_prop))
    (fun n => (lsc_intDist_record (isCompact_exh hU n)).comp (g := fun q : (LSCMetric (Space d) × LSCMetric (Space d)) × (Space d × Space d) => (q.1.2, q.2)) (by fun_prop))
    (.of_forall fun _ _ _ => rfl) (.of_forall fun _ _ _ => rfl)
  exact ⟨A, hA, by filter_upwards [h] with ω h1; exact propext h1⟩

/-! ### Records in `LSC(F × F)` -/

/-- a code in `LSC(F × F)` as a function on all pairs, `∞` off `F × F` -/
def cval (F : Closeds (Space d)) (q : LSCOn F × (Space d × Space d)) : ℝ≥0∞ := by
  classical exact if h : q.2.1 ∈ F ∧ q.2.2 ∈ F then q.1 (⟨q.2.1, h.1⟩, ⟨q.2.2, h.2⟩) else ∞

theorem lsc_cval (F : Closeds (Space d)) : LowerSemicontinuous (cval F) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  by_cases hc : c = ∞
  · subst hc; convert isClosed_univ using 1; exact eq_univ_of_forall fun q => mem_preimage.2 (mem_Iic.2 le_top)
  · have h1 : IsClosedEmbedding fun p : LSCOn F × (F × F) => (p.1, ((p.2.1 : Space d), (p.2.2 : Space d))) :=
      IsClosedEmbedding.id.prodMap (F.isClosed.isClosedEmbedding_subtypeVal.prodMap F.isClosed.isClosedEmbedding_subtypeVal)
    have h2 := h1.isClosedMap _ ((lsc_eval_code F).isClosed_preimage c)
    convert h2 using 1
    ext ⟨e, x, y⟩
    simp only [mem_preimage, mem_Iic, mem_image, cval]
    constructor
    · intro h
      split_ifs at h with h3
      · exact ⟨(e, (⟨x, h3.1⟩, ⟨y, h3.2⟩)), h, rfl⟩
      · exact absurd (top_le_iff.1 h) hc
    · rintro ⟨⟨e', x', y'⟩, h, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [dite_eq_left_of_eq_true (eq_true ⟨x'.2, y'.2⟩)]; exact h

/-- the exhaustion as closed sets -/
def exhC {U : Set (Space d)} (hU : IsOpen U) (n : ℕ) : Closeds (Space d) := ⟨exh hU n, (isCompact_exh hU n).isClosed⟩

theorem cval_eq {F : Closeds (Space d)} {D : ExtMetric (Space d)} {e : LSCOn F} (h : ∀ p : F × F, e p = intDist D F p.1 p.2) (p : Space d × Space d) : cval F (e, p) = intDist D F p.1 p.2 := by
  unfold cval
  split_ifs with h1
  · exact h _
  · by_contra h2
    exact h1 (mem_of_intDist_lt_top (lt_top_iff_ne_top.2 (Ne.symm h2)))

/-- **Locality in the form of `StA4`**: if for every `n` the lsc functions `D(·,·;F_n)`, `E(·,·;F_n)` on `F_n × F_n` are a.s. equal to random elements of `LSC(F_n × F_n)` which are measurable for `m`, the test is a.s. equal to an event of `m`. -/
theorem arcTest_local_codes {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {P : Measure Ω} [IsFiniteMeasure P] {D E : Ω → ExtMetric (Space d)} (hD : ∀ᵐ ω ∂P, Reg (D ω)) (hE : ∀ᵐ ω ∂P, Reg (E ω))
    {U : Set (Space d)} (hU : IsOpen U) (hSU : S ⊆ U) (hS : IsCompact S) (hS₁ : IsClosed S₁) (hEn : IsClosed En) (hne : ∀ p ∈ En, p.1 ≠ p.2) (hEn₁ : IsClosed En₁) (hK : K ≠ ∞) (cap b : ℝ≥0∞)
    (hDm : ∀ n, ∃ e : Ω → LSCOn (exhC hU n), Measurable[m] e ∧ ∀ᵐ ω ∂P, ∀ p : exhC hU n × exhC hU n, e ω p = intDist (D ω) (exh hU n) p.1 p.2)
    (hEm : ∀ n, ∃ e : Ω → LSCOn (exhC hU n), Measurable[m] e ∧ ∀ᵐ ω ∂P, ∀ p : exhC hU n × exhC hU n, e ω p = intDist (E ω) (exh hU n) p.1 p.2) :
    ∃ A : Set Ω, MeasurableSet[m] A ∧ ∀ᵐ ω ∂P, ArcTest (D ω) (E ω) U S S₁ En En₁ K cap b ↔ ω ∈ A := by
  choose e he heD using hDm
  choose e' he' heE using hEm
  have h1 : Measurable[m] fun ω => fun n => e n ω := @Measurable.of_eval _ _ _ m _ _ he
  have h2 : Measurable[m] fun ω => fun n => e' n ω := @Measurable.of_eval _ _ _ m _ _ he'
  have h3 : Measurable[m] fun ω => ((fun n => e n ω), fun n => e' n ω) := h1.prodMk h2
  refine arcTest_local (Y := (∀ n, LSCOn (exhC hU n)) × (∀ n, LSCOn (exhC hU n))) hm hD hE hU hSU hS hS₁ hEn hne hEn₁ hK cap b (R := fun ω => (fun n => e n ω, fun n => e' n ω))
    (R' := fun ω => (fun n => e n ω, fun n => e' n ω)) h3 .rfl
    (G := fun n q => cval (exhC hU n) (q.1.1 n, q.2)) (G' := fun n q => cval (exhC hU n) (q.1.2 n, q.2))
    (fun n => (lsc_cval (exhC hU n)).comp (g := fun q : ((∀ n, LSCOn (exhC hU n)) × (∀ n, LSCOn (exhC hU n))) × (Space d × Space d) => (q.1.1 n, q.2)) (by fun_prop))
    (fun n => (lsc_cval (exhC hU n)).comp (g := fun q : ((∀ n, LSCOn (exhC hU n)) × (∀ n, LSCOn (exhC hU n))) × (Space d × Space d) => (q.1.2 n, q.2)) (by fun_prop)) ?_ ?_
  · filter_upwards [ae_all_iff.2 heD] with ω h n p; exact cval_eq (h n) p
  · filter_upwards [ae_all_iff.2 heE] with ω h n p; exact cval_eq (h n) p

end Meas

end ChargeContinuity.A5
