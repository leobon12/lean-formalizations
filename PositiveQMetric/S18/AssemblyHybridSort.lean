import PositiveQMetric.S18.AssemblyHybridLedger

/-!
# The glued code's data from a label's swallowed shortcuts

For a label's restoration window `[ra, rb]` and its swallowed shortcut intervals
`[sa j, sb j]` (`j ∈ Sw`, pairwise disjoint, inside the window), with an inserted curve for each:

* `exists_sorted_enum`: an increasing enumeration `e : Fin |Sw| → α` of `Sw` by left endpoint
  (consecutive intervals strictly separated);
* `hybStart`, `hybStop`: the retained times of the window in `[0, 1]`
  (`start 0 = 0`, `stop i = (sa_{e i} − ra)/ℓ`, `start (i+1) = (sb_{e i} − ra)/ℓ`, `stop n = 1`);
* `hybridData_of_swallowed`: S17's incidence conditions on these times, the inserted-curve
  endpoint incidences, and `Σ_{j∈Sw}(sb_j − sa_j) = ℓ · Σ gaps`;
* `hhybrid_of_swallowed`: the ledger's `hhybrid` bound for the label stated with the swallowed
  set directly, from S17's hybrid obligation.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open S17

/-- **Increasing enumeration of disjoint intervals by left endpoint.** -/
theorem exists_sorted_enum {α : Type*} (Sw : Finset α) (sa sb : α → ℝ)
    (hab : ∀ j ∈ Sw, sa j ≤ sb j)
    (hdisj : ∀ j ∈ Sw, ∀ j' ∈ Sw, j ≠ j' → Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j'))) :
    ∃ e : Fin Sw.card → α, (∀ i, e i ∈ Sw) ∧ (∀ j ∈ Sw, ∃ i, e i = j) ∧
      Function.Injective e ∧ (∀ i i' : Fin Sw.card, i < i' → sb (e i) < sa (e i')) := by
  classical
  have hinj : Set.InjOn sa Sw := by
    intro j hj j' hj' hjj
    by_contra hne
    exact Set.disjoint_left.mp (hdisj j hj j' hj' hne) ⟨le_rfl, hab j hj⟩
      ⟨hjj ▸ le_rfl, hjj ▸ hab j' hj'⟩
  set T := Sw.image sa with hT
  have hcard : T.card = Sw.card := Finset.card_image_of_injOn hinj
  set φ := T.orderEmbOfFin hcard with hφ
  have hmem : ∀ i, ∃ j ∈ Sw, sa j = φ i := fun i =>
    Finset.mem_image.mp (T.orderEmbOfFin_mem hcard i)
  choose! e he hesa using hmem
  have hmono : StrictMono fun i => sa (e i) := by
    intro i i' hii'
    simp only [hesa]
    exact φ.strictMono hii'
  have hinjE : Function.Injective e := by
    intro i i' h
    have : sa (e i) = sa (e i') := by rw [h]
    exact hmono.injective this
  refine ⟨e, he, ?_, hinjE, ?_⟩
  · intro j hj
    have hjT : sa j ∈ T := Finset.mem_image_of_mem sa hj
    have hrange : sa j ∈ Set.range φ := by
      rw [hφ, Finset.range_orderEmbOfFin]; exact hjT
    obtain ⟨i, hi⟩ := hrange
    refine ⟨i, hinj (he i) hj ?_⟩
    rw [hesa, hi]
  · intro i i' hii'
    have hlt := hmono hii'
    simp only at hlt
    by_contra hle
    rw [not_lt] at hle
    have hne : e i ≠ e i' := hinjE.ne (ne_of_lt hii')
    exact Set.disjoint_left.mp (hdisj _ (he i) _ (he i') hne) ⟨hlt.le, hle⟩
      ⟨le_rfl, hab _ (he i')⟩

/-- Retained start times. -/
def hybStart {α : Type*} {n : ℕ} (e : Fin n → α) (sb : α → ℝ) (ra ℓ : ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : (i : ℕ) = 0 then 0 else (sb (e ⟨(i : ℕ) - 1, by omega⟩) - ra) / ℓ

/-- Retained stop times. -/
def hybStop {α : Type*} {n : ℕ} (e : Fin n → α) (sa : α → ℝ) (ra ℓ : ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : (i : ℕ) < n then (sa (e ⟨i, h⟩) - ra) / ℓ else 1

theorem hybStart_succ {α : Type*} {n : ℕ} (e : Fin n → α) (sb : α → ℝ) (ra ℓ : ℝ) (i : Fin n) :
    hybStart e sb ra ℓ i.succ = (sb (e i) - ra) / ℓ := by
  unfold hybStart
  rw [dif_neg (by simp)]
  congr 3

theorem hybStop_castSucc {α : Type*} {n : ℕ} (e : Fin n → α) (sa : α → ℝ) (ra ℓ : ℝ)
    (i : Fin n) : hybStop e sa ra ℓ i.castSucc = (sa (e i) - ra) / ℓ := by
  unfold hybStop
  rw [dif_pos (by simp)]
  rfl

/-- **S17's incidence conditions on the retained times** of a window with sorted swallowed
shortcuts. -/
theorem hybridTimes_of_sorted {α : Type*} {n : ℕ} (e : Fin n → α) (sa sb : α → ℝ) {ra rb : ℝ}
    (hrab : ra < rb) (hin : ∀ i, ra ≤ sa (e i) ∧ sa (e i) ≤ sb (e i) ∧ sb (e i) ≤ rb)
    (hord : ∀ i i' : Fin n, i < i' → sb (e i) < sa (e i')) :
    (∀ i, 0 ≤ hybStart e sb ra (rb - ra) i ∧ hybStart e sb ra (rb - ra) i ≤
        hybStop e sa ra (rb - ra) i ∧ hybStop e sa ra (rb - ra) i ≤ 1) ∧
      hybStart e sb ra (rb - ra) 0 = 0 ∧ hybStop e sa ra (rb - ra) (Fin.last n) = 1 ∧
      ∀ i : Fin n, hybStop e sa ra (rb - ra) i.castSucc ≤ hybStart e sb ra (rb - ra) i.succ := by
  have hℓ : 0 < rb - ra := sub_pos.mpr hrab
  refine ⟨fun i => ?_, by simp [hybStart], by simp [hybStop], fun i => ?_⟩
  · unfold hybStart hybStop
    by_cases h0 : (i : ℕ) = 0
    · rw [dif_pos h0]
      by_cases hn : (i : ℕ) < n
      · rw [dif_pos hn]
        obtain ⟨h1, -, h3⟩ := hin ⟨i, hn⟩
        refine ⟨le_rfl, div_nonneg (by linarith) hℓ.le, ?_⟩
        rw [div_le_one hℓ]; linarith [(hin ⟨i, hn⟩).2.1]
      · rw [dif_neg hn]; norm_num
    · rw [dif_neg h0]
      set k : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      obtain ⟨h1, h2, h3⟩ := hin k
      refine ⟨div_nonneg (by linarith) hℓ.le, ?_, ?_⟩
      · by_cases hn : (i : ℕ) < n
        · rw [dif_pos hn]
          have hlt : k < ⟨i, hn⟩ := by
            show (i : ℕ) - 1 < (i : ℕ); omega
          exact div_le_div_of_nonneg_right (by linarith [hord k ⟨i, hn⟩ hlt]) hℓ.le
        · rw [dif_neg hn, div_le_one hℓ]; linarith
      · by_cases hn : (i : ℕ) < n
        · rw [dif_pos hn, div_le_one hℓ]
          linarith [(hin ⟨i, hn⟩).2.1, (hin ⟨i, hn⟩).2.2]
        · rw [dif_neg hn]
  · rw [hybStop_castSucc, hybStart_succ]
    exact div_le_div_of_nonneg_right (by linarith [(hin i).2.1]) hℓ.le

/-- The original-slot `E`-length bound for an original that is a window of a unit-speed path. -/
theorem hybrid_origLen_le {X : Type*} [MetricSpace X] (D E : ExtMetric X) (P : ℝ → X)
    {L Cl : ℝ} (hCl : 0 ≤ Cl) (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal Cl * D (x, y))
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)) {ra rb : ℝ} (hra : 0 ≤ ra) (hrab : ra ≤ rb)
    (hrb : rb ≤ L) (O : C(unitInterval, X))
    (hOcode : ∀ σ : unitInterval, O σ = P (ra + (σ : ℝ) * (rb - ra))) {a' b' : ℝ}
    (h0 : 0 ≤ a') (h12 : a' ≤ b') (h1 : b' ≤ 1) :
    E.len (IccExtend zero_le_one O) a' b' ≤ ENNReal.ofReal (Cl * (rb - ra) * (b' - a')) := by
  set ℓ := rb - ra with hℓdef
  have hℓ : 0 ≤ ℓ := sub_nonneg.mpr hrab
  set ψ : ℝ → ℝ := fun σ => ra + σ * ℓ with hψ
  have hsub : Icc a' b' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0 h1
  have heq : EqOn (E.pt ∘ IccExtend zero_le_one O) ((E.pt ∘ P) ∘ ψ) (Icc a' b') := by
    intro σ hσ
    simp only [Function.comp_apply]
    rw [IccExtend_of_mem zero_le_one _ (hsub hσ), hOcode]
  have hmono : MonotoneOn ψ (Icc a' b') := by
    intro x _ y _ hxy; simp only [hψ]; nlinarith
  have hlenEq : E.len (IccExtend zero_le_one O) a' b' = E.len P (ψ a') (ψ b') := by
    unfold ExtMetric.len
    rw [LQGMetric.MetricGeometry.curveLength_congr heq,
      LQGMetric.MetricGeometry.curveLength_comp_of_continuousOn_monotoneOn _ h12
        (by fun_prop) hmono]
  have hψa : ψ a' ∈ Icc 0 L := ⟨by simp only [hψ]; nlinarith, by simp only [hψ]; nlinarith⟩
  have hψb : ψ b' ∈ Icc 0 L := ⟨by simp only [hψ]; nlinarith, by simp only [hψ]; nlinarith⟩
  have hψab : ψ a' ≤ ψ b' := hmono ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
  rw [hlenEq]
  calc E.len P (ψ a') (ψ b') ≤ ENNReal.ofReal Cl * D.len P (ψ a') (ψ b') :=
        s18_len_le_of_comparison D E hcomp P _ _
    _ = ENNReal.ofReal Cl * ENNReal.ofReal (ψ b' - ψ a') := by
        unfold ExtMetric.len
        rw [curveLength_of_hasUnitSpeedOn_Icc hunit hψa hψb hψab]
    _ = ENNReal.ofReal (Cl * ℓ * (b' - a')) := by
        rw [← ENNReal.ofReal_mul hCl]; congr 1; simp only [hψ]; ring

/-- **One label's hybrid cost from S17's hybrid obligation, in terms of its swallowed shortcuts**
(`Sw`: disjoint intervals `[sa j, sb j]` inside the window `[ra, rb]`, each replaced by an inserted
curve from `P (sa j)` to `P (sb j)` in a common other region `Oth`, of `E`-length
`≤ c₁ (sb j − sa j)`). -/
theorem hhybrid_of_swallowed {X S α : Type*} [MetricSpace X] [MeasurableSpace S]
    (Dm Em : S → LSCMetric X) (s : S) (w : X → ℝ) (B W Bt U Oth : Set X) (A b c1 : ℝ)
    (K : Set X) (wT f : X → ℝ) (P : ℝ → X) {L Cl c₁ : ℝ} (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁)
    (hcomp : ∀ x y, (Em s).toExtMetric (x, y) ≤ ENNReal.ofReal Cl * (Dm s).toExtMetric (x, y))
    (hunit : HasUnitSpeedOn ((Dm s).toExtMetric.pt ∘ P) (Icc 0 L)) {ra rb : ℝ} (hra : 0 ≤ ra)
    (hrab : ra < rb) (hrb : rb ≤ L) (O : C(unitInterval, X))
    (hOcode : ∀ σ : unitInterval, O σ = P (ra + (σ : ℝ) * (rb - ra)))
    (Sw : Finset α) (sa sb : α → ℝ)
    (hin : ∀ j ∈ Sw, ra ≤ sa j ∧ sa j ≤ sb j ∧ sb j ≤ rb)
    (hdisj : ∀ j ∈ Sw, ∀ j' ∈ Sw, j ≠ j' → Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j')))
    (Ins : α → C(unitInterval, X)) (hI0 : ∀ j ∈ Sw, Ins j 0 = P (sa j))
    (hI1 : ∀ j ∈ Sw, Ins j 1 = P (sb j))
    (hinsLen : ∀ j ∈ Sw, (Em s).toExtMetric.len (IccExtend zero_le_one (Ins j)) 0 1 ≤
      ENNReal.ofReal (c₁ * (sb j - sa j)))
    (hOE : ContinuousOn ((Em s).toExtMetric.pt ∘ IccExtend zero_le_one O) (Icc 0 1))
    (hIE : ∀ j ∈ Sw, ContinuousOn ((Em s).toExtMetric.pt ∘ IccExtend zero_le_one (Ins j)) (Icc 0 1))
    (hOK : ∀ u, O u ∈ K) (hIK : ∀ j ∈ Sw, ∀ u, Ins j u ∈ K)
    (hOw : ∀ u, f (O u) ≤ 0 → wT (O u) ≤ 1)
    (hIw : ∀ j ∈ Sw, ∀ u, f (Ins j u) ≤ 0 → wT (Ins j u) ≤ 1)
    (hconf : ∀ j ∈ Sw, MapsTo (Ins j) univ Oth)
    (buffers : ℕ → Set X) {Arest q S' : ℝ} (hbudget : 0 ≤ 2 * Arest * q * S')
    (hcostT : ∀ k x y, x ∈ K → y ∈ K → (Em s).toExtMetric.weightedDistOn wT K (x, y) ≤
      S17.restorationEndpointCost (Em s).toExtMetric (buffers k) x y)
    (hadm : (s, O) ∈ localAdmissibleCodes Dm Em w B W A) (rI : ℝ≥0∞)
    (hobl : ∀ c : FiniteHybridCode X Sw.card,
      (s, c) ∈ localHybridDomain Dm Em w B W Bt A (fun _ => Oth) →
      (s, c) ∈ localHybridObligation Dm Em w U b c1 f buffers rI
        (ENNReal.ofReal (2 * Arest * q * S'))) :
    (Em s).toExtMetric.weightedDistOn wT K (P ra, P rb) ≤
      ENNReal.ofReal (Cl * ((rb - ra) - ∑ j ∈ Sw, (sb j - sa j)) +
        c₁ * ∑ j ∈ Sw, (sb j - sa j) + 2 * Arest * q * S') := by
  classical
  have hℓ : 0 < rb - ra := sub_pos.mpr hrab
  obtain ⟨e, he, hesurj, heinj, hord⟩ :=
    exists_sorted_enum Sw sa sb (fun j hj => (hin j hj).2.1) hdisj
  set st := hybStart e sb ra (rb - ra) with hst
  set sp := hybStop e sa ra (rb - ra) with hsp
  obtain ⟨h1, h2, h3, h4⟩ := hybridTimes_of_sorted e sa sb hrab (fun i => hin _ (he i)) hord
  -- the original at a time of the window
  have hOat : ∀ x, ra ≤ x → x ≤ rb → IccExtend zero_le_one O ((x - ra) / (rb - ra)) = P x := by
    intro x hx1 hx2
    have hm : (x - ra) / (rb - ra) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hℓ.le, (div_le_one hℓ).mpr (by linarith)⟩
    rw [IccExtend_of_mem zero_le_one _ hm, hOcode]
    congr 1; field_simp; ring
  have h5 : ∀ i : Fin Sw.card, (Ins (e i)) 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      (Ins (e i)) 1 = IccExtend zero_le_one O (st i.succ) := by
    intro i
    rw [hsp, hst, hybStop_castSucc, hybStart_succ]
    obtain ⟨hh1, hh2, hh3⟩ := hin _ (he i)
    rw [hOat _ hh1 (hh2.trans hh3), hOat _ (hh1.trans hh2) hh3]
    exact ⟨hI0 _ (he i), hI1 _ (he i)⟩
  have hgap : ∀ i : Fin Sw.card, st i.succ - sp i.castSucc = (sb (e i) - sa (e i)) / (rb - ra) := by
    intro i; rw [hsp, hst, hybStop_castSucc, hybStart_succ]; ring
  have hins : ∀ i : Fin Sw.card, (Em s).toExtMetric.len (IccExtend zero_le_one (Ins (e i))) 0 1 ≤
      ENNReal.ofReal (c₁ * (rb - ra) * (st i.succ - sp i.castSucc)) := by
    intro i
    rw [hgap i]
    have : c₁ * (rb - ra) * ((sb (e i) - sa (e i)) / (rb - ra)) = c₁ * (sb (e i) - sa (e i)) := by
      field_simp
    rw [this]; exact hinsLen _ (he i)
  have hsw : ∑ j ∈ Sw, (sb j - sa j) = (rb - ra) * ∑ i : Fin Sw.card, (st i.succ - sp i.castSucc) := by
    have hbij : ∑ i : Fin Sw.card, (sb (e i) - sa (e i)) = ∑ j ∈ Sw, (sb j - sa j) := by
      refine Finset.sum_bij (fun i _ => e i) (fun i _ => he i)
        (fun i _ i' _ h => heinj h) (fun j hj => ?_) (fun i _ => rfl)
      obtain ⟨i, hi⟩ := hesurj j hj
      exact ⟨i, Finset.mem_univ _, hi⟩
    simp only [hgap]
    rw [← Finset.sum_div, hbij]
    field_simp
  -- finiteness of the assembled path's `E`-length
  have hc := hybridIncidences_glued O st sp (fun i => Ins (e i)) h1 h2 h3 h4 h5
  have horig : ∀ i : Fin (Sw.card + 1), (Em s).toExtMetric.len (IccExtend zero_le_one O) (st i) (sp i) ≤
      ENNReal.ofReal (Cl * (rb - ra) * (sp i - st i)) := fun i =>
    hybrid_origLen_le (Dm s).toExtMetric (Em s).toExtMetric P hCl hcomp hunit hra hrab.le hrb O
      hOcode (h1 i).1 (h1 i).2.1 (h1 i).2.2
  have hfin : (Em s).toExtMetric.len
      (IccExtend zero_le_one (hybAssembledCM O st sp (fun i => Ins (e i)) h5)) 0 1 < ⊤ :=
    (hybrid_len_le (c := ((hybAssembledCM O st sp (fun i => Ins (e i)) h5, O, st, sp,
      fun i => Ins (e i)) : FiniteHybridCode X Sw.card)) hc (Em s).toExtMetric hCl hc₁ hℓ.le horig hins).trans_lt
      ENNReal.ofReal_lt_top
  exact hhybrid_of_hybridObligation Dm Em s w B W Bt U A b c1 (fun _ => Oth) K wT f P hCl hc₁ hcomp
    hunit hra hrab.le hrb O hOcode st sp (fun i => Ins (e i)) h1 h2 h3 h4 h5 hins hOE
    (fun i => hIE _ (he i)) hOK (fun i => hIK _ (he i)) hOw (fun i => hIw _ (he i)) buffers
    hbudget hcostT (fun i => hconf _ (he i)) hadm hfin rI hobl Sw sa sb hsw

end PositiveQMetric

#print axioms PositiveQMetric.exists_sorted_enum
#print axioms PositiveQMetric.hybridTimes_of_sorted
#print axioms PositiveQMetric.hybrid_origLen_le
#print axioms PositiveQMetric.hhybrid_of_swallowed
