import PositiveQMetric.S18.AssemblyLedgerWindowsV
import PositiveQMetric.S18.AssemblyHybridSort
import PositiveQMetric.S18.O6C7r

/-!
# O14C7, part 1: the ledger's hybrid chain with a separate restoration metric (QAUDIT-9 §L1, item 6b)

S17's hybrid obligation reads both restorations in the metric `E s` of the common field. QAUDIT-9 §L1
(ruling Q65) costs them in the original `E` of the field at which the output event is evaluated,
`E (h + F_Z)` (O6C7r, `o6c7rHybridObligationB`). This file copies the ledger's hybrid chain with the
restoration metric `Er` separate from the hybrid path's metric `E`; every proof is the original's.

* `o14c7_codeRestoration_le_len` (`codeRestoration_le_len`): the only place where the restoration is
  opened; the endpoint-cost hypothesis is needed only for points of the buffer (the restoration's
  endpoints are `restorationSafe`, inside the buffer);
* `o14c7_hybridRestoration_bound`, `o14c7_hhybrid_of_hybridCode`, `o14c7_hhybrid_of_glued`,
  `o14c7_hhybrid_of_hybridObligation`, `o14c7_hhybrid_of_swallowed`,
  `o14c7_hybridLedgerData_of_obligations`: verbatim copies, `Er` passed through;
* `o14c7_hybridLedgerData_windowsV` (`s18_hybridLedgerData_windowsV`): the endpoint-cost step `hcostT`
  is the only step of the ledger chain that used the buffer sign `hbuff` (with `hbufB`, to get
  `e^{ξ F_Z} ≤ 1` on the buffers, comparing `E h` with the target weight). With restoration in
  `Er Z s = (E h)^{e^{ξ F_Z}}` it is `weightedDistOn_anti` plus `hEr`; no sign condition is used.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- A restoration endpoint lies in its buffer. -/
theorem o14c7_mem_of_restorationSafe {X : Type*} [MetricSpace X] {f : X → ℝ} {U : Set X}
    {x : X} (h : x ∈ S17.restorationSafe f U) : x ∈ U := by
  obtain ⟨O, -, hxO, hOU, -⟩ := S17.mem_restorationSafe_iff.mp h
  exact hOU hxO

/-- **Restoration of any code, restoration metric `Er` separate** (`codeRestoration_le_len` with the
restoration costed in `Er`): if the target cost between two points of one buffer is at most their
`Er`-restoration cost in that buffer, the target cost between the code's ends is at most the code's
`E`-length plus the budget. -/
theorem o14c7_codeRestoration_le_len {X : Type*} [MetricSpace X] (E Er : ExtMetric X) (K : Set X)
    (wT f : X → ℝ) (c : C(unitInterval, X))
    (hEc : E.IsCurve (IccExtend zero_le_one c) 0 1) (hcK : ∀ σ, c σ ∈ K)
    (hwT : ∀ σ : unitInterval, f (c σ) ≤ 0 → wT (c σ) ≤ 1)
    (buffers : ℕ → Set X) (r : ℝ≥0∞)
    (hcostT : ∀ k x y, x ∈ buffers k → y ∈ buffers k →
      E.weightedDistOn wT K (x, y) ≤ S17.restorationEndpointCost Er (buffers k) x y)
    (hrest : S17.StrictRestoration Er f buffers r c) :
    E.weightedDistOn wT K (c 0, c 1) ≤ E.len (IccExtend zero_le_one c) 0 1 + r := by
  obtain ⟨n, s, t, lab, hRT⟩ := hrest
  set P : ℝ → X := IccExtend zero_le_one c with hPdef
  have hPc : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1), P τ = c ⟨τ, hτ⟩ := fun τ hτ =>
    IccExtend_of_mem zero_le_one _ hτ
  have hPK : MapsTo P (Icc 0 1) K := fun τ hτ => by rw [hPc τ hτ]; exact hcK _
  have htimes : ∀ k, 0 < s k ∧ s k < t k ∧ t k < 1 := hRT.1.1
  have hmain := replacement_ennreal_open (fun x y => E.weightedDistOn wT K (P x, P y))
    (fun x y => E.len P x y) 1 (t₀ := 0) (t₁ := 1)
    (fun x y z _ _ _ _ =>
      HigherDimLQGMetric.weylDistOn_triangle (E.pt (P x)) (E.pt (P y)) (E.pt (P z)))
    (fun x y z _ hxy hyz _ => E.len_add P hxy hyz)
    Finset.univ s t
    (fun k => S17.restorationEndpointCost Er (buffers (lab k)) (P (s k)) (P (t k)))
    (fun k _ => (htimes k).2.1) (fun k _ => ⟨(htimes k).1.le, (htimes k).2.2.le⟩)
    (fun k _ k' _ hkk' => by
      rcases lt_or_gt_of_ne hkk' with hlt | hlt
      · have hts := hRT.1.2 k k' hlt
        refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
        simp only [mem_Ioo] at hτ hτ'
        linarith [hτ.2, hτ'.1]
      · have hts := hRT.1.2 k' k hlt
        refine Set.disjoint_left.mpr fun τ hτ hτ' => ?_
        simp only [mem_Ioo] at hτ hτ'
        linarith [hτ.1, hτ'.2])
    (fun x y hx hxy hyL hgap => by
      rcases hxy.eq_or_lt with hxy' | hxy'
      · subst hxy'
        have hmem : E.pt (P x) ∈ E.pt '' K := ⟨P x, hPK ⟨hx, hyL⟩, rfl⟩
        have h0 : E.weightedDistOn wT K (P x, P x) = 0 := HigherDimLQGMetric.weylDistOn_self hmem
        show E.weightedDistOn wT K (P x, P x) ≤ _
        rw [h0]; exact bot_le
      have hmaps : MapsTo P (Icc x y) K := hPK.mono_left (Icc_subset_Icc hx hyL)
      have hw : ∀ τ ∈ Icc x y, wT (P τ) ≤ 1 := by
        intro τ hτ
        have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hx.trans hτ.1, hτ.2.trans hyL⟩
        rw [hPc τ hτI]
        apply hwT
        refine hRT.2.1 ⟨τ, hτI⟩ (fun k hk => ?_)
        have hτk : τ ∈ Ioo (s k) (t k) := hk
        have hcl : τ ∈ closure (Ioo x y) := by rw [closure_Ioo hxy'.ne]; exact hτ
        obtain ⟨τ', hτ'k, hτ'xy⟩ := mem_closure_iff_nhds.mp hcl _ (isOpen_Ioo.mem_nhds hτk)
        exact Set.disjoint_left.mp (hgap k (Finset.mem_univ _)) hτ'xy hτ'k
      have hEcurve : E.IsCurve P x y := ⟨hxy, hEc.2.mono (Icc_subset_Icc hx hyL)⟩
      calc E.weightedDistOn wT K (P x, P y) ≤ E.weightedLen wT P x y :=
            E.weightedDistOn_le_weightedLen _ K hEcurve hmaps
        _ ≤ ENNReal.ofReal 1 * curveLength (E.pt ∘ P) x y :=
            HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength (fun s hs => hw s hs)
        _ = 1 * E.len P x y := by rw [ENNReal.ofReal_one]; rfl)
    (fun k _ => hcostT _ _ _ (o14c7_mem_of_restorationSafe (hRT.2.2.1 k).1)
      (o14c7_mem_of_restorationSafe (hRT.2.2.1 k).2))
    zero_le_one
  have hP0 : P 0 = c 0 := hPc 0 (left_mem_Icc.mpr zero_le_one)
  have hP1 : P 1 = c 1 := hPc 1 (right_mem_Icc.mpr zero_le_one)
  rw [← hP0, ← hP1]
  calc E.weightedDistOn wT K (P 0, P 1)
      ≤ 1 * E.len P 0 1 + ∑ k, S17.restorationEndpointCost Er (buffers (lab k)) (P (s k))
          (P (t k)) := hmain
    _ ≤ E.len P 0 1 + r := by
        rw [one_mul]
        exact add_le_add le_rfl hRT.2.2.2.le

section SlotsB

open S17

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- **The hybrid restoration cost of one label, restoration in `Er`** (`hybridRestoration_bound`; SV-18.21, the `hhybrid` bound of the ledger
scene): S17's strict restoration of the assembled hybrid code, whose original is the label's
window `[ra, rb]` of a unit-speed `D`-path and whose inserted curves cost at most `c₁ ×` the
removed (swallowed) time, gives target cost
`≤ Cl·((rb − ra) − Σ_sw) + c₁·Σ_sw + r`, `Σ_sw = (rb − ra)·Σ gaps`. -/
theorem o14c7_hybridRestoration_bound (D E Er : ExtMetric X) (K : Set X) (wT f : X → ℝ) (P : ℝ → X)
    {L Cl c₁ : ℝ} (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal Cl * D (x, y))
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)) {ra rb : ℝ} (hra : 0 ≤ ra) (hrab : ra ≤ rb)
    (hrb : rb ≤ L) (c : FiniteHybridCode X n) (hc : HybridIncidences c)
    (horigCode : ∀ σ : unitInterval, hybridOriginal c σ = P (ra + (σ : ℝ) * (rb - ra)))
    (hins : ∀ i : Fin n, E.len (IccExtend zero_le_one (hybridInserted c i)) 0 1 ≤
      ENNReal.ofReal (c₁ * (rb - ra) * (hybridStart c i.succ - hybridStop c i.castSucc)))
    (hEc : E.IsCurve (IccExtend zero_le_one (hybridAssembled c)) 0 1)
    (hAK : ∀ σ, hybridAssembled c σ ∈ K)
    (hwT : ∀ σ : unitInterval, f (hybridAssembled c σ) ≤ 0 → wT (hybridAssembled c σ) ≤ 1)
    (buffers : ℕ → Set X) (r : ℝ≥0∞)
    (hcostT : ∀ k x y, x ∈ buffers k → y ∈ buffers k →
      E.weightedDistOn wT K (x, y) ≤ S17.restorationEndpointCost Er (buffers k) x y)
    (hrest : S17.StrictRestoration Er f buffers r (hybridAssembled c)) :
    E.weightedDistOn wT K (P ra, P rb) ≤
      ENNReal.ofReal (Cl * ((rb - ra) - (rb - ra) *
          ∑ i : Fin n, (hybridStart c i.succ - hybridStop c i.castSucc)) +
        c₁ * ((rb - ra) * ∑ i : Fin n, (hybridStart c i.succ - hybridStop c i.castSucc))) + r := by
  set ℓ := rb - ra with hℓdef
  have hℓ : 0 ≤ ℓ := sub_nonneg.mpr hrab
  set ψ : ℝ → ℝ := fun σ => ra + σ * ℓ with hψ
  -- the original path on `[0,1]` is `P ∘ ψ`
  have hOeq : ∀ σ ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one (hybridOriginal c) σ = P (ψ σ) := by
    intro σ hσ
    rw [IccExtend_of_mem zero_le_one _ hσ, horigCode]
  have horig : ∀ i : Fin (n + 1), E.len (IccExtend zero_le_one (hybridOriginal c))
      (hybridStart c i) (hybridStop c i) ≤
        ENNReal.ofReal (Cl * ℓ * (hybridStop c i - hybridStart c i)) := by
    intro i
    obtain ⟨h0, h12, h1⟩ := hc.1 i
    set a' := hybridStart c i
    set b' := hybridStop c i
    have hsub : Icc a' b' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0 h1
    have heq : EqOn (E.pt ∘ IccExtend zero_le_one (hybridOriginal c)) ((E.pt ∘ P) ∘ ψ)
        (Icc a' b') := by
      intro σ hσ
      simp only [Function.comp_apply]
      rw [hOeq σ (hsub hσ)]
    have hmono : MonotoneOn ψ (Icc a' b') := by
      intro x _ y _ hxy; simp only [hψ]; nlinarith
    have hlenEq : E.len (IccExtend zero_le_one (hybridOriginal c)) a' b' = E.len P (ψ a') (ψ b') := by
      unfold ExtMetric.len
      rw [curveLength_congr heq, curveLength_comp_of_continuousOn_monotoneOn _ h12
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
  have hlen := hybrid_len_le hc E hCl hc₁ hℓ horig hins
  have hres := o14c7_codeRestoration_le_len E Er K wT f (hybridAssembled c) hEc hAK hwT buffers r hcostT
    hrest
  -- endpoints
  obtain ⟨he0, he1⟩ := hybrid_endpoints hc
  have hA0 : hybridAssembled c 0 = P ra := by
    have h := he0
    rw [IccExtend_of_mem zero_le_one _ (left_mem_Icc.mpr zero_le_one),
      IccExtend_of_mem zero_le_one _ (left_mem_Icc.mpr zero_le_one), horigCode] at h
    simpa using h
  have hA1 : hybridAssembled c 1 = P rb := by
    have h := he1
    rw [IccExtend_of_mem zero_le_one _ (right_mem_Icc.mpr zero_le_one),
      IccExtend_of_mem zero_le_one _ (right_mem_Icc.mpr zero_le_one), horigCode] at h
    have hrb' : ra + ℓ = rb := by rw [hℓdef]; ring
    simpa [hrb'] using h
  rw [hA0, hA1] at hres
  calc E.weightedDistOn wT K (P ra, P rb)
      ≤ E.len (IccExtend zero_le_one (hybridAssembled c)) 0 1 + r := hres
    _ ≤ _ := by
        refine add_le_add (hlen.trans (le_of_eq ?_)) le_rfl
        congr 1; ring

/-- **The ledger's `hhybrid` field from a restoration in `Er`** (`hhybrid_of_hybridCode`): when the swallowed shortcut
intervals' total length is the hybrid code's removed time (`Σ_{j∈Sw}(sb_j − sa_j) = (rb − ra)·Σ gaps`,
the code's gaps being the swallowed shortcuts) and the restoration budget is `2 A_rest q S`. -/
theorem o14c7_hhybrid_of_hybridCode {α : Type*} (D E Er : ExtMetric X) (K : Set X) (wT f : X → ℝ)
    (P : ℝ → X) {L Cl c₁ : ℝ} (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal Cl * D (x, y))
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)) {ra rb : ℝ} (hra : 0 ≤ ra) (hrab : ra ≤ rb)
    (hrb : rb ≤ L) (c : FiniteHybridCode X n) (hc : HybridIncidences c)
    (horigCode : ∀ σ : unitInterval, hybridOriginal c σ = P (ra + (σ : ℝ) * (rb - ra)))
    (hins : ∀ i : Fin n, E.len (IccExtend zero_le_one (hybridInserted c i)) 0 1 ≤
      ENNReal.ofReal (c₁ * (rb - ra) * (hybridStart c i.succ - hybridStop c i.castSucc)))
    (hEc : E.IsCurve (IccExtend zero_le_one (hybridAssembled c)) 0 1)
    (hAK : ∀ σ, hybridAssembled c σ ∈ K)
    (hwT : ∀ σ : unitInterval, f (hybridAssembled c σ) ≤ 0 → wT (hybridAssembled c σ) ≤ 1)
    (buffers : ℕ → Set X) {Arest q S : ℝ} (hbudget : 0 ≤ 2 * Arest * q * S)
    (hcostT : ∀ k x y, x ∈ buffers k → y ∈ buffers k →
      E.weightedDistOn wT K (x, y) ≤ S17.restorationEndpointCost Er (buffers k) x y)
    (hrest : S17.StrictRestoration Er f buffers (ENNReal.ofReal (2 * Arest * q * S))
      (hybridAssembled c))
    (Sw : Finset α) (sa sb : α → ℝ)
    (hsw : ∑ j ∈ Sw, (sb j - sa j) =
      (rb - ra) * ∑ i : Fin n, (hybridStart c i.succ - hybridStop c i.castSucc)) :
    E.weightedDistOn wT K (P ra, P rb) ≤
      ENNReal.ofReal (Cl * ((rb - ra) - ∑ j ∈ Sw, (sb j - sa j)) +
        c₁ * ∑ j ∈ Sw, (sb j - sa j) + 2 * Arest * q * S) := by
  have h := o14c7_hybridRestoration_bound D E Er K wT f P hCl hc₁ hcomp hunit hra hrab hrb c hc horigCode
    hins hEc hAK hwT buffers _ hcostT hrest
  rw [← hsw] at h
  have hG0 : 0 ≤ ∑ i : Fin n, (hybridStart c i.succ - hybridStop c i.castSucc) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hc.2.2.2.1 i)
  have h1G : 0 ≤ 1 - ∑ i : Fin n, (hybridStart c i.succ - hybridStop c i.castSucc) := by
    rw [← hybrid_retained_add_gaps hc]
    exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hc.1 i).2.1
  have hℓ : 0 ≤ rb - ra := sub_nonneg.mpr hrab
  have hX : 0 ≤ Cl * ((rb - ra) - ∑ j ∈ Sw, (sb j - sa j)) + c₁ * ∑ j ∈ Sw, (sb j - sa j) := by
    rw [hsw]
    have e : (rb - ra) - (rb - ra) * ∑ i : Fin n, (hybridStart c i.succ - hybridStop c i.castSucc) =
        (rb - ra) * (1 - ∑ i : Fin n, (hybridStart c i.succ - hybridStop c i.castSucc)) := by ring
    rw [e]
    exact add_nonneg (mul_nonneg hCl (mul_nonneg hℓ h1G)) (mul_nonneg hc₁ (mul_nonneg hℓ hG0))
  rw [ENNReal.ofReal_add hX hbudget]
  exact h

end SlotsB

section GlueB

open S17

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- **The ledger's `hhybrid` bound from a strict restoration of the glued assembled path, restoration in `Er`** (`hhybrid_of_glued`). -/
theorem o14c7_hhybrid_of_glued {α : Type*} (D E Er : ExtMetric X) (K : Set X) (wT f : X → ℝ)
    (P : ℝ → X) {L Cl c₁ : ℝ} (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal Cl * D (x, y))
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)) {ra rb : ℝ} (hra : 0 ≤ ra) (hrab : ra ≤ rb)
    (hrb : rb ≤ L) (O : C(unitInterval, X))
    (hOcode : ∀ σ : unitInterval, O σ = P (ra + (σ : ℝ) * (rb - ra)))
    (st sp : Fin (n + 1) → ℝ) (Ins : Fin n → C(unitInterval, X))
    (h1 : ∀ i, 0 ≤ st i ∧ st i ≤ sp i ∧ sp i ≤ 1) (h2 : st 0 = 0) (h3 : sp (Fin.last n) = 1)
    (h4 : ∀ i : Fin n, sp i.castSucc ≤ st i.succ)
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ))
    (hins : ∀ i : Fin n, E.len (IccExtend zero_le_one (Ins i)) 0 1 ≤
      ENNReal.ofReal (c₁ * (rb - ra) * (st i.succ - sp i.castSucc)))
    (hOE : ContinuousOn (E.pt ∘ IccExtend zero_le_one O) (Icc 0 1))
    (hIE : ∀ i, ContinuousOn (E.pt ∘ IccExtend zero_le_one (Ins i)) (Icc 0 1))
    (hOK : ∀ u, O u ∈ K) (hIK : ∀ i u, Ins i u ∈ K)
    (hOw : ∀ u, f (O u) ≤ 0 → wT (O u) ≤ 1) (hIw : ∀ i u, f (Ins i u) ≤ 0 → wT (Ins i u) ≤ 1)
    (buffers : ℕ → Set X) {Arest q S : ℝ} (hbudget : 0 ≤ 2 * Arest * q * S)
    (hcostT : ∀ k x y, x ∈ buffers k → y ∈ buffers k →
      E.weightedDistOn wT K (x, y) ≤ S17.restorationEndpointCost Er (buffers k) x y)
    (hrest : S17.StrictRestoration Er f buffers (ENNReal.ofReal (2 * Arest * q * S))
      (hybAssembledCM O st sp Ins h5))
    (Sw : Finset α) (sa sb : α → ℝ)
    (hsw : ∑ j ∈ Sw, (sb j - sa j) = (rb - ra) * ∑ i : Fin n, (st i.succ - sp i.castSucc)) :
    E.weightedDistOn wT K (P ra, P rb) ≤
      ENNReal.ofReal (Cl * ((rb - ra) - ∑ j ∈ Sw, (sb j - sa j)) +
        c₁ * ∑ j ∈ Sw, (sb j - sa j) + 2 * Arest * q * S) :=
  o14c7_hhybrid_of_hybridCode D E Er K wT f P hCl hc₁ hcomp hunit hra hrab hrb
    ((hybAssembledCM O st sp Ins h5, O, st, sp, Ins) : FiniteHybridCode X n)
    (hybridIncidences_glued O st sp Ins h1 h2 h3 h4 h5) hOcode hins
    (hybAssembled_isCurve E O st sp Ins h1 h5 hOE hIE)
    (hybAssembled_mem O st sp Ins h5 K hOK hIK)
    (fun σ => hybAssembled_mem O st sp Ins h5 {x | f x ≤ 0 → wT x ≤ 1} hOw hIw σ)
    buffers hbudget hcostT hrest Sw sa sb hsw

/-- **The ledger's `hhybrid` bound from the hybrid obligation with restoration metric `Er`**
(`hhybrid_of_hybridObligation` for `o6c7rHybridObligationB`, general budget `2 A_rest q S`) applied to the glued code in its domain. -/
theorem o14c7_hhybrid_of_hybridObligation {S α : Type*} [MeasurableSpace S] (Dm Em : S → LSCMetric X)
    (Er : S → ExtMetric X) (s : S) (w : X → ℝ) (B W Bt U : Set X) (A b c1 : ℝ) (other : Fin n → Set X)
    (K : Set X) (wT f : X → ℝ) (P : ℝ → X) {L Cl c₁ : ℝ} (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁)
    (hcomp : ∀ x y, (Em s).toExtMetric (x, y) ≤ ENNReal.ofReal Cl * (Dm s).toExtMetric (x, y))
    (hunit : HasUnitSpeedOn ((Dm s).toExtMetric.pt ∘ P) (Icc 0 L)) {ra rb : ℝ} (hra : 0 ≤ ra)
    (hrab : ra ≤ rb) (hrb : rb ≤ L) (O : C(unitInterval, X))
    (hOcode : ∀ σ : unitInterval, O σ = P (ra + (σ : ℝ) * (rb - ra)))
    (st sp : Fin (n + 1) → ℝ) (Ins : Fin n → C(unitInterval, X))
    (h1 : ∀ i, 0 ≤ st i ∧ st i ≤ sp i ∧ sp i ≤ 1) (h2 : st 0 = 0) (h3 : sp (Fin.last n) = 1)
    (h4 : ∀ i : Fin n, sp i.castSucc ≤ st i.succ)
    (h5 : ∀ i : Fin n, Ins i 0 = IccExtend zero_le_one O (sp i.castSucc) ∧
      Ins i 1 = IccExtend zero_le_one O (st i.succ))
    (hins : ∀ i : Fin n, (Em s).toExtMetric.len (IccExtend zero_le_one (Ins i)) 0 1 ≤
      ENNReal.ofReal (c₁ * (rb - ra) * (st i.succ - sp i.castSucc)))
    (hOE : ContinuousOn ((Em s).toExtMetric.pt ∘ IccExtend zero_le_one O) (Icc 0 1))
    (hIE : ∀ i, ContinuousOn ((Em s).toExtMetric.pt ∘ IccExtend zero_le_one (Ins i)) (Icc 0 1))
    (hOK : ∀ u, O u ∈ K) (hIK : ∀ i u, Ins i u ∈ K)
    (hOw : ∀ u, f (O u) ≤ 0 → wT (O u) ≤ 1) (hIw : ∀ i u, f (Ins i u) ≤ 0 → wT (Ins i u) ≤ 1)
    (buffers : ℕ → Set X) {Arest q S' : ℝ} (hbudget : 0 ≤ 2 * Arest * q * S')
    (hcostT : ∀ k x y, x ∈ buffers k → y ∈ buffers k → (Em s).toExtMetric.weightedDistOn wT K (x, y) ≤
      S17.restorationEndpointCost (Er s) (buffers k) x y)
    (hconf : ∀ i, MapsTo (Ins i) univ (other i))
    (hadm : (s, O) ∈ localAdmissibleCodes Dm Em w B W A)
    (hfin : (Em s).toExtMetric.len (IccExtend zero_le_one (hybAssembledCM O st sp Ins h5)) 0 1 < ∞)
    (rI : ℝ≥0∞)
    (hobl : ∀ c : FiniteHybridCode X n, (s, c) ∈ localHybridDomain Dm Em w B W Bt A other →
      (s, c) ∈ o6c7rHybridObligationB Dm Em Er w U b c1 f buffers rI
        (ENNReal.ofReal (2 * Arest * q * S')))
    (Sw : Finset α) (sa sb : α → ℝ)
    (hsw : ∑ j ∈ Sw, (sb j - sa j) = (rb - ra) * ∑ i : Fin n, (st i.succ - sp i.castSucc)) :
    (Em s).toExtMetric.weightedDistOn wT K (P ra, P rb) ≤
      ENNReal.ofReal (Cl * ((rb - ra) - ∑ j ∈ Sw, (sb j - sa j)) +
        c₁ * ∑ j ∈ Sw, (sb j - sa j) + 2 * Arest * q * S') := by
  have hdom := glued_mem_localHybridDomain Dm Em w B W Bt A other s O st sp Ins h1 h2 h3 h4 h5
    hconf hadm hfin
  have hrest := (hobl _ hdom).2
  exact o14c7_hhybrid_of_glued (Dm s).toExtMetric (Em s).toExtMetric (Er s) K wT f P hCl hc₁ hcomp hunit hra
    hrab hrb O hOcode st sp Ins h1 h2 h3 h4 h5 hins hOE hIE hOK hIK hOw hIw buffers hbudget
    hcostT hrest Sw sa sb hsw

end GlueB

section SortB

open S17

/-- **One label's hybrid cost, restoration in `Er`, in terms of its swallowed shortcuts**
(`hhybrid_of_swallowed` for `o6c7rHybridObligationB`;
(`Sw`: disjoint intervals `[sa j, sb j]` inside the window `[ra, rb]`, each replaced by an inserted
curve from `P (sa j)` to `P (sb j)` in a common other region `Oth`, of `E`-length
`≤ c₁ (sb j − sa j)`). -/
theorem o14c7_hhybrid_of_swallowed {X S α : Type*} [MetricSpace X] [MeasurableSpace S]
    (Dm Em : S → LSCMetric X) (Er : S → ExtMetric X) (s : S) (w : X → ℝ) (B W Bt U Oth : Set X) (A b c1 : ℝ)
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
    (hcostT : ∀ k x y, x ∈ buffers k → y ∈ buffers k → (Em s).toExtMetric.weightedDistOn wT K (x, y) ≤
      S17.restorationEndpointCost (Er s) (buffers k) x y)
    (hadm : (s, O) ∈ localAdmissibleCodes Dm Em w B W A) (rI : ℝ≥0∞)
    (hobl : ∀ c : FiniteHybridCode X Sw.card,
      (s, c) ∈ localHybridDomain Dm Em w B W Bt A (fun _ => Oth) →
      (s, c) ∈ o6c7rHybridObligationB Dm Em Er w U b c1 f buffers rI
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
  exact o14c7_hhybrid_of_hybridObligation Dm Em Er s w B W Bt U A b c1 (fun _ => Oth) K wT f P hCl hc₁ hcomp
    hunit hra hrab.le hrb O hOcode st sp (fun i => Ins (e i)) h1 h2 h3 h4 h5 hins hOE
    (fun i => hIE _ (he i)) hOK (fun i => hIK _ (he i)) hOw (fun i => hIw _ (he i)) buffers
    hbudget hcostT (fun i => hconf _ (he i)) hadm hfin rI hobl Sw sa sb hsw

end SortB

open Classical in
/-- **`S18HybridLedgerData` from hybrid obligations with restoration metrics `Er Z`**
(`hybridLedgerData_of_obligations` for `o6c7rHybridObligationB`) per restoration window: the swallowed
shortcuts' inserted curves are extracted from their strict weight-1 costs
(`exists_curve_of_weightedDistOn_one_lt`), each window's hybrid cost comes from
`hhybrid_of_swallowed`, and the retained/swallowed bookkeeping from `hybridLedgerData_of_nested`. -/
theorem o14c7_hybridLedgerData_of_obligations {X S α : Type*} [MetricSpace X] [MeasurableSpace S]
    [DecidableEq α] (Dm Em : S → LSCMetric X) (Er : Finset α → S → ExtMetric X) (s : S) (hval : Continuous (Em s).toExtMetric.val)
    (K : Set X) (fam : Finset (Finset α)) {q δ Cl c₁ Arest S' : ℝ} (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁)
    (hbudget : 0 ≤ 2 * Arest * q * S')
    (hcomp : ∀ x y, (Em s).toExtMetric (x, y) ≤ ENNReal.ofReal Cl * (Dm s).toExtMetric (x, y))
    (P : ℝ → X) {L : ℝ} (hunit : HasUnitSpeedOn ((Dm s).toExtMetric.pt ∘ P) (Icc 0 L))
    (activeOf : Finset α → Finset α) (sa sb : α → ℝ) (U : α → Set X)
    (hsab : ∀ j ∈ fam.biUnion activeOf, sa j ≤ sb j)
    (hmaps : ∀ j ∈ fam.biUnion activeOf, MapsTo P (Icc (sa j) (sb j)) (U j))
    (hstrict : ∀ j ∈ fam.biUnion activeOf, (Em s).toExtMetric.weightedDistOn (fun _ => 1) (U j)
      (P (sa j), P (sb j)) < ENNReal.ofReal (c₁ * (sb j - sa j)))
    (hsdisj : ∀ j ∈ fam.biUnion activeOf, ∀ j' ∈ fam.biUnion activeOf, j ≠ j' →
      Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j')))
    (hUK : ∀ j ∈ fam.biUnion activeOf, U j ⊆ K)
    -- restoration windows, nested with the shortcuts
    (ra rb : Finset α → α → ℝ) (hrab : ∀ Z ∈ fam, ∀ i ∈ Z, ra Z i < rb Z i)
    (hsubZ : ∀ Z ∈ fam, ∀ i ∈ Z, 0 ≤ ra Z i ∧ rb Z i ≤ L)
    (hdisjZZ : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' →
      Disjoint (Icc (ra Z i) (rb Z i)) (Icc (ra Z i') (rb Z i')))
    (hnest : ∀ Z ∈ fam, ∀ j ∈ fam.biUnion activeOf \ Z,
      (∀ i ∈ Z, Disjoint (Icc (sa j) (sb j)) (Icc (ra Z i) (rb Z i))) ∨
        ∃ i ∈ Z, ra Z i ≤ sa j ∧ sb j ≤ rb Z i)
    -- per window: the code, S17's data and obligation
    (O : Finset α → α → C(unitInterval, X))
    (hOcode : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ σ : unitInterval,
      O Z i σ = P (ra Z i + (σ : ℝ) * (rb Z i - ra Z i)))
    (hOE : ∀ Z ∈ fam, ∀ i ∈ Z,
      ContinuousOn ((Em s).toExtMetric.pt ∘ IccExtend zero_le_one (O Z i)) (Icc 0 1))
    (hOK : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ u, O Z i u ∈ K)
    (f : α → X → ℝ) (w : Finset α → X → ℝ)
    (hOw : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ u, f i (O Z i u) ≤ 0 → w Z (O Z i u) ≤ 1)
    (hUw : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ fam.biUnion activeOf \ Z, ∀ z ∈ U j,
      f i z ≤ 0 → w Z z ≤ 1)
    (wS : α → X → ℝ) (B W Bt U' : α → Set X) (A b' c1' : α → ℝ) (Oth : Finset α → α → Set X)
    (hOth : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ fam.biUnion activeOf \ Z, U j ⊆ Oth Z i)
    (buffers : α → ℕ → Set X)
    (hcostT : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ k x y, x ∈ buffers i k → y ∈ buffers i k →
      (Em s).toExtMetric.weightedDistOn (w Z) K (x, y) ≤
        S17.restorationEndpointCost (Er Z s) (buffers i k) x y)
    (hadm : ∀ Z ∈ fam, ∀ i ∈ Z, (s, O Z i) ∈ S17.localAdmissibleCodes Dm Em (wS i) (B i) (W i) (A i))
    (rI : α → ℝ≥0∞)
    (hobl : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ (n : ℕ) (c : S17.FiniteHybridCode X n),
      (s, c) ∈ S17.localHybridDomain Dm Em (wS i) (B i) (W i) (Bt i) (A i) (fun _ => Oth Z i) →
      (s, c) ∈ o6c7rHybridObligationB Dm Em (Er Z) (wS i) (U' i) (b' i) (c1' i) (f i) (buffers i) (rI i)
        (ENNReal.ofReal (2 * Arest * q * S')))
    -- the target weight off the windows and retained shortcuts, and near-maximality
    (hweight : ∀ Z ∈ fam, ∀ x y, 0 ≤ x → x < y → y ≤ L →
      (∀ j ∈ s18Retained (fam.biUnion activeOf) Z sa sb (ra Z) (rb Z),
        Disjoint (Ioo x y) (Ioo (sa j) (sb j))) →
      (∀ i ∈ Z, Disjoint (Ioo x y) (Ioo (ra Z i) (rb Z i))) → ∀ τ ∈ Icc x y, w Z (P τ) ≤ 1)
    (hwU : ∀ Z ∈ fam, ∀ j ∈ s18Retained (fam.biUnion activeOf) Z sa sb (ra Z) (rb Z),
      ∀ z ∈ U j, w Z z ≤ 1)
    (hlower : ∀ Z ∈ fam, ENNReal.ofReal (Cl * L - δ * S') ≤
      (Em s).toExtMetric.weightedDistOn (w Z) K (P 0, P L)) :
    S18HybridLedgerData (Em s).toExtMetric K fam q δ Cl c₁ Arest P L S' activeOf sa sb U := by
  set Act := fam.biUnion activeOf with hAct
  -- the inserted curves of all active shortcuts
  have hcurve : ∀ j ∈ Act, ∃ Q : C(unitInterval, X), Q 0 = P (sa j) ∧ Q 1 = P (sb j) ∧
      (∀ u, Q u ∈ U j) ∧ ContinuousOn ((Em s).toExtMetric.pt ∘ IccExtend zero_le_one Q) (Icc 0 1) ∧
      (Em s).toExtMetric.len (IccExtend zero_le_one Q) 0 1 < ENNReal.ofReal (c₁ * (sb j - sa j)) :=
    fun j hj => exists_curve_of_weightedDistOn_one_lt (Em s).toExtMetric hval (U j)
      (hmaps j hj ⟨le_rfl, hsab j hj⟩) (hmaps j hj ⟨hsab j hj, le_rfl⟩) (hstrict j hj)
  have : Nonempty C(unitInterval, X) := ⟨ContinuousMap.const _ (P 0)⟩
  choose! Ins hI0 hI1 hIU hIE hIlen using hcurve
  refine hybridLedgerData_of_nested (Em s).toExtMetric K fam q δ Cl c₁ Arest P L S' activeOf sa sb U
    hsab ra rb (fun Z hZ i hi => (hrab Z hZ i hi).le) hsubZ hdisjZZ hnest w hweight hwU ?_ hlower
  intro Z hZ i hi
  set Sw := s18Swallowed Act Z sa sb (ra Z) (rb Z) i with hSw
  have hSwA : ∀ j ∈ Sw, j ∈ Act \ Z := fun j hj => (Finset.mem_filter.mp hj).1
  have hSwAct : ∀ j ∈ Sw, j ∈ Act := fun j hj => (Finset.mem_sdiff.mp (hSwA j hj)).1
  exact o14c7_hhybrid_of_swallowed Dm Em (Er Z) s (wS i) (B i) (W i) (Bt i) (U' i) (Oth Z i) (A i) (b' i) (c1' i)
    K (w Z) (f i) P hCl hc₁ hcomp hunit (hsubZ Z hZ i hi).1 (hrab Z hZ i hi) (hsubZ Z hZ i hi).2
    (O Z i) (hOcode Z hZ i hi) Sw sa sb
    (fun j hj => ⟨(Finset.mem_filter.mp hj).2.1, hsab j (hSwAct j hj), (Finset.mem_filter.mp hj).2.2⟩)
    (fun j hj j' hj' hjj' => hsdisj j (hSwAct j hj) j' (hSwAct j' hj') hjj')
    Ins (fun j hj => hI0 j (hSwAct j hj)) (fun j hj => hI1 j (hSwAct j hj))
    (fun j hj => (hIlen j (hSwAct j hj)).le) (hOE Z hZ i hi) (fun j hj => hIE j (hSwAct j hj))
    (hOK Z hZ i hi) (fun j hj u => hUK j (hSwAct j hj) (hIU j (hSwAct j hj) u))
    (hOw Z hZ i hi) (fun j hj u => hUw Z hZ i hi j (hSwA j hj) _ (hIU j (hSwAct j hj) u))
    (fun j hj u _ => hOth Z hZ i hi j (hSwA j hj) (hIU j (hSwAct j hj) u)) (buffers i) hbudget
    (hcostT Z hZ i hi) (hadm Z hZ i hi) (rI i) (hobl Z hZ i hi Sw.card)

open HigherDimLQGMetric in
open Classical in
/-- **`S18HybridLedgerData` from windows of the visit regions, restoration in `Er Z`**
(`s18_hybridLedgerData_windowsV` retyped per QAUDIT-9 §L1): the obligation's restorations are costed in
`Er Z s` (for the ledger: `E (h + F_Z)`), and the endpoint-cost step needs only `hEr` (the target
weight `e^{ξ F_Z}` is the restoration metric's weight). The original's `hbufB`/`hbuff` (used there only
for this step, to get `e^{ξ F_Z} ≤ 1` on the buffers) are not needed; the retained pieces use `hUoff`
(positive supports in the insertion balls), as in the original. -/
theorem o14c7_hybridLedgerData_windowsV {S : Type*} [MeasurableSpace S] {d : ℕ}
    (Dm Em : S → LSCMetric (Space d)) (s : S) (hval : Continuous (Em s).toExtMetric.val)
    (K : Set (Space d)) {α : Type*} [DecidableEq α] (labels : Finset α)
    (fam : Finset (Finset α)) (hfamL : ∀ Z ∈ fam, Z ⊆ labels)
    {q δ Cl c₁ Arest S' ξ : ℝ} (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁) (hbudget : 0 ≤ 2 * Arest * q * S')
    (hξ : 0 ≤ ξ)
    (hcomp : ∀ x y, (Em s).toExtMetric (x, y) ≤ ENNReal.ofReal Cl * (Dm s).toExtMetric (x, y))
    (P : ℝ → Space d) (hPc : Continuous P) {L : ℝ}
    (hunit : HasUnitSpeedOn ((Dm s).toExtMetric.pt ∘ P) (Icc 0 L)) (hPK : MapsTo P (Icc 0 L) K)
    -- the active labels and their shortcuts
    (activeOf : Finset α → Finset α) (hactZ : ∀ Z ∈ fam, activeOf Z ⊆ Z)
    (sa sb : α → ℝ) (U : α → Set (Space d))
    (hsab : ∀ j ∈ fam.biUnion activeOf, sa j ≤ sb j)
    (hmaps : ∀ j ∈ fam.biUnion activeOf, MapsTo P (Icc (sa j) (sb j)) (U j))
    (hstrict : ∀ j ∈ fam.biUnion activeOf, (Em s).toExtMetric.weightedDistOn (fun _ => 1) (U j)
      (P (sa j), P (sb j)) < ENNReal.ofReal (c₁ * (sb j - sa j)))
    (hsdisj : ∀ j ∈ fam.biUnion activeOf, ∀ j' ∈ fam.biUnion activeOf, j ≠ j' →
      Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j')))
    (hssub : ∀ j ∈ fam.biUnion activeOf, 0 ≤ sa j ∧ sb j ≤ L)
    (hUK : ∀ j ∈ fam.biUnion activeOf, U j ⊆ K)
    -- the cubical geometry
    (z : α → Space d) (rad : α → ℝ) (wm : ℝ)
    (hcolor : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j))
    (hUsub : ∀ j ∈ labels, U j ⊆ s18CBall (z j) (wm * rad j))
    (f : α → Space d → ℝ)
    -- the visit regions: closed, inside the insertion regions, containing the positive supports
    (Bv : α → Set (Space d)) (hBv : ∀ i ∈ labels, Bv i ⊆ s18CBall (z i) (wm * rad i))
    (hposBv : ∀ i ∈ labels, ∀ w, 0 < f i w → w ∈ Bv i)
    (Fof : Finset α → Space d → ℝ) (hFof : ∀ Z ∈ fam, ∀ x, Fof Z x = ∑ i ∈ Z, f i x)
    -- restoration windows: all visits of the visit regions, disjoint within `Z`
    (ra rb : Finset α → α → ℝ) (hrab : ∀ Z ∈ fam, ∀ i ∈ Z, ra Z i < rb Z i)
    (hsubZ : ∀ Z ∈ fam, ∀ i ∈ Z, 0 ≤ ra Z i ∧ rb Z i ≤ L)
    (hdisjZZ : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' →
      Disjoint (Icc (ra Z i) (rb Z i)) (Icc (ra Z i') (rb Z i')))
    (hra : ∀ Z ∈ fam, ∀ i ∈ Z, P (ra Z i) ∈ Bv i)
    (hrb : ∀ Z ∈ fam, ∀ i ∈ Z, P (rb Z i) ∈ Bv i)
    (hout : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ τ ∈ Icc 0 L, P τ ∈ Bv i → τ ∈ Icc (ra Z i) (rb Z i))
    -- S17's data: working regions, the window's weight bound, buffers, obligation
    (wS : α → Space d → ℝ) (B W Bt U' : α → Set (Space d)) (A b' c1' W₀ : α → ℝ)
    (hposW : ∀ i ∈ labels, ∀ w, 0 < f i w → w ∈ W i)
    (hendW : ∀ Z ∈ fam, ∀ i ∈ Z, P (ra Z i) ∉ W i ∧ P (rb Z i) ∉ W i)
    (hW₀ : ∀ i ∈ labels, 0 ≤ W₀ i)
    (hwS : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ τ ∈ Icc (ra Z i) (rb Z i), wS i (P τ) ≤ W₀ i)
    (hAw : ∀ Z ∈ fam, ∀ i ∈ Z, W₀ i * (rb Z i - ra Z i) ≤ A i)
    (Oth : Finset α → α → Set (Space d))
    (hOth : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ fam.biUnion activeOf \ Z, U j ⊆ Oth Z i)
    (buffers : α → ℕ → Set (Space d)) (hbufK : ∀ i ∈ labels, ∀ k, buffers i k ⊆ K)
    -- §L1: the restoration metric of output `Z` costs at least the target weight `e^{ξ F_Z}` in each
    -- buffer (equality for `Er Z s = (Em s)^{e^{ξ F_Z}}`); replaces `hbufB`/`hbuff` of the original
    (Er : Finset α → S → ExtMetric (Space d))
    (hEr : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ k x y, x ∈ buffers i k → y ∈ buffers i k →
      (Em s).toExtMetric.weightedDistOn (fun x => Real.exp (ξ * Fof Z x)) (buffers i k) (x, y) ≤
        S17.restorationEndpointCost (Er Z s) (buffers i k) x y)
    (rI : α → ℝ≥0∞)
    (hobl : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ (n : ℕ) (c : S17.FiniteHybridCode (Space d) n),
      (s, c) ∈ S17.localHybridDomain Dm Em (wS i) (B i) (W i) (Bt i) (A i) (fun _ => Oth Z i) →
      (s, c) ∈ o6c7rHybridObligationB Dm Em (Er Z) (wS i) (U' i) (b' i) (c1' i) (f i) (buffers i) (rI i)
        (ENNReal.ofReal (2 * Arest * q * S')))
    -- the near-maximal lower bound at the target weight
    (hlower : ∀ Z ∈ fam, ENNReal.ofReal (Cl * L - δ * S') ≤
      (Em s).toExtMetric.weightedDistOn (fun x => Real.exp (ξ * Fof Z x)) K (P 0, P L)) :
    S18HybridLedgerData (Em s).toExtMetric K fam q δ Cl c₁ Arest P L S' activeOf sa sb U := by
  have hposB : ∀ i ∈ labels, ∀ w, 0 < f i w → w ∈ s18CBall (z i) (wm * rad i) :=
    fun i hi w hw => hBv i hi (hposBv i hi w hw)
  set Act := fam.biUnion activeOf with hAct
  set w : Finset α → Space d → ℝ := fun Z x => Real.exp (ξ * Fof Z x) with hwdef
  have hActL : ∀ j ∈ Act, j ∈ labels := by
    intro j hj
    obtain ⟨Z, hZ, hjZ⟩ := Finset.mem_biUnion.mp hj
    exact hfamL Z hZ (hactZ Z hZ hjZ)
  -- the weight is `≤ 1` where every label of `Z` has `f_i ≤ 0`
  have hw1 : ∀ Z ∈ fam, ∀ x, (∀ i ∈ Z, f i x ≤ 0) → w Z x ≤ 1 := by
    intro Z hZ x hx
    simp only [hwdef]
    rw [hFof Z hZ x]
    exact s18_expSum_le_one Z f hξ x hx
  -- insertion regions of distinct labels are disjoint
  have hballs : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j →
      Disjoint (s18CBall (z i) (wm * rad i)) (s18CBall (z j) (wm * rad j)) := by
    intro i hi j hj hij
    refine s18CBall_disjoint ?_
    have := hcolor i hi j hj hij
    linarith
  -- a point of another label's insertion region has `f_i ≤ 0`
  have hfoff : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → ∀ x ∈ s18CBall (z j) (wm * rad j),
      f i x ≤ 0 := by
    intro i hi j hj hij x hx
    by_contra hpos
    exact Set.disjoint_left.mp (hballs i hi j hj hij) (hposB i hi x (lt_of_not_ge hpos)) hx
  -- activity regions of labels outside `Z` carry no positive part of `Z`'s profiles
  have hUoff : ∀ Z ∈ fam, ∀ j ∈ Act \ Z, ∀ x ∈ U j, ∀ i ∈ Z, f i x ≤ 0 := by
    intro Z hZ j hj x hx i hi
    obtain ⟨hjA, hjZ⟩ := Finset.mem_sdiff.mp hj
    have hij : i ≠ j := fun h => hjZ (h ▸ hi)
    exact hfoff i (hfamL Z hZ hi) j (hActL j hjA) hij x (hUsub j (hActL j hjA) hx)
  -- a path time where `f_i > 0` lies in the window of `i`
  have hinwin : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ τ ∈ Icc 0 L, 0 < f i (P τ) → τ ∈ Icc (ra Z i) (rb Z i) :=
    fun Z hZ i hi τ hτ hpos => hout Z hZ i hi τ hτ (hposBv i (hfamL Z hZ hi) _ hpos)
  -- the window codes
  have hOc : ∀ Z : Finset α, ∀ i : α, Continuous fun σ : unitInterval =>
      P (ra Z i + (σ : ℝ) * (rb Z i - ra Z i)) := fun Z i => by fun_prop
  let O : Finset α → α → C(unitInterval, Space d) := fun Z i => ⟨_, hOc Z i⟩
  have hOcode : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ σ : unitInterval,
      O Z i σ = P (ra Z i + (σ : ℝ) * (rb Z i - ra Z i)) := fun _ _ _ _ _ => rfl
  have hφ : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ σ ∈ Icc (0 : ℝ) 1,
      ra Z i + σ * (rb Z i - ra Z i) ∈ Icc (ra Z i) (rb Z i) := by
    intro Z hZ i hi σ hσ
    have h1 := (hrab Z hZ i hi).le
    constructor <;> nlinarith [hσ.1, hσ.2]
  have hwinL : ∀ Z ∈ fam, ∀ i ∈ Z, Icc (ra Z i) (rb Z i) ⊆ Icc 0 L := fun Z hZ i hi =>
    Icc_subset_Icc (hsubZ Z hZ i hi).1 (hsubZ Z hZ i hi).2
  have hExt : ∀ Z ∈ fam, ∀ i ∈ Z, EqOn (IccExtend zero_le_one (O Z i))
      (P ∘ fun σ => ra Z i + σ * (rb Z i - ra Z i)) (Icc 0 1) := by
    intro Z _ i _ σ hσ
    simp only [Function.comp_apply]
    rw [IccExtend_of_mem zero_le_one _ hσ]
    rfl
  have hPE : ContinuousOn ((Em s).toExtMetric.pt ∘ P) (Icc 0 L) :=
    s18_continuousOn_pt_of_comparison _ _ hcomp P _ (s18_continuousOn_of_unitSpeed hunit)
  have hOE : ∀ Z ∈ fam, ∀ i ∈ Z,
      ContinuousOn ((Em s).toExtMetric.pt ∘ IccExtend zero_le_one (O Z i)) (Icc 0 1) := by
    intro Z hZ i hi
    have hmaps' : MapsTo (fun σ : ℝ => ra Z i + σ * (rb Z i - ra Z i)) (Icc 0 1) (Icc 0 L) :=
      fun σ hσ => hwinL Z hZ i hi (hφ Z hZ i hi σ hσ)
    have h := hPE.comp (by fun_prop : Continuous fun σ : ℝ => ra Z i + σ * (rb Z i - ra Z i)).continuousOn
      hmaps'
    refine h.congr fun σ hσ => ?_
    simp only [Function.comp_apply]
    rw [hExt Z hZ i hi hσ]
    rfl
  have hOK : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ u, O Z i u ∈ K := by
    intro Z hZ i hi u
    rw [hOcode Z hZ i hi u]
    exact hPK (hwinL Z hZ i hi (hφ Z hZ i hi u ⟨u.2.1, u.2.2⟩))
  -- `w ≤ 1` on the window codes where `f_i ≤ 0`
  have hOw : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ u, f i (O Z i u) ≤ 0 → w Z (O Z i u) ≤ 1 := by
    intro Z hZ i hi u hfi
    refine hw1 Z hZ _ fun i' hi' => ?_
    by_cases hii' : i' = i
    · exact hii' ▸ hfi
    · by_contra hpos
      rw [hOcode Z hZ i hi u] at hpos
      have hτ := hφ Z hZ i hi u ⟨u.2.1, u.2.2⟩
      have h' := hinwin Z hZ i' hi' _ (hwinL Z hZ i hi hτ) (lt_of_not_ge hpos)
      exact Set.disjoint_left.mp (hdisjZZ Z hZ i hi i' hi' (Ne.symm hii')) hτ h'
  have hUw : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ Act \ Z, ∀ x ∈ U j, f i x ≤ 0 → w Z x ≤ 1 :=
    fun Z hZ _ _ j hj x hx _ => hw1 Z hZ x (hUoff Z hZ j hj x hx)
  -- endpoint costs (§L1): the target weight IS the restoration metric's weight, no sign needed
  have hcostT : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ k x y, x ∈ buffers i k → y ∈ buffers i k →
      (Em s).toExtMetric.weightedDistOn (w Z) K (x, y) ≤
        S17.restorationEndpointCost (Er Z s) (buffers i k) x y := by
    intro Z hZ i hi k x y hx hy
    exact ((Em s).toExtMetric.weightedDistOn_anti _ (hbufK i (hfamL Z hZ hi) k) _).trans
      (hEr Z hZ i hi k x y hx hy)
  -- admissibility of the window codes
  have hadm : ∀ Z ∈ fam, ∀ i ∈ Z,
      (s, O Z i) ∈ S17.localAdmissibleCodes Dm Em (wS i) (B i) (W i) (A i) := by
    intro Z hZ i hi
    exact s18_admissible_visitCode Dm Em (wS i) (B i) (W i) (A i) s P hunit hcomp
      (hsubZ Z hZ i hi).1 (hrab Z hZ i hi).le (hsubZ Z hZ i hi).2 (O Z i) (hOcode Z hZ i hi)
      (hW₀ i (hfamL Z hZ hi)) (hwS Z hZ i hi) (hAw Z hZ i hi) (hendW Z hZ i hi).1
      (hendW Z hZ i hi).2
  -- nesting: every active shortcut outside `Z` misses `Z`'s insertion regions
  have hnest := hnest_of_regions P fam activeOf sa sb U hsab hssub hmaps
    Bv ra rb hra hrb hout (fun Z hZ i hi j hj => by
      right
      obtain ⟨hjA, hjZ⟩ := Finset.mem_sdiff.mp hj
      have hij : i ≠ j := fun h => hjZ (h ▸ hi)
      exact (((hballs i (hfamL Z hZ hi) j (hActL j hjA) hij).mono_right
        (hUsub j (hActL j hjA))).symm).mono_right (hBv i (hfamL Z hZ hi)))
  -- the weight off the windows
  have hweight : ∀ Z ∈ fam, ∀ x y, 0 ≤ x → x < y → y ≤ L →
      (∀ j ∈ s18Retained Act Z sa sb (ra Z) (rb Z), Disjoint (Ioo x y) (Ioo (sa j) (sb j))) →
      (∀ i ∈ Z, Disjoint (Ioo x y) (Ioo (ra Z i) (rb Z i))) → ∀ τ ∈ Icc x y, w Z (P τ) ≤ 1 := by
    intro Z hZ
    refine hweight_of_offWindows (w Z) P Z _ sa sb (ra Z) (rb Z) fun τ hτ hoff => ?_
    refine hw1 Z hZ _ fun i hi => ?_
    by_contra hpos
    have hpos' := lt_of_not_ge hpos
    have hwin := hinwin Z hZ i hi τ hτ hpos'
    have hpW := hposW i (hfamL Z hZ hi) _ hpos'
    rcases eq_or_lt_of_le hwin.1 with h1 | h1
    · exact (hendW Z hZ i hi).1 (h1 ▸ hpW)
    rcases eq_or_lt_of_le hwin.2 with h2 | h2
    · exact (hendW Z hZ i hi).2 (h2 ▸ hpW)
    exact hoff i hi ⟨h1, h2⟩
  have hwU : ∀ Z ∈ fam, ∀ j ∈ s18Retained Act Z sa sb (ra Z) (rb Z), ∀ x ∈ U j, w Z x ≤ 1 :=
    fun Z hZ j hj x hx => hw1 Z hZ x (hUoff Z hZ j (Finset.mem_filter.mp hj).1 x hx)
  exact o14c7_hybridLedgerData_of_obligations Dm Em Er s hval K fam hCl hc₁ hbudget hcomp P hunit activeOf
    sa sb U hsab hmaps hstrict hsdisj hUK ra rb hrab hsubZ hdisjZZ hnest O hOcode hOE hOK f w hOw
    hUw wS B W Bt U' A b' c1' Oth hOth buffers hcostT hadm rI hobl hweight hwU hlower

end PositiveQMetric

#print axioms PositiveQMetric.o14c7_mem_of_restorationSafe
#print axioms PositiveQMetric.o14c7_codeRestoration_le_len
#print axioms PositiveQMetric.o14c7_hybridRestoration_bound
#print axioms PositiveQMetric.o14c7_hhybrid_of_hybridCode
#print axioms PositiveQMetric.o14c7_hhybrid_of_glued
#print axioms PositiveQMetric.o14c7_hhybrid_of_hybridObligation
#print axioms PositiveQMetric.o14c7_hhybrid_of_swallowed
#print axioms PositiveQMetric.o14c7_hybridLedgerData_of_obligations
#print axioms PositiveQMetric.o14c7_hybridLedgerData_windowsV
