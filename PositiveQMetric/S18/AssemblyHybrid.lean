import PositiveQMetric.S18.AssemblyAdmissible
import PositiveQMetric.S17.Hybrid

/-!
# Hybrid restoration costs (SV-18.21's swallowed shortcuts) from S17's hybrid obligation

S17's hybrid obligation (`localHybridObligation`) gives a strict restoration of the **assembled**
hybrid code (`hybridAssembled c`: the original path with the inserted curves in other working
regions). This file converts it to a target-cost bound.

* `codeRestoration_le_len`: for any `E`-continuous code in `K` with a strict restoration whose
  deleted intervals cover the positive visits (weight `≤ 1` off them) and whose endpoint costs
  dominate the target cost, the target cost between the code's endpoints is at most the code's
  `E`-length plus the restoration budget.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- **Restoration of any code**: target cost `≤ E`-length of the code `+ r`. -/
theorem codeRestoration_le_len {X : Type*} [MetricSpace X] (E : ExtMetric X) (K : Set X)
    (wT f : X → ℝ) (c : C(unitInterval, X))
    (hEc : E.IsCurve (IccExtend zero_le_one c) 0 1) (hcK : ∀ σ, c σ ∈ K)
    (hwT : ∀ σ : unitInterval, f (c σ) ≤ 0 → wT (c σ) ≤ 1)
    (buffers : ℕ → Set X) (r : ℝ≥0∞)
    (hcostT : ∀ k x y, x ∈ K → y ∈ K →
      E.weightedDistOn wT K (x, y) ≤ S17.restorationEndpointCost E (buffers k) x y)
    (hrest : S17.StrictRestoration E f buffers r c) :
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
    (fun k => S17.restorationEndpointCost E (buffers (lab k)) (P (s k)) (P (t k)))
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
    (fun k _ => by
      obtain ⟨h1, h2, h3⟩ := htimes k
      exact hcostT _ _ _ (hPK ⟨h1.le, (h2.trans h3).le⟩) (hPK ⟨(h1.trans h2).le, h3.le⟩))
    zero_le_one
  have hP0 : P 0 = c 0 := hPc 0 (left_mem_Icc.mpr zero_le_one)
  have hP1 : P 1 = c 1 := hPc 1 (right_mem_Icc.mpr zero_le_one)
  rw [← hP0, ← hP1]
  calc E.weightedDistOn wT K (P 0, P 1)
      ≤ 1 * E.len P 0 1 + ∑ k, S17.restorationEndpointCost E (buffers (lab k)) (P (s k))
          (P (t k)) := hmain
    _ ≤ E.len P 0 1 + r := by
        rw [one_mul]
        exact add_le_add le_rfl hRT.2.2.2.le

section Slots

open S17

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- The `E`-length of the assembled path on original slot `i` is the `E`-length of the original
path on `[start i, stop i]`. -/
theorem hybrid_len_origSlot {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    (E : ExtMetric X) (i : Fin (n + 1)) {a b : ℝ} (ha : a = 2 * (i : ℝ) / (2 * n + 1))
    (hb : b = (2 * (i : ℝ) + 1) / (2 * n + 1)) :
    E.len (IccExtend zero_le_one (hybridAssembled c)) a b =
      E.len (IccExtend zero_le_one (hybridOriginal c)) (hybridStart c i) (hybridStop c i) := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have hab : a ≤ b := by rw [ha, hb]; exact div_le_div_of_nonneg_right (by linarith) hN.le
  have heq : EqOn (E.pt ∘ IccExtend zero_le_one (hybridAssembled c))
      ((E.pt ∘ IccExtend zero_le_one (hybridOriginal c)) ∘ hybridSlotMap c i) (Icc a b) := by
    intro τ hτ
    simp only [Function.comp_apply]
    rw [hybrid_original_slot hc i (ha ▸ hτ.1) (hb ▸ hτ.2)]
    rfl
  unfold ExtMetric.len
  rw [curveLength_congr heq, curveLength_comp_of_continuousOn_monotoneOn _ hab
    (hybridSlotMap_continuous c i).continuousOn ((hybridSlotMap_monotone hc i).monotoneOn _)]
  have h1 : hybridSlotMap c i a = hybridStart c i := by
    unfold hybridSlotMap; rw [ha]; field_simp; ring
  have h2 : hybridSlotMap c i b = hybridStop c i := by
    unfold hybridSlotMap; rw [hb]; field_simp; ring
  rw [h1, h2]

/-- The `E`-length of the assembled path on inserted slot `i` is the `E`-length of the inserted
curve. -/
theorem hybrid_len_insSlot {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    (E : ExtMetric X) (i : Fin n) {a b : ℝ} (ha : a = (2 * (i : ℝ) + 1) / (2 * n + 1))
    (hb : b = (2 * (i : ℝ) + 2) / (2 * n + 1)) :
    E.len (IccExtend zero_le_one (hybridAssembled c)) a b =
      E.len (IccExtend zero_le_one (hybridInserted c i)) 0 1 := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have hab : a ≤ b := by rw [ha, hb]; exact div_le_div_of_nonneg_right (by linarith) hN.le
  set φ : ℝ → ℝ := fun τ => (2 * n + 1) * τ - (2 * (i : ℝ) + 1) with hφ
  have heq : EqOn (E.pt ∘ IccExtend zero_le_one (hybridAssembled c))
      ((E.pt ∘ IccExtend zero_le_one (hybridInserted c i)) ∘ φ) (Icc a b) := by
    intro τ hτ
    have h1 := hτ.1; have h2 := hτ.2
    rw [ha] at h1; rw [hb] at h2
    have hu0 : 0 ≤ φ τ := by
      simp only [hφ]; rw [div_le_iff₀ hN] at h1; linarith
    have hu1 : φ τ ≤ 1 := by
      simp only [hφ]; rw [le_div_iff₀ hN] at h2; linarith
    have hτ' : (2 * (i : ℝ) + 1 + φ τ) / (2 * n + 1) = τ := by
      simp only [hφ]; field_simp; ring
    have := hc.2.2.2.2.2.2 i ⟨φ τ, hu0, hu1⟩
    simp only [hτ'] at this
    simp only [Function.comp_apply]
    rw [this, IccExtend_of_mem zero_le_one _ ⟨hu0, hu1⟩]
  have hmono : MonotoneOn φ (Icc a b) := by
    intro x _ y _ hxy; simp only [hφ]; nlinarith
  unfold ExtMetric.len
  rw [curveLength_congr heq, curveLength_comp_of_continuousOn_monotoneOn _ hab
    (by fun_prop) hmono]
  have h1 : φ a = 0 := by simp only [hφ]; rw [ha]; field_simp; ring
  have h2 : φ b = 1 := by simp only [hφ]; rw [hb]; field_simp; ring
  rw [h1, h2]

open Classical in
/-- The original-slot lengths, indexed by `ℕ`. -/
def hybridLo (E : ExtMetric X) (c : FiniteHybridCode X n) (j : ℕ) : ℝ≥0∞ :=
  if h : j < n + 1 then
    E.len (IccExtend zero_le_one (hybridOriginal c)) (hybridStart c ⟨j, h⟩) (hybridStop c ⟨j, h⟩)
  else 0

open Classical in
/-- The inserted-slot lengths, indexed by `ℕ`. -/
def hybridLi (E : ExtMetric X) (c : FiniteHybridCode X n) (j : ℕ) : ℝ≥0∞ :=
  if h : j < n then E.len (IccExtend zero_le_one (hybridInserted c ⟨j, h⟩)) 0 1 else 0

/-- **Slot decomposition** of the assembled path's `E`-length up to the end of original slot
`m`. -/
theorem hybrid_len_partial {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    (E : ExtMetric X) : ∀ m, m ≤ n →
    E.len (IccExtend zero_le_one (hybridAssembled c)) 0 ((2 * (m : ℝ) + 1) / (2 * n + 1)) =
      ∑ j ∈ Finset.range (m + 1), hybridLo E c j + ∑ j ∈ Finset.range m, hybridLi E c j := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  intro m
  induction m with
  | zero =>
    intro _
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, add_zero]
    have h0 : (0 : ℕ) < n + 1 := Nat.succ_pos n
    rw [hybrid_len_origSlot hc E ⟨0, h0⟩ (by simp) (by simp)]
    simp [hybridLo, h0]
  | succ m ih =>
    intro hm
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    have hmn : m < n := hm
    have hm1 : m + 1 < n + 1 := Nat.succ_lt_succ hmn
    have hx1 : (0 : ℝ) ≤ (2 * (m : ℝ) + 1) / (2 * n + 1) := by positivity
    have hx2 : (2 * (m : ℝ) + 1) / (2 * n + 1) ≤ (2 * (m : ℝ) + 2) / (2 * n + 1) :=
      div_le_div_of_nonneg_right (by linarith) hN.le
    have hx3 : (2 * (m : ℝ) + 2) / (2 * n + 1) ≤ (2 * ((m + 1 : ℕ) : ℝ) + 1) / (2 * n + 1) :=
      div_le_div_of_nonneg_right (by push_cast; linarith) hN.le
    rw [← E.len_add _ (hx1) (hx2.trans hx3), ← E.len_add _ hx2 hx3, ih hm']
    rw [hybrid_len_insSlot hc E ⟨m, hmn⟩ (by simp) (by simp),
      hybrid_len_origSlot hc E ⟨m + 1, hm1⟩ (by push_cast; ring) (by push_cast; ring)]
    rw [Finset.sum_range_succ (fun j => hybridLo E c j) (m + 1),
      Finset.sum_range_succ (fun j => hybridLi E c j) m]
    simp only [hybridLo, hybridLi, hmn, hm1, dite_true]
    ring

/-- The total `E`-length of the assembled path, slot by slot. -/
theorem hybrid_len_total {c : FiniteHybridCode X n} (hc : HybridIncidences c)
    (E : ExtMetric X) :
    E.len (IccExtend zero_le_one (hybridAssembled c)) 0 1 =
      ∑ j ∈ Finset.range (n + 1), hybridLo E c j + ∑ j ∈ Finset.range n, hybridLi E c j := by
  have hN : (2 * (n : ℝ) + 1) / (2 * n + 1) = 1 := div_self (by positivity)
  rw [← hybrid_len_partial hc E n le_rfl, hN]

/-- **Telescoping**: retained original time plus removed (gap) time is the whole interval. -/
theorem hybrid_retained_add_gaps {c : FiniteHybridCode X n} (hc : HybridIncidences c) :
    ∑ i : Fin (n + 1), (hybridStop c i - hybridStart c i) =
      1 - ∑ i : Fin n, (hybridStart c i.succ - hybridStop c i.castSucc) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Fin.sum_univ_castSucc (fun i => hybridStop c i),
    Fin.sum_univ_succ (fun i => hybridStart c i), hc.2.1, hc.2.2.1]
  ring

/-- **The assembled path's `E`-length**: original slots at rate `Cl ℓ`, inserted curves at rate
`c₁ ℓ` of the removed time. -/
theorem hybrid_len_le {c : FiniteHybridCode X n} (hc : HybridIncidences c) (E : ExtMetric X)
    {Cl c₁ ℓ : ℝ} (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁) (hℓ : 0 ≤ ℓ)
    (horig : ∀ i : Fin (n + 1), E.len (IccExtend zero_le_one (hybridOriginal c))
      (hybridStart c i) (hybridStop c i) ≤
        ENNReal.ofReal (Cl * ℓ * (hybridStop c i - hybridStart c i)))
    (hins : ∀ i : Fin n, E.len (IccExtend zero_le_one (hybridInserted c i)) 0 1 ≤
      ENNReal.ofReal (c₁ * ℓ * (hybridStart c i.succ - hybridStop c i.castSucc))) :
    E.len (IccExtend zero_le_one (hybridAssembled c)) 0 1 ≤
      ENNReal.ofReal (Cl * ℓ * (1 - ∑ i : Fin n, (hybridStart c i.succ - hybridStop c i.castSucc)) +
        c₁ * ℓ * ∑ i : Fin n, (hybridStart c i.succ - hybridStop c i.castSucc)) := by
  classical
  set G := ∑ i : Fin n, (hybridStart c i.succ - hybridStop c i.castSucc) with hG
  have hret : ∀ i : Fin (n + 1), 0 ≤ hybridStop c i - hybridStart c i :=
    fun i => sub_nonneg.mpr (hc.1 i).2.1
  have hgap : ∀ i : Fin n, 0 ≤ hybridStart c i.succ - hybridStop c i.castSucc :=
    fun i => sub_nonneg.mpr (hc.2.2.2.1 i)
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun i _ => hgap i
  have h1G : 0 ≤ 1 - G := by
    rw [← hybrid_retained_add_gaps hc]; exact Finset.sum_nonneg fun i _ => hret i
  -- original slots
  have hO : ∑ j ∈ Finset.range (n + 1), hybridLo E c j ≤ ENNReal.ofReal (Cl * ℓ * (1 - G)) := by
    rw [← Fin.sum_univ_eq_sum_range (hybridLo E c) (n + 1)]
    calc ∑ i : Fin (n + 1), hybridLo E c i
        ≤ ∑ i : Fin (n + 1), ENNReal.ofReal (Cl * ℓ * (hybridStop c i - hybridStart c i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [hybridLo, i.2, dite_true, Fin.eta]
          exact horig i
      _ = ENNReal.ofReal (∑ i : Fin (n + 1), Cl * ℓ * (hybridStop c i - hybridStart c i)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ =>
            mul_nonneg (mul_nonneg hCl hℓ) (hret i)).symm
      _ = ENNReal.ofReal (Cl * ℓ * (1 - G)) := by
          rw [← Finset.mul_sum, hybrid_retained_add_gaps hc]
  -- inserted slots
  have hI : ∑ j ∈ Finset.range n, hybridLi E c j ≤ ENNReal.ofReal (c₁ * ℓ * G) := by
    rw [← Fin.sum_univ_eq_sum_range (hybridLi E c) n]
    calc ∑ i : Fin n, hybridLi E c i
        ≤ ∑ i : Fin n, ENNReal.ofReal (c₁ * ℓ * (hybridStart c i.succ - hybridStop c i.castSucc)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [hybridLi, i.2, dite_true, Fin.eta]
          exact hins i
      _ = ENNReal.ofReal (∑ i : Fin n, c₁ * ℓ * (hybridStart c i.succ - hybridStop c i.castSucc)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ =>
            mul_nonneg (mul_nonneg hc₁ hℓ) (hgap i)).symm
      _ = ENNReal.ofReal (c₁ * ℓ * G) := by rw [← Finset.mul_sum]
  rw [hybrid_len_total hc E, ENNReal.ofReal_add (mul_nonneg (mul_nonneg hCl hℓ) h1G)
    (mul_nonneg (mul_nonneg hc₁ hℓ) hG0)]
  exact add_le_add hO hI

/-- **The hybrid restoration cost of one label** (SV-18.21, the `hhybrid` bound of the ledger
scene): S17's strict restoration of the assembled hybrid code, whose original is the label's
window `[ra, rb]` of a unit-speed `D`-path and whose inserted curves cost at most `c₁ ×` the
removed (swallowed) time, gives target cost
`≤ Cl·((rb − ra) − Σ_sw) + c₁·Σ_sw + r`, `Σ_sw = (rb − ra)·Σ gaps`. -/
theorem hybridRestoration_bound (D E : ExtMetric X) (K : Set X) (wT f : X → ℝ) (P : ℝ → X)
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
    (hcostT : ∀ k x y, x ∈ K → y ∈ K →
      E.weightedDistOn wT K (x, y) ≤ S17.restorationEndpointCost E (buffers k) x y)
    (hrest : S17.StrictRestoration E f buffers r (hybridAssembled c)) :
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
  have hres := codeRestoration_le_len E K wT f (hybridAssembled c) hEc hAK hwT buffers r hcostT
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

/-- **The ledger's `hhybrid` field from S17's hybrid restoration**: when the swallowed shortcut
intervals' total length is the hybrid code's removed time (`Σ_{j∈Sw}(sb_j − sa_j) = (rb − ra)·Σ gaps`,
the code's gaps being the swallowed shortcuts) and the restoration budget is `2 A_rest q S`. -/
theorem hhybrid_of_hybridCode {α : Type*} (D E : ExtMetric X) (K : Set X) (wT f : X → ℝ)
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
    (hcostT : ∀ k x y, x ∈ K → y ∈ K →
      E.weightedDistOn wT K (x, y) ≤ S17.restorationEndpointCost E (buffers k) x y)
    (hrest : S17.StrictRestoration E f buffers (ENNReal.ofReal (2 * Arest * q * S))
      (hybridAssembled c))
    (Sw : Finset α) (sa sb : α → ℝ)
    (hsw : ∑ j ∈ Sw, (sb j - sa j) =
      (rb - ra) * ∑ i : Fin n, (hybridStart c i.succ - hybridStop c i.castSucc)) :
    E.weightedDistOn wT K (P ra, P rb) ≤
      ENNReal.ofReal (Cl * ((rb - ra) - ∑ j ∈ Sw, (sb j - sa j)) +
        c₁ * ∑ j ∈ Sw, (sb j - sa j) + 2 * Arest * q * S) := by
  have h := hybridRestoration_bound D E K wT f P hCl hc₁ hcomp hunit hra hrab hrb c hc horigCode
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

end Slots

end PositiveQMetric

#print axioms PositiveQMetric.codeRestoration_le_len
#print axioms PositiveQMetric.hybrid_len_origSlot
#print axioms PositiveQMetric.hybrid_len_insSlot
#print axioms PositiveQMetric.hybrid_len_partial
#print axioms PositiveQMetric.hybrid_len_total
#print axioms PositiveQMetric.hybrid_retained_add_gaps
#print axioms PositiveQMetric.hybrid_len_le
#print axioms PositiveQMetric.hybridRestoration_bound
#print axioms PositiveQMetric.hhybrid_of_hybridCode
