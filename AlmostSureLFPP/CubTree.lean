import AlmostSureLFPP.MnhMesh

/-!
# Step CUb, part 1: multi-level bad sets on a grid

`e` is the mesh, `rs e s = 2^s e` the radius of the level `s`. For every truncation level `t` there are bad events `V t z` and contact events `A t z s`; `X t q z` is the event "the cell `z` has rank at least `q`": it is bad, and in each window `W 0, …, W (q-1)` fewer than half of the levels `s` have contact and
a shell `Sh e z s` without cells of the rank before. `Sys` collects what is used: on `G t y s` the truncation at `t` is controlled near `(y,s)` by that at `s` (`grow`), what is truncated at `s` is local near `(y,s)` (`loc`), few levels fail (`count`), and two probabilities.
`prob_X`: the probability of rank `q+1` is `≤ C 2^{-A₀ w_q}`, `w_q` the length of the window. No independence of cells is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (gridPts)
open PositiveQMetric (Space)
open scoped ENNReal

namespace AlmostSureLFPP.Cub

variable {d : ℕ} {Ω : Type*}

def rs (e : ℝ) (s : ℕ) : ℝ := 2 ^ s * e

theorem rs_pos {e : ℝ} (he : 0 < e) (s : ℕ) : 0 < rs e s := by unfold rs; positivity

theorem rs_mono {e : ℝ} (he : 0 < e) {s t : ℕ} (h : s ≤ t) : rs e s ≤ rs e t := by unfold rs; gcongr; norm_num

theorem rs_add {e : ℝ} (s k : ℕ) : rs e (s + k) = 2 ^ k * rs e s := by unfold rs; rw [pow_add]; ring

theorem rs_gap {e : ℝ} (he : 0 < e) {s t : ℕ} (h : s + 10 ≤ t) : 1024 * rs e s ≤ rs e t := by
  refine le_trans (le_of_eq ?_) (rs_mono he h); rw [rs_add]; norm_num

/-- the grid points in the shell `{a r ≤ |z-y| ≤ b r}`, `r = 2^s e` -/
def Zone (e a b : ℝ) (y : Space d) (s : ℕ) : Set (Space d) := {z | z ∈ gridPts e ∧ z ∈ cbox y (b * rs e s) ∧ z ∉ obox y (a * rs e s)}

abbrev Sh (e : ℝ) (y : Space d) (s : ℕ) : Set (Space d) := Zone e (1 / 5) 8 y s
abbrev Zn (e : ℝ) (y : Space d) (s : ℕ) : Set (Space d) := Zone e (1 / 6) 9 y s

theorem zone_finset {e : ℝ} (he : 0 < e) (y : Space d) (s : ℕ) : ∃ F : Finset (Space d), (F : Set (Space d)) = Sh e y s ∧ (F.card : ℝ) ≤ (20 * 2 ^ s) ^ d := by
  classical
  have hr := rs_pos he s
  obtain ⟨F, hF, hc⟩ := Mnh.exists_finset he (ρ := 8 * rs e s) (by positivity) y
  refine ⟨F.filter fun z => z ∉ obox y (1 / 5 * rs e s), ?_, ?_⟩
  · ext z
    have h : z ∈ F ↔ z ∈ gridPts e ∩ cbox y (8 * rs e s) := by rw [← hF]; exact Finset.mem_coe.symm
    simp only [Finset.coe_filter, h, mem_inter_iff, mem_ofPred_eq, Zone, and_assoc]
  · refine (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (hc.trans (pow_le_pow_left₀ (by positivity) ?_ d))
    have h1 : 8 * rs e s / e = 8 * 2 ^ s := by unfold rs; field_simp
    have h2 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ one_le_two
    rw [h1]; linarith

/-- the event that `z` has rank `≥ q`, computed with the truncation `t` -/
def X (e : ℝ) (V : ℕ → Space d → Set Ω) (A : ℕ → Space d → ℕ → Set Ω) (W : ℕ → Finset ℕ) (t : ℕ) : ℕ → Space d → Set Ω
  | 0, z => V t z
  | q + 1, z => X e V A W t q z ∩ {ω | 2 * {s | s ∈ W q ∧ ω ∈ A t z s ∧ ∀ z' ∈ Sh e z s, ω ∉ X e V A W t q z'}.ncard < (W q).card}

variable {e : ℝ} {V : ℕ → Space d → Set Ω} {A : ℕ → Space d → ℕ → Set Ω} {W : ℕ → Finset ℕ}

theorem X_succ {t q : ℕ} {z : Space d} {ω : Ω} : ω ∈ X e V A W t (q + 1) z ↔ ω ∈ X e V A W t q z ∧ 2 * {s | s ∈ W q ∧ ω ∈ A t z s ∧ ∀ z' ∈ Sh e z s, ω ∉ X e V A W t q z'}.ncard < (W q).card := Iff.rfl

theorem finite_lev {W : Finset ℕ} {p : ℕ → Prop} : {s | s ∈ W ∧ p s}.Finite := W.finite_toSet.subset fun _ h => h.1

variable [MeasurableSpace Ω]

structure Sys (P : Measure Ω) (e : ℝ) (i₀ T : ℕ) (V : ℕ → Space d → Set Ω) (A G : ℕ → Space d → ℕ → Set Ω) (B : Space d → ℕ → Set Ω) (𝓛 : Space d → ℕ → MeasurableSpace Ω) (p₀ A₀ C π₀ : ℝ) : Prop where
  he : 0 < e
  growV : ∀ {s t : ℕ} {y : Space d} {ω : Ω}, i₀ ≤ s → s < t → t ≤ T → ω ∈ G t y s → ∀ z ∈ Zn e y s, ω ∈ V t z → ω ∈ V s z
  growA : ∀ {s t : ℕ} {y : Space d} {ω : Ω}, i₀ ≤ s → s < t → t ≤ T → ω ∈ G t y s → ∀ z ∈ Zn e y s, ∀ k, i₀ ≤ k → k + 10 ≤ s → ω ∈ A s z k → ω ∈ A t z k
  growB : ∀ {s t : ℕ} {y : Space d} {ω : Ω}, i₀ ≤ s → s < t → t ≤ T → ω ∈ G t y s → ω ∈ B y s → ω ∈ A t y s
  locB : ∀ y s, i₀ ≤ s → s < T → MeasurableSet[𝓛 y s] (B y s)
  locV : ∀ y s, i₀ ≤ s → s < T → ∀ z ∈ Zn e y s, MeasurableSet[𝓛 y s] (V s z)
  locA : ∀ y s, i₀ ≤ s → s < T → ∀ z ∈ Zn e y s, ∀ k, i₀ ≤ k → k + 10 ≤ s → MeasurableSet[𝓛 y s] (A s z k)
  count : ∀ (y : Space d) (t a w : ℕ) (J : Finset ℕ) (F : ℕ → Set Ω), i₀ ≤ a → a + w < t → t ≤ T → 1 ≤ w → (∀ s ∈ J, a ≤ s ∧ s ≤ a + w) → w ≤ 8 * J.card →
    (∀ s ∈ J, MeasurableSet[𝓛 y s] (F s) ∧ P (F s)ᶜ ≤ ENNReal.ofReal p₀) → P {ω | J.card < 4 * {s | s ∈ J ∧ ¬ (ω ∈ F s ∧ ω ∈ G t y s)}.ncard} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A₀ * w)))
  probB : ∀ y s, i₀ ≤ s → s < T → P (B y s)ᶜ ≤ ENNReal.ofReal (p₀ / 2)
  probV : ∀ t z, i₀ ≤ t → t ≤ T → P (V t z) ≤ ENNReal.ofReal π₀

/-- windows `W q ⊆ [bot q, top q]` with the numbers which the induction needs -/
structure Win (d i₀ : ℕ) (W : ℕ → Finset ℕ) (bot top : ℕ → ℕ) (p₀ A₀ C π₀ : ℝ) : Prop where
  mem : ∀ q, ∀ s ∈ W q, bot q ≤ s ∧ s ≤ top q
  first : i₀ ≤ bot 0
  lt : ∀ q, bot q + 1 ≤ top q
  gap : ∀ q, top q + 10 ≤ bot (q + 1)
  many : ∀ q, top q - bot q ≤ 8 * (W q).card
  nonneg : 0 ≤ C ∧ 0 ≤ π₀
  num₀ : (20 * 2 ^ top 0) ^ d * π₀ ≤ p₀ / 2
  num : ∀ q, (20 * 2 ^ top (q + 1)) ^ d * (C * (2 : ℝ) ^ (-(A₀ * (top q - bot q : ℕ)))) ≤ p₀ / 2

variable {P : Measure Ω} {i₀ T : ℕ} {G : ℕ → Space d → ℕ → Set Ω} {B : Space d → ℕ → Set Ω} {𝓛 : Space d → ℕ → MeasurableSpace Ω} {p₀ A₀ C π₀ : ℝ} {bot top : ℕ → ℕ}

section Win
omit [MeasurableSpace Ω]
variable (hW : Win d i₀ W bot top p₀ A₀ C π₀)
include hW

theorem Win.top_mono {q q' : ℕ} (h : q < q') : top q + 10 ≤ bot q' := by
  induction q', h using Nat.le_induction with
  | base => exact hW.gap q
  | succ n _ ih => have := hW.gap n; have := hW.lt n; omega

theorem Win.first_le (q : ℕ) : i₀ ≤ bot q := by
  rcases Nat.eq_zero_or_pos q with rfl | h
  · exact hW.first
  · have := hW.top_mono h; have := hW.lt 0; have := hW.first; omega

/-- how far the recursion of `X _ q` looks -/
def reach (e : ℝ) (top : ℕ → ℕ) (q : ℕ) : ℝ := ∑ i ∈ Finset.range q, 8 * rs e (top i)

omit hW in
theorem reach_succ (q : ℕ) : reach e top (q + 1) = reach e top q + 8 * rs e (top q) := Finset.sum_range_succ _ _

theorem Win.reach_le (he : 0 < e) (q s : ℕ) (h : ∀ q' < q, top q' + 10 ≤ s) : reach e top q ≤ rs e s / 64 := by
  induction q generalizing s with
  | zero => have := rs_pos he s; simp only [reach, Finset.range_zero, Finset.sum_empty]; positivity
  | succ q ih =>
    have h1 := ih (top q) fun q' hq' => by have := hW.top_mono hq'; have := hW.lt q; omega
    have h2 := rs_gap he (h q q.lt_succ_self)
    have h3 := rs_pos he (top q)
    rw [reach_succ]; linarith

end Win

omit [MeasurableSpace Ω] in
theorem zone_of_near (he : 0 < e) {y z z' : Space d} {s : ℕ} (hz : z ∈ Sh e y s) (h' : z' ∈ gridPts e) (h : z' ∈ cbox z (rs e s / 64)) : z' ∈ Zn e y s := by
  have hr := rs_pos he s
  refine ⟨h', fun i => ?_, fun hn => hz.2.2 fun i => ?_⟩
  · have h1 := abs_add_le (z' i - z i) (z i - y i)
    rw [sub_add_sub_cancel] at h1
    linarith [h i, hz.2.1 i]
  · have h1 := abs_add_le (z i - z' i) (z' i - y i)
    rw [sub_add_sub_cancel, abs_sub_comm (z i) (z' i)] at h1
    linarith [h i, hn i]

variable (hS : Sys P e i₀ T V A G B 𝓛 p₀ A₀ C π₀) (hW : Win d i₀ W bot top p₀ A₀ C π₀)
include hS hW

omit [MeasurableSpace Ω] hS hW in
theorem zone_step (he : 0 < e) {z z' z'' : Space d} {q k : ℕ} (hk : k ≤ top q) (h' : z' ∈ Sh e z k) (h : z'' ∈ cbox z' (reach e top q)) : z'' ∈ cbox z (reach e top (q + 1)) := fun i => by
  have h1 := abs_add_le (z'' i - z' i) (z' i - z i)
  rw [sub_add_sub_cancel] at h1
  have h2 := rs_mono he hk
  rw [reach_succ]
  linarith [h i, h'.2.1 i]

omit [MeasurableSpace Ω] hS hW in
theorem reach_nonneg (he : 0 < e) (q : ℕ) : 0 ≤ reach e top q := Finset.sum_nonneg fun i _ => by have := rs_pos he (top i); positivity

omit [MeasurableSpace Ω] hS hW in
theorem reach_mono (he : 0 < e) (q : ℕ) : reach e top q ≤ reach e top (q + 1) := by rw [reach_succ]; have := rs_pos he (top q); linarith

/-- on `G t y s` the rank for the truncation `t` is at most the rank for the truncation `s`, near `(y,s)` -/
theorem X_grow {s t : ℕ} {y : Space d} {ω : Ω} (hs : i₀ ≤ s) (hst : s < t) (ht : t ≤ T) (hG : ω ∈ G t y s) : ∀ q : ℕ, (∀ q' < q, top q' + 10 ≤ s) → ∀ z ∈ gridPts (d := d) e,
    (∀ z' ∈ gridPts e, z' ∈ cbox z (reach e top q) → z' ∈ Zn e y s) → ω ∈ X e V A W t q z → ω ∈ X e V A W s q z
  | 0, _, z, hz, hm, h => hS.growV hs hst ht hG z (hm z hz fun i => by simp [reach]) h
  | q + 1, hq, z, hz, hm, h => by
    have he := hS.he
    obtain ⟨h1, h2⟩ := X_succ.1 h
    have hq' : ∀ q' < q, top q' + 10 ≤ s := fun q' h => hq q' (by omega)
    refine X_succ.2 ⟨X_grow hs hst ht hG q hq' z hz (fun z' hz' hd => hm z' hz' fun i => (hd i).trans (reach_mono he q)) h1, lt_of_le_of_lt ?_ h2⟩
    refine Nat.mul_le_mul_left 2 (ncard_le_ncard (fun k hk => ⟨hk.1, ?_, fun z' hz' hX => hk.2.2 z' hz' ?_⟩) finite_lev)
    · have h3 := hW.mem q k hk.1
      have := hW.first_le q
      have := hq q q.lt_succ_self
      exact hS.growA hs hst ht hG z (hm z hz fun i => by simpa using reach_nonneg he _) k (by omega) (by omega) hk.2.1
    · exact X_grow hs hst ht hG q hq' z' hz'.1 (fun z'' hz'' hd => hm z'' hz'' (zone_step he (hW.mem q k hk.1).2 hz' hd)) hX

omit hS hW [MeasurableSpace Ω] in
/-- a condition on the number of levels at which something happens is a finite boolean combination -/
theorem meas_card {m : MeasurableSpace Ω} (J : Finset ℕ) {E : ℕ → Set Ω} (hE : ∀ s ∈ J, MeasurableSet[m] (E s)) (p : ℕ → Prop) : MeasurableSet[m] {ω | p {s | s ∈ J ∧ ω ∈ E s}.ncard} := by
  classical
  have h : {ω | p {s | s ∈ J ∧ ω ∈ E s}.ncard} = ⋃ S ∈ J.powerset.filter fun S => p S.card, ⋂ s ∈ J, if s ∈ S then E s else (E s)ᶜ := by
    ext ω
    have hc : {s | s ∈ J ∧ ω ∈ E s} = ((J.filter fun s => ω ∈ E s : Finset ℕ) : Set ℕ) := by ext s; simp
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.mem_filter, Finset.mem_powerset, hc, ncard_coe_finset]
    constructor
    · intro hp
      refine ⟨_, ⟨Finset.filter_subset _ _, hp⟩, fun s hs => ?_⟩
      by_cases hE : ω ∈ E s <;> simp [hs, hE]
    · rintro ⟨S, ⟨hS, hp⟩, h⟩
      have : (J.filter fun s => ω ∈ E s) = S := by
        ext s
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨hs, hE⟩; by_contra hn; have := h s hs; rw [ite_eq_right hn] at this; exact this hE
        · intro hs; have := h s (hS hs); rw [ite_eq_left hs] at this; exact ⟨hS hs, this⟩
      rwa [this]
  rw [h]
  refine Finset.measurableSet_biUnion _ fun S _ => Finset.measurableSet_biInter _ fun s hs => ?_
  split_ifs
  · exact hE s hs
  · exact (hE s hs).compl

omit hS hW [MeasurableSpace Ω] in
theorem meas_free {m : MeasurableSpace Ω} (he : 0 < e) (y : Space d) (s : ℕ) {E : Space d → Set Ω} (hE : ∀ z ∈ Sh e y s, MeasurableSet[m] (E z)) : MeasurableSet[m] {ω | ∀ z ∈ Sh e y s, ω ∉ E z} := by
  obtain ⟨F, hF, -⟩ := zone_finset he y s
  have h : {ω | ∀ z ∈ Sh e y s, ω ∉ E z} = ⋂ z ∈ F, (E z)ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, ← hF, Finset.mem_coe]
  rw [h]
  exact Finset.measurableSet_biInter _ fun z hz => (hE z (hF ▸ hz)).compl

theorem X_loc {s : ℕ} {y : Space d} (hs : i₀ ≤ s) (hsT : s < T) : ∀ q : ℕ, (∀ q' < q, top q' + 10 ≤ s) → ∀ z ∈ gridPts (d := d) e,
    (∀ z' ∈ gridPts e, z' ∈ cbox z (reach e top q) → z' ∈ Zn e y s) → MeasurableSet[𝓛 y s] (X e V A W s q z)
  | 0, _, z, hz, hm => hS.locV y s hs hsT z (hm z hz fun i => by simp [reach])
  | q + 1, hq, z, hz, hm => by
    have he := hS.he
    have hq' : ∀ q' < q, top q' + 10 ≤ s := fun q' h => hq q' (by omega)
    refine (X_loc hs hsT q hq' z hz fun z' hz' hd => hm z' hz' fun i => (hd i).trans (reach_mono he q)).inter ?_
    refine meas_card (W q) (E := fun k => A s z k ∩ {ω | ∀ z' ∈ Sh e z k, ω ∉ X e V A W s q z'}) (fun k hk => ?_) (fun n => 2 * n < (W q).card)
    have h3 := hW.mem q k hk
    have := hW.first_le q
    have := hq q q.lt_succ_self
    refine (hS.locA y s hs hsT z (hm z hz fun i => by simpa using reach_nonneg he _) k (by omega) (by omega)).inter (meas_free he z k fun z' hz' => ?_)
    exact X_loc hs hsT q hq' z' hz'.1 fun z'' hz'' hd => hm z'' hz'' (zone_step he h3.2 hz' hd)

/-- the bound of the probability of rank `≥ q` -/
def piq (bot top : ℕ → ℕ) (A₀ C π₀ : ℝ) : ℕ → ℝ
  | 0 => π₀
  | q + 1 => C * (2 : ℝ) ^ (-(A₀ * (top q - bot q : ℕ)))

omit hS [MeasurableSpace Ω] in
theorem piq_num (q : ℕ) : 0 ≤ piq bot top A₀ C π₀ q ∧ (20 * 2 ^ top q) ^ d * piq bot top A₀ C π₀ q ≤ p₀ / 2 := by
  cases q with
  | zero => exact ⟨hW.nonneg.2, hW.num₀⟩
  | succ q => exact ⟨mul_nonneg hW.nonneg.1 (by positivity), hW.num q⟩

theorem prob_X : ∀ (q t : ℕ), bot q ≤ t → t ≤ T → ∀ z : Space d, P (X e V A W t q z) ≤ ENNReal.ofReal (piq bot top A₀ C π₀ q)
  | 0, t, h, ht, z => hS.probV t z (hW.first.trans h) ht
  | q + 1, t, h, ht, y => by
    have he := hS.he
    have h1 := hW.gap q
    have h2 := hW.lt q
    have hi := hW.first_le q
    have hw : bot q + (top q - bot q) = top q := by omega
    refine (measure_mono ?_).trans (hS.count y t (bot q) (top q - bot q) (W q) (fun s => B y s ∩ {ω | ∀ z ∈ Sh e y s, ω ∉ X e V A W s q z}) hi (by omega) ht (by omega) (fun s hs => by rw [hw]; exact hW.mem q s hs) (hW.many q) fun s hs => ?_)
    · intro ω hω
      have h3 := (X_succ.1 hω).2
      set a := {s | s ∈ W q ∧ ω ∈ A t y s ∧ ∀ z' ∈ Sh e y s, ω ∉ X e V A W t q z'}
      set b := {s | s ∈ W q ∧ ¬ (ω ∈ B y s ∩ {ω | ∀ z ∈ Sh e y s, ω ∉ X e V A W s q z} ∧ ω ∈ G t y s)}
      have h4 : ((W q : Finset ℕ) : Set ℕ) ⊆ a ∪ b := fun s hs => by
        by_cases hc : ω ∈ B y s ∩ {ω | ∀ z ∈ Sh e y s, ω ∉ X e V A W s q z} ∧ ω ∈ G t y s
        · have h5 := hW.mem q s hs
          refine Or.inl ⟨hs, hS.growB (by omega) (by omega) ht hc.2 hc.1.1, fun z hz hX => hc.1.2 z hz ?_⟩
          have h6 : ∀ q' < q, top q' + 10 ≤ s := fun q' hq' => (hW.top_mono hq').trans h5.1
          exact X_grow hS hW (by omega) (by omega) ht hc.2 q h6 z hz.1 (fun z' hz' hd => zone_of_near he hz hz' fun i => (hd i).trans (hW.reach_le he q s h6)) hX
        · exact Or.inr ⟨hs, hc⟩
      have h5 := (ncard_le_ncard h4 (finite_lev.union finite_lev)).trans (ncard_union_le _ _)
      rw [ncard_coe_finset] at h5
      change (W q).card < 4 * b.ncard
      omega
    · have h5 := hW.mem q s hs
      have h6 : ∀ q' < q, top q' + 10 ≤ s := fun q' hq' => (hW.top_mono hq').trans h5.1
      refine ⟨(hS.locB y s (by omega) (by omega)).inter (meas_free he y s fun z hz => X_loc hS hW (by omega) (by omega) q h6 z hz.1 fun z' hz' hd => zone_of_near he hz hz' fun i => (hd i).trans (hW.reach_le he q s h6)), ?_⟩
      obtain ⟨F, hF, hFc⟩ := zone_finset he y s
      have h7 : (B y s ∩ {ω | ∀ z ∈ Sh e y s, ω ∉ X e V A W s q z})ᶜ ⊆ (B y s)ᶜ ∪ ⋃ z ∈ F, X e V A W s q z := fun ω hω => by
        by_contra hn
        simp only [mem_union, mem_compl_iff, not_or, not_not, mem_iUnion, not_exists] at hn
        exact hω ⟨hn.1, fun z hz => hn.2 z (by rw [← hF] at hz; exact hz)⟩
      obtain ⟨h8, h9⟩ := piq_num hW q
      have hp : 0 ≤ p₀ / 2 := (by positivity : (0 : ℝ) ≤ _).trans h9
      refine (measure_mono h7).trans ((measure_union_le _ _).trans ((add_le_add (hS.probB y s (by omega) (by omega)) ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z _ => prob_X q s h5.1 (by omega) z))).trans ?_))
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add hp (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h10 : (F.card : ℝ) * piq bot top A₀ C π₀ q ≤ p₀ / 2 := (mul_le_mul_of_nonneg_right (hFc.trans (pow_le_pow_left₀ (by positivity) (by gcongr; exacts [one_le_two, h5.2]) d)) h8).trans h9
      linarith

end AlmostSureLFPP.Cub
