import ChargeContinuity.A7Main
import ChargeContinuity.SkelQDef

/-!
# `StQ4`, part 1: assembling a path which ends at the entrance point (deterministic)

* `chain`: good points along a sequence of places, joined place by place.
* `assemble`: a connection `p → y_J` and connections `y_j → y_{j+1}`, `j ≥ J`, in shells about `g` add up to one arc `p → g`; before it is at `y_j` it stays at distance `≥ 2^{-j}/4` from `g`.
* `stops`: the clause `stops` of `ExtPath`, `LeadPath`.
* `unit_path`: an arc as a path on `[0,1]`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel ChargeContinuity.A7
open scoped ENNReal

namespace ChargeContinuity.Q4

variable {d : ℕ} {M : ExtMetric (Space d)}

theorem msh_add (j m : ℕ) : msh (j + m) = msh j * msh m := pow_add _ _ _
theorem msh_succ (j : ℕ) : msh (j + 1) = msh j / 2 := by rw [msh, pow_succ, msh]; ring
theorem msh_anti {k m : ℕ} (h : k ≤ m) : msh m ≤ msh k := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
theorem msh_tendsto : Tendsto msh atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- **A chain.** At each place `i ≤ n` there is a point of `R i`; points of one place, and of consecutive places, are joined in `U` at cost `≤ c`. -/
theorem chain {U : Set (Space d)} {R : ℕ → Set (Space d)} {c : ℝ≥0∞} {n : ℕ} (hne : ∀ i ≤ n, (R i).Nonempty) (h0 : ∀ p ∈ R 0, ∀ q ∈ R 0, intDist M U p q ≤ c)
    (hs : ∀ i < n, ∀ p ∈ R i, ∀ q ∈ R (i + 1), intDist M U p q ≤ c) : ∀ p ∈ R 0, ∀ q ∈ R n, intDist M U p q ≤ (n + 1) * c := by
  induction n with
  | zero => intro p hp q hq; simpa using h0 p hp q hq
  | succ n ih =>
    intro p hp q hq
    obtain ⟨v, hv⟩ := hne n n.le_succ
    have h1 := ih (fun i hi => hne i (hi.trans n.le_succ)) (fun i hi => hs i (hi.trans n.lt_succ_self)) p hp v hv
    refine (Tkt.intDist_triangle p v q).trans ((add_le_add h1 (hs n n.lt_succ_self v hv q hq)).trans_eq ?_)
    push_cast; ring

/-- a time before the junction `n` lies in one of the pieces `m < n` -/
theorem mem_piece {l : ℕ → ℝ} (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (hn : 0 < n) (ht : t ≤ clock l n) : ∃ m < n, clock l m ≤ t ∧ t ≤ clock l (m + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : clock l n ≤ t
    · exact ⟨n, n.lt_succ_self, h, ht⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn'
      · exact absurd (by rw [clock_zero]; exact h0) h
      · obtain ⟨m, h1, h2⟩ := ih hn' (not_le.1 h).le
        exact ⟨m, h1.trans n.lt_succ_self, h2⟩

/-- the part of `F` at distance `≥ 2^{-i}/4` from `g` -/
def Off' (F : Set (Space d)) (g : Space d) (i : ℕ) : Set (Space d) := F ∩ {z | msh i / 4 ≤ ‖z - g‖}

/-- **Assembly of one arc.** -/
theorem assemble (hM : Tkt.Reg M) {g p : Space d} {F : Set (Space d)} {y : ℕ → Space d} {J : ℕ} {a : ℕ → ℝ} {c₀ e : ℝ} (hg : g ∈ F) (hy : Tendsto (fun n => y (J + n)) atTop (𝓝 g))
    (hc : 0 ≤ c₀) (ha : ∀ n, 0 ≤ a n) (hs : Summable a) (h0 : intDist M (Off' F g J) p (y J) ≤ ENNReal.ofReal c₀)
    (h1 : ∀ n, intDist M (Off' F g (J + (n + 1))) (y (J + n)) (y (J + (n + 1))) ≤ ENNReal.ofReal (a n)) (he : 0 < e) :
    ∃ (R : ℝ → Space d) (L : ℝ), Tkt.IsArc M F R L ∧ R 0 = p ∧ R L = g ∧ L ≤ c₀ + ∑' n, a n + e ∧
      ∀ n, ∃ τ ∈ Icc 0 L, R τ = y (J + n) ∧ ∀ τ' ∈ Icc 0 τ, msh (J + n) / 4 ≤ ‖R τ' - g‖ := by
  classical
  let q : ℕ → Space d := fun n => Nat.casesOn n p fun m => y (J + m)
  let b : ℕ → ℝ := fun n => Nat.casesOn n c₀ a
  have hb : ∀ n, 0 ≤ b n := fun n => by cases n; exacts [hc, ha _]
  have hbs : Summable b := (summable_nat_add_iff 1).1 hs
  have hbt : ∑' n, b n = c₀ + ∑' n, a n := hbs.tsum_eq_zero_add
  let ε : ℕ → ℝ := fun n => e / 2 * (1 / 2) ^ n
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεs : HasSum ε (e / 2 * 2) := hasSum_geometric_two.mul_left _
  have hq : ∀ n, intDist M (Off' F g (J + n)) (q n) (q (n + 1)) ≤ ENNReal.ofReal (b n) := fun n => by cases n; exacts [h0, h1 _]
  choose P l hP hP0 hP1 hl using fun n => Tkt.exists_arc_lt ((hq n).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hb n)).2 (lt_add_of_pos_right _ (hε n))))
  have hl0 : ∀ n, 0 ≤ l n := fun n => (hP n).1
  have hl' : ∀ n, l n ≤ b n + ε n := fun n => (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hb n) (hε n).le)).1 (hl n).le
  have hls : Summable l := Summable.of_nonneg_of_le hl0 hl' (hbs.add hεs.summable)
  have hqt : Tendsto q atTop (𝓝 g) := (tendsto_add_atTop_iff_nat 1).1 hy
  obtain ⟨R, h2, h3, h4, h5, -⟩ := exists_concat hM (S := F) (P := P) (l := l) (x := g) (fun n => (hP n).mono inter_subset_left) (fun n => by rw [hP1, hP0]) hls (hqt.congr fun n => (hP0 n).symm)
  rw [insert_eq_of_mem hg] at h2
  refine ⟨R, _, h2, h3.trans (hP0 0), h4, ?_, fun n => ⟨clock l (n + 1), ⟨by simpa [clock_zero] using clock_mono hl0 (Nat.zero_le (n + 1)), clock_le hl0 hls _⟩, ?_, fun τ' hτ' => ?_⟩⟩
  · calc ∑' n, l n ≤ ∑' n, (b n + ε n) := hls.tsum_le_tsum hl' (hbs.add hεs.summable)
      _ = _ := by rw [hbs.tsum_add hεs.summable, hbt, hεs.tsum_eq]; ring
  · have := h5 (n + 1) 0 (left_mem_Icc.2 (hl0 _))
    rw [add_zero] at this
    rw [this, hP0]
  · obtain ⟨m, hm, h6, h7⟩ := mem_piece (n + 1) hτ'.1 n.succ_pos hτ'.2
    rw [clock_succ] at h7
    have h8 : τ' - clock l m ∈ Icc 0 (l m) := ⟨by linarith, by linarith⟩
    have h9 := h5 m _ h8
    rw [add_sub_cancel] at h9
    rw [h9]
    exact (div_le_div_of_nonneg_right (msh_anti (by omega)) (by norm_num)).trans ((hP m).mapsTo h8).2

/-- the scale of a small number -/
theorem exists_scale {J : ℕ} {ℓ : ℝ} (h0 : 0 < ℓ) (h : ℓ ≤ msh J) : ∃ n : ℕ, 5 / 4 * msh (J + n) ≤ ℓ ∧ ℓ / 10 ≤ msh (J + n) / 4 := by
  classical
  have hex : ∃ n : ℕ, 5 / 4 * msh (J + n) ≤ ℓ := by
    have h1 : Tendsto (fun n => 5 / 4 * msh (J + n)) atTop (𝓝 0) := by
      simpa using ((msh_tendsto.comp (tendsto_add_atTop_nat J)).congr fun l => by rw [Function.comp, add_comm]).const_mul (5 / 4)
    exact (h1.eventually (ge_mem_nhds h0)).exists
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hn : Nat.find hex ≠ 0 := fun h1 => by
    have := Nat.find_spec hex
    rw [h1, add_zero] at this
    linarith [msh_pos J]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h2 := Nat.find_min hex (m := m) (by omega)
  rw [hm, Nat.succ_eq_add_one, ← add_assoc, msh_succ]
  linarith

/-- an arc as a path on `[0,1]` -/
theorem unit_path {S : Set (Space d)} {R : ℝ → Space d} {L : ℝ} (h : Tkt.IsArc M S R L) : IsPath M (fun τ => R (L * τ)) 0 1 ∧ M.len (fun τ => R (L * τ)) 0 1 ≤ ENNReal.ofReal L := by
  have hm : MapsTo (fun τ : ℝ => L * τ) (Icc 0 1) (Icc 0 L) := fun τ hτ => ⟨mul_nonneg h.1 hτ.1, mul_le_of_le_one_right h.1 hτ.2⟩
  have hle : M.len (fun τ => R (L * τ)) 0 1 ≤ ENNReal.ofReal L := by
    rw [← h.len]
    exact eVariationOn.comp_le_of_monotoneOn (M.pt ∘ R) (fun τ : ℝ => L * τ) (fun _ _ _ _ hst => mul_le_mul_of_nonneg_left hst h.1) hm
  exact ⟨⟨⟨zero_le_one, h.isCurve.2.comp (by fun_prop) hm⟩, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle⟩, hle⟩

end ChargeContinuity.Q4
