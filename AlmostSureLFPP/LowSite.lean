import HigherDimLQGMetric.Shell.EpsilonChain
import PositiveQMetric.S03.ClusterTail
import HigherDimLFPP.Exist.Discretize

/-!
# Step J18 (lower tail by percolation), part 2: the sites of a curve and the Peierls bound

The lattice is `r ℤ^d`. A curve visits a `*`-connected set of sites (`chain_sites`). `perc_tail`: if the bad events are product-bounded at separated sites and have probability `≤ pd d ρ`, then off probability `7^d R^d r^{-d} · 2 e^{-(log 2/8) n}` there is no curve in `Q_R` of diameter `≥ n r` all of whose sites are bad.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric
open HigherDimLFPP (Rd)
open HigherDimLFPP.DGZ (cbox obox latPt roundLat abs_latPt_roundLat_sub_lt abs_latPt_roundLat_le withinInf_roundLat latPt_apply)
open HigherDimLFPP.Perc
open scoped ENNReal

namespace AlmostSureLFPP.Low
variable {d : ℕ}

/-- The sites of the cubes which a curve visits are `*`-connected. -/
theorem chain_sites {r : ℝ} (hr : 0 < r) {Q : ℝ → Rd d} {a b s t : ℝ} (hQ : ContinuousOn Q (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Relation.ReflTransGen (StepIn (roundLat r '' (Q '' Icc a b)) SAdj) (roundLat r (Q s)) (roundLat r (Q t)) := by
  have hK : IsConnected (Q '' Icc a b) := (isConnected_Icc (hs.1.trans hs.2)).image _ hQ
  refine Relation.ReflTransGen.lift' (roundLat r) ?_ _ _ (HigherDimLQGMetric.connected_epsilon_chain hK hr (mem_image_of_mem _ hs) (mem_image_of_mem _ ht))
  rintro x y ⟨hx, hy, hxy⟩
  by_cases e : roundLat r x = roundLat r y
  · change Relation.ReflTransGen _ (roundLat r x) (roundLat r y)
    rw [e]
  refine .single ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy, e, withinInf_roundLat hr fun i => ?_⟩
  refine lt_of_le_of_lt ?_ hxy
  have h := PiLp.norm_apply_le (x - y) i
  rwa [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h

/-- Every point is in the cube of its site. -/
theorem mem_cbox_site {r : ℝ} (hr : 0 < r) (x : Rd d) : x ∈ cbox (latPt r (roundLat r x)) r := fun i => by
  rw [abs_sub_comm]; exact (abs_latPt_roundLat_sub_lt hr x i).le

/-- The site of a point of `Q_R` is in `Q_R`. -/
theorem site_mem {r R : ℝ} (hr : 0 < r) {x : Rd d} (hx : x ∈ cbox 0 R) : latPt r (roundLat r x) ∈ cbox 0 R := fun i => by
  have h := hx i
  rw [PiLp.zero_apply, sub_zero] at h ⊢
  exact (abs_latPt_roundLat_le hr x i).trans h

/-- The sites in `Q_R`, as a finite set. -/
def sites (d : ℕ) (R r : ℝ) : Finset (Zd d) := boxF 0 ⌊R / r⌋₊

theorem mem_sites {r R : ℝ} (hr : 0 < r) {z : Zd d} (hz : latPt r z ∈ cbox 0 R) : z ∈ sites d R r := by
  refine mem_boxF.2 fun i => ?_
  have h := hz i
  rw [PiLp.zero_apply, sub_zero, latPt_apply, abs_mul, abs_of_pos hr, mul_comm, ← le_div_iff₀ hr] at h
  rw [Pi.zero_apply, sub_zero]
  have e : |(z i : ℝ)| = ((z i).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e] at h
  have := Nat.le_floor h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

theorem mem_of_sites {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {z : Zd d} (hz : z ∈ sites d R r) : latPt r z ∈ cbox 0 R := fun i => by
  have h : |z i - (0 : Zd d) i| ≤ (⌊R / r⌋₊ : ℤ) := mem_boxF.1 hz i
  rw [Pi.zero_apply, sub_zero] at h
  have h1 : |(z i : ℝ)| ≤ (⌊R / r⌋₊ : ℝ) := by exact_mod_cast h
  rw [PiLp.zero_apply, sub_zero, latPt_apply, abs_mul, abs_of_pos hr, mul_comm, ← le_div_iff₀ hr]
  exact h1.trans (Nat.floor_le (div_nonneg hR hr.le))

theorem card_sites {r R R' : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hR : 1 ≤ R) (h0 : 0 ≤ R') (h : R' ≤ R + 2) : ((sites d R' r).card : ℝ) ≤ 7 ^ d * (R ^ d * (r⁻¹) ^ d) := by
  rw [sites, card_boxF]
  push_cast
  rw [← mul_pow, ← mul_pow]
  have h1 : (⌊R' / r⌋₊ : ℝ) ≤ R' * r⁻¹ := (Nat.floor_le (by positivity)).trans_eq (div_eq_mul_inv _ _)
  have h2 : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
  refine pow_le_pow_left₀ (by positivity) ?_ d
  nlinarith [mul_le_mul hR h2 zero_le_one (by linarith), mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ r⁻¹), mul_le_mul_of_nonneg_right hR (by linarith : 0 ≤ r⁻¹)]

/-- the sites of a curve all of whose sites are bad form a bad component of diameter `≥ n/2` -/
theorem large_of_curve {Ω : Type*} {B : Zd d → Set Ω} {ω : Ω} {r R n : ℝ} (hr : 0 < r) (hn : 4 ≤ n) {Q : ℝ → Rd d} {a b : ℝ} (hQ : ContinuousOn Q (Icc a b)) (hR : MapsTo Q (Icc a b) (cbox 0 R))
    (hW : ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, Q t ∉ obox (Q s) (n * r)) (hB : ∀ t ∈ Icc a b, ω ∈ B (roundLat r (Q t))) : ω ∈ largeBadComponent B (sites d R r) (n / 2) := by
  obtain ⟨s, hs, t, ht, hst⟩ := hW
  obtain ⟨i, hi⟩ : ∃ i, n * r ≤ |Q t i - Q s i| := by simpa only [obox, mem_ofPred_eq, not_forall, not_lt] using hst
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen (chain_sites hr hQ hs ht)
  have hmem : ∀ y ∈ roundLat r (Q s) :: l, y ∈ roundLat r '' (Q '' Icc a b) :=
    List.IsChain.induction (fun y => y ∈ roundLat r '' (Q '' Icc a b)) _ hl (fun _ _ hab _ => hab.2.1) (fun _ => mem_image_of_mem _ (mem_image_of_mem _ hs))
  have hbad : ∀ y ∈ roundLat r (Q s) :: l, ω ∈ B y := fun y hy => by
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hmem y hy
    exact hB v hv
  refine ⟨roundLat r (Q s), mem_sites hr (site_mem hr (hR hs)), l, [], hl.imp fun _ _ h => h.2.2, List.isChain_singleton _, hbad,
    fun w hw => by rw [List.mem_singleton.1 hw]; exact hB s hs, roundLat r (Q t), ?_, roundLat r (Q s), List.mem_singleton_self _, i, ?_⟩
  · rw [← hlast]; exact List.getLast_mem _
  · have h1 := abs_latPt_roundLat_sub_lt hr (Q t) i
    have h2 := abs_latPt_roundLat_sub_lt hr (Q s) i
    rw [latPt_apply] at h1 h2
    have h3 : |Q t i - Q s i| ≤ |r * (roundLat r (Q t) i : ℝ) - r * (roundLat r (Q s) i : ℝ)| + 2 * r := by
      rcases abs_cases (Q t i - Q s i) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · linarith [le_abs_self (r * (roundLat r (Q t) i : ℝ) - r * (roundLat r (Q s) i : ℝ)), (abs_lt.1 h1).1, (abs_lt.1 h2).2]
      · linarith [neg_abs_le (r * (roundLat r (Q t) i : ℝ) - r * (roundLat r (Q s) i : ℝ)), (abs_lt.1 h1).2, (abs_lt.1 h2).1]
    rw [← mul_sub, abs_mul, abs_of_pos hr] at h3
    have h4 : r * (n - 2) ≤ r * |(roundLat r (Q t) i : ℝ) - (roundLat r (Q s) i : ℝ)| := by linarith
    have := le_of_mul_le_mul_left h4 hr
    linarith

/-- The threshold `p₁(d,ρ)`. -/
def pd (d N : ℕ) : ℝ := ((2 * (3 : ℝ) ^ d)⁻¹) ^ ((N + 1) ^ d)

theorem pd_pos (d N : ℕ) : 0 < pd d N := by unfold pd; positivity

theorem perc_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Zd d → Set Ω} {N : ℕ} (hB : ∀ z, P (B z) ≤ ENNReal.ofReal (pd d N)) (hind : ProductBound P B N) (A : Finset (Zd d)) {n : ℝ} (hn : 0 < n) :
    P (largeBadComponent B A (n / 2)) ≤ ENNReal.ofReal (A.card * (2 * Real.exp (-(Real.log 2 / 8 * n)))) := by
  have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have h0 : 0 < (2 * (3 : ℝ) ^ d)⁻¹ := by positivity
  have h1 : (2 * (3 : ℝ) ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (2 * (3 : ℝ) ^ d)⁻¹ ≤ 2⁻¹ := by
    have e : (3 : ℝ≥0∞) ^ d = ENNReal.ofReal ((3 : ℝ) ^ d) := by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    have e2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos]; norm_num
    rw [e, e2, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  refine (measure_largeBadComponent_le_peierls hB hind (ENNReal.ofReal_le_one.2 h1) (by rw [pd, ENNReal.ofReal_pow h0.le]) h2 A (half_pos hn)).trans ?_
  have e2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos]; norm_num
  rw [e2, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hf := Nat.lt_floor_add_one (n / 2 / 4)
  calc (2⁻¹ : ℝ) ^ ⌊n / 2 / 4⌋₊ = Real.exp ((⌊n / 2 / 4⌋₊ : ℝ) * (-Real.log 2)) := by rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos]
    _ ≤ Real.exp (Real.log 2 + -(Real.log 2 / 8 * n)) := Real.exp_le_exp.2 (by nlinarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log two_pos]

/-- Independence at separated centres gives the product bound for the bad sites in a set `V` of centres. -/
theorem productBound_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {r ρ : ℝ} (hr : 0 < r) {N : ℕ} (hN : ρ ≤ N) (g : Rd d → Set Ω) (V : Set (Rd d))
    (h : ∀ Z : Finset (Rd d), (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → w ∉ obox z (ρ * r)) → iIndepSet (fun z : Z => g z) P) :
    ProductBound P (fun z : Zd d => {ω | latPt r z ∈ V ∧ ω ∉ g (latPt r z)}) N := by
  classical
  intro S hS
  by_cases hV : ∀ z ∈ S, latPt r z ∈ V
  swap
  · push Not at hV
    obtain ⟨z, hz, hzV⟩ := hV
    have e : (⋂ x ∈ S, {ω : Ω | latPt r x ∈ V ∧ ω ∉ g (latPt r x)}) = ∅ := eq_empty_of_forall_notMem fun ω hω => hzV (mem_iInter₂.1 hω z hz).1
    rw [e, measure_empty]; exact zero_le
  have hinj : Function.Injective (latPt r : Zd d → Rd d) := fun x y hxy => funext fun i => by
    have h1 := congrArg (fun p : Rd d => p i) hxy
    simp only [latPt_apply] at h1
    exact_mod_cast mul_left_cancel₀ hr.ne' h1
  have hsep : ∀ z ∈ S.image (latPt r), ∀ w ∈ S.image (latPt r), z ≠ w → w ∉ obox z (ρ * r) := by
    simp only [Finset.mem_image]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hne hmem
    refine hS z hz w hw (fun e => hne (by rw [e])) fun i => ?_
    have h1 := hmem i
    rw [latPt_apply, latPt_apply, ← mul_sub, abs_mul, abs_of_pos hr, mul_comm ρ] at h1
    have h2 := (lt_of_mul_lt_mul_left h1 hr.le).le.trans hN
    rw [abs_sub_comm] at h2
    have h3 : ((|z i - w i| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by push_cast; exact h2
    exact Int.cast_le.1 h3
  have hi := iIndep.meas_iInter (s := fun z : S.image (latPt r) => (g z)ᶜ) (h _ hsep) fun z => (MeasurableSpace.measurableSet_generateFrom (mem_singleton _)).compl
  have e1 : (⋂ x ∈ S, {ω : Ω | latPt r x ∈ V ∧ ω ∉ g (latPt r x)}) = ⋂ z : S.image (latPt r), (g z)ᶜ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_compl_iff, Subtype.forall, Finset.mem_image]
    exact ⟨fun h' _ ⟨x, hx, e⟩ => e ▸ (h' x hx).2, fun h' x hx => ⟨hV x hx, h' _ ⟨x, hx, rfl⟩⟩⟩
  rw [e1, hi, Finset.prod_coe_sort (S.image (latPt r)) fun z => P (g z)ᶜ, Finset.prod_image fun x _ y _ hxy => hinj hxy]
  refine (Finset.prod_congr rfl fun x hx => congrArg P (ext fun ω => ?_)).le
  exact ⟨fun h' => ⟨hV x hx, h'⟩, fun h' => h'.2⟩

end AlmostSureLFPP.Low
