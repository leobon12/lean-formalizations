import AlmostSureLFPP.LczRec
import AlmostSureLFPP.LczArm

/-!
# Step J19c, fourth part: the lower bound

`lim_curve`: limits of `T_n^{g_n}`-curves in a cube are `e^{ψ g₀}·D`-curves (J19b with a weight `f_i ≈ g₀`). `low_step`, `low`: if `T_n^{g_n}(x_n,y_n) < c` for all `n` and `x_n → x`, `y_n → y`, then `(e^{ψ g₀}·D)(x,y) ≤ c`. If infinitely many almost minimal curves stay in one cube this is `lim_curve`. If not, they are cut at the first exit from a big cube and at the last entrance;
the limits of the two pieces are joined through `N` shells.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Lcz
open Skel
variable {d : ℕ} {ψ : ℝ} {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)}

/-- **limits of curves in a cube** -/
theorem lim_curve (hB : StJ19b d) (hd : 2 ≤ d) (h : Lim ψ 1 f D φ) {g : ℕ → C(Space d, ℝ)} {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) {R η : ℝ} (hη : 0 < η) {P : ℕ → ℝ → Space d} {a b l : ℕ → ℝ} {ℓ : ℝ} (hl : Tendsto l atTop (𝓝 ℓ))
    (hP : ∀ n, FinCurve (pathMet ψ (φ n + g n)) (cbox 0 R) (P n) (a n) (b n) ∧ (pathMet ψ (φ n + g n)).len (P n) (a n) (b n) ≤ ENNReal.ofReal (l n)) :
    ∃ (s : ℕ → ℕ) (Q : ℝ → Space d) (a' b' : ℝ), StrictMono s ∧ FinCurve (W ψ D.toExtMetric g₀) (cbox 0 R) Q a' b' ∧ (W ψ D.toExtMetric g₀).len Q a' b' ≤ ENNReal.ofReal (Real.exp (ψ * (3 * η)) * ℓ) ∧
      Tendsto (fun k => P (s k) (a (s k))) atTop (𝓝 (Q a')) ∧ Tendsto (fun k => P (s k) (b (s k))) atTop (𝓝 (Q b')) := by
  obtain ⟨i, hi⟩ := h.dir g₀ R η hη
  obtain ⟨D', hD', h'⟩ := shift h i
  obtain ⟨N, hN⟩ := eventually_atTop.1 (unif_cbox hg R hη)
  have hs : StrictMono fun n : ℕ => n + N := fun m n h => Nat.add_lt_add_right h N
  have key := fun n => (path_change h.pos (φ' := φ (n + N)) (hN (n + N) (Nat.le_add_left _ _)) hi).2 (hP (n + N)).1
  obtain ⟨s, Q, a', b', hs', hQ, hQl, h1, h2, -⟩ := hB hd ψ 1 _ D' _ (sub h' hs.tendsto_atTop) (cbox 0 R) (HigherDimLFPP.Osc.isCompact_box 0 R) (fun n => P (n + N)) (fun n => a (n + N)) (fun n => b (n + N)) (fun n => Real.exp (ψ * (2 * η)) * l (n + N))
    (Real.exp (ψ * (2 * η)) * ℓ) ((hl.comp hs.tendsto_atTop).const_mul _) fun n => ⟨(key n).1, (key n).2.trans (by rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; exact mul_le_mul' le_rfl (hP (n + N)).2)⟩
  rw [hD'] at hQ hQl
  obtain ⟨k1, k2⟩ := len_change h.pos (reg h) (f i) g₀ hQ (η := η) fun x hx => by linarith [(abs_le.1 (hi x hx)).1]
  refine ⟨fun k => s k + N, Q, a', b', hs.comp hs', k1, k2.trans ((mul_le_mul' le_rfl hQl).trans_eq ?_), h1, h2⟩
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, one_mul, ← mul_assoc, ← Real.exp_add]
  congr 3; ring

/-- a curve which leaves a cube: the piece up to the first exit and the piece from the last entrance -/
theorem cut {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {P : ℝ → Space d} {l R c : ℝ} (hP : E.IsCurve P 0 l) (hl : E.len P 0 l ≤ ENNReal.ofReal c) (hc : 0 ≤ c) (h0 : P 0 ∈ cbox 0 R) (h1 : P l ∈ cbox 0 R) (hout : ∃ t ∈ Icc 0 l, P t ∉ cbox 0 R) :
    ∃ u v α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ c ∧ FinCurve E (cbox 0 R) P 0 u ∧ FinCurve E (cbox 0 R) P v l ∧ E.len P 0 u ≤ ENNReal.ofReal α ∧ E.len P v l ≤ ENNReal.ofReal β ∧ P u ∈ lsph 0 R ∧ P v ∈ lsph 0 R := by
  obtain ⟨t, ht, hto⟩ := hout
  have hto' : P t ∉ obox 0 R := fun h => hto (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h)
  have hcont := isCurve_continuousOn hE hP
  obtain ⟨u, hu, hu1, hu2⟩ := Bind.exists_exit ht.1 (hcont.mono (Icc_subset_Icc le_rfl ht.2)) h0 hto'
  obtain ⟨v, hv, hv1, hv2⟩ := Bind.exists_exit_rev ht.2 (hcont.mono (Icc_subset_Icc ht.1 le_rfl)) h1 hto'
  have huv := hu.2.trans hv.1
  have hfin : E.len P 0 l ≠ ∞ := (hl.trans_lt ENNReal.ofReal_lt_top).ne
  have f1 : E.len P 0 u ≠ ∞ := ne_top_of_le_ne_top hfin (Bind.len_mono E P le_rfl (hu.2.trans ht.2))
  have f2 : E.len P v l ≠ ∞ := ne_top_of_le_ne_top hfin (Bind.len_mono E P (ht.1.trans hv.1) le_rfl)
  refine ⟨u, v, (E.len P 0 u).toReal, (E.len P v l).toReal, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ?_, ⟨Bind.isCurve_sub hP le_rfl hu.1 (hu.2.trans ht.2), f1, hu1⟩, ⟨Bind.isCurve_sub hP (ht.1.trans hv.1) hv.2 le_rfl, f2, hv1⟩,
    (ENNReal.ofReal_toReal f1).ge, (ENNReal.ofReal_toReal f2).ge, hu2, hv2⟩
  rw [← ENNReal.toReal_add f1 f2, ← ENNReal.toReal_ofReal hc]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_trans ?_ hl)
  rw [← E.len_add P (hu.1.trans huv) hv.2, ← E.len_add P hu.1 huv, add_assoc]
  exact add_le_add le_rfl le_add_self

/-- One step of the lower bound, with an error for `N = k + 1` shells. -/
theorem low_step (hJ : StJ1c d) (hB : StJ19b d) (hd : 2 ≤ d) (h : Lim ψ 1 f D φ) {g : ℕ → C(Space d, ℝ)} {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) {C : ℝ} (hC : 0 ≤ C) {j : ℕ → ℕ} (hj : StrictMono j) (hc : ∀ k, Contact (W ψ D.toExtMetric g₀) 0 (4 ^ j k) C)
    {x y : ℕ → Space d} {x₀ y₀ : Space d} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) {c : ℝ} (hF : ∀ n, pathMet ψ (φ n + g n) (x n, y n) < ENNReal.ofReal c) (k : ℕ) :
    W ψ D.toExtMetric g₀ (x₀, y₀) ≤ ENNReal.ofReal (1 + 2 * C / ((k + 1 : ℕ) : ℝ)) * ENNReal.ofReal (Real.exp (ψ * (3 * (1 / ((k : ℝ) + 1)))) * c) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
  have hE := W_reg (ψ := ψ) (reg h) g₀
  set E := W ψ D.toExtMetric g₀ with hEdef
  have hη : 0 < 1 / ((k : ℝ) + 1) := by positivity
  set η := 1 / ((k : ℝ) + 1)
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + 2 * C / ((k + 1 : ℕ) : ℝ)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  have hreg := fun n => pathMet_isLocallyRegular ψ (φ n + g n)
  have hc0 : 0 < c := ENNReal.ofReal_pos.1 (pos_of_gt (hF 0))
  have hpath : ∀ n, ∃ (l : ℝ) (P : ℝ → Space d), (pathMet ψ (φ n + g n)).IsCurve P 0 l ∧ P 0 = x n ∧ P l = y n ∧ (pathMet ψ (φ n + g n)).len P 0 l ≤ ENNReal.ofReal c := fun n => by
    have h1 := hF n
    rw [← (hreg n).isLength (x n) (y n)] at h1
    obtain ⟨l, P, hl, -, h2, h3, hlc, hlip⟩ := exists_unit_path (U := univ) (D := pathMet ψ (φ n + g n)) (c := ENNReal.ofReal c) (by
      rw [NonposCharge.intDist, show (pathMet ψ (φ n + g n)).pt '' univ = univ from image_univ_of_surjective fun z => ⟨(pathMet ψ (φ n + g n)).val z, rfl⟩]; exact h1)
    have hl1 := lip_iff.2 hlip
    exact ⟨l, P, ⟨hl, hl1.continuousOn⟩, h2, h3, (show _ ≤ ENNReal.ofReal l by simpa using len_le_of_lip hl1).trans hlc.le⟩
  choose l P hP hP0 hP1 hPl using hpath
  by_cases H : ∃ R, ∃ᶠ n in atTop, MapsTo (P n) (Icc 0 (l n)) (cbox 0 R)
  · -- infinitely many curves in one cube
    obtain ⟨R, hR⟩ := H
    obtain ⟨s, hs, hsR⟩ := extraction_of_frequently_atTop hR
    obtain ⟨t, Q, a, b, ht, hQ, hQl, h1, h2⟩ := lim_curve hB hd (sub h hs.tendsto_atTop) (hg.comp hs.tendsto_atTop) (R := R) hη (P := fun n => P (s n)) (a := fun _ => 0) (b := fun n => l (s n)) (tendsto_const_nhds (x := c))
      fun n => ⟨⟨hP _, ((hPl _).trans_lt ENNReal.ofReal_lt_top).ne, hsR n⟩, hPl _⟩
    simp only [hP0, hP1] at h1 h2
    have hst := hs.tendsto_atTop.comp ht.tendsto_atTop
    rw [tendsto_nhds_unique (hx.comp hst) h1, tendsto_nhds_unique (hy.comp hst) h2]
    exact ((E.le_len Q hQ.1.1).trans hQl).trans ((le_mul_of_one_le_left zero_le hone).trans le_self_add)
  · -- the curves leave every cube
    push Not at H
    obtain ⟨R₀, -, hR₀⟩ := subset_cbox (isCompact_singleton (x := x₀) |>.union (isCompact_singleton (x := y₀)))
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt R₀ (by norm_num : (1 : ℝ) < 4)
    have hj' : StrictMono fun i => j (m + i) := fun a b hab => hj (Nat.add_lt_add_left hab m)
    have h40 : R₀ ≤ 4 ^ j (m + 0) := hm.le.trans (pow_le_pow_right₀ (by norm_num) (hj.le_apply (x := m)))
    have hxy : ∀ z ∈ ({x₀} ∪ {y₀} : Set (Space d)), z ∈ cbox (0 : Space d) (4 ^ j (m + 0)) := fun z hz i => (hR₀ hz i).trans h40
    set R : ℝ := 2 * 4 ^ j (m + (k + 1)) with hRdef
    have hmono : ∀ i < k + 1, (2 : ℝ) * 4 ^ j (m + i) ≤ R := fun i hi => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hj'.monotone hi.le)) two_pos.le
    have hRlt : (4 : ℝ) ^ j (m + 0) < R := by
      have h1 := hmono 0 (Nat.succ_pos k)
      have h2 : (0 : ℝ) < 4 ^ j (m + 0) := by positivity
      linarith
    have hev : ∀ {z : ℕ → Space d} {w : Space d}, Tendsto z atTop (𝓝 w) → w ∈ cbox (0 : Space d) (4 ^ j (m + 0)) → ∀ᶠ n in atTop, z n ∈ cbox (0 : Space d) R := fun hz hw =>
      (hz.eventually ((HigherDimLFPP.DGZ.isOpen_obox 0 R).mem_nhds fun i => (hw i).trans_lt hRlt)).mono fun n hn => HigherDimLFPP.DGZ.obox_subset_cbox _ _ hn
    obtain ⟨M, hM⟩ := eventually_atTop.1 (((hev hx (hxy _ (.inl rfl))).and (hev hy (hxy _ (.inr rfl)))).and (H R))
    have hMs : Tendsto (fun n : ℕ => n + M) atTop atTop := tendsto_add_atTop_nat M
    choose u v α β hα hβ hαβ hu hv hul hvl hus hvs using fun n => cut (hreg (n + M)) (hP (n + M)) (hPl (n + M)) hc0.le (by rw [hP0]; exact (hM (n + M) (Nat.le_add_left _ _)).1.1) (by rw [hP1]; exact (hM (n + M) (Nat.le_add_left _ _)).1.2) (by
      have := (hM (n + M) (Nat.le_add_left _ _)).2
      simpa only [MapsTo, not_forall, exists_prop] using this)
    obtain ⟨⟨α₀, β₀⟩, -, t, ht, hlim⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 c ×ˢ Icc 0 c)).tendsto_subseq (x := fun n => (α n, β n)) fun n => ⟨⟨hα n, by linarith [hβ n, hαβ n]⟩, ⟨hβ n, by linarith [hα n, hαβ n]⟩⟩
    have hαl : Tendsto (fun n => α (t n)) atTop (𝓝 α₀) := hlim.fst_nhds
    have hβl : Tendsto (fun n => β (t n)) atTop (𝓝 β₀) := hlim.snd_nhds
    have hα0 : 0 ≤ α₀ := ge_of_tendsto' hαl fun n => hα _
    have hβ0 : 0 ≤ β₀ := ge_of_tendsto' hβl fun n => hβ _
    have hsum : α₀ + β₀ ≤ c := le_of_tendsto' (hαl.add hβl) fun n => hαβ _
    have ht' := hMs.comp ht.tendsto_atTop
    obtain ⟨s₁, Q₁, a₁, b₁, hs₁, hQ₁, hl₁, e1, e2⟩ := lim_curve hB hd (sub h ht') (hg.comp ht') (R := R) hη (P := fun n => P (t n + M)) (a := fun _ => 0) (b := fun n => u (t n)) hαl fun n => ⟨hu _, hul _⟩
    have ht₁ := ht'.comp hs₁.tendsto_atTop
    obtain ⟨s₂, Q₂, a₂, b₂, hs₂, hQ₂, hl₂, e3, e4⟩ := lim_curve hB hd (sub h ht₁) (hg.comp ht₁) (R := R) hη (P := fun n => P (t (s₁ n) + M)) (a := fun n => v (t (s₁ n))) (b := fun n => l (t (s₁ n) + M)) (hβl.comp hs₁.tendsto_atTop) fun n => ⟨hv _, hvl _⟩
    have ht₂ := ht₁.comp hs₂.tendsto_atTop
    simp only [hP0] at e1
    simp only [hP1] at e4
    have hx0 : x₀ = Q₁ a₁ := tendsto_nhds_unique (hx.comp ht₁) e1
    have hy0 : y₀ = Q₂ b₂ := tendsto_nhds_unique (hy.comp ht₂) e4
    have hb : Q₁ b₁ ∈ lsph 0 R := (HigherDimLQGMetric.DGZ.isClosed_lsph 0 R).mem_of_tendsto e2 (Eventually.of_forall fun n => hus _)
    have ha : Q₂ a₂ ∈ lsph 0 R := (HigherDimLQGMetric.DGZ.isClosed_lsph 0 R).mem_of_tendsto e3 (Eventually.of_forall fun n => hvs _)
    have hfin := join hJ hE hC hj' (fun i => hc (m + i)) (Nat.succ_pos k) hη hmono hQ₁ hQ₂ (hx0 ▸ hxy _ (.inl rfl)) (hy0 ▸ hxy _ (.inr rfl)) hb.2 ha.2
    rw [hx0, hy0]
    refine hfin.trans (add_le_add (mul_le_mul' le_rfl ((add_le_add hl₁ hl₂).trans ?_)) le_rfl)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)

/-- **the lower bound** -/
theorem low (hJ : StJ1c d) (hB : StJ19b d) (hd : 2 ≤ d) (h : Lim ψ 1 f D φ) (hS : SInf D.toExtMetric) {g : ℕ → C(Space d, ℝ)} {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) {B : ℝ} (hb : ∀ x, |g₀ x| ≤ B)
    {x y : ℕ → Space d} {x₀ y₀ : Space d} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) {c : ℝ} (hF : ∀ n, pathMet ψ (φ n + g n) (x n, y n) < ENNReal.ofReal c) : W ψ D.toExtMetric g₀ (x₀, y₀) ≤ ENNReal.ofReal c := by
  obtain ⟨C, hC⟩ := hS
  obtain ⟨j, hj, hc⟩ := extraction_of_frequently_atTop hC
  set C' := Real.exp (ψ * B) * (max C 0 * Real.exp (ψ * B)) with hC'
  have hC0 : 0 ≤ C' := by positivity
  have key := low_step hJ hB hd h hg hC0 hj (fun k => contact_W h.pos (reg h) hb (le_max_right C 0) ((hc k).mono (le_max_left _ _))) hx hy hF
  have t0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t1 : Tendsto (fun k : ℕ => 1 + 2 * C' / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have := (t0.const_mul (2 * C')).const_add 1
    simpa only [mul_zero, add_zero, mul_one_div, Nat.cast_add, Nat.cast_one] using this
  have t2 : Tendsto (fun k : ℕ => Real.exp (ψ * (3 * (1 / ((k : ℝ) + 1)))) * c) atTop (𝓝 c) := by
    have h1 : Continuous fun e : ℝ => Real.exp (ψ * (3 * e)) * c := by fun_prop
    have h2 := (h1.tendsto 0).comp t0
    simpa [Function.comp_def] using h2
  have t3 := (ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal t1) (.inl (by simp)) (ENNReal.tendsto_ofReal t2) (.inr (by simp))).add (ENNReal.tendsto_ofReal t0)
  rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, add_zero] at t3
  exact ge_of_tendsto' t3 key

end AlmostSureLFPP.Lcz
