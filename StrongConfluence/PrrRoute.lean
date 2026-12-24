import StrongConfluence.ChnMain
import StrongConfluence.AttTkt

/-!
# The short cut, part 1: the lattice route, one realization

* `chain_rep`: along a connected set `C` of the working cube the representatives of level `k` are joined by lattice paths of good sites which stay near `C`. Two representatives of points at distance `≤ 2^{-k}` are joined by a good
  route (`Lat.exists_good_route_of_near`); then `IsPreconnected.induction₂'`. No explicit path in the shell is needed.
* **`route_in`**: the points of two representatives over `C` are joined in every `V` which contains the cubes of radius `Π(k) 2^{-k}` around `C`, at the cost of the route. Each site is counted once.
* **`mid_route`**: `C` = the closed middle band of the shell `A(a,a+δ)`, connected for `d ≥ 2`; the form for the short cut.
* **`cross_le`**: `C` = the segment from `0` to `(b+1) e₀`; the crossing cost of `A(a,b)` is at most the cost of the route, if `Π(k) 2^{-k} < a` and `Π(k) 2^{-k} < 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Relation
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem StrongConfluence.Msh StrongConfluence.Usa StrongConfluence.Chn
open NonposCharge hiding cbox_mono isCompact_cbox
open NonposCharge.Proofs (supD supD_le_iff supD_lt_iff)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Prr

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}
variable {S : Setup K P} {R M L L' a δ u : ℝ} {k : ℕ} {ω : Ω}

omit [NeZero d] in
/-- a lattice path is a chain of steps in every set which contains it -/
theorem steps_of_list {B : Set (Zd d)} : ∀ (γ : List (Zd d)) {z w : Zd d}, γ.IsChain LAdj → γ.head? = some z → γ.getLast? = some w → (∀ y ∈ γ, y ∈ B) → ReflTransGen (StepIn B LAdj) z w
  | [], _, _, _, h, _, _ => by simp at h
  | [y], z, w, _, h, h', _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h h'
    subst h; subst h'; exact .refl
  | y :: y' :: l, z, w, hc, h, h', hB => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at h'
    exact .head ⟨hB y (by simp), hB y' (by simp), hc.1⟩ (steps_of_list (y' :: l) hc.2 rfl h' fun p hp => hB p (List.mem_cons_of_mem _ hp))

/-- the sites used: in the infinite good component, near `C` -/
def Tube (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R M L' : ℝ) (k : ℕ) (ω : Ω) (C : Set (Space d)) : Set (Zd d) :=
  {z | z ∈ Lat.infComp (goodX ξ q ρ D S R M L' k ω) ∧ ∃ c ∈ C, site k z ∈ cbox c ((4 * (k : ℝ) ^ 2 + 5) * 2⁻¹ ^ k)}

theorem rep_tube {C : Set (Space d)} {x : Space d} (hx : x ∈ C) {z : Zd d} (hz : IsRep ξ q ρ D S R M L' k ω x z) : z ∈ Tube ξ q ρ D S R M L' k ω C :=
  ⟨Lat.infComp_mono eligX_subset hz.1, x, hx, rad_mono x (by nlinarith [sq_nonneg (k : ℝ)]) hz.2⟩

/-- representatives of two near points -/
theorem step_rep (hd : 2 ≤ d) (hG : Lat.ClusterBound (goodX ξ q ρ D S R M L' k ω) (k ^ 2)) {C : Set (Space d)} {x y : Space d} (hx : x ∈ C) (hxy : y ∈ cbox x (2⁻¹ ^ k)) {z w : Zd d}
    (hz : IsRep ξ q ρ D S R M L' k ω x z) (hw : IsRep ξ q ρ D S R M L' k ω y w) : ReflTransGen (StepIn (Tube ξ q ρ D S R M L' k ω C) LAdj) z w := by
  have hzw : WithinInf ((2 * k ^ 2 + 3 : ℕ) : ℤ) z w := withinInf_of_site (k := k) fun i => by
    have h1 := hz.2 i; have h2 := hw.2 i; have h3 := hxy i
    have h4 := abs_sub_le (site k z i) (x i) (site k w i)
    have h5 := abs_sub_le (x i) (y i) (site k w i)
    rw [abs_sub_comm (x i) (y i), abs_sub_comm (y i) (site k w i)] at h5
    push_cast; linarith
  obtain ⟨γ, g1, g2, g3, -, -, g6⟩ := Lat.exists_good_route_of_near hd goodX_fin hG (Lat.infComp_mono eligX_subset hz.1) (Lat.infComp_mono eligX_subset hw.1) hzw
  refine steps_of_list γ g1 g2 g3 fun p hp => ⟨(g6 p hp).1, x, hx, ?_⟩
  have h1 := site_mem (g6 p hp).2 hz.2
  push_cast at h1
  exact rad_mono x (by linarith) h1

/-- **Representatives over a connected set are joined by good sites near this set.** -/
theorem chain_rep (hd : 2 ≤ d) (hG : Lat.ClusterBound (goodX ξ q ρ D S R M L' k ω) (k ^ 2)) (hE : Lat.ClusterBound (eligX ξ q ρ D S R M L' k ω) (k ^ 2)) {C : Set (Space d)} (hC : IsPreconnected C)
    {x y : Space d} (hx : x ∈ C) (hy : y ∈ C) {z w : Zd d} (hz : IsRep ξ q ρ D S R M L' k ω x z) (hw : IsRep ξ q ρ D S R M L' k ω y w) : ReflTransGen (StepIn (Tube ξ q ρ D S R M L' k ω C) LAdj) z w := by
  have key := hC.induction₂' (fun x y => ∀ z w, IsRep ξ q ρ D S R M L' k ω x z → IsRep ξ q ρ D S R M L' k ω y w → ReflTransGen (StepIn (Tube ξ q ρ D S R M L' k ω C) LAdj) z w) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 a b ha hb => by
      obtain ⟨p, hp⟩ := exists_rep hd hE y
      exact (h1 a p ha hp).trans (h2 p b hp hb)) hx hy
  · exact key z w hz hw
  · have h1 : ∀ᶠ y in 𝓝[C] x, y ∈ cbox x (2⁻¹ ^ k) := by
      have h2 : ∀ᶠ y in 𝓝 x, ∀ i, |y i - x i| < 2⁻¹ ^ k := Filter.eventually_all.2 fun i => by
        have h3 : Continuous fun y : Space d => |y i - x i| := by fun_prop
        exact h3.continuousAt.eventually (gt_mem_nhds (by simp))
      exact (h2.filter_mono nhdsWithin_le_nhds).mono fun y hy i => (hy i).le
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyC
    exact ⟨fun z w hz hw => step_rep hd hG hx hy hz hw, fun z w hz hw => step_rep hd hG hyC (fun i => by rw [abs_sub_comm]; exact hy i) hz hw⟩

/-- The right side of the cost of the route, before the division by `s_1(0)`: `(number of sites)·r^{ξq} e^{ξu} M` -/
def bnd (d : ℕ) (ξ q M L' u : ℝ) (k : ℕ) : ℝ := (2 * L' + 1) ^ d * 2 ^ (d * k) * ((2⁻¹ ^ k) ^ (ξ * q) * Real.exp (ξ * u) * M)

/-- **The route along a connected set.** -/
theorem route_in (hd : 2 ≤ d) (hR : 1 / 10 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L') (hI : Inside R L L' k) (hG : Lat.ClusterBound (goodX ξ q ρ D S R M L' k ω) (k ^ 2)) (hE : Lat.ClusterBound (eligX ξ q ρ D S R M L' k ω) (k ^ 2))
    (hc : CostAt ξ q ρ D S k ω) (hH : ∀ p ∈ cbox (0 : Space d) L', H S (2⁻¹ ^ k) ω p ≤ u) {C V : Set (Space d)} (hC : IsPreconnected C) (hCL : C ⊆ cbox (0 : Space d) L) (hV : ∀ c ∈ C, cbox c (Pol R k * 2⁻¹ ^ k) ⊆ V)
    {x y : Space d} (hx : x ∈ C) (hy : y ∈ C) {z w : Zd d} (hz : IsRep ξ q ρ D S R M L' k ω x z) (hw : IsRep ξ q ρ D S R M L' k ω y w) :
    intDist (nrm ξ ρ D (field S ω)).toExtMetric V (mpt ξ q ρ D S k z ω) (mpt ξ q ρ D S k w ω) ≤ ENNReal.ofReal (bnd d ξ q M L' u k) := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  obtain ⟨γ, g1, g2, g3, g4, g5⟩ := Lat.exists_nodup_list (rep_tube hx hz) (chain_rep hd hG hE hC hx hy hz hw)
  have hin : ∀ p ∈ γ, site k p ∈ cbox (0 : Space d) L' := fun p hp => by
    obtain ⟨-, c, hcC, h⟩ := g5 p hp
    exact inside_sub hI (hCL hcC) (rad_mono c (by unfold Pol; nlinarith) h)
  have h1 := route_cost (V := V ∩ cbox (0 : Space d) L') hc hR g1 g2 g3 (fun p hp => of_inside (g5 p hp).1.1 (hin p hp)) (fun p hp => by
    obtain ⟨-, c, hcC, h⟩ := g5 p hp
    have h2 : cbox (site k p) (R * 2⁻¹ ^ k) ⊆ cbox c (Pol R k * 2⁻¹ ^ k) := cbox_sub h (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by unfold Pol; nlinarith) hr.le)
    exact subset_inter (h2.trans (hV c hcC)) (h2.trans (inside_sub hI (hCL hcC)))) fun p hp => hH p hp.2
  refine (Tkt.intDist_anti inter_subset_left _ _).trans (h1.trans ?_)
  have hcard : (γ.length : ℝ) ≤ (2 * L' + 1) ^ d * 2 ^ (d * k) := by
    classical
    rw [← List.toFinset_card_of_nodup g4]
    exact (Nat.cast_le.2 (Finset.card_le_card fun p hp => mem_boxSites.2 (hin p (List.mem_toFinset.1 hp)))).trans (card_boxSites_le k (0 : Space d) hL)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))

/-! ### The middle band of the shell -/

omit [NeZero d] in
/-- the sup norm changes by at most the radius of a cube -/
theorem supD_near {c p : Space d} {s : ℝ} (hs : 0 ≤ s) (h : p ∈ cbox c s) : supD 0 p ≤ supD 0 c + s ∧ supD 0 c ≤ supD 0 p + s := by
  have h0 : ∀ v : Space d, 0 ≤ supD 0 v := fun v => NonposCharge.Proofs.supD_nonneg 0 v
  have h1 : ∀ v : Space d, ∀ i, |v i| ≤ supD 0 v := fun v i => by simpa using (supD_le_iff (z := (0 : Space d)) (h0 v)).1 le_rfl i
  constructor
  · refine (supD_le_iff (add_nonneg (h0 c) hs)).2 fun i => ?_
    rw [PiLp.zero_apply, sub_zero]
    have := abs_sub_le (p i) (c i) 0
    simp only [sub_zero] at this
    linarith [h1 c i, h i]
  · refine (supD_le_iff (add_nonneg (h0 p) hs)).2 fun i => ?_
    rw [PiLp.zero_apply, sub_zero]
    have := abs_sub_le (c i) (p i) 0
    simp only [sub_zero] at this
    rw [abs_sub_comm] at this
    linarith [h1 p i, h i]

/-- **The route in the middle of the shell** `A(a,a+δ)`, the form for the short cut. -/
theorem mid_route {σ : ℝ} (hd : 2 ≤ d) (hR : 1 / 10 ≤ R) (hM : 0 ≤ M) (ha : 0 < a) (hδ : 0 < δ) (hL : a + δ ≤ L) (hLL : L ≤ L') (h : Chained ξ q ρ D S R M L L' σ k ω) (hc : CostAt ξ q ρ D S k ω)
    (hbuf : 100 * (Pol R k * 2⁻¹ ^ k) ≤ δ) (hH : ∀ p ∈ cbox (0 : Space d) L', H S (2⁻¹ ^ k) ω p ≤ u)
    {x y : Space d} (hx : supD 0 x ∈ Att.midThird a (a + δ)) (hy : supD 0 y ∈ Att.midThird a (a + δ)) {z w : Zd d} (hz : IsRep ξ q ρ D S R M L' k ω x z) (hw : IsRep ξ q ρ D S R M L' k ω y w) :
    intDist (nrm ξ ρ D (field S ω)).toExtMetric (shl 0 1 a (a + δ)) (mpt ξ q ρ D S k z ω) (mpt ξ q ρ D S k w ω) ≤
      ENNReal.ofReal ((2 * L' + 1) ^ d * 2 ^ (d * k) * ((2⁻¹ ^ k) ^ (ξ * q) * Real.exp (ξ * u) * M)) := by
  have hp : 0 ≤ Pol R k * 2⁻¹ ^ k := mul_nonneg (by unfold Pol; positivity) (by positivity)
  have hmem : ∀ c : Space d, c ∈ cshl (0 : Space d) 1 (a + δ / 3) (a + 2 * δ / 3) ↔ supD 0 c ∈ Att.midThird a (a + δ) := fun c => by
    rw [mem_cshl one_pos (by positivity) (by positivity), one_mul, one_mul, Att.midThird, add_sub_cancel_left]; rfl
  refine route_in hd hR hM (by linarith) h.inside h.clusters_good h.clusters_elig hc hH (isConnected_cshl hd 0 one_pos (by positivity) (by linarith)).isPreconnected
    (fun c hc => ?_) (fun c hc p hp' => ?_) ((hmem x).2 hx) ((hmem y).2 hy) hz hw
  · rw [mem_cshl one_pos (by positivity) (by positivity), one_mul, one_mul] at hc
    exact (supD_le_iff (by linarith)).1 (by linarith [hc.2])
  · rw [mem_cshl one_pos (by positivity) (by positivity), one_mul, one_mul] at hc
    have h1 := supD_near hp hp'
    rw [mem_shl one_pos ha.le (by positivity), one_mul, one_mul]
    constructor <;> linarith [hc.1, hc.2, h1.1, h1.2]

/-! ### A crossing -/

/-- **The upper bound for the crossing cost**: a route along the segment from `0` to `(b+1) e₀`, trimmed. -/
theorem cross_le {σ b : ℝ} (hd : 2 ≤ d) (hreg : Tkt.Reg (nrm ξ ρ D (field S ω)).toExtMetric) (hR : 1 / 10 ≤ R) (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b) (hL : b + 1 ≤ L) (hLL : L ≤ L') (h : Chained ξ q ρ D S R M L L' σ k ω)
    (hc : CostAt ξ q ρ D S k ω) (hbuf : Pol R k * 2⁻¹ ^ k ≤ a) (hbuf' : Pol R k * 2⁻¹ ^ k ≤ 1) (hH : ∀ p ∈ cbox (0 : Space d) L', H S (2⁻¹ ^ k) ω p ≤ u) :
    Tkt.shCross (nrm ξ ρ D (field S ω)).toExtMetric 0 1 a b ≤ ENNReal.ofReal (bnd d ξ q M L' u k) := by
  have hb := ha.trans hab
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  let i₀ : Fin d := ⟨0, by omega⟩
  let f : ℝ → Space d := fun t => EuclideanSpace.single i₀ t
  have hf : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    by_cases hi : i = i₀
    · subst hi; simpa using continuous_id'
    · simpa [Pi.single_apply, hi] using continuous_const
  have hC : IsPreconnected (f '' Icc 0 (b + 1)) := isPreconnected_Icc.image f hf.continuousOn
  have h0 : (0 : ℝ) ∈ Icc 0 (b + 1) := ⟨le_rfl, by linarith⟩
  have h1 : b + 1 ∈ Icc 0 (b + 1) := ⟨by linarith, le_rfl⟩
  obtain ⟨z, hz⟩ := h.exists_rep (f 0)
  obtain ⟨w, hw⟩ := h.exists_rep (f (b + 1))
  have h2 := route_in (V := univ) hd hR hM (by linarith) h.inside h.clusters_good h.clusters_elig hc hH hC (by
    rintro _ ⟨t, ht, rfl⟩ i
    rw [PiLp.zero_apply, sub_zero]
    by_cases hi : i = i₀
    · subst hi; simp only [f, PiLp.single_apply, ite_true, abs_of_nonneg ht.1]; linarith [ht.2]
    · simp only [f, PiLp.single_apply, hi, ite_false, abs_zero]; linarith) (fun _ _ => subset_univ _) (mem_image_of_mem f h0) (mem_image_of_mem f h1) hz hw
  have near : ∀ {x : Space d} {p : Zd d}, IsRep ξ q ρ D S R M L' k ω x p → mpt ξ q ρ D S k p ω ∈ cbox x (Pol R k * 2⁻¹ ^ k) := fun {x p} hp =>
    cbox_sub hp.2 (b := R * 2⁻¹ ^ k) (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by unfold Pol; nlinarith [Nat.cast_nonneg (α := ℝ) k]) hr.le) (mpt_mem' S hR k p ω)
  refine le_of_forall_gt fun c hc' => ?_
  obtain ⟨Q, ℓ, hQ, hQ0, hQ1, hlt⟩ := Tkt.exists_arc_lt (h2.trans_lt hc')
  obtain ⟨s, t, hs, -, ht, hcr⟩ := Tkt.exists_shCrossing (z := (0 : Space d)) (r := 1) (a := a) (b := b) hreg hQ.isCurve (by rw [hQ.len]; exact ENNReal.ofReal_ne_top) one_pos ha hab
    (by
      rw [hQ0, one_mul]; intro i
      have h3 := near hz i
      have h4 : f 0 i = 0 := by simp [f]
      rw [h4] at h3; rw [PiLp.zero_apply]; exact h3.trans hbuf)
    (by
      rw [hQ1, one_mul]; intro hmem
      have h3 := abs_le.1 (near hw i₀)
      have h4 : f (b + 1) i₀ = b + 1 := by simp [f]
      have h5 := abs_lt.1 (hmem i₀)
      rw [h4] at h3; rw [PiLp.zero_apply, sub_zero] at h5
      linarith [h3.1, h5.2])
  refine (Tkt.IsCrossing.cross_le hcr).trans_lt (lt_of_le_of_lt ?_ hlt)
  rw [← hQ.len]
  exact eVariationOn.mono _ (Icc_subset_Icc hs ht)

end StrongConfluence.Prr
