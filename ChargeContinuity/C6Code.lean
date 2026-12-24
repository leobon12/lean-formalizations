import ChargeContinuity.C6Grad
import ChargeContinuity.A5Pen
import ChargeContinuity.A5Skel

/-!
# `C6`, part 3: competitors as codes

A code of a graph is a number `n` and a sequence of pairs (path on `[0,1]`, its length), of which the first `n` count: `Code d`, a standard Borel space. `gr c` is the graph of `c`.
* `isClosed_preconn`: "the union of finitely many paths is connected" is closed in the paths;
* `measurableSet_VB`: "`c` is a competitor for the state `x`" is a Borel set of `(x,c)`; `isGr_of_mem`; `exists_mem`: every competitor has a code with the same objective.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open HigherDimLQGMetric NonposCharge
open NonposCharge.Proofs.Mean (Fld kf)
open ChargeContinuity.A5
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal unitInterval

namespace ChargeContinuity.C6
variable {d : ℕ}

/-! ### Connected unions -/

theorem isClosed_preconn {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι] : IsClosed {f : ι → C(I, X) | IsPreconnected (⋃ i, range (f i))} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro f hf
  have hK : IsCompact (⋃ i, range (f i)) := isCompact_iUnion fun i => isCompact_range (f i).continuous
  set K := ⋃ i, range (f i) with hKe
  rw [mem_compl_iff, mem_ofPred_eq, isPreconnected_iff_subset_of_disjoint_closed] at hf
  push Not at hf
  obtain ⟨a, b, ha, hb, hab, hd, hna, hnb⟩ := hf
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := SeparatedNhds.of_isCompact_isCompact (hK.inter_right ha) (hK.inter_right hb)
    (disjoint_left.2 fun x h1 h2 => (hd ▸ (⟨h1.1, h1.2, h2.2⟩ : x ∈ K ∩ (a ∩ b)) : x ∈ (∅ : Set X)))
  obtain ⟨p, hpK, hpa⟩ := not_subset.1 hna
  obtain ⟨q, hqK, hqb⟩ := not_subset.1 hnb
  have hp : p ∈ v := hbv ⟨hpK, (hab hpK).resolve_left hpa⟩
  have hq : q ∈ u := hau ⟨hqK, (hab hqK).resolve_right hqb⟩
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hpK
  obtain ⟨j, r, rfl⟩ := mem_iUnion.1 hqK
  have h1 : ∀ k, ∀ᶠ g : ι → C(I, X) in 𝓝 f, MapsTo (g k) univ (u ∪ v) := fun k =>
    ((continuous_apply k).tendsto f).eventually (ContinuousMap.eventually_mapsTo isCompact_univ (hu.union hv) fun t _ => by
      have ht : f k t ∈ K := mem_iUnion.2 ⟨k, mem_range_self t⟩
      exact (hab ht).imp (fun h => hau ⟨ht, h⟩) fun h => hbv ⟨ht, h⟩)
  have h2 : ∀ᶠ g : ι → C(I, X) in 𝓝 f, g i s ∈ v := ((by fun_prop : Continuous fun g : ι → C(I, X) => g i s).tendsto f).eventually (hv.mem_nhds hp)
  have h3 : ∀ᶠ g : ι → C(I, X) in 𝓝 f, g j r ∈ u := ((by fun_prop : Continuous fun g : ι → C(I, X) => g j r).tendsto f).eventually (hu.mem_nhds hq)
  filter_upwards [eventually_all.2 h1, h2, h3] with g h1 h2 h3 hg
  rw [mem_ofPred_eq, isPreconnected_iff_subset_of_disjoint] at hg
  have h4 := hg u v hu hv (iUnion_subset fun k => by rintro _ ⟨t, rfl⟩; exact h1 k (mem_univ t)) (by rw [huv.inter_eq, inter_empty])
  rcases h4 with h4 | h4
  · exact disjoint_left.1 huv (h4 (mem_iUnion.2 ⟨i, mem_range_self s⟩)) h2
  · exact disjoint_left.1 huv h3 (h4 (mem_iUnion.2 ⟨j, mem_range_self r⟩))

/-! ### Codes -/

/-- codes of graphs -/
abbrev Code (d : ℕ) : Type := ℕ × (ℕ → C(I, Space d) × ℝ)

/-- the graph of a code -/
def gr (c : Code d) : Gr d := ⟨c.1, fun i => ext (c.2 i).1, fun _ => 0, fun _ => 1⟩

theorem image_ext (f : C(I, Space d)) : ext f '' Icc 0 1 = range f := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, (IccExtend_of_mem _ _ hr).symm⟩
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, IccExtend_val _ _ r⟩

theorem gr_im (c : Code d) : (gr c).im = ⋃ i : Fin c.1, range (c.2 i).1 := iUnion_congr fun i => image_ext (c.2 i).1

/-- a function of a state and a code is measurable, if it is for every number of paths -/
theorem measurable_code {Z γ : Type*} [MeasurableSpace Z] [MeasurableSpace γ] {f : Z × Code d → γ} (h : ∀ n, Measurable fun q : Z × (ℕ → C(I, Space d) × ℝ) => f (q.1, (n, q.2))) : Measurable f := by
  have h1 : Measurable fun p : (Z × (ℕ → C(I, Space d) × ℝ)) × ℕ => f (p.1.1, (p.2, p.1.2)) := measurable_from_prod_countable_left h
  exact h1.comp (by fun_prop : Measurable fun q : Z × Code d => ((q.1, q.2.2), q.2.1))

theorem measurableSet_code {Z : Type*} [MeasurableSpace Z] {B : Set (Z × Code d)} (h : ∀ n, MeasurableSet {q : Z × (ℕ → C(I, Space d) × ℝ) | (q.1, (n, q.2)) ∈ B}) : MeasurableSet B := by
  have h1 : MeasurableSet {p : (Z × (ℕ → C(I, Space d) × ℝ)) × ℕ | (p.1.1, (p.2, p.1.2)) ∈ B} := by
    have h2 : {p : (Z × (ℕ → C(I, Space d) × ℝ)) × ℕ | (p.1.1, (p.2, p.1.2)) ∈ B} = ⋃ n, {q : Z × (ℕ → C(I, Space d) × ℝ) | (q.1, (n, q.2)) ∈ B} ×ˢ {n} := by
      ext ⟨q, n⟩; simp
    rw [h2]
    exact MeasurableSet.iUnion fun n => (h n).prod (measurableSet_singleton n)
  exact h1.preimage (by fun_prop : Measurable fun q : Z × Code d => ((q.1, q.2.2), q.2.1))

/-- **the competitors as codes**, for the states in `R` -/
def VB (Q : Par d) (R : Set (St d)) : Set (St d × Code d) :=
  {q | q.1 ∈ R ∧ (∀ i : Fin q.2.1, IsCode (fun p => Q.D q.1.1 p) (q.2.2 i).1 (q.2.2 i).2 ∧ ∀ r, (q.2.2 i).1 r ∈ V3 d) ∧ IsConnected (⋃ i : Fin q.2.1, range (q.2.2 i).1)}

variable {Q : Par d} {R : Set (St d)}

theorem measurableSet_VB (hQ : Measurable Q.D) (hR : MeasurableSet R) : MeasurableSet (VB Q R) := by
  refine measurableSet_code fun n => ?_
  have hf : ∀ i : ℕ, Measurable fun q : St d × (ℕ → C(I, Space d) × ℝ) => (q.2 i).1 := fun i => by fun_prop
  have hl : ∀ i : ℕ, Measurable fun q : St d × (ℕ → C(I, Space d) × ℝ) => (q.2 i).2 := fun i => by fun_prop
  have hM : Measurable fun q : St d × (ℕ → C(I, Space d) × ℝ) => Q.D q.1.1 := hQ.comp (by fun_prop)
  have e1 : MeasurableSet {q : St d × (ℕ → C(I, Space d) × ℝ) | ∀ i : Fin n, IsCode (fun p => Q.D q.1.1 p) (q.2 i).1 (q.2 i).2 ∧ ∀ r, (q.2 i).1 r ∈ V3 d} := by
    have h1 : MeasurableSet (⋂ i : Fin n, {q : St d × (ℕ → C(I, Space d) × ℝ) | IsCode (fun p => Q.D q.1.1 p) (q.2 i).1 (q.2 i).2 ∧ ∀ r, (q.2 i).1 r ∈ V3 d}) :=
      MeasurableSet.iInter fun i => (measurableSet_isCode (rdist_metric hM) (hf i) (hl i)).inter (measurableSet_mapsTo_open Metric.isOpen_ball (hf i))
    convert h1 using 1
    ext q; simp only [mem_iInter]; rfl
  have e2 : MeasurableSet {q : St d × (ℕ → C(I, Space d) × ℝ) | IsConnected (⋃ i : Fin n, range (q.2 i).1)} := by
    have h1 : MeasurableSet {f : Fin n → C(I, Space d) | IsPreconnected (⋃ i, range (f i))} := isClosed_preconn.measurableSet
    have h2 : MeasurableSet {q : St d × (ℕ → C(I, Space d) × ℝ) | IsPreconnected (⋃ i : Fin n, range (q.2 i).1)} :=
      h1.preimage (measurable_pi_iff.2 fun i => hf i : Measurable fun (q : St d × (ℕ → C(I, Space d) × ℝ)) (i : Fin n) => (q.2 i).1)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · convert MeasurableSet.empty using 1
      ext q
      refine iff_of_false (fun h => ?_) (notMem_empty _)
      obtain ⟨y, hy⟩ := IsConnected.nonempty h
      obtain ⟨i, -⟩ := mem_iUnion.1 hy
      exact i.elim0
    · convert h2 using 1
      ext q
      exact ⟨fun h => IsConnected.isPreconnected h, fun h => ⟨⟨_, mem_iUnion.2 ⟨⟨0, hn⟩, mem_range_self 0⟩⟩, h⟩⟩
  exact (hR.preimage measurable_fst).inter (e1.inter e2)

/-- a code in `VB` is a competitor -/
theorem isGr_of_mem {q : St d × Code d} (h : q ∈ VB Q R) : IsGr (Q.E q.1) (V3 d) (gr q.2) := by
  obtain ⟨-, h1, h2⟩ := h
  refine ⟨fun i => IsCode.isPath (D := Q.E q.1) (h1 i).1, fun i => ?_, ?_, ?_⟩
  · exact ((q.2.2 i).1.continuous.Icc_extend' (h := zero_le_one)).continuousOn
  · rw [gr_im]; exact iUnion_subset fun i => by rintro _ ⟨r, rfl⟩; exact (h1 i).2 r
  · rw [gr_im]; exact h2

/-- every path has a code with the same image and the same weighted length -/
theorem exists_code_im {D : ExtMetric (Space d)} {w : Space d → ℝ} {U : Set (Space d)} (hD : Reg D) (hw : ContinuousOn w U) {P : ℝ → Space d} {u v : ℝ} (hP : IsPath D P u v) (hU : MapsTo P (Icc u v) U) :
    ∃ (f : C(I, Space d)) (ℓ : ℝ), IsCode (fun p => D p) f ℓ ∧ range f = P '' Icc u v ∧ wlen D w (ext f) 0 1 = wlen D w P u v := by
  rcases hP.curve.1.eq_or_lt with rfl | huv
  · obtain ⟨f, ℓ, hf, hfU, h0, -, hc⟩ := exists_code_wlen hD hw hP hU
    have hu : P u ∈ U := hU (left_mem_Icc.2 le_rfl)
    have hcst := isCode_const D (P u)
    have h0 : ∀ {R : ℝ → Space d} {a b : ℝ} (h : IsPath D R a b), D.len R a b = 0 → wlen D w R a b = 0 := fun {R a b} h hL => by
      rw [wlen, dite_eq_left h, NonposCharge.arcIntegral]
      have h1 : curveArclengthMeasure (D.pt ∘ R) h.curve.1 h.curve.2 h.finite = 0 := by
        exact Measure.measure_univ_eq_zero.1 ((curveArclengthMeasure_univ (D.pt ∘ R) h.curve.1 h.curve.2 h.finite).trans hL)
      rw [h1, lintegral_zero_measure]
    refine ⟨ContinuousMap.const I (P u), 0, hcst, ?_, ?_⟩
    · rw [Icc_self, image_singleton]; exact range_const
    · rw [h0 hcst.isPath (by rw [hcst.len_total, ENNReal.ofReal_zero]), h0 hP]
      exact eVariationOn.subsingleton _ (by rw [Icc_self]; exact subsingleton_singleton)
  · obtain ⟨f, φ, hf, hφ, him, hφu, hφv, hPf, -⟩ := exists_code hD huv hP.curve hP.finite
    have hr : range f = P '' Icc u v := by
      rw [← image_ext, ← him, image_image]
      exact image_congr fun r hr => (hPf hr).symm
    have hfU : ∀ r, f r ∈ U := fun r => by
      have h1 : f r ∈ P '' Icc u v := hr ▸ mem_range_self r
      obtain ⟨s, hs, h2⟩ := h1
      exact h2 ▸ hU hs
    refine ⟨f, _, hf, hr, ?_⟩
    rw [wlen_code hD hw hf hfU, wlen_eq_weightedLen hD hw hP hU, S17.weightedLen_eq_weightedLengthWith, cWLen]
    have h2 := weightedLengthWith_comp (fun x y => D (x, y)) w (ext f) huv.le (continuousOn_of_mono huv.le hφ him) hφ
    rw [hφu, hφv] at h2
    rw [← h2]
    refine partitionSup_congr fun s t hs hst ht => ?_
    have hsub : Icc s t ⊆ Icc u v := Icc_subset_Icc hs ht
    refine congrArg₂ (· * ·) (infAlong_congr fun r hr => by rw [hPf (hsub hr)]) (partitionSup_congr fun a b ha hab hb => ?_)
    rw [hPf (hsub ⟨ha, hab.trans hb⟩), hPf (hsub ⟨ha.trans hab, hb⟩)]

theorem mass_univ_eq {D : ExtMetric (Space d)} {w : Space d → ℝ} (hD : Reg D) {V : Set (Space d)} {G : Gr d} (h : IsGr D V G) : G.mass D w univ = ∑ i, wlen D w (G.P i) (G.u i) (G.v i) := by
  rw [Gr.mass, Measure.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => C3.pathMeas_univ hD (h.path i)

/-- **every competitor has a code with the same objective** -/
theorem exists_mem {x : St d} (hx : x ∈ R) (hD : Reg (Q.E x)) (hw : ContinuousOn Q.w (V3 d)) {G : Gr d} (hG : IsGr (Q.E x) (V3 d) G) : ∃ c : Code d, (x, c) ∈ VB Q R ∧ Q.obj x (gr c) = Q.obj x G := by
  have h1 := fun i => exists_code_im hD hw (hG.path i) (mapsTo_of_isGr hG i)
  choose f ℓ hf hr hl using h1
  let c : Code d := (G.n, fun i => if h : i < G.n then (f ⟨i, h⟩, ℓ ⟨i, h⟩) else (ContinuousMap.const I 0, 0))
  have hc : ∀ i : Fin G.n, c.2 i = (f i, ℓ i) := fun i => dite_eq_left i.2
  have him : (⋃ i : Fin G.n, range (c.2 i).1) = G.im := iUnion_congr fun i => by rw [hc i]; exact hr i
  have hm : (x, c) ∈ VB Q R := by
    refine ⟨hx, fun i => ?_, ?_⟩
    · have h2 := hc i
      change IsCode (fun p => Q.D x.1 p) (c.2 i).1 (c.2 i).2 ∧ ∀ r, (c.2 i).1 r ∈ V3 d
      rw [h2]
      refine ⟨hf i, fun r => ?_⟩
      have h3 : f i r ∈ G.P i '' Icc (G.u i) (G.v i) := hr i ▸ mem_range_self r
      exact hG.sub (mem_iUnion.2 ⟨i, h3⟩)
    · change IsConnected (⋃ i : Fin G.n, range (c.2 i).1)
      rw [him]; exact hG.conn
  refine ⟨c, hm, ?_⟩
  have h4 : (gr c).im = G.im := (gr_im c).trans him
  rw [Par.obj, Par.obj, h4, mass_univ_eq hD (isGr_of_mem hm), mass_univ_eq hD hG]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change wlen (Q.E x) Q.w (ext (c.2 (i : Fin G.n)).1) 0 1 = _
  rw [hc i]; exact hl i

end ChargeContinuity.C6
