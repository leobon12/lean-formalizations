import NonposCharge.Proofs.S16Lnk
import NonposCharge.Proofs.S11CntA
import NonposCharge.Proofs.S12CloC

/-!
# Theorem 13.8 (`thm:exist`), part A: finite distances between balls, for certified labels

`IsBallFinite D`: in every connected open `U`, some points close to `z₁` and `z₂` have finite distance `D(·,·;U)`.
`ballFinite_of_labels`: this follows from certified labels at all large scales. In the ring of a certified label the finite points are dense, and two of them have finite distance in the ring (Lemma 11.10(b)); a point is finite or not
independently of the label. A minimal finite cover of a path from `z₁` to `z₂` by the cubes of certified labels gives a chain of rings, in which neighbors meet.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Exi13

variable {d : ℕ}

private theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

/-- The conclusion for (A5s): cubes `C°_ϱ(z₁)` and `C°_ϱ(z₂)` have finite distance in `U`. -/
def IsBallFinite (D : ExtMetric (Space d)) : Prop :=
  ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ z₁ ∈ U, ∀ z₂ ∈ U, ∀ ϱ : ℝ, 0 < ϱ →
    ∃ x ∈ obox z₁ ϱ, ∃ y ∈ obox z₂ ϱ, intDist D U x y < ∞

/-- The finite points of the fields and of a label are the same. -/
theorem label_of_isFinitePt {ξ q : ℝ} {η : ℕ → Space d → ℝ} {z : Space d} {j : ℕ} {x : Space d}
    (h : IsFinitePt ξ q η (z + (2 : ℝ) ^ (-(j : ℝ)) • x)) : IsFinitePt ξ q (labelEta η z j) x := by
  set y := z + (2 : ℝ) ^ (-(j : ℝ)) • x with hy
  set c : ℝ := (2 : ℝ) ^ (-((-(ξ * q) + 1 / 20) * (j : ℝ))) * Real.exp (-(ξ * η j z)) with hc
  have hc0 : 0 ≤ c := mul_nonneg (tpos _).le (Real.exp_pos _).le
  have h1 : gFun ξ q (labelEta η z j) ⊤ 0 x ≤ ENNReal.ofReal c * gFun ξ q η ⊤ 0 y := by
    rw [gFun, gFun, ← ENNReal.tsum_mul_left]
    refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective j) _)
    refine tsum_congr fun i => ?_
    rw [ite_eq_left ⟨Nat.zero_le _, le_top⟩, ite_eq_left ⟨Nat.zero_le _, le_top⟩, ← ENNReal.ofReal_mul hc0]
    congr 1
    rw [labelEta, ← hy, hc, Nat.cast_add, mul_add, Real.rpow_add (by norm_num), mul_sub, sub_eq_add_neg, Real.exp_add, Real.rpow_neg (by norm_num)]
    have := (tpos ((-(ξ * q) + 1 / 20) * (j : ℝ))).ne'
    field_simp
  exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

/-- The open ring of the label `(z_j(x),j)`. -/
def ring (x : Space d) (j : ℕ) : Set (Space d) := affE (twoPow (-(j : ℝ))) (centerAt j x) '' interior annA

theorem isOpen_ring (x : Space d) (j : ℕ) : IsOpen (ring x j) := Clo12.isOpen_image_affE _ _ isOpen_interior

theorem mem_ring {x p : Space d} {j : ℕ} (h1 : p ∈ obox (centerAt j x) (16 * (2 : ℝ) ^ (-(j : ℝ)))) (h2 : p ∉ cbox (centerAt j x) (1 / 16 * (2 : ℝ) ^ (-(j : ℝ)))) :
    p ∈ ring x j := by
  obtain ⟨v, rfl⟩ := (affE (twoPow (-(j : ℝ))) (centerAt j x)).surjective p
  refine mem_image_of_mem _ (interior_maximal (s := (annA : Set (Space d))) (t := obox 0 16 \ cbox 0 (1 / 16)) ?_
    ((HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (HigherDimLFPP.DGZ.isClosed_cbox _ _)) ⟨affE_mem_obox.1 h1, fun h => h2 (affE_mem_cbox.2 h)⟩)
  exact fun w hw => ⟨fun i => (hw.1 i).le, fun h => hw.2 fun i => (h i).le⟩

theorem ring_sub (x : Space d) (j : ℕ) : ring x j ⊆ cbox (centerAt j x) (16 * (2 : ℝ) ^ (-(j : ℝ))) := by
  rintro _ ⟨v, hv, rfl⟩
  exact affE_mem_cbox (r := twoPow (-(j : ℝ))).2 (interior_subset hv).1

variable {ξ q : ℝ} {L : ℕ} {κ : ℕ → PosReal} {f : ℕ → Space d → ℝ} {D : ExtMetric (Space d)}

theorem ring_finite (hd : 2 ≤ d) {x : Space d} {j : ℕ} (h : LabelCertified ξ q κ κ f D D L ⊤ (centerAt j x) j) {p p' : Space d}
    (hp : p ∈ ring x j) (hp' : p' ∈ ring x j) (hf : IsFinitePt ξ q f p) (hf' : IsFinitePt ξ q f p') : intDist D (ring x j) p p' < ∞ := by
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨v', hv', rfl⟩ := hp'
  have h1 := intDist_finite_points h isOpen_interior (Cnt.isConnected_interior_annA hd) interior_subset hv hv' (label_of_isFinitePt hf) (label_of_isFinitePt hf')
  rw [labelMet, affMet_intDist] at h1
  refine lt_top_iff_ne_top.2 fun h2 => h1.ne ?_
  unfold ring at h2
  rw [h2]
  exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (Subtype.prop _)).ne'

theorem ring_dense (hd : 0 < d) (hξ : 0 < ξ) (hD : IsLocallyRegular D) {x : Space d} {j : ℕ} (h : LabelCertified ξ q κ κ f D D L ⊤ (centerAt j x) j)
    {V : Set (Space d)} (hV : IsOpen V) (hne : (V ∩ ring x j).Nonempty) : ∃ p ∈ V ∩ ring x j, IsFinitePt ξ q f p := by
  obtain ⟨_, hpV, v, hv, rfl⟩ := hne
  obtain ⟨w, hw, hf⟩ := exists_finite_point hd hξ (affMet_isLocallyRegular hD _ _ (centerAt j x)) h
    ((hV.preimage (Clo12.continuous_affE (twoPow (-(j : ℝ))) (centerAt j x))).inter isOpen_interior) ⟨v, hpV, hv⟩ (inter_subset_right.trans interior_subset)
  exact ⟨_, ⟨hw.1, mem_image_of_mem _ hw.2⟩, isFinitePt_of_label hf⟩

/-- Two cubes of labels which meet, the smaller one not inside the larger one: the rings meet. -/
theorem rings_meet {x y : Space d} {j k : ℕ} (hjk : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (-(j : ℝ)))
    (hm : (obox (centerAt j x) (4 * (2 : ℝ) ^ (-(j : ℝ))) ∩ obox (centerAt k y) (4 * (2 : ℝ) ^ (-(k : ℝ)))).Nonempty)
    (hn : ¬ obox (centerAt k y) (4 * (2 : ℝ) ^ (-(k : ℝ))) ⊆ obox (centerAt j x) (4 * (2 : ℝ) ^ (-(j : ℝ)))) : (ring x j ∩ ring y k).Nonempty := by
  have hr := tpos (-(j : ℝ))
  have hs := tpos (-(k : ℝ))
  obtain ⟨w, hw, hw'⟩ := hm
  obtain ⟨u, hu, hu'⟩ := not_subset.1 hn
  set a : Space d := centerAt j x
  set b : Space d := centerAt k y
  set r := (2 : ℝ) ^ (-(j : ℝ))
  set s := (2 : ℝ) ^ (-(k : ℝ))
  have hab : ∀ i, |b i - a i| < 4 * r + 4 * s := fun i => by
    have h1 := abs_lt.1 (hw i); have h2 := abs_lt.1 (hw' i)
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨i, hi⟩ := not_forall.1 hu'
  have hi1 : 4 * r - 4 * s < |b i - a i| := by
    have h1 := hu i
    have h2 := abs_sub_le (u i) (b i) (a i)
    linarith [not_lt.1 hi]
  have key : ∀ t : ℝ, |t| = s → |(b i - a i) + t| = |b i - a i| + s → (ring x j ∩ ring y k).Nonempty := fun t ht ht' => by
    set p : Space d := b + EuclideanSpace.single i t with hp
    have hpi : p i = b i + t := by simp [hp]
    have hpk : ∀ k, k ≠ i → p k = b k := fun k hk => by simp [hp, hk]
    have e1 : |p i - a i| = |b i - a i| + s := by rw [hpi, ← ht']; congr 1; ring
    have e2 : |p i - b i| = s := by rw [hpi, ← ht]; congr 1; ring
    refine ⟨p, mem_ring (fun l => ?_) (fun h => ?_), mem_ring (fun l => ?_) (fun h => ?_)⟩
    · by_cases hl : l = i
      · subst hl; linarith [hab l]
      · rw [hpk l hl]; linarith [hab l]
    · have := h i; linarith
    · by_cases hl : l = i
      · subst hl; linarith
      · rw [hpk l hl, sub_self, abs_zero]; linarith
    · have := h i; linarith
  rcases le_total 0 (b i - a i) with h | h
  · exact key s (abs_of_pos hs) (by rw [abs_of_nonneg h, abs_of_nonneg (by linarith)])
  · exact key (-s) (by rw [abs_neg, abs_of_pos hs]) (by rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]; ring)

theorem iD_tri (D : ExtMetric (Space d)) (U : Set (Space d)) (x y z : Space d) : intDist D U x z ≤ intDist D U x y + intDist D U y z := internalEDist_triangle _ _ _ _

theorem iD_symm (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : intDist D U x y = intDist D U y x := internalEDist_comm _ _ _

/-- Certified labels at all large scales give finite distances between cubes in every connected open set. -/
theorem ballFinite_of_labels (hd : 3 ≤ d) (hξ : 0 < ξ) (hD : IsLocallyRegular D) (h : S16Lnk.GoodLabels ξ q L κ f D) : IsBallFinite D := by
  classical
  intro U hU hUc z₁ hz₁ z₂ hz₂ ϱ hϱ
  obtain ⟨γ, hγ⟩ := (hU.isConnected_iff_isPathConnected.1 hUc).joinedIn z₁ hz₁ z₂ hz₂
  set A : Set (Space d) := range γ with hA
  have hAc : IsCompact A := isCompact_range γ.continuous
  have hAp : IsPreconnected A := isPreconnected_range γ.continuous
  have hz₁A : z₁ ∈ A := ⟨0, γ.source⟩
  have hz₂A : z₂ ∈ A := ⟨1, γ.target⟩
  obtain ⟨δ, hδ, h1⟩ := hAc.exists_thickening_subset_open hU (range_subset_iff.2 hγ)
  obtain ⟨σ, hσ, h2⟩ := exists_obox_sub (d := d) hδ
  obtain ⟨R, -, hAR⟩ := Con12.exists_cbox_of_compact hAc
  have hpow : Tendsto (fun J : ℕ => 32 * (2 : ℝ) ^ (-(J : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 32
    rw [mul_zero] at h1
    refine h1.congr fun J => ?_
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := (h.and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop R).and (hpow.eventually (gt_mem_nhds (lt_min hϱ hσ))))).exists
  -- a certified label at every point of the path
  have hex : ∀ x : Space d, ∃ j : ℕ, J ≤ j ∧ (x ∈ A → LabelCertified ξ q κ κ f D D L ⊤ (centerAt j x) j) := fun x => by
    by_cases hx : x ∈ A
    · by_contra hcon
      push Not at hcon
      have h3 := hJ1 x fun i => (hAR hx i).trans hJ2
      have h4 : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ f D D L ⊤ (centerAt j x) j} = ↑(Finset.Icc J (2 * J)) := by
        ext j
        simp only [mem_ofPred_eq, Finset.coe_Icc, mem_Icc]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (hcon j h.1).2⟩⟩
      rw [h4, Set.ncard_coe_finset, Nat.card_Icc, show 2 * J + 1 - J = J + 1 by omega] at h3
      push_cast at h3
      linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
    · exact ⟨J, le_rfl, fun h => absurd h hx⟩
  choose j hj hcert using hex
  have hsm : ∀ x, 32 * (2 : ℝ) ^ (-(j x : ℝ)) < min ϱ σ := fun x => by
    have : (J : ℝ) ≤ j x := by exact_mod_cast hj x
    have h3 : (2 : ℝ) ^ (-(j x : ℝ)) ≤ (2 : ℝ) ^ (-(J : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  let Q : Space d → Set (Space d) := fun x => obox (centerAt (j x) x) (4 * (2 : ℝ) ^ (-(j x : ℝ)))
  have hQo : ∀ x, IsOpen (Q x) := fun x => HigherDimLFPP.DGZ.isOpen_obox _ _
  have hxQ : ∀ x, x ∈ Q x := fun x i => by
    have := centerAt_near' (j x) x i
    linarith [tpos (-(j x : ℝ))]
  have hRU : ∀ x ∈ A, ring x (j x) ⊆ U := fun x hx p hp => h1 (Metric.mem_thickening_iff.2 ⟨x, hx, h2 x p fun i => by
    have h3 := ring_sub x (j x) hp i
    have h4 := centerAt_near' (j x) x i
    rw [abs_sub_comm] at h4
    have h5 := abs_sub_le (p i) (centerAt (j x) x i) (x i)
    linarith [tpos (-(j x : ℝ)), hsm x, min_le_right ϱ σ]⟩)
  -- a cover with the smallest number of members
  obtain ⟨t₀, ht₀, ht₀'⟩ := hAc.elim_nhds_subcover Q fun x _ => (hQo x).mem_nhds (hxQ x)
  obtain ⟨t, ⟨htA, htc⟩, hmin⟩ := (measure (fun t : Finset (Space d) => t.card)).wf.has_min {t | (∀ x ∈ t, x ∈ A) ∧ A ⊆ ⋃ x ∈ t, Q x} ⟨t₀, ht₀, ht₀'⟩
  have hnot : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ Q y ⊆ Q x := fun x hx y hy hxy hsub => by
    refine hmin (t.erase y) ⟨fun w hw => htA w (Finset.mem_of_mem_erase hw), fun w hw => ?_⟩ (Finset.card_erase_lt_of_mem hy)
    obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 (htc hw)
    by_cases hvy : v = y
    · subst hvy; exact mem_iUnion₂.2 ⟨x, Finset.mem_erase.2 ⟨hxy, hx⟩, hsub hwv⟩
    · exact mem_iUnion₂.2 ⟨v, Finset.mem_erase.2 ⟨hvy, hv⟩, hwv⟩
  let rel : Space d → Space d → Prop := fun x y => ∀ p ∈ ring x (j x), ∀ p' ∈ ring y (j y), IsFinitePt ξ q f p → IsFinitePt ξ q f p' → intDist D U p p' < ∞
  have hin : ∀ x ∈ A, ∀ p ∈ ring x (j x), ∀ p' ∈ ring x (j x), IsFinitePt ξ q f p → IsFinitePt ξ q f p' → intDist D U p p' < ∞ := fun x hx p hp p' hp' hf hf' =>
    (internalEDist_anti (image_mono (hRU x hx)) _ _).trans_lt (ring_finite (by omega) (hcert x hx) hp hp' hf hf')
  have hmeet : ∀ x ∈ A, ∀ y ∈ A, (ring x (j x) ∩ ring y (j y)).Nonempty → rel x y := fun x hx y hy hne p hp p' hp' hf hf' => by
    obtain ⟨w, hw, hfw⟩ := ring_dense (by omega) hξ hD (hcert y hy) (isOpen_ring x (j x)) hne
    exact (iD_tri D U p w p').trans_lt (ENNReal.add_lt_top.2 ⟨hin x hx p hp w hw.1 hf hfw, hin y hy w hw.2 p' hp' hfw hf'⟩)
  have hrne : ∀ x ∈ A, ∃ p ∈ ring x (j x), IsFinitePt ξ q f p := fun x hx => by
    obtain ⟨p, hp, hf⟩ := ring_dense (by omega) hξ hD (hcert x hx) isOpen_univ
      (by rw [univ_inter]; exact (Cnt.isConnected_interior_annA (by omega)).nonempty.image _)
    exact ⟨p, hp.2, hf⟩
  have htr : ∀ x, ∀ y ∈ A, ∀ z, rel x y → rel y z → rel x z := fun x y hy z hxy hyz p hp p' hp' hf hf' => by
    obtain ⟨w, hw, hfw⟩ := hrne y hy
    exact (iD_tri D U p w p').trans_lt (ENNReal.add_lt_top.2 ⟨hxy p hp w hw hf hfw, hyz w hw p' hp' hfw hf'⟩)
  have hrel : ∀ x ∈ t, ∀ y ∈ t, (Q x ∩ Q y).Nonempty → rel x y := fun x hx y hy hne => by
    by_cases hxy : x = y
    · subst hxy; exact hin x (htA x hx)
    · rcases le_total ((2 : ℝ) ^ (-(j y : ℝ))) ((2 : ℝ) ^ (-(j x : ℝ))) with hle | hle
      · exact hmeet x (htA x hx) y (htA y hy) (rings_meet hle hne (hnot x hx y hy hxy))
      · exact hmeet x (htA x hx) y (htA y hy) (by
          rw [inter_comm] at hne ⊢
          exact rings_meet hle hne (hnot y hy x hx (Ne.symm hxy)))
  obtain ⟨x₁, hx₁, hzx₁⟩ := mem_iUnion₂.1 (htc hz₁A)
  obtain ⟨x₂, hx₂, hzx₂⟩ := mem_iUnion₂.1 (htc hz₂A)
  have hmain : rel x₁ x₂ := by
    by_contra hcon
    obtain ⟨w, -, hw, hw'⟩ := hAp (⋃ x ∈ {x | x ∈ t ∧ rel x₁ x}, Q x) (⋃ x ∈ {x | x ∈ t ∧ ¬ rel x₁ x}, Q x)
      (isOpen_biUnion fun x _ => hQo x) (isOpen_biUnion fun x _ => hQo x) (fun w hw => by
        obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 (htc hw)
        by_cases hr : rel x₁ v
        · exact Or.inl (mem_iUnion₂.2 ⟨v, ⟨hv, hr⟩, hwv⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨v, ⟨hv, hr⟩, hwv⟩))
      ⟨z₁, hz₁A, mem_iUnion₂.2 ⟨x₁, ⟨hx₁, hin x₁ (htA x₁ hx₁)⟩, hzx₁⟩⟩ ⟨z₂, hz₂A, mem_iUnion₂.2 ⟨x₂, ⟨hx₂, hcon⟩, hzx₂⟩⟩
    obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 hw
    obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 hw'
    exact hv.2 (htr x₁ u (htA u hu.1) v hu.2 (hrel u hu.1 v hv.1 ⟨w, hwu, hwv⟩))
  have hnear : ∀ x z p, z ∈ Q x → p ∈ ring x (j x) → p ∈ obox z ϱ := fun x z p hz hp i => by
    have h3 := ring_sub x (j x) hp i
    have h4 := hz i
    rw [abs_sub_comm] at h4
    have h5 := abs_sub_le (p i) (centerAt (j x) x i) (z i)
    linarith [tpos (-(j x : ℝ)), hsm x, min_le_left ϱ σ]
  obtain ⟨p, hp, hf⟩ := hrne x₁ (htA x₁ hx₁)
  obtain ⟨p', hp', hf'⟩ := hrne x₂ (htA x₂ hx₂)
  exact ⟨p, hnear x₁ z₁ p hzx₁ hp, p', hnear x₂ z₂ p' hzx₂ hp', hmain p hp p' hp' hf hf'⟩

/-- The property passes to `w · D`: both metrics have the same paths of finite length. -/
theorem IsBallFinite.weyl (hd : 3 ≤ d) (hD : IsLocallyRegular D) (h : IsBallFinite D) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    IsBallFinite (weylMet D w) := by
  intro U hU hUc z₁ hz₁ z₂ hz₂ ϱ hϱ
  obtain ⟨x, hx, y, hy, hlt⟩ := h U hU hUc z₁ hz₁ z₂ hz₂ ϱ hϱ
  refine ⟨x, hx, y, hy, ?_⟩
  obtain ⟨b, P, hb, hP, hP0, hPb, hlb, hlip⟩ := exists_unit_path hlt
  have hLip := lip_iff.2 hlip
  have hC : D.IsCurve P 0 b := ⟨hb, hLip.continuousOn⟩
  have hL : D.len P 0 b ≠ ∞ := ((len_le_of_lip hLip).trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨-, -, hpath, -, -⟩ := (locallyRegular_paths hd hD).2.2.2 w hw hpos
  obtain ⟨hC', hL'⟩ := (hpath P 0 b).2 ⟨hC, hL⟩
  have := intDist_le_len hC' hP
  rw [hP0, hPb] at this
  exact this.trans_lt hL'.lt_top

end NonposCharge.Proofs.Exi13
