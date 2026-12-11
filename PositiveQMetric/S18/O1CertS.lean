import PositiveQMetric.S18.O1CertSScale
import PositiveQMetric.S01.Scaling

/-!
# O1-CertS: Lemma 13.28's core in the paper's order — the wall certificate with thresholds after the shift

**Target** (packet O1-CertS): `O1CertInputC7rS` (`S18/O1CertF2.lean`, O1-Cert's restatement): Definition 13.24's
wall certificate for a placed C7 template under the `f ≤ 0` buffer convention, each template carrying its own
record so that `b'` and `rG` are chosen after the microscopic shift `σ`.

**Verdict: CONDITIONAL** on ONE named hypothesis, `O1CertSConstructInput`: the same certificate statement, at one
shift at a time, on the marks event **intersected with the scale event of `S18/O1CertSScale.lean`**, with the
template family (hence `b'`, `rG`) chosen after the shift `σ` and after the scale `β` of the marks.

* `o1certs_holds`: `O1CertSConstructInput … (η/2) K₀ → O1CertInputC7rS … η K₀` (for `0 < Q p`, canonical `E`, any
  rescaling profile `c` of `E`). The scale event costs the other `η/2` (`o1certs_scale`, **proved**).
* `o1certs_input_of_target`: conversely `O1CertInputC7rS … η K₀ → O1CertSConstructInput … η K₀`. So the reduction
  loses nothing: the named hypothesis is the target up to the factor 2 in `η`, with the extra information that the
  marks are macroscopic.
* `o1certs_mark_scale_rec` (what the scale event gives the certificate's prover): almost surely, on marks ∩ scale,
  every box holds a mark `x` whose witness pair `(a, b)` has **recentred** `D`-internal distance
  `> ρ'·b₂·β·c(r)`, i.e. a strict low-ratio pair of `D`-scale above `b'·c(r)` for every `b' < ρ' b₂ β`. This is
  exactly what O1-Cert's F2 says every cut needs (`o1cert_C7r_cut_macroscopic`: `K.b'·c r < cutLow R`), so with
  `b' < λ₋·ρ'·b₂·β/2` per template (paper 3671: "choose `b < λ min_R a'_R / 2`") F2's obstruction is gone.

**Why the remaining hypothesis is not proved here** (report `planning/reports/O1-CertS.md`): it is the paper's whole
§13.5–13.7 construction (protected star, walls, gate charts, ports, Prop. 13.19 with strict reserves, Lemmas
13.21–13.26) **run under the repaired convention** (S17's `exists_valid_wallCertificate_of_frame` puts the general
restoration network in the discounted tube, which the convention forbids — O1-Box), plus the uniformity of Lemma
13.27 over the levels `j` (a finite template family for all capped levels and centres at once), which the paper
gets from an enhanced relatively compact family of laws and certificate transfer (Lemma 13.25/13.22), neither of
which is in Lean. Neither part is a gap of the paper.

**W-fb (QAUDIT-9 §L1, ruling Q65)**: restoration is costed in the original `E` of the evaluated field; S17's
`WallCertificate` already records it (`stub`, `reserve_inactive`, `Valid.leafRoute`), so this target needs no
"routes in `{f = 0}`" clause, and neither the named hypothesis nor `O1RealCertAt` carries one.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The named hypothesis -/

/-- **The named hypothesis: Lemma 13.28's construction at one shift, on macroscopic marks.** The geometry
(`θa`, `r₀`, the label offsets `v`), the reserve `ρ'`, the boxes (`u`, `θb`) and a shift threshold `σR` come
first; then, for every shift `σ ≥ σR` and every mark scale `β > 0`, a finite family of C7 templates, each
carrying its own record (agreeing with `K₀` except in `b'`, `rG`) and satisfying the repaired contract, such
that for every capped level `j` and centre `z`, the event "a protected mark in every box, every trial pair of
every box point at `E`-internal distance `≥ β·s_r(w)`, and no placed template has a Definition 13.24
certificate" has outer probability `≤ η`. Paper: 4144–4166 (the construction after the amplification, in the
order "microscopic ratio, then the finite prefix, then the minimum threshold"). -/
def O1CertSConstructInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    (K₀ : T18C7Consts) : Prop :=
  ∃ (θa r₀ : ℝ) (v : ℤ → Space p.d) (ρ' : ℝ) (m : ℕ) (u : Fin m → Space p.d) (θb : ℝ) (σR : ℤ),
    0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧ (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧
    0 < ρ' ∧ ρ' < 1 ∧ 0 < θb ∧
    ∀ σ : ℤ, σR ≤ σ → ∀ β : ℝ, 0 < β →
      ∃ T : ℕ → T18C7Consts × (T18O1Template p.d × Set (Space p.d)),
        (range T).Finite ∧ (∀ k, O1CertOKC7rS K₀ (T k)) ∧
        ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
          i11Law p (o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb σ z j ∩
            o1certsScaleEvent p E c (o1placedCen v u) θb β σ (z + v (j + σ)) z j ∩
            {h | ¬ ∃ k, O1RealCertAt D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
              (o1certPlaceC7S p.ξ.1 c c₁ (T k) (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) h}) ≤
            ENNReal.ofReal η

/-- The named hypothesis for every input of field 4's O1 gate (the binders of `T18F4O1C7`). -/
def O1CertSConstructInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η : ℝ, 0 < η → O1CertSConstructInput p D E c c₁ ARev pRev b₂ η K₀

/-! ## §2. The target from the named hypothesis -/

/-- **O1-CertS (the target), CONDITIONAL on `O1CertSConstructInput`**: Definition 13.24 certificates for placed
C7 templates carrying their own records (`b'`, `rG` after the shift), on the marks event, up to probability `η`,
at every large shift, every capped level and every centre. The scale event is supplied by `o1certs_scale` at
`η/2`; the named hypothesis at `η/2` does the rest. -/
theorem o1certs_holds (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hE : Canonical p E)
    (c : ℝ → ℝ) (hc : I11RescalingProfile p E c) (c₁ ARev pRev b₂ : ℝ) {η : ℝ} (hη : 0 < η)
    (K₀ : T18C7Consts) (H : O1CertSConstructInput p D E c c₁ ARev pRev b₂ (η / 2) K₀) :
    O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ := by
  obtain ⟨θa, r₀, v, ρ', m, u, θb, σR, hθa, hlo, hhi, hv, hρ0, hρ1, hθb, HC⟩ := H
  set σ₀ : ℤ := max σR 0 with hσ₀
  have hη2 : 0 < η / 2 := by positivity
  -- the mark scale at every shift (at `max σ σ₀ ≥ 0`)
  have hβ : ∀ σ : ℤ, ∃ β : ℝ, 0 < β ∧ ∀ (j : ℤ) (z : Space p.d),
      i11Law p (o1certsScaleEvent p E c (o1placedCen v u) θb β (max σ σ₀)
        (z + v (j + max σ σ₀)) z j)ᶜ ≤ ENNReal.ofReal (η / 2) := fun σ =>
    o1certs_scale p hQ hE hc v u θb (max σ σ₀)
      ((le_max_right σR 0).trans (le_max_right σ σ₀)) hη2
  choose β hβpos hβ using hβ
  -- the template family at every shift, after the scale
  have hT : ∀ σ : ℤ, ∃ T : ℕ → T18C7Consts × (T18O1Template p.d × Set (Space p.d)),
      (range T).Finite ∧ (∀ k, O1CertOKC7rS K₀ (T k)) ∧
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p (o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb (max σ σ₀) z j ∩
          o1certsScaleEvent p E c (o1placedCen v u) θb (β σ) (max σ σ₀) (z + v (j + max σ σ₀)) z j ∩
          {h | ¬ ∃ k, O1RealCertAt D E ((64 : ℝ) ^ (j + max σ σ₀)) (z + v (j + max σ σ₀))
            (o1certPlaceC7S p.ξ.1 c c₁ (T k) (z + v (j + max σ σ₀))
              ((64 : ℝ) ^ (j + max σ σ₀))) h}) ≤ ENNReal.ofReal (η / 2) := fun σ =>
    HC (max σ σ₀) ((le_max_left σR 0).trans (le_max_right σ σ₀)) (β σ) (hβpos σ)
  choose T hTfin hTok hTb using hT
  refine ⟨θa, r₀, v, hθa, hlo, hhi, hv, ρ', T, σ₀, m, u, θb, hρ0, hρ1, hTfin, hTok, hθb,
    fun σ hσ j hj z => ?_⟩
  have hS : max σ σ₀ = σ := max_eq_left hσ
  have h1 := hTb σ j hj z
  have h2 := hβ σ j z
  rw [hS] at h1 h2
  set Mk := o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb σ z j with hMk
  set Sc := o1certsScaleEvent p E c (o1placedCen v u) θb (β σ) σ (z + v (j + σ)) z j with hSc
  set Nc := {h | ¬ ∃ k, O1RealCertAt D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
    (o1certPlaceC7S p.ξ.1 c c₁ (T σ k) (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) h} with hNc
  calc i11Law p (Mk ∩ Nc)
      ≤ i11Law p ((Mk ∩ Sc ∩ Nc) ∪ Scᶜ) := by
        refine measure_mono fun h ⟨hm, hn⟩ => ?_
        by_cases hs : h ∈ Sc
        · exact Or.inl ⟨⟨hm, hs⟩, hn⟩
        · exact Or.inr hs
    _ ≤ i11Law p (Mk ∩ Sc ∩ Nc) + i11Law p Scᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hη2.le hη2.le]; ring_nf

/-- **The target for every input of field 4's O1 gate**, CONDITIONAL on the named hypothesis. -/
theorem o1certs_holds_all (p : Parameters) (H : O1CertSConstructInputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  exact o1certs_holds p hQ hE c hc c₁ ARev pRev b₂ hη K₀
    (H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ (η / 2) (by positivity))

/-! ## §3. Probes: nothing is lost, consistency, content -/

/-- **The reduction loses nothing**: the target implies the named hypothesis at the same `η` (the family need
not depend on `β`). So `O1CertSConstructInput` and `O1CertInputC7rS` are equivalent up to the factor 2 in `η`. -/
theorem o1certs_input_of_target {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (H : O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀) :
    O1CertSConstructInput p D E c c₁ ARev pRev b₂ η K₀ := by
  obtain ⟨θa, r₀, v, hθa, hlo, hhi, hv, ρ', T, σR, m, u, θb, hρ0, hρ1, hfin, hok, hθb, hR⟩ := H
  exact ⟨θa, r₀, v, ρ', m, u, θb, σR, hθa, hlo, hhi, hv, hρ0, hρ1, hθb, fun σ hσ _ _ =>
    ⟨T σ, hfin σ, hok σ, fun j hj z =>
      le_trans (measure_mono (by intro h hh; exact ⟨hh.1.1, hh.2⟩)) (hR σ hσ j hj z)⟩⟩

/-- **The named hypothesis is consistent**: it holds at every `η ≥ 1` (O1-Cert's `o1cert_C7rS_of_one_le`). -/
theorem o1certs_input_of_one_le (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ)
    {η : ℝ} (hη : 1 ≤ η) (K₀ : T18C7Consts) : O1CertSConstructInput p D E c c₁ ARev pRev b₂ η K₀ :=
  o1certs_input_of_target (o1cert_C7rS_of_one_le p D E c c₁ ARev pRev b₂ hη K₀)

/-- **The named hypothesis has content**: at `η/2` it gives, through the target and O1-Cert's
`o1cert_C7rS_marginal`, the marginal restoration bound `P(no placed template's working event) ≤ 2η` at all large
shifts, every capped level and every centre. -/
theorem o1certs_marginal (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc : I11RescalingProfile p E c) (c₁ ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1)
    (b₂ : ℝ) {η : ℝ} (hη : 0 < η) (K₀ : T18C7Consts)
    (H : O1CertSConstructInput p D E c c₁ ARev pRev b₂ (η / 2) K₀) :
    ∃ (v : ℤ → Space p.d) (T : ℤ → ℕ → T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
      (σ₀ : ℤ), (∀ σ k, O1CertOKC7rS K₀ (T σ k)) ∧
      ∀ σ : ℤ, σ₀ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
          (o1boxPlaceC7 p.ξ.1 c c₁ (T σ k).1 (T σ k).2.1 (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))} ≤
          ENNReal.ofReal (2 * η) :=
  o1cert_C7rS_marginal p hQ hD hDpre hE hEpre c c₁ ARev pRev hp0 hp1 b₂ hη K₀
    (o1certs_holds p hQ hE c hc c₁ ARev pRev b₂ hη K₀ H)

/-! ## §4. What the scale event gives the certificate's prover -/

/-- **Marks on the scale event are macroscopic low-ratio pairs** (unrecentred form): every box holds a point `x`
with a witness pair `(a, b)` at the trial radius `R = 64^j` whose `E`-internal distance is at most
`(ARev/ρ')·s_R(x)` and whose `D`-internal distance exceeds `ρ'·b₂·β·s_r(w)`. -/
theorem o1certs_mark_scale {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {ARev ρ' b₂ β : ℝ}
    (hρb : 0 ≤ ρ' * b₂) {m : ℕ} {cen : Fin m → Space p.d → ℤ → Space p.d} {θb : ℝ} {σ : ℤ}
    {w z : Space p.d} {j : ℤ} {h : Distribution p.d}
    (hm : h ∈ o1pMarks p D E c ARev ρ' b₂ cen θb σ z j)
    (hs : h ∈ o1certsScaleEvent p E c cen θb β σ w z j) (i : Fin m) :
    ∃ x ∈ Metric.closedBall (cen i z (j + σ)) (θb * (64 : ℝ) ^ (j + σ)),
      ∃ a b : cappedConstraint x ((64 : ℝ) ^ j),
        cubicalRadius ((a : Space p.d) - x) = (64 : ℝ) ^ j ∧
        cubicalRadius ((b : Space p.d) - x) = 2 * (64 : ℝ) ^ j ∧
        (i11Metric E h).internal (cappedConstraint x ((64 : ℝ) ^ j)) (a, b) ≤
          ENNReal.ofReal (ARev / ρ' * i11RawUnit p c ((64 : ℝ) ^ j) x h) ∧
        ENNReal.ofReal (ρ' * b₂ * (β * i11RawUnit p c ((64 : ℝ) ^ (j + σ)) w h)) <
          (i11Metric D h).internal (cappedConstraint x ((64 : ℝ) ^ j)) (a, b) := by
  obtain ⟨x, hx, hw⟩ := mem_iUnion₂.mp (mem_iInter.mp hm i)
  obtain ⟨a, b, ha, hb, hup, hlt⟩ := hw
  refine ⟨x, hx, a, b, ha, hb, hup, ?_⟩
  have hsc := hs i x hx a b ha hb
  rw [ENNReal.ofReal_mul hρb]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsc zero_le) hlt

/-- **Marks on the scale event are macroscopic in label units, recentred** (the form a Definition 13.24
certificate reads, `O1RealCertAt`'s recentred metrics): almost surely, on marks ∩ scale, every box holds a
witness pair whose recentred `D`-internal distance (field `h − h_r(w)`) exceeds `ρ'·b₂·β·c(r)`. Hence for any
template record with `b' < ρ' b₂ β` the threshold `b'·c(r)` lies strictly below the mark's `D`-scale, which is
what every cut needs (`o1cert_C7r_cut_macroscopic`). -/
theorem o1certs_mark_scale_rec (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D) (c : ℝ → ℝ)
    {ARev ρ' b₂ β : ℝ} (hρb : 0 ≤ ρ' * b₂) {m : ℕ} (cen : Fin m → Space p.d → ℤ → Space p.d)
    (θb : ℝ) (σ : ℤ) :
    ∀ᵐ h ∂i11Law p, ∀ (w z : Space p.d) (j : ℤ),
      h ∈ o1pMarks p D E c ARev ρ' b₂ cen θb σ z j →
      h ∈ o1certsScaleEvent p E c cen θb β σ w z j → ∀ i : Fin m,
      ∃ x ∈ Metric.closedBall (cen i z (j + σ)) (θb * (64 : ℝ) ^ (j + σ)),
        ∃ a b : cappedConstraint x ((64 : ℝ) ^ j),
          cubicalRadius ((a : Space p.d) - x) = (64 : ℝ) ^ j ∧
          cubicalRadius ((b : Space p.d) - x) = 2 * (64 : ℝ) ^ j ∧
          ENNReal.ofReal (ρ' * b₂ * β * c ((64 : ℝ) ^ (j + σ))) <
            (D (t18wlRec ((64 : ℝ) ^ (j + σ)) w h)).toExtMetric.internal
              (cappedConstraint x ((64 : ℝ) ^ j)) (a, b) := by
  filter_upwards [t18wl_rec_eq_scale_ae p D hDpre] with h hrec w z j hm hs i
  obtain ⟨x, hx, a, b, ha, hb, -, hlt⟩ := o1certs_mark_scale hρb hm hs i
  refine ⟨x, hx, a, b, ha, hb, ?_⟩
  set r : ℝ := (64 : ℝ) ^ (j + σ) with hr
  set e : ℝ := Real.exp (p.ξ.1 * -sphereAvg h r w) with he
  have he0 : 0 < e := Real.exp_pos _
  rw [hrec r w, ExtMetric.internal_scale]
  have hu : ρ' * b₂ * β * c r = e * (ρ' * b₂ * (β * i11RawUnit p c r w h)) := by
    unfold i11RawUnit
    have : e * Real.exp (p.ξ.1 * sphereAvg h r w) = 1 := by
      rw [he, ← Real.exp_add, show p.ξ.1 * -sphereAvg h r w + p.ξ.1 * sphereAvg h r w = 0 by ring,
        Real.exp_zero]
    calc ρ' * b₂ * β * c r = ρ' * b₂ * β * c r * (e * Real.exp (p.ξ.1 * sphereAvg h r w)) := by
          rw [this, mul_one]
      _ = e * (ρ' * b₂ * (β * (c r * Real.exp (p.ξ.1 * sphereAvg h r w)))) := by ring
  rw [hu, ENNReal.ofReal_mul he0.le]
  have h1 : ENNReal.ofReal e ≠ 0 := (ENNReal.ofReal_pos.mpr he0).ne'
  have h2 : ENNReal.ofReal e ≠ ∞ := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_lt_mul_iff_right h1 h2).mpr hlt

end PositiveQMetric

#print axioms PositiveQMetric.o1certs_internal_ge_of_cross
#print axioms PositiveQMetric.o1certs_crossEvent_le
#print axioms PositiveQMetric.o1certs_cross
#print axioms PositiveQMetric.o1certs_incr_tail
#print axioms PositiveQMetric.o1certs_max_log_le
#print axioms PositiveQMetric.o1certs_profile_ratio
#print axioms PositiveQMetric.o1certs_grid
#print axioms PositiveQMetric.o1certs_scale
#print axioms PositiveQMetric.o1certs_holds
#print axioms PositiveQMetric.o1certs_holds_all
#print axioms PositiveQMetric.o1certs_input_of_target
#print axioms PositiveQMetric.o1certs_input_of_one_le
#print axioms PositiveQMetric.o1certs_marginal
#print axioms PositiveQMetric.o1certs_mark_scale
#print axioms PositiveQMetric.o1certs_mark_scale_rec
