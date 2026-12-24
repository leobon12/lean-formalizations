import ChargeContinuity.Q10aDet

/-!
# `StQ10a`, part 2: `TwoEnt` as a condition on codes

`SpanC`, `ActC`, `SkipC`, `EntC` are `SpanLe`, `QActive`, `QSkip` and the condition on the ends in (i), for a code `(f,ℓ)`, `f ∈ C([0,1],ℝ^d)`, `ℓ` = time. The metrics occur only through functions on pairs of points: `g n = (w·M)(·,·;F_n)`, `C = (w·M)(·,·;F)`, `C₀ = M(·,·;F)`, `H = (e^{sφ}·N)(·,·;F)`, `F = inspC 0 1`.
`twoEnt_iff`: the event of Proposition 6.1, for regular `M`, in these words.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge StrongConfluence.Tkt
open ChargeContinuity.Skel
open scoped ENNReal unitInterval

namespace ChargeContinuity.Q10a

variable {d : ℕ}

/-- the compact region of the replacements, `z = 0`, `r = 1` -/
abbrev Kc (d : ℕ) : Set (Space d) := inspC (0 : Space d) 1

def SpanC (A : ℝ) (f : C(I, Space d)) (ℓ : ℝ) : Prop := ∀ x y : I, f x ∈ Metric.closedBall (0 : Space d) 5 → f y ∈ Metric.closedBall (0 : Space d) 5 → ℓ * (y - x) ≤ A

def ActC (H : Space d × Space d → ℝ≥0∞) (c b : ℝ) (f : C(I, Space d)) (ℓ : ℝ) : Prop :=
  ∃ x y : I, x ≤ y ∧ (∀ r, x ≤ r → r ≤ y → f r ∈ Metric.closedBall 0 1 ∩ Kc d) ∧ b ≤ ℓ * (y - x) ∧ H (f x, f y) ≤ ENNReal.ofReal (c * (ℓ * (y - x)))

/-- two intervals `[x,x'] , [y,y']` which cost at most `c`, and `φ ≥ 0` elsewhere -/
def Skip2 (C₀ : Space d × Space d → ℝ≥0∞) (φ : Space d → ℝ) (c : ℝ) (f : C(I, Space d)) : Prop :=
  ∃ x x' y y' : I, x ≤ x' ∧ x' ≤ y ∧ y ≤ y' ∧ (f x ∈ Kc d ∧ f x' ∈ Kc d ∧ f y ∈ Kc d ∧ f y' ∈ Kc d) ∧ C₀ (f x, f x') + C₀ (f y, f y') ≤ ENNReal.ofReal c ∧
    (∀ r, r ≤ x → 0 ≤ φ (f r)) ∧ (∀ r, x' ≤ r → r ≤ y → 0 ≤ φ (f r)) ∧ ∀ r, y' ≤ r → 0 ≤ φ (f r)

def SkipC (C₀ : Space d × Space d → ℝ≥0∞) (φ : Space d → ℝ) (c : ℝ) (f : C(I, Space d)) : Prop := (∀ r, 0 ≤ φ (f r)) ∨ Skip2 C₀ φ c f

/-- the first and the last visit to `B̄_1` -/
def fsC (f : C(I, Space d)) : ℝ := A5.hitAfter (Metric.closedBall 0 1) f 0
def lsC (f : C(I, Space d)) : ℝ := A5.hitBefore (Metric.closedBall 0 1) f 1

def EntC (C : Space d × Space d → ℝ≥0∞) (g₀ : ℝ) (f : C(I, Space d)) (ℓ : ℝ) : Prop :=
  C (A5.ext f (fsC f), A5.ext f (lsC f)) ≤ ENNReal.ofReal (ℓ * (lsC f - fsC f) - 2 * g₀) ∧ 2 * g₀ ≤ ℓ * (lsC f - fsC f)

variable {P : ℝ → Space d} {u v ℓ : ℝ} {f : C(I, Space d)}

theorem spanC_iff (h : Rel P u v f ℓ) {A : ℝ} : SpanLe P u v 0 1 (A * 1) ↔ SpanC A f ℓ := by
  have hd : ∀ x y : I, u + y * ℓ - (u + x * ℓ) = ℓ * (y - x) := fun x y => by ring
  constructor
  · intro H x y hx hy
    rw [← hd, ← mul_one A]
    exact H _ ⟨h.time_mem x, by rw [← h.eq, mul_one]; exact hx⟩ _ ⟨h.time_mem y, by rw [← h.eq, mul_one]; exact hy⟩
  · rintro H s ⟨hs, hs'⟩ s' ⟨ht, ht'⟩
    obtain ⟨x, rfl⟩ := h.exists_time hs
    obtain ⟨y, rfl⟩ := h.exists_time ht
    rw [← h.eq, mul_one] at hs' ht'
    rw [hd, mul_one]; exact H x y hs' ht'

theorem actC_iff (h : Rel P u v f ℓ) {N : ExtMetric (Space d)} {s b w : ℝ} {φ : Space d → ℝ} :
    QActive N s φ 0 1 1 1 b w P u v ↔ ActC (fun p => wdist N (ew s φ) (Kc d) p.1 p.2) (1 + 12 * w) b f ℓ := by
  have hd : ∀ x y : I, u + y * ℓ - (u + x * ℓ) = ℓ * (y - x) := fun x y => by ring
  simp only [QActive, ActC, mvf_unit, mul_one, div_one]
  constructor
  · rintro ⟨ρ, ρ', h1, h2, h3, h4, h5, h6⟩
    obtain ⟨x, y, hxy, rfl, rfl⟩ := h.exists_times h1 h2 h3
    rw [← h.eq, ← h.eq, hd] at h6
    exact ⟨x, y, hxy, (h.mapsTo hxy).1 h4, hd x y ▸ h5, h6⟩
  · rintro ⟨x, y, hxy, h4, h5, h6⟩
    refine ⟨u + x * ℓ, u + y * ℓ, (h.time_mem x).1, h.time_mono hxy, (h.time_mem y).2, (h.mapsTo hxy).2 h4, (hd x y).symm ▸ h5, ?_⟩
    rw [← h.eq, ← h.eq, hd]; exact h6

theorem skipC_iff (h : Rel P u v f ℓ) {M : ExtMetric (Space d)} {φ : Space d → ℝ} {c : ℝ} : QSkip M φ 0 1 c P u v ↔ SkipC (fun p => intDist M (Kc d) p.1 p.2) φ c f := by
  simp only [QSkip, SkipC, mvf_unit]
  constructor
  · rintro ⟨n, ρ, ρ', hn, h1, h2, h3, h4⟩
    interval_cases n
    · left
      intro r
      rw [h.eq]; exact h4 _ (h.time_mem r) fun i => i.elim0
    · right
      obtain ⟨a1, a2, a3, a4, a5⟩ := h1 0
      obtain ⟨x, y, hxy, hx, hy⟩ := h.exists_times a1 a2 a3
      rw [hx, ← h.eq] at a4
      rw [hy, ← h.eq] at a5
      rw [Fin.sum_univ_one, hx, hy, ← h.eq, ← h.eq] at h3
      refine ⟨x, y, y, y, hxy, le_rfl, le_rfl, ⟨a4, a5, a5, a5⟩, ?_, fun r hr => ?_, fun r hr hr' => ?_, fun r hr => ?_⟩
      · simpa only [intDist_self a5, add_zero] using h3
      · rw [h.eq]; exact h4 _ (h.time_mem r) fun i hi => by
          rw [Subsingleton.elim i 0, hx] at hi; exact absurd (h.time_mono hr) (not_le.2 hi.1)
      · rw [h.eq]; exact h4 _ (h.time_mem r) fun i hi => by
          rw [Subsingleton.elim i 0, hy] at hi; exact absurd (h.time_mono hr) (not_le.2 hi.2)
      · rw [h.eq]; exact h4 _ (h.time_mem r) fun i hi => by
          rw [Subsingleton.elim i 0, hy] at hi; exact absurd (h.time_mono hr) (not_le.2 hi.2)
    · right
      obtain ⟨a1, a2, a3, a4, a5⟩ := h1 0
      obtain ⟨b1, b2, b3, b4, b5⟩ := h1 1
      have h01 := h2 0 1 (by decide)
      obtain ⟨y, y', hyy, hy, hy'⟩ := h.exists_times b1 b2 b3
      obtain ⟨x₁', h5, h6, h7⟩ := h.between (x := 0) (y := y) y.2.1 (t := ρ' 0) ⟨by simpa using a1.trans a2, hy ▸ h01⟩
      obtain ⟨x₁, h8, h9, h10⟩ := h.between (x := 0) (y := x₁') x₁'.2.1 (t := ρ 0) ⟨by simpa using a1, h7 ▸ a2⟩
      rw [h10, ← h.eq] at a4
      rw [h7, ← h.eq] at a5
      rw [hy, ← h.eq] at b4
      rw [hy', ← h.eq] at b5
      rw [Fin.sum_univ_two, h10, h7, hy, hy', ← h.eq, ← h.eq, ← h.eq, ← h.eq] at h3
      have key : ∀ r : I, (r ≤ x₁ ∨ x₁' ≤ r) → (r ≤ y ∨ y' ≤ r) → 0 ≤ φ (f r) := fun r hr hr' => by
        rw [h.eq]
        refine h4 _ (h.time_mem r) fun i => ?_
        fin_cases i
        · change _ ∉ Ioo (ρ 0) (ρ' 0)
          rw [h10, h7]
          rcases hr with hr | hr
          · exact fun hi => absurd (h.time_mono hr) (not_le.2 hi.1)
          · exact fun hi => absurd (h.time_mono hr) (not_le.2 hi.2)
        · change _ ∉ Ioo (ρ 1) (ρ' 1)
          rw [hy, hy']
          rcases hr' with hr | hr
          · exact fun hi => absurd (h.time_mono hr) (not_le.2 hi.1)
          · exact fun hi => absurd (h.time_mono hr) (not_le.2 hi.2)
      exact ⟨x₁, x₁', y, y', h9, h6, hyy, ⟨a4, a5, b4, b5⟩, h3, fun r hr => key r (.inl hr) (.inl (hr.trans (h9.trans h6))), fun r hr hr' => key r (.inr hr) (.inl hr'),
        fun r hr => key r (.inr (h6.trans (hyy.trans hr))) (.inr hr)⟩
  · rintro (H | ⟨x, x', y, y', h1, h2, h3, ⟨k1, k2, k3, k4⟩, h5, h6, h7, h8⟩)
    · refine ⟨0, fun i => i.elim0, fun i => i.elim0, by omega, fun i => i.elim0, fun i => i.elim0, by simp, fun τ hτ _ => ?_⟩
      obtain ⟨r, rfl⟩ := h.exists_time hτ
      rw [← h.eq]; exact H r
    · refine ⟨2, ![u + x * ℓ, u + y * ℓ], ![u + x' * ℓ, u + y' * ℓ], le_rfl, fun i => ?_, fun i j hij => ?_, ?_, fun τ hτ hn => ?_⟩
      · fin_cases i
        · exact ⟨(h.time_mem x).1, h.time_mono h1, (h.time_mem x').2, h.eq x ▸ k1, h.eq x' ▸ k2⟩
        · exact ⟨(h.time_mem y).1, h.time_mono h3, (h.time_mem y').2, h.eq y ▸ k3, h.eq y' ▸ k4⟩
      · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h.time_mono h2
      · rw [Fin.sum_univ_two]
        change intDist M _ (P (u + x * ℓ)) (P (u + x' * ℓ)) + intDist M _ (P (u + y * ℓ)) (P (u + y' * ℓ)) ≤ _
        rw [← h.eq, ← h.eq, ← h.eq, ← h.eq]; exact h5
      · have n1 : ¬ (u + x * ℓ < τ ∧ τ < u + x' * ℓ) := hn 0
        have n2 : ¬ (u + y * ℓ < τ ∧ τ < u + y' * ℓ) := hn 1
        have go : ∀ {a b : I}, a ≤ b → τ ∈ Icc (u + a * ℓ) (u + b * ℓ) → (∀ r, a ≤ r → r ≤ b → 0 ≤ φ (f r)) → 0 ≤ φ (P τ) := fun hab ht H => by
          obtain ⟨r, hr, hr', rfl⟩ := h.between hab ht
          rw [← h.eq]; exact H r hr hr'
        have hv := h.len
        rcases le_or_gt τ (u + x * ℓ) with c1 | c1
        · exact go (a := 0) (b := x) x.2.1 ⟨by simpa using hτ.1, c1⟩ fun r _ hr => h6 r hr
        have c2 : u + x' * ℓ ≤ τ := not_lt.1 fun c => n1 ⟨c1, c⟩
        rcases le_or_gt τ (u + y * ℓ) with c3 | c3
        · exact go h2 ⟨c2, c3⟩ h7
        have c4 : u + y' * ℓ ≤ τ := not_lt.1 fun c => n2 ⟨c3, c⟩
        exact go (a := y') (b := 1) y'.2.2 ⟨c4, by simp only [Icc.coe_one, one_mul]; linarith [hτ.2]⟩ fun r hr _ => h8 r hr

/-- the first and the last visit -/
theorem visit_eq (h : Rel P u v f ℓ) (hne : ∃ x : I, f x ∈ Metric.closedBall (0 : Space d) 1) :
    fstV P u v (Metric.closedBall 0 1) = u + fsC f * ℓ ∧ lstV P u v (Metric.closedBall 0 1) = u + lsC f * ℓ ∧ P (u + fsC f * ℓ) = A5.ext f (fsC f) ∧ P (u + lsC f * ℓ) = A5.ext f (lsC f) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hA : IsClosed (Metric.closedBall (0 : Space d) 1) := Metric.isClosed_closedBall
  have m1 : fsC f ∈ I := A5.hitAfter_mem_I hA
  have m2 : lsC f ∈ I := A5.hitBefore_mem_I hA
  have s1 := (A5.hitAfter_spec hA x₀.2.1 hx₀).2
  have s2 := (A5.hitBefore_spec hA x₀.2.2 hx₀).2
  have e1 := h.eq ⟨_, m1⟩
  have e2 := h.eq ⟨_, m2⟩
  refine ⟨IsLeast.csInf_eq ⟨⟨h.time_mem ⟨_, m1⟩, ?_⟩, ?_⟩, IsGreatest.csSup_eq ⟨⟨h.time_mem ⟨_, m2⟩, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact e1 ▸ s1
  · rintro s ⟨hs, hs'⟩
    obtain ⟨x, rfl⟩ := h.exists_time hs
    exact h.time_mono (x := ⟨_, m1⟩) (A5.hitAfter_le x.2.1 (h.eq x ▸ hs'))
  · exact e2 ▸ s2
  · rintro s ⟨hs, hs'⟩
    obtain ⟨x, rfl⟩ := h.exists_time hs
    exact h.time_mono (y := ⟨_, m2⟩) (A5.le_hitBefore x.2.2 (h.eq x ▸ hs'))
  · rw [A5.ext, IccExtend_of_mem _ _ m1]; exact e1.symm
  · rw [A5.ext, IccExtend_of_mem _ _ m2]; exact e2.symm

/-- **`TwoEnt` on codes.** `g`, `gw φ`, `C φ`, `C₀`, `H φ` are functions on pairs of points. -/
def TwoC (g : ℕ → Space d × Space d → ℝ≥0∞) (gw : (Space d → ℝ) → ℕ → Space d × Space d → ℝ≥0∞) (C H : (Space d → ℝ) → Space d × Space d → ℝ≥0∞) (C₀ : Space d × Space d → ℝ≥0∞)
    (𝓛 : Finset (Space d → ℝ)) (A₀ g₀ b w : ℝ) : Prop :=
  ∀ q : C(I, Space d) × ℝ, (VisC g (Fx d) q.1 q.2 ∧ SpanC A₀ q.1 q.2 ∧ ∃ x, q.1 x ∈ Metric.closedBall 0 (1 / 1000)) →
    ∃ φ ∈ 𝓛, EntC (C φ) g₀ q.1 q.2 ∧ ∀ q' : C(I, Space d) × ℝ, (VisC (gw φ) (Fx d) q'.1 q'.2 ∧ SpanC A₀ q'.1 q'.2) → ActC (H φ) (1 + 12 * w) b q'.1 q'.2 ∨ SkipC C₀ φ (g₀ / 4) q'.1

theorem twoEnt_iff {M N : ExtMetric (Space d)} (hM : Reg M) {t s A₀ g₀ b w : ℝ} {𝓛 : Finset (Space d → ℝ)} (hc : ∀ φ ∈ 𝓛, Continuous φ) :
    TwoEnt M N t s 𝓛 0 1 1 1 A₀ g₀ b w ↔ TwoC (fun n p => wdist M (fun _ => 1) (Fx d n) p.1 p.2) (fun φ n p => wdist M (ew t φ) (Fx d n) p.1 p.2) (fun φ p => wdist M (ew t φ) (Kc d) p.1 p.2)
      (fun φ p => wdist N (ew s φ) (Kc d) p.1 p.2) (fun p => intDist M (Kc d) p.1 p.2) 𝓛 A₀ g₀ b w := by
  have v1 : ∀ {P u v}, IsVis M (fun _ => 1) 0 1 P u v ↔ _ := fun {P u v} => isVis_iff hM continuous_const (fun _ => one_pos) (P := P) (u := u) (v := v)
  have v2 : ∀ φ ∈ 𝓛, ∀ {P u v}, IsVis M (ew t φ) 0 1 P u v ↔ _ := fun φ hφ {P u v} =>
    isVis_iff hM (Real.continuous_exp.comp ((hc φ hφ).const_mul t)) (fun _ => Real.exp_pos _) (P := P) (u := u) (v := v)
  have hhit : ∀ {P : ℝ → Space d} {u v : ℝ} {f : C(I, Space d)} {ℓ : ℝ}, Rel P u v f ℓ → ((∃ τ ∈ Icc u v, ‖P τ - 0‖ ≤ 1 / 1000) ↔ ∃ x, f x ∈ Metric.closedBall 0 (1 / 1000)) := fun {P u v f ℓ} h => by
    constructor
    · rintro ⟨τ, hτ, h1⟩
      obtain ⟨x, rfl⟩ := h.exists_time hτ
      exact ⟨x, by rw [h.eq, mem_closedBall_iff_norm]; exact h1⟩
    · rintro ⟨x, hx⟩
      exact ⟨_, h.time_mem x, by rw [← h.eq, ← mem_closedBall_iff_norm]; exact hx⟩
  have hent : ∀ {P : ℝ → Space d} {u v : ℝ} {f : C(I, Space d)} {ℓ : ℝ}, Rel P u v f ℓ → (∃ x, f x ∈ Metric.closedBall 0 (1 / 1000)) → ∀ φ : Space d → ℝ,
      ((wdist M (ew t φ) (Kc d) (P (fstV P u v (Metric.closedBall 0 1))) (P (lstV P u v (Metric.closedBall 0 1))) ≤ ENNReal.ofReal (lstV P u v (Metric.closedBall 0 1) - fstV P u v (Metric.closedBall 0 1) - 2 * g₀ * 1) ∧
        2 * g₀ * 1 ≤ lstV P u v (Metric.closedBall 0 1) - fstV P u v (Metric.closedBall 0 1)) ↔ EntC (fun p => wdist M (ew t φ) (Kc d) p.1 p.2) g₀ f ℓ) := fun {P u v f ℓ} h ⟨x, hx⟩ φ => by
    obtain ⟨e1, e2, e3, e4⟩ := visit_eq h ⟨x, Metric.closedBall_subset_closedBall (by norm_num) hx⟩
    rw [e1, e2, e3, e4, EntC, mul_one, show u + lsC f * ℓ - (u + fsC f * ℓ) = ℓ * (lsC f - fsC f) by ring]
  constructor
  · rintro H ⟨f, ℓ⟩ ⟨h1, h2, h3⟩
    have h := exists_path h1.nonneg h1.const
    obtain ⟨φ, hφ, a1, a2, a3⟩ := H _ 0 ℓ (v1.2 (h.visP_iff.2 h1)) ((spanC_iff h).2 h2) ((hhit h).2 h3)
    simp only [mvf_unit] at a1 a3
    refine ⟨φ, hφ, (hent h h3 φ).1 ⟨a1, a2⟩, ?_⟩
    rintro ⟨f', ℓ'⟩ ⟨b1, b2⟩
    have h' := exists_path b1.nonneg b1.const
    have := a3 _ 0 ℓ' ((v2 φ hφ).2 (h'.visP_iff.2 b1)) ((spanC_iff h').2 b2)
    rwa [actC_iff h', mul_one, skipC_iff h'] at this
  · intro H P p q h1 h2 h3
    obtain ⟨f, h⟩ := exists_rel h1.le h1.cont
    have h3' := (hhit h).1 h3
    obtain ⟨φ, hφ, a1, a3⟩ := H (f, q - p) ⟨h.visP_iff.1 (v1.1 h1), (spanC_iff h).1 h2, h3'⟩
    obtain ⟨a1, a2⟩ := (hent h h3' φ).2 a1
    refine ⟨φ, hφ, ?_, a2, fun Q p' q' b1 b2 => ?_⟩
    · simpa only [mvf_unit] using a1
    · rw [mvf_unit] at b1
      obtain ⟨f', h'⟩ := exists_rel b1.le b1.cont
      have := a3 (f', q' - p') ⟨h'.visP_iff.1 ((v2 φ hφ).1 b1), (spanC_iff h').1 b2⟩
      rwa [actC_iff h', mul_one, skipC_iff h']

end ChargeContinuity.Q10a
