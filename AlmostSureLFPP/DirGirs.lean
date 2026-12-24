import AlmostSureLFPP.DirDense
import AlmostSureLFPP.SkelJ3

/-!
# J20, seventh part: the statements `StJ20a` and `StJ20g`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Dir

variable {d : ℕ}

/-- **J20, one direction.** (The hypothesis of `StJ20a` is `ContDiff ℝ ω f`; `law_shift` is the statement for all smooth `f`.) -/
theorem main_a (d : ℕ) : Skel.StJ20a d := fun hd _ _ P _ _ hh f hf hc => ⟨sav f, law_shift hd P hh f (hf.of_le le_top) hc⟩

variable [NeZero d]

/-- the cutoffs of the direction `f`, if the sharp cutoff at `ε` is `F ε` -/
def fcut (F : Scale → C(Space d, ℝ)) (o : Option (Mollifier d)) (ε : Scale) : C(Space d, ℝ) :=
  match o with
  | none => F ε
  | some κ => mollifiedField κ ε (ofCont (F ε))

omit [NeZero d] in
theorem fcut_rate {f : C(Space d, ℝ)} (hc : HasCompactSupport f) {F : Scale → C(Space d, ℝ)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hF : ∀ ε : Scale, ε.1 ≤ δ₀ → F ε = f) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), 0 ≤ ρ₀ → (∀ κ ∈ o, tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀) → ∀ ε : Scale, ε.1 * (1 + ρ₀) ≤ δ → ∀ x, |fcut F o ε x - f x| ≤ η := by
  obtain ⟨δ, hδ, h⟩ := exists_rate hc hη
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun o ρ₀ h0 ho ε hε x => ?_⟩
  have h1 : ε.1 ≤ δ₀ := by
    have h2 := hε.trans (min_le_right _ _)
    have h3 : 0 < ε.1 := ε.2
    nlinarith
  cases o with
  | none =>
    change |F ε x - f x| ≤ η
    rw [hF ε h1, sub_self, abs_zero]; exact hη.le
  | some κ =>
    change |mollify κ ε (ofCont (F ε)) x - f x| ≤ η
    rw [hF ε h1]; exact h κ ρ₀ h0 (ho κ rfl) ε (hε.trans (min_le_left _ _)) x

/-- **a smooth function with compact support is a direction of the field model** -/
theorem girs_field (hd : 2 ≤ d) : ∃ f : ℕ → C(Space d, ℝ), Skel.GirsDir d none f := by
  obtain ⟨f, hf, hdir⟩ := (dns_csm (d := d)).exists_seq
  refine ⟨f, hdir, fun i => ?_, fun i => ⟨sav (f i), fcut fun _ => f i, fcut_rate (hf i).2 one_pos fun _ _ => rfl, fun P _ W hW => ?_⟩⟩
  · obtain ⟨B, hB⟩ := (hf i).2.exists_bound_of_continuous (f i).continuous
    exact ⟨B, hB⟩
  · cases W with
    | noise hd' K S hS => simp [Skel.World.ker] at hW
    | field h hh =>
      obtain ⟨P', h1, h2, h3, h4⟩ := exists_field_shift hd P hh (f i) (hf i).1 (hf i).2
      refine ⟨P', h1, .field _ h4, h2, h3, rfl, Eventually.of_forall fun ω => ⟨rfl, fun o ρ₀ ho ε _ => ?_⟩⟩
      cases o with
      | none => exact ho.elim
      | some κ => exact mollifiedField_addFun κ ε (h ω) (f i) _

/-- **`Tv` is a direction of the noise model** -/
theorem girs_noise (hd : 3 ≤ d) (K : NoiseKernel d) : ∃ f : ℕ → C(Space d, ℝ), Skel.GirsDir d (some K) f := by
  obtain ⟨f, hf, hdir⟩ := (dns_tnm K).exists_seq
  refine ⟨f, hdir, fun i => ?_, fun i => ?_⟩
  · obtain ⟨B, hB⟩ := (hf i).1.exists_bound_of_continuous (f i).continuous
    exact ⟨B, hB⟩
  obtain ⟨hc, v, hv, hfv⟩ := hf i
  have hfi : f i = shiftC v K := ContinuousMap.ext hfv
  obtain ⟨t₀, ht₀⟩ := v.exists_scale
  have hrate : ∀ ε : Scale, ε.1 ≤ min 1 ((2 : ℝ) ^ (-t₀)) → TS v K (cutT ε.1) = f i := fun ε hε => by
    rw [hfi]
    refine TS_eq v K _ fun p hp => ht₀ p ?_
    rw [two_rpow_cutT ε.2 (hε.trans (min_le_left _ _))] at hp
    exact hp.trans (hε.trans (min_le_right _ _))
  refine ⟨sav (f i), fcut fun ε => TS v K (cutT ε.1), fcut_rate hc (lt_min one_pos (Real.rpow_pos_of_pos two_pos _)) hrate, fun P _ W hW => ?_⟩
  cases W with
  | field h hh => simp [Skel.World.ker] at hW
  | noise hd' K' S hS =>
    obtain rfl : K' = K := Option.some.inj hW
    obtain ⟨P', h1, h2, h3, h4⟩ := exists_noise_shift S v
    refine ⟨P', h1, .noise hd _ (sh S v hv h2 h4) (sh_joint S hS v hv h2 h4), h2, h3, rfl, ?_⟩
    filter_upwards [ae_shift hd S v hv h2 h4] with ω hω
    rw [hfi]
    refine ⟨hω.1, fun o ρ₀ ho ε _ => ?_⟩
    cases o with
    | none => exact hω.2 ε.1
    | some κ =>
      change mollifiedField κ ε (ofCont ((sh S v hv h2 h4).hcut .sphere ε.1 ω)) = _
      rw [hω.2 ε.1]
      exact mollifiedField_ofCont_add κ ε _ _ _

/-- a kernel exists only as a hypothesis: for `d = 2` and a noise kernel there is no world, and every bounded dense family will do -/
theorem girs_none (hd : d < 3) (K : NoiseKernel d) : ∃ f : ℕ → C(Space d, ℝ), Skel.GirsDir d (some K) f := by
  obtain ⟨f, hf, hdir⟩ := (dns_csm (d := d)).exists_seq
  refine ⟨f, hdir, fun i => ?_, fun i => ⟨0, fcut fun _ => f i, fcut_rate (hf i).2 one_pos fun _ _ => rfl, fun P _ W hW => ?_⟩⟩
  · obtain ⟨B, hB⟩ := (hf i).2.exists_bound_of_continuous (f i).continuous
    exact ⟨B, hB⟩
  · cases W with
    | noise hd' K S hS => omega
    | field h hh => simp [Skel.World.ker] at hW

/-- **J20, change of measure** -/
theorem main_g (d : ℕ) [NeZero d] : Skel.StJ20g d := fun hd k => by
  cases k with
  | none => exact girs_field hd
  | some K =>
    rcases le_or_gt 3 d with h | h
    · exact girs_noise h K
    · exact girs_none h K

end AlmostSureLFPP.Dir
