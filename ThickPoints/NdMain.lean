import ThickPoints.SkelRT1
import ThickPoints.NdGram
import ThickPoints.NdLaw

/-!
# F6: the laws of the bands

* `sum`: `H_{s,u} = H_{s,t} + H_{t,u}` almost surely at all points; `sum'` for every universe;
* `indep_scales`: bands with disjoint scale intervals, any index set, are independent;
* `similarity`: sequences (any index set) of bands, similarity and sign, two models in any universes;
* `finite_range`: families of bands of scales `≤ 2^{-s₀}` on sets at distances `> 2·2^{-s₀}` are independent;
* `main_F6`, `main_F6seq`: the steps.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (bandVec)
open scoped RealInnerProductSpace

namespace ThickPoints.Nd
open RT1 (bandMap)

universe u v
variable {d : ℕ} {K : Space d → ℝ} {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {W : WhiteNoiseIndex d → Ω → ℝ} {W' : WhiteNoiseIndex d → Ω' → ℝ}

theorem two_rpow_pos (t : ℝ) : (0 : ℝ) < 2 ^ t := Real.rpow_pos_of_pos two_pos _

theorem two_rpow_neg_le {s t : ℝ} (h : s ≤ t) : (2 : ℝ) ^ (-t) ≤ 2 ^ (-s) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)

/-- **Sum.** -/
theorem sum (hK : IsBandKernel K) (hW : IsWhiteNoise P W) {s t u : ℝ} {H₁ H₂ H : Space d → Ω → ℝ} (hst : s ≤ t) (htu : t ≤ u)
    (h₁ : IsBand P W K s t H₁) (h₂ : IsBand P W K t u H₂) (h : IsBand P W K s u H) : ∀ᵐ ω ∂P, ∀ x, H x ω = H₁ x ω + H₂ x ω := by
  refine HigherDimLFPP.IsBandVersion.ae_eq_forall h (H' := fun x ω => H₁ x ω + H₂ x ω)
    ⟨fun ω => (h₁.continuous ω).add (h₂.continuous ω), fun x => (h₁.measurable x).add (h₂.measurable x), fun x => ?_⟩
  rw [bandVec_add hK (two_rpow_pos _) (two_rpow_neg_le htu) (two_rpow_neg_le hst)]
  filter_upwards [h₁.ae_eq x, h₂.ae_eq x, hW.add_ae (bandVec K (2 ^ (-u)) (2 ^ (-t)) x) (bandVec K (2 ^ (-t)) (2 ^ (-s)) x)] with ω e1 e2 e3
  rw [e1, e2, e3, add_comm]

/-- **Independence of scales**, any index set. -/
theorem indep_scales (hK : IsBandKernel K) (hW : IsWhiteNoise P W) {J : Type*} (s t : J → ℝ) (H : J → Space d → Ω → ℝ) (h : ∀ i, IsBand P W K (s i) (t i) (H i))
    (hst : Pairwise fun i k => t i ≤ s k ∨ t k ≤ s i) : iIndepFun (fun i => bandMap (h i)) P := by
  have h1 := iIndepFun_of_inner_eq_zero hW (N := Unit) (S := fun _ : J => Space d) (fun i ω _ => bandMap (h i) ω) (fun i _ x => bandVec K (2 ^ (-t i)) (2 ^ (-s i)) x)
    (fun i _ x => (h i).measurable x) (fun i _ x => (h i).ae_eq x) fun i k hik _ x _ y =>
      inner_eq_zero_of_scales hK (two_rpow_pos _) (two_rpow_pos _) ((hst hik).imp two_rpow_neg_le two_rpow_neg_le) x y
  exact h1.comp (fun _ f => f ()) fun _ => measurable_pi_apply ()

/-- **Similarity and sign**, for a family of bands with any index set, two models. -/
theorem similarity (hK : IsBandKernel K) (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') {N : Type*} (s t : N → ℝ) (c : ℝ) (H : N → Space d → Ω → ℝ) (H' : N → Space d → Ω' → ℝ)
    (h : ∀ n, IsBand P W K (s n) (t n) (H n)) (h' : ∀ n, IsBand P' W' K (s n - c) (t n - c) (H' n)) (U : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) (g : C(Space d, Space d))
    (hg : ∀ x, g x = z + (2 : ℝ) ^ (-c) • U x) :
    P.map (fun ω n => (bandMap (h n) ω).comp g) = P'.map (fun ω n => bandMap (h' n) ω) ∧ P.map (fun ω n => -(bandMap (h n) ω).comp g) = P'.map (fun ω n => bandMap (h' n) ω) := by
  have e : ∀ s : ℝ, (2 : ℝ) ^ (-(s - c)) = 2 ^ (-s) / 2 ^ (-c) := fun s => by rw [← Real.rpow_sub two_pos]; congr 1; ring
  have h1 : ∀ n x n' x', ⟪bandVec K (2 ^ (-t n)) (2 ^ (-s n)) (g x), bandVec K (2 ^ (-t n')) (2 ^ (-s n')) (g x')⟫ =
      ⟪bandVec K (2 ^ (-(t n - c))) (2 ^ (-(s n - c))) x, bandVec K (2 ^ (-(t n' - c))) (2 ^ (-(s n' - c))) x'⟫ := fun n x n' x' => by
    rw [hg, hg, inner_sim hK U z (two_rpow_pos (-c)) (two_rpow_pos _) (two_rpow_pos _), e, e, e, e]
  constructor
  · exact map_eq_of_inner_eq hW hW' (fun n x => bandVec K (2 ^ (-t n)) (2 ^ (-s n)) (g x)) (fun n x => bandVec K (2 ^ (-(t n - c))) (2 ^ (-(s n - c))) x)
      (fun n x => (h n).measurable (g x)) (fun n x => (h' n).measurable x) (fun n x => (h n).ae_eq (g x)) (fun n x => (h' n).ae_eq x) h1
  · refine map_eq_of_inner_eq hW hW' (fun n x => (-1 : ℝ) • bandVec K (2 ^ (-t n)) (2 ^ (-s n)) (g x)) (fun n x => bandVec K (2 ^ (-(t n - c))) (2 ^ (-(s n - c))) x)
      (fun n x => ((h n).measurable (g x)).neg) (fun n x => (h' n).measurable x) (fun n x => ?_) (fun n x => (h' n).ae_eq x) fun n x n' x' => ?_
    · filter_upwards [(h n).ae_eq (g x), hW.smul_ae (-1) (bandVec K (2 ^ (-t n)) (2 ^ (-s n)) (g x))] with ω e1 e2
      rw [e2, ← e1, neg_one_mul]; rfl
    · rw [real_inner_smul_left, real_inner_smul_right, h1]; ring

/-- **Finite range**, for a family of bands with any index set `N` and sets `A i` with any index set `J`. -/
theorem finite_range (hK : IsBandKernel K) (hW : IsWhiteNoise P W) {N J : Type*} (s t : N → ℝ) (s₀ : ℝ) (H : N → Space d → Ω → ℝ) (h : ∀ n, IsBand P W K (s n) (t n) (H n))
    (hs : ∀ n, s₀ ≤ s n) (A : J → Set (Space d)) (hA : ∀ i, IsCompact (A i)) (hd : Pairwise fun i k => ∀ x ∈ A i, ∀ y ∈ A k, 2 * (2 : ℝ) ^ (-s₀) < ‖x - y‖) :
    iIndepFun (fun i ω n => (bandMap (h n) ω).restrict (A i)) P := by
  have := fun i => isCompact_iff_compactSpace.1 (hA i)
  exact iIndepFun_of_inner_eq_zero hW (S := fun i => A i) (fun i ω n => (bandMap (h n) ω).restrict (A i)) (fun i n x => bandVec K (2 ^ (-t n)) (2 ^ (-s n)) x)
    (fun i n x => (h n).measurable x) (fun i n x => (h n).ae_eq x) fun i k hik n x n' y =>
      inner_eq_zero_of_far hK (two_rpow_pos _) (two_rpow_pos _) (two_rpow_neg_le (hs n)) (hd hik x x.2 y y.2)

/-- **F6.** -/
theorem main_F6 : RT1.StF6 := by
  intro d K hK Ω _ P W hW
  refine ⟨fun s t u H₁ H₂ H hst htu h₁ h₂ h => sum hK hW hst htu h₁ h₂ h, fun s t H h hst => indep_scales hK hW s t H h hst, ?_, ?_⟩
  · intro Ω' _ P' W' hW' s t c U z H H' h h' g hg
    have h1 := similarity hK hW hW' (N := Unit) (fun _ => s) (fun _ => t) c (fun _ => H) (fun _ => H') (fun _ => h) (fun _ => h') U z g hg
    have m1 : Measurable fun ω => (bandMap h ω).comp g := ContinuousMap.measurable_iff_eval.2 fun x => h.measurable (g x)
    have m2 : Measurable fun ω => -(bandMap h ω).comp g := ContinuousMap.measurable_iff_eval.2 fun x => (h.measurable (g x)).neg
    have m3 : Measurable (bandMap h') := ContinuousMap.measurable_iff_eval.2 fun x => h'.measurable x
    have h2 := congrArg (Measure.map fun f : Unit → C(Space d, ℝ) => f ()) h1.1
    have h3 := congrArg (Measure.map fun f : Unit → C(Space d, ℝ) => f ()) h1.2
    rw [Measure.map_map (measurable_pi_apply ()) (measurable_pi_iff.2 fun _ => m1), Measure.map_map (measurable_pi_apply ()) (measurable_pi_iff.2 fun _ => m3)] at h2
    rw [Measure.map_map (measurable_pi_apply ()) (measurable_pi_iff.2 fun _ => m2), Measure.map_map (measurable_pi_apply ()) (measurable_pi_iff.2 fun _ => m3)] at h3
    exact ⟨h2, h3⟩
  · intro J _ A s t H h hA hd
    exact (finite_range hK hW (N := Unit) (fun _ => s) (fun _ => t) s (fun _ => H) (fun _ => h) (fun _ => le_rfl) A hA hd).comp (fun _ f => f ()) fun _ => measurable_pi_apply ()

/-- **F6, last part**: the law of the sequence of bands is the same in all models. -/
theorem main_F6seq : RT1.StF6seq.{u, v} := by
  intro d K hK Ω Ω' _ _ P P' W W' H H' hW hW' h h'
  refine map_eq_of_inner_eq hW hW' (fun n x => bandVec K (2 ^ (-(n : ℝ))) (2 ^ (-(0 : ℝ))) x) (fun n x => bandVec K (2 ^ (-(n : ℝ))) (2 ^ (-(0 : ℝ))) x)
    (fun n x => (h n).measurable x) (fun n x => (h' n).measurable x) (fun n x => (h n).ae_eq x) (fun n x => (h' n).ae_eq x) fun _ _ _ _ => rfl

/-! ### Three separate forms: sum of bands, laws of sequences of bands under similarities, finite range -/

/-- **Sum of two bands.** -/
theorem main_F4a : ∀ {d : ℕ} (K : Space d → ℝ), IsBandKernel K → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ), IsWhiteNoise P W →
    ∀ (s t u : ℝ) (H₁ H₂ H : Space d → Ω → ℝ), s ≤ t → t ≤ u → IsBand P W K s t H₁ → IsBand P W K t u H₂ → IsBand P W K s u H → ∀ᵐ ω ∂P, ∀ x, H x ω = H₁ x ω + H₂ x ω :=
  fun _ hK _ _ _ _ hW _ _ _ _ _ _ hst htu h₁ h₂ h => sum hK hW hst htu h₁ h₂ h

/-- **Law of a sequence of bands under a similarity.** -/
theorem main_F4b : ∀ {d : ℕ} (K : Space d → ℝ), IsBandKernel K → ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    (W : WhiteNoiseIndex d → Ω → ℝ) (W' : WhiteNoiseIndex d → Ω' → ℝ), IsWhiteNoise P W → IsWhiteNoise P' W' →
    ∀ (s t : ℕ → ℝ) (c : ℝ) (H : ℕ → Space d → Ω → ℝ) (H' : ℕ → Space d → Ω' → ℝ) (h : ∀ n, IsBand P W K (s n) (t n) (H n)) (h' : ∀ n, IsBand P' W' K (s n - c) (t n - c) (H' n))
      (U : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) (g : C(Space d, Space d)), (∀ x, g x = z + (2 : ℝ) ^ (-c) • U x) →
      P.map (fun ω n => (bandMap (h n) ω).comp g) = P'.map (fun ω n => bandMap (h' n) ω) ∧ P.map (fun ω n => -(bandMap (h n) ω).comp g) = P'.map (fun ω n => bandMap (h' n) ω) :=
  fun _ hK _ _ _ _ _ _ _ _ hW hW' s t c H H' h h' U z g hg => similarity hK hW hW' s t c H H' h h' U z g hg

/-- **Finite range, for sequences of bands.** -/
theorem main_F4c : ∀ {d : ℕ} (K : Space d → ℝ), IsBandKernel K → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ), IsWhiteNoise P W →
    ∀ (s t : ℕ → ℝ) (s₀ : ℝ) (H : ℕ → Space d → Ω → ℝ) (h : ∀ n, IsBand P W K (s n) (t n) (H n)), (∀ n, s₀ ≤ s n) →
      ∀ {J : Type} [Fintype J] (A : J → Set (Space d)), (∀ i, IsCompact (A i)) → Pairwise (fun i k => ∀ x ∈ A i, ∀ y ∈ A k, 2 * (2 : ℝ) ^ (-s₀) < ‖x - y‖) →
        iIndepFun (fun i ω n => (bandMap (h n) ω).restrict (A i)) P :=
  fun _ hK _ _ _ _ hW s t s₀ H h hs _ _ A hA hd => finite_range hK hW s t s₀ H h hs A hA hd

end ThickPoints.Nd
