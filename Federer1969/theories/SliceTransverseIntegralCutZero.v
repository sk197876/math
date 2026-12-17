(** Federer (1969), 4.3.11, p. 449, with zero target
    dimension. The fibre is the whole source. A scalar
    weight that takes integer values on the original
    support is a finite integer combination of regular
    integral cuts. The empty-target slice is the weighted
    current itself by 4.3.1, p. 437. *)
From mathcomp Require Import all_boot all_order all_algebra ssrint finmap
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormClassOneUP
  NormRegularity NormClassZeroTopology NormClassOneCompactLipschitz ScalarNormExtendedEmbedding
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm AlternatingPairing
  CurrentSpaces CurrentDomain CurrentBoundary CurrentEvaluation CurrentPointEvaluation CurrentSupportGeometry
  CurrentDegreeTransport CurrentDegreeTransportIdentity FlatCurrentsUP
  CurrentIntegrationCriterion CurrentSlicesUP CurrentMeasurableRestriction CurrentFiniteMassRepresentation
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP CurrentRadonSupport
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentUnionInclusions IntegralCurrentAlgebra
  IntegralCurrentNegate RectifiableCurrentBasic RectifiableNeighbourhoodRetract RectifiableIntegerScale
  FlatChainsModNuSlice SmoothCompactSet RealMetricBackground LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  LipschitzNeighbourhoodRetractUP
  McShaneExtensionTheorem LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  CharacteristicFunctionUP CharacteristicFunctionSealed RealSubsetCharacteristicIntegral
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralAlmostEquality MeasureIntegralUniqueness FiniteSignedRealIntegral
  SummableRealFunctionUP SummableRealArithmetic VitaliNonmeasurableSet
  MapSliceDefinition MapSliceContinuity SliceTimeDegreeTransport SliceEmptyTarget
  SliceTransverseRegularCut SliceTransverseWeight SliceTransverseWeightAlgebra
  SliceTransverseIntegralCutIntervals SliceTransverseIntegralCutBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WholeIntegerWeight.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable N : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation LR := (real_line_metric R).
Local Notation NC := (fun t:R^o=>`|t|).
Local Notation U := (fun _ : X=>True).
Local Notation hU := (fun (x : X) (_ : True)=>@norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R N U).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation Rep d := (@is_integration_representable_current R h2 N d U hU).
Local Notation spt d := (@current_support R h2 N U hU d).
Local Notation cv d := (@current_value R h2 N U hU d).
Local Notation tv d := (@current_test_value R h2 N U hU d).
Local Notation Leb1 := (@lebesgue_scalar_measure R).
Local Notation hLeb1 := (@lebesgue_scalar_is_measure R).
Variable K : smooth_compact_set hNX U.
Hypothesis hK : @is_metric_lipschitz_neighbourhood_retract R XT U (smooth_compact_carrier K).
Local Notation IK d := (@is_integral_current_supported_in R h2 N U hU d K).

(** Source for [cut_zero_integral_scale]: supporting step for the integral
    weighted conclusion of Federer 4.3.11, p. 449, when the fibre is the whole
    source, with scalar cuts from 4.2.1, pp. 395–396. *)
Local Lemma cut_zero_integral_scale d (T : C d) c : @real_integers R c -> IK d T -> IK d (c*:T).
Proof.
case: d T=> [|d] T hc hT; first exact: (@rectifiable_current_integer_scale R h2 N 0 U hU K T c hc hT).
split; first exact: (@rectifiable_current_integer_scale R h2 N d.+1 U hU K T c hc hT.1).
rewrite (linZ (hom_linear (@current_boundary R h2 N d U hU))).
exact: (@rectifiable_current_integer_scale R h2 N d U hU K _ c hc hT.2).
Qed.

Variable (u : X->R) (hu : @is_metric_lipschitz R XT LR U u).
Local Notation hUC := (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hu)).
Local Notation Lo r := (@current_slice_closed_sublevel R N U u r).
Local Notation hLo d T hT r := (@current_slice_closed_sublevel_measurable R h2 N U hU u hUC d T hT r).
Local Notation Low d T hT r := (@current_measurable_restriction R h2 N d U hU T hT (Lo r) (hLo d T hT r)).
Local Notation Cut d T hT a b := (@slice_transverse_band_cut R h2 N u hUC d T hT a b).

(** Source for [cut_zero_regular_levels]: supporting step for the integral
    weighted conclusion of Federer 4.3.11, p. 449, when the fibre is the whole
    source, with scalar cuts from 4.2.1, pp. 395–396. *)
Local Lemma cut_zero_regular_levels d (T : C d) (hT : Rep d T) : IK d T ->
  measure_almost_everywhere Leb1 [set r : LR | IK d (Low d T hT r)].
Proof.
case: d T hT=> [|d] T hT hI.
- apply: (@measure_almost_everywhere_mono R LR Leb1 hLeb1 _ _ _
    (@measure_almost_everywhere_true R LR Leb1 hLeb1))=> r _.
  apply: (@rectifiable_neighbourhood_retract_index R h2 N U hU K hK 0 _).2.
  split.
  - exact: (@nu_flat_sublevel_rect R h2 N U hU u hu 0 T hT r (ex_intro _ K hI)).
  move=> x hx; apply: (@rectifiable_current_support R h2 N 0 U hU K T hI).
  exact: (@current_measurable_restriction_support_subset R h2 N 0 U hU T hT (Lo r) (hLo 0 T hT r) x hx).
pose hN := (@integral_current_normal_supported R h2 N U hU K d.+1 T hI).1.
rewrite (Prop_irrelevance hT hN.1.1).
exact: (@slice_transverse_regular_cut R h2 N d K hK u hu T hI).1.
Qed.

Variable m : nat.
Variables (T : C m) (hT : Rep m T) (hTI : IK m T).
Variable (alpha : X->R) (hAlpha : norm_class_zero NX NC U alpha).
Hypotheses (hAlphaC : continuous (fun x : XT => (alpha x : LR)))
  (hUeq : forall x,spt m T x -> u x=alpha x)
  (hInteger : forall x,spt m T x -> @real_integers R (alpha x)).
Local Notation P := (@slice_transverse_weight R h2 N m U hU T hT alpha hAlpha).
Local Notation mu := (@NormalisedCurrent.measure R h2 N m U hU T hT).
Local Notation eta := (@NormalisedCurrent.auxiliary_density R h2 N m U hU T hT).

(** Source for [slice_transverse_whole_integer_weight]: the
    integral assertion in Federer 4.3.11, p. 449, when
    the fibre is the whole source. The scalar cut laws
    are Federer 4.2.1, p. 395, and 4.3.6, p. 443. *)
Theorem slice_transverse_whole_integer_weight : IK m P.
Proof.
have hC := (@integral_current_normal_supported R h2 N U hU K m T hTI).1.2.
have hGood := @cut_zero_regular_levels m T hT hTI.
have [I [a [b [hBands hCover]]]] := @slice_transverse_choose_integer_bands R XT (spt m T)
  alpha hC hAlphaC hInteger _ hGood.
pose ci (i : I) : R := (val i)%:~R.
pose S (i : I) := Lo (b i) `\` Lo (a i).
pose chi i := @CharacteristicFunction.value R UT (S i).
pose hChi i := @CharacteristicFunction.laws R UT (S i).
pose Q i := Cut m T hT (a i) (b i).
pose Z := \sum_(i : I) ci i*:Q i.
have hQI i : IK m (Q i).
  have [hi [ha0 [ha [hb [hb0 [hr hs]]]]]] := hBands i.
  rewrite /Q (@slice_transverse_band_cut_difference R h2 N u hUC m T hT _ _ (ltW (lt_trans ha hb))).
  exact: (@integral_current_add_supported R h2 N U hU K m _ _ hs
    (@integral_current_negate_supported R h2 N U hU K m _ hr)).
have hZI : IK m Z.
  rewrite /Z; apply: (big_ind (IK m)).
  - exact: integral_current_zero_supported.
  - exact: integral_current_add_supported.
  move=> i _; apply: (@cut_zero_integral_scale m (Q i) (ci i) _ (hQI i)).
  by exists (val i).
suff <- : Z = P by exact hZI.
apply: (@current_values_extensional R h2 N m U hU)=> psi.
pose w (x : UT) := pairing (eta x) (tv m psi (set_val x)).
have hm := distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N m U hU T hT)).
have hQInt i : is_measure_subset_integral mu (S i) (real_total_integrand w) (cv m (Q i) psi)%:E.
  rewrite /Q /slice_transverse_band_cut; exact: current_measurable_restriction_action.
have hI i : is_measure_integral mu (real_total_integrand (fun x => ci i*(chi i x*w x)))
    (cv m (ci i*:Q i) psi)%:E.
  rewrite current_value_scale.
  exact: (@real_total_integral_scale R UT mu hm _ _ _
    ((@real_subset_characteristic_integral R UT mu (S i) (chi i) w _ (hChi i)).1 (hQInt i))).
pose J := [the finType of (I : Type)].
have hSum := @finite_signed_real_sum_integral R UT J mu hm (index_enum J)
  (fun i x=>ci i*(chi i x*w x)) (fun i=>cv m (ci i*:Q i) psi) (fun i _=>hI i).
have eChi i x : spt m T (set_val x) -> chi i x=(if alpha (set_val x)==ci i then 1 else 0).
  move=> hx; have [_ [ha0 [ha [hb [hb0 _]]]]] := hBands i.
  have eU := @hUeq (set_val x) hx.
  case: eqP=> hA.
  - apply: characteristic_on_set; first exact: hChi i.
    split; first by change (is_true (u (set_val x)<=b i)); rewrite eU hA (ltW hb).
    by change (~ (u (set_val x)<=a i)); rewrite eU hA leNgt ha.
  apply: characteristic_off_set; first exact: hChi i.
  move=> [hh hb']; apply: hA.
  have [l eL] := @hInteger (set_val x) hx.
  have hL : a i<=(l%:~R:R) /\ l%:~R<=b i.
    rewrite -eL -eU; split; last exact hh.
    apply: ltW; rewrite ltNge; exact/negP.
  have eI := (@slice_transverse_integer_band_at R (val i) l (a i) (b i) ha0 ha hb hb0).1 hL.
  by rewrite eL /ci -eI.
have eA x : spt m T (set_val x) -> (\sum_(i : I) ci i*chi i x)=alpha (set_val x).
  move=> hx; case: (eqVneq (alpha (set_val x)) 0)=> [e0|hNe].
  - rewrite e0; apply: big1=> i _.
    have hNei : ci i !=0 by rewrite /ci intr_eq0; exact: (hBands i).1.
    by rewrite (@eChi i x hx) e0 eq_sym (negPf hNei) mulr0.
  have [i eI] := @hCover (set_val x) hx hNe.
  rewrite (bigD1 i) //= (@eChi i x hx) eI eqxx mulr1.
  suff -> : (\sum_(l : I | l != i) ci l*chi l x)=0 by rewrite addr0.
  apply: big1=> l hl.
  have he : ci i!=ci l.
    apply/eqP=> h; have hL : l = i := val_inj (esym (intr_inj h)).
    by move: hl; rewrite hL eqxx.
  by rewrite (@eChi l x hx) eI (negPf he) mulr0.
have hResult : is_measure_integral mu (real_total_integrand (fun x=>alpha (set_val x)*w x))
    (cv m Z psi)%:E.
  rewrite /Z current_value_finite_sum.
  apply: (@measure_integral_almost_equal R UT mu hm _ _ _ hSum).
  apply: (@measure_almost_everywhere_mono R UT mu hm _ _ _
    (@current_radon_outside_support_null R h2 N m U hU T hT))=> x hx.
  exists (alpha (set_val x)*w x)%:E; split; last by rewrite real_total_integrand_graph.
  rewrite real_total_integrand_graph -(@eA x hx) big_distrl.
  by congr (_%:E); apply: eq_bigr=> i _; rewrite mulrA.
exact: (EFin_inj (measure_integral_unique hResult
  (@slice_transverse_weight_integral R h2 N m U hU T hT alpha hAlpha psi))).
Qed.

(** Source for [federer_4_3_11_transverse_integral_empty_target]:
    the ball quotients of Federer 4.3.1, p. 437, are
    constant for the target of dimension zero. The
    coefficient condition is the integer-valued case
    of the integral assertion in 4.3.11, p. 449. *)
Theorem federer_4_3_11_transverse_integral_empty_target
    (f : X->R_n R 0)
    (hf : @is_locally_metric_lipschitz R XT
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 0))) U f)
    (z : R_n R 0) :
  let Q := @current_degree_transport R h2 N U hU m (m+0) (esym (addn0 m)) P in
  exists hQ : @is_flat_current R h2 N (m+0) U hU Q,
    @is_map_slice_at R h2 N 0 m U hU f hf Q hQ z P /\ IK m P.
Proof.
move=> Q.
have hPI := slice_transverse_whole_integer_weight.
have hPF := @map_slice_normal_flat R h2 N U hU m K P
  (@integral_current_normal_supported R h2 N U hU K m P hPI).
pose hQ := (ex_intro _ K (@slice_time_flat_transport_supported R h2 N U hU m (m+0)
  (esym (addn0 m)) K P hPF) : @is_flat_current R h2 N (m+0) U hU Q).
exists hQ; split=> //.
have hAt := @slice_empty_target_at R h2 N m U hU f hf Q hQ z.
exact: (eq_ind _ (fun S=>@is_map_slice_at R h2 N 0 m U hU f hf Q hQ z S) hAt P
  (@current_degree_transport_roundtrip R h2 N U hU m (m+0) (esym (addn0 m)) (addn0 m) P)).
Qed.
End WholeIntegerWeight.
