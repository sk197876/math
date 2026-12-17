(** Federer (1969), 4.3.11, p. 449: move the scalar weight across
    the continuous pullback of a chart. The degree-zero restriction
    of 4.1.7, pp. 355–356, extends to the continuous form action of
    4.1.14, p. 372, by uniform approximation on the common support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormCompactFunctionBound NormClassZeroScalarProduct NormScalarClassZeroTopology HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm AlternatingForms AlternatingZero
  SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation CurrentSpaces CurrentDomain
  CurrentPointEvaluation CurrentCoefficientNorms CurrentIntegrationCriterion
  CurrentMassSealed CurrentMassBasic CurrentMassRepresentation NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentOriginalBallFormula CompactCurrentContinuousLoneMember CompactRepresentedCurrentMass
  CurrentContinuousTestActionBound CurrentContinuousTestApproximation CurrentRadonSupport
  CurrentSupportGeometry CurrentLoneSequenceLimit CurrentMeasurableProducts
  CurrentMeasurableProductCoefficients CurrentMeasurableMultiplierSupport
  CurrentCoefficientCompleteness MeasureAlmostUP MeasureAlmostBasic PartialFunctionBasic
  CurrentSliceFlatError SliceTransverseWeightAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightContinuous.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation A := (A_m X R^o m).
Local Notation NA := (@current_form_comass R h2 N m).
Local Notation hNA := (@current_form_comass_real_norm R h2 N m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R N U).
Local Notation C := (@current_space R h2 N U hU m).
Local Notation D := (@current_test_space R h2 N U hU m).
Local Notation ev := (@current_value R h2 N U hU m).
Local Notation tv := (@current_test_value R h2 N U hU m).
Local Notation M := (@CurrentMass.value R h2 N m U hU).
Local Notation spt := (@current_support R h2 N U hU m).
Local Notation Rep := (@is_integration_representable_current R h2 N m U hU).
Local Notation mu P hP := (@NormalisedCurrent.measure R h2 N m U hU P hP).
Local Notation xi P hP := (@NormalisedCurrent.auxiliary_density R h2 N m U hU P hP).
Local Notation laws P hP := (@NormalisedCurrent.laws R h2 N m U hU P hP).
Local Notation Body P hP := (@current_representation_lone_integral R h2 N m U hU P
  (mu P hP) (xi P hP) (laws P hP)).
Local Notation total g := (partial_function_total
  (fun x : UT=>(g (set_val x):real_norm_metric_space hNA))).
Variable K : smooth_compact_set hNX U.
Local Notation K0 := (smooth_compact_carrier K).

(** Source for [slice_transverse_continuous_action_error]:
    the finite-mass estimate supporting the continuous action on
    the chart pullback in Federer 4.1.14, p. 372. *)
Local Lemma slice_transverse_continuous_action_error (P : C) (hP : Rep P)
    (a e : R) (phi psi : X->A) :
  mu P hP setT=a%:E -> spt P `<=` K0 ->
  norm_class_zero NX NA U phi -> norm_class_zero NX NA U psi ->
  (forall x, K0 x -> NA (phi x-psi x)<=e) ->
  `|Body P hP (total phi)-Body P hP (total psi)|<=e*a.
Proof.
move=> hMass hK hPhi hPsi hEstimate.
have hCompact := @current_support_compact_bound R h2 N m U hU K P hK.
have hF := @compact_represented_current_continuous_lone_member R h2 N m U hU P hP hCompact phi hPhi.
have hG := @compact_represented_current_continuous_lone_member R h2 N m U hU P hP hCompact psi hPsi.
have hm := distribution_representation_measure (normalised_distribution_representation_laws (laws P hP)).
have hNull := @current_radon_outside_support_null R h2 N m U hU P hP.
have hPoint : measure_almost_everywhere (mu P hP)
  [set x : UT | NA (phi (set_val x)-psi (set_val x))<=e].
  apply: (@measure_almost_everywhere_mono R UT (mu P hP) hm _ _ _ hNull)=> x hx.
  exact: (@hEstimate (set_val x) (@hK (set_val x) hx)).
exact: (@current_lone_almost_uniform_action_bound R h2 N m U hU P
  (mu P hP) (xi P hP) (laws P hP) a e _ _ hMass hF hG hPoint).
Qed.

Variables (T : C) (hT : Rep T).
Hypothesis hTK : spt T `<=` K0.
Variable alpha : X->R.
Hypothesis hAlpha : norm_class_zero NX (fun t:R^o=>`|t|) U alpha.
Local Notation cform := (fun x : UT=>@zero_form R X R^o (alpha (set_val x))).
Let hCForm := @current_slice_continuous_zero_form_locally_summable R h2 N U (mu T hT)
  (distribution_representation_measure (normalised_distribution_representation_laws (laws T hT)))
  (distribution_representation_radon (normalised_distribution_representation_laws (laws T hT)))
  (fun x : UT=>alpha (set_val x))
  (@norm_class_zero_scalar_restriction_continuous R X NX hNX U alpha hAlpha).
Local Notation S := (@current_measurable_contraction R h2 N 0 m U hU T hT cform hCForm).
Local Notation amul g := (fun x=>alpha x*:g x).

(** Source for [slice_transverse_weight_continuous]: apply the
    continuous chart pullback before the restriction by the class-one
    weight of Federer 4.3.11, p. 449. *)
Theorem slice_transverse_weight_continuous (hS : Rep S) (phi : X->A) :
  norm_class_zero NX NA U phi ->
  Body S hS (total phi)=Body T hT (total (amul phi)).
Proof.
move=> hPhi.
have hST : spt S `<=` spt T.
  exact: (@current_measurable_multiplier_support_subset R h2 N m m U hU (A_m X R^o 0)
    (@current_form_comass R h2 N 0) (@current_form_comass_real_norm R h2 N 0)
    (@current_form_separable R h2 N 0) (@current_density_form_contraction R h2 N 0 m)
    (@current_density_form_contraction_bounded R h2 N 0 m) T hT cform hCForm).
have hSK x : spt S x -> K0 x by move=> hx; exact: (@hTK x (@hST x hx)).
have hTCompact := @current_support_compact_bound R h2 N m U hU K T hTK.
have hSCompact := @current_support_compact_bound R h2 N m U hU K S hSK.
have [a [ha hA]] := @current_finite_mass_value R h2 N m U hU T
  (@compact_represented_current_finite_mass R h2 N m U hU T hT hTCompact).
have [b [hb hB]] := @current_finite_mass_value R h2 N m U hU S
  (@compact_represented_current_finite_mass R h2 N m U hU S hS hSCompact).
have hAT : mu T hT setT=a%:E by rewrite -(@current_represented_mass_total R h2 N m U hU T hT).
have hBS : mu S hS setT=b%:E by rewrite -(@current_represented_mass_total R h2 N m U hU S hS).
have [c [hc hC]] := @norm_class_zero_compact_bounded R X R^o NX (fun t:R^o=>`|t|)
  hNX (@scalar_absolute_value_norm R) U K0 alpha
  (smooth_compact_is_compact K) (smooth_compact_in_domain K) hAlpha.
pose u := Body S hS (total phi).
pose v := Body T hT (total (amul phi)).
change (u=v).
have hApprox e : 0<e -> `|u-v|<e.
  move=> he.
  pose d := e/(b+c*a+1).
  have hCa : 0<=c*a := mulr_ge0 (ltW hc) ha.
  have hDEN : 0<b+c*a+1 := ltr_wpDl (addr_ge0 hb hCa) ltr01.
  have hd : 0<d := divr_gt0 he hDEN.
  have [psi hPsi] := @current_continuous_test_approximation_at_scale R h2 N m U hU K phi hPhi d hd.
  have hTest : norm_class_zero NX NA U (tv psi).
    exact: (norm_class_continuous (@smooth_test_value_smooth R X A NX NA hNX hNA U
      (@current_smooth_space R h2 N U hU m) (@current_smooth_value R h2 N U hU m)
      (@current_smooth_space_laws R h2 N U hU m) psi 0%N)).
  have hErr x : K0 x -> NA (phi x-tv psi x)<=d.
    move=> hx; rewrite (real_seminorm_subtract hNA.1); exact: ltW (@hPsi x hx).
  have hBoundS : (M S<=b%:E)%E by rewrite hB.
  have hLeft := @current_continuous_test_action_error_bound R h2 N m U hU K S hS b d phi psi
    hBoundS hSK hPhi (ltW hd) hErr.
  have hAmul g : norm_class_zero NX NA U g -> norm_class_zero NX NA U (amul g).
    exact: (@norm_class_zero_scalar_product R X A NX NA hNA U alpha g hAlpha).
  have hRight := @slice_transverse_continuous_action_error T hT a (c*d) (amul (tv psi)) (amul phi)
    hAT hTK (hAmul (tv psi) hTest) (hAmul phi hPhi).
  have hRE x : K0 x -> NA (amul (tv psi) x-amul phi x)<=c*d.
    move=> hx; rewrite -scalerBr (real_seminorm_scale hNA.1).
    have hPos := real_seminorm_nonnegative hNA.1 (tv psi x-phi x).
    apply: (ler_pM (normr_ge0 _) hPos (@hC x hx)).
    by rewrite (real_seminorm_subtract hNA.1); exact: @hErr x hx.
  have hR := hRight hRE.
  have eqPsi := @slice_transverse_weight_action R h2 N m U hU T hT hTCompact alpha hAlpha psi.
  have eU : u-v = (u-ev S psi)+(Body T hT (total (amul (tv psi)))-v).
    by rewrite eqPsi; ring.
  rewrite eU; apply: le_lt_trans (ler_normD _ _) _.
  apply: le_lt_trans (lerD hLeft hR) _.
  have eqD : d*b+c*d*a=d*(b+c*a) by ring.
  have eBound : d*(b+c*a+1)=e by rewrite /d (divfK (lt0r_neq0 hDEN)).
  by rewrite eqD -eBound [d*(b+c*a+1)]mulrDr mulr1 ltrDl.
apply/eqP; rewrite -subr_eq0 -normr_eq0.
case: (eqVneq `|u-v| 0)=> // hn.
have hPos : 0<`|u-v| by rewrite lt0r hn normr_ge0.
have hh := @hApprox `|u-v| hPos.
by rewrite ltxx in hh.
Qed.
End WeightContinuous.
