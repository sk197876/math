(** Federer (1969), 4.3.8 (1), p. 444, supplied proof detail for bounded
    Baire forms: a summable dominating function.  For fixed psi in
    D^(m-n)(U) there is an H^m summable H >= 0 with
    |<xi restricted <a, /\^n ap Df>(x), psi(x)>| <= ||a|| H(x) for every
    n-form a on R^n and every x.  H is built from a test form theta
    whose values on f(K) lie within ||Omega|| / 2 of Omega (4.1.5,
    p. 349, uniform approximation; 4.1.14, p. 372), from (1) for test
    forms, and from the one-dimensionality of the n-forms on R^n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormOpenDomainLaws NormDifferentialLinear InnerNorm
  InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct HausdorffMeasure MeasureUP MeasureIntegralUP
  ExteriorGrading ExteriorHomogeneousProducts AlternatingForms
  AlternatingDual AlternatingPairing AlternatingProduct ExteriorMaps
  LeftInterior ScalarCoefficients LipschitzUP
  SmoothCompactSet SmoothTestSpaces SmoothFormPullbackUP
  SmoothFormPullbackSealed SummableRealFunctionUP CurrentSpaces
  FlatCurrentsUP CurrentTestFormProduct CurrentContraction
  CurrentDegreeTransport CurrentCartesianZeroSwapSlice
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat CurrentRectifiableSourceSupport
  EuclideanBlockLinearMaps MapSliceTopAction MapSliceCurrent
  MapSliceSmoothContraction MapSliceSupport SliceGraphMaps
  SliceGraphCurrents SliceRectifiableAlgebra SliceRectifiableDifferential
  SliceRectifiableGraphAction SliceRectifiableProjectionAction
  SliceRectifiableTestBaire PartialFunctionPostcomposition
  PartialFunctionUP PartialAbsolutePartsGraph MeasureIntegralAbsolute
  MeasureIntegralGraphEquivalence
  SummableRealArithmetic NormClassZeroWhole CurrentLipschitzCompactImage
  CurrentContinuousTestApproximation CurrentCoefficientNorms MapSliceBallForm
  SliceRectifiableContractionTest SliceRectifiableTopForm
  SliceRectifiableContractionScalar.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_rectifiable_absolute_graph]: the absolute value
    |f| of a real function f as an extended real integrand, Federer
    2.4.2, p. 81, used for the dominating function in 4.3.8 (1),
    p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_absolute_graph (R:realType) (X:Type) (f:X->R) x z:
  partial_function_graph (partial_extended_function_absolute_value
    (real_total_integrand f)) x z<->
  partial_function_graph (real_total_integrand (fun y=>`|f y|)) x z.
Proof.
split.
  case=>y [/real_total_integrand_graph <- <-].
  by apply/real_total_integrand_graph;rewrite abse_EFin.
move/real_total_integrand_graph=><-.
exists (f x)%:E;split;first exact/real_total_integrand_graph.
by rewrite abse_EFin.
Qed.

Section SliceRectifiableContractionDominator.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation Z:=(R_n R (N+n)).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R (N+n))).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNZ:=(inner_norm_real_norm
  (@euclidean_inner_productP R (N+n))).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hFullY:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation A:=(A_m Y R^o n).
Local Notation DY:=(@current_test_space R h2 n FullY hFullY n).
Local Notation tY phi:=(@current_test_value R h2 n FullY hFullY n phi).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable T:@current_space R h2 N U hU (k+n).
Hypothesis hT:@is_current_rectifiable_source R h2 N (k+n) U hU xi T.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation tX d psi:=(@current_test_value R h2 N U hU d psi).
Local Notation V:=(@slice_graph_domain R N n U).
Local Notation hV:=(@slice_graph_domain_open R N n U hU).
Local Notation G:=(@slice_graph_map R N n F).
Local Notation hGI:=(@slice_graph_image R N n U F).
Local Notation hGL:=(@slice_graph_lipschitz R N n U hU F hF).
Local Notation q:=(@euclidean_last_block R N n).
Local Notation hQL:=(@slice_graph_last_lipschitz R N n U hU).
Local Notation hq:=(@federer_4_3_7_last_class_infinity R N n U hU).
Local Notation hTF:=(@current_rectifiable_simple_density_flat R h2 N (k+n)
  U hU K xi T hXi hT).
Local Notation SF phi:=(@map_slice_form_contraction R h2 N n k U hU F hF
  T hTF phi).
Local Notation Df x:=(hom_as_linear (slice_rectifiable_differential xi F x)).
Local Notation E x:=(hom_as_linear (slice_rectifiable_graph_hom
  (slice_rectifiable_differential xi F x))).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation Omega:=(map_slice_volume_form h2 n).
Local Notation c:=(@slice_rectifiable_top_coefficient R n).
Local Notation eta:=(@slice_rectifiable_contraction_field R h2 N n k xi F).
Local Notation I phi psi x:=(pairing (eta phi x) (tX k psi x)).

(** Source for [slice_rectifiable_contraction_dominator]: for fixed psi
    in D^(m-n)(U) the integrands <xi restricted <phi o f, /\^n ap Df>,
    psi> of Federer 4.3.8 (1), p. 444, with ||phi|| <= D are dominated
    by D H for one H^m summable H.  Supplied detail for the bounded
    convergence theorem, 2.4.9, p. 85.  Supporting lemma. *)
Lemma slice_rectifiable_contraction_dominator (psi:DT k):
  exists H:X->R,(exists b:R,is_measure_integral Hm (real_total_integrand H)
    b%:E) /\ (forall x,0<=H x) /\
    forall (a:A) x,`|I (fun=>a) psi x|<=AN a*H x.
Proof.
have hm:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n).
pose KY:=@current_lipschitz_compact_image R N n U FullY hU F
  (fun _ _=>Logic.I) hF K.
have hc:norm_class_zero NY AN FullY (fun=>Omega).
  apply:(@norm_continuous_whole_class_zero R Y A NY AN hNY hAN (fun=>Omega)).
  exact:cst_continuous.
have[P hP]:=@current_continuous_test_approximation R h2 n n FullY hFullY KY
  (fun=>Omega) hc.
have[_ hO]:=slice_rectifiable_top_comass h2 Omega.
have hO2:0<AN Omega/2 by rewrite divr_gt0 // ltr0n.
have[delta [hd hD]]:=hP _ hO2.
pose theta:=P (delta/2).
have hTheta x:smooth_compact_carrier K x->
    1<=2*`|c (tY theta (F x))|.
  move=>hx.
  have hLt:AN (tY theta (F x)-Omega)<AN Omega/2.
    apply:(hD (delta/2));[lra|lra|by exists x].
  set t:=tY theta (F x).
  have hc1:c Omega = 1 by exact:slice_rectifiable_top_unit_pairing.
  have hlin:c (t-Omega)=c t-1.
    have->:t-Omega=(-1)*:Omega+t by rewrite scaleN1r addrC.
    by rewrite slice_rectifiable_top_coefficient_linear hc1 mulN1r addrC.
  have[hcm _]:=slice_rectifiable_top_comass h2 (t-Omega).
  rewrite hcm hlin in hLt.
  have hs:`|c t-1|<1/2.
    move:hLt;set s:=`|c t-1|;have:=normr_ge0 (c t-1);rewrite -/s;nra.
  have h1:1-c t<=`|c t-1| by rewrite distrC ler_norm.
  have h2t:=ler_norm (c t).
  lra.
have hTest:=@federer_4_3_8_1_test_form R h2 N n k U hU K xi hXi T hT F hF
  theta psi.
have hSum:is_measure_summable Hm
    (real_total_integrand (fun x=>I (tY theta) psi x)).
  by exists (@current_value R h2 N U hU k (SF (tY theta)) psi).
have[b hb]:=measure_summable_absolute_value hm hSum.
have hb':=measure_integral_graph_equivalent
  (@slice_rectifiable_absolute_graph R X _) hb.
exists (fun x=>2/AN Omega*`|I (tY theta) psi x|).
split;first by exists (2/AN Omega*b);exact:real_total_integral_scale.
have hH x:0<=2/AN Omega*`|I (tY theta) psi x|.
  apply:mulr_ge0;last exact:normr_ge0.
  by apply:divr_ge0;[exact:ler0n|exact:ltW].
split;first exact:hH.
move=>a x.
have hS phi:=@slice_rectifiable_contraction_scalar R h2 N n k xi F phi x
  (tX k psi x).
have[hx|hx]:=pselect (smooth_compact_carrier K x);last first.
  rewrite (@slice_rectifiable_contraction_outside R h2 N n k U K xi hXi F
    (fun=>a) x _ hx) normr0.
  exact:(mulr_ge0 (real_seminorm_nonnegative hAN.1 a) (hH x)).
have hIO:`|I (fun=>Omega) psi x|<=2*`|I (tY theta) psi x|.
  rewrite (hS (tY theta)) normrM.
  have:=hTheta x hx;have:=normr_ge0 (I (fun=>Omega) psi x).
  set q:=`|I (fun=>Omega) psi x|;set r:=`|c (tY theta (F x))|;nra.
have[ha _]:=slice_rectifiable_top_comass h2 a.
have hca:`|c a|=AN a/AN Omega by rewrite ha mulfK // gt_eqF.
rewrite (hS (fun=>a)) normrM hca.
have->:AN a*(2/AN Omega*`|I (tY theta) psi x|)=
  AN a/AN Omega*(2*`|I (tY theta) psi x|) by ring.
apply:ler_wpM2l=>//.
by rewrite divr_ge0 ?(real_seminorm_nonnegative hAN.1) ?ltW.
Qed.
End SliceRectifiableContractionDominator.
