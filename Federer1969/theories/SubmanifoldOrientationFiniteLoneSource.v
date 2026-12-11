(** Federer (1969), 4.1.31(2), p. 390:
    a finite auxiliary manifold section has
    an actual unit Hausdorff L1 orientation
    field. Its zero extension keeps the
    original all-test orientation action. Finiteness
    belongs only to this internally chosen
    local section, not its whole component. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import HausdorffClosedCoverAgreement
  RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentVectorCompleteness CurrentSpaces
  EuclideanSubmanifoldUP SubmanifoldBorel SubmanifoldOrientationUP
  SubmanifoldOrientationExtension SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationAmbientAction CurrentRectifiableSourceUP
  HausdorffMeasure BorelRegularMeasureUP MeasureUP MeasureBasic
  MeasureLpMembershipUP PartialFunctionBasic BoundedRestrictedVectorIntegrability
  CurrentCarrierTotalField.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orientation_finite_lone_source]:
    the finite local unit source used
    to identify a coefficient in
    4.1.31(2), p. 390. Its current
    is the original current supplied by
    the independent orientation action; no new
    global current is substituted for it. *)
Theorem submanifold_orientation_finite_lone_source
    (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (A:set (R_n R n))
    (eta:set_type (A:set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))))->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (P:@current_space R h2 n U hU m) :
  @is_euclidean_submanifold R n m 1 A ->
  @is_submanifold_orienting_field R h2 n m A eta ->
  (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m A< +oo)%E ->
  @is_submanifold_orientation_current R h2 n m U hU A eta P ->
  exists g:R_n R n->exterior_power (R_n R n) m,
    (forall x,~A x->g x=0) /\
    (forall x,A x->@current_vector_mass R h2 n m (g x)= 1) /\
    is_measure_lp_function (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) 1%R
      (partial_function_total (fun x=>(g x:real_norm_metric_space
        (@current_vector_mass_real_norm R h2 n m)))) /\
    @is_current_rectifiable_source R h2 n m U hU g P.
Proof.
move=>hA hEta hFinite hP.
pose X:=R_n R n.
pose IT:=inner_metric_space (@euclidean_inner_productP R n).
pose XT:=real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
pose H:=@hausdorff_measure R IT m.
pose V:=exterior_power X m.
pose VN:=@current_vector_mass R h2 n m.
pose hVN:=@current_vector_mass_real_norm R h2 n m.
pose AT:=[the topologicalType of set_type (A:set XT)].
have hH:=@hausdorff_measure_is_measure R IT m.
have hAMeas:=borel_regular_borel_measurable hH
  (@hausdorff_measure_borel_regular R IT m)
  (@euclidean_submanifold_borel R n m 1 A hA).
have [g [hOn [hOff [hMeas hUnit]]]]:=
  @submanifold_orientation_measurable_extension R h2 n m A eta hA hEta.
have hNorm x:A x->VN (g x)= 1.
  move=>hx;pose a:AT:=exist _ x (mem_set hx);exact:hUnit a.
have hBound x:VN (g x)<=1.
  case:(pselect (A x))=>hx;first by rewrite (hNorm x hx).
  have hZero : VN 0 = 0 := real_seminorm_zero hVN.1.
  by rewrite (@hOff x hx) hZero ler01.
have hFiniteNumber:H A \is a fin_num.
  have hNonnegative : (0 <= H A)%E := measure_nonnegative hH A.
  rewrite (ge0_fin_numE hNonnegative); exact hFinite.
have hValue:H A=(fine (H A))%:E := esym (fineK hFiniteNumber).
have [D [hCountable hDense]]:=@current_multivector_mass_separable R h2 n m.
have hRestricted:=@bounded_restricted_vector_lone R X V VN hVN D H hH A
  (fine (H A)) 1 (fun x=>(g x:real_norm_metric_space hVN))
  hCountable hDense hValue hMeas hBound.
have [f [hFOn [hFOff [hFLp _]]]]:=@current_carrier_total_field R h2 n m
  H hH A hAMeas g hRestricted.
have hSame:f=g.
  apply:funext=>x;case:(pselect (A x))=>hx;first exact:@hFOn x hx.
  by rewrite (@hFOff x hx) (@hOff x hx).
have hLp:is_measure_lp_function H 1%R
    (partial_function_total (fun x=>(g x:real_norm_metric_space hVN))).
  by rewrite -hSame.
exists g;split;first exact:hOff.
split;first exact:hNorm.
split;first exact:hLp.
exact:(@submanifold_orientation_current_ambient_action R h2 n m U hU A
  eta g P hA hOn hOff hP).
Qed.
