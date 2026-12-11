(** Federer (1969), 4.3.8 (2), p. 444: two details for the coarea
    formula 3.2.22 (3) with the weight ||zeta|| on W, f = F|W.

    Proof details supplied (Federer passes over them).  First, ap J_n f
    is H^m almost everywhere bounded on W: 3.2.22, pp. 259-260, gives
    this for a Lipschitzian map, and F agrees near K with a
    Lipschitzian plateau G (the approximate Jacobians of F|W and G|W
    coincide).  Second, the inner integrand of 3.2.22 (3) for the
    weight ||zeta|| on W is ||zeta_y|| on f^-1{y}, because zeta_y(x)
    != 0 only for x in W with F(x) = y.  Here m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral ExteriorGrading
  AlternatingForms AlternatingPairing PairingLinear RealMetricBackground
  SmoothCompactSet LipschitzUP LipschitzBasic NormDifferentialUP
  EuclideanLebesgueDimensions SummableRealFunctionUP SummableRealArithmetic
  SupportedSummableRealExtension PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialFunctionExtensionUP
  PartialSourceTotalAgreement PartialZeroExtension PartialDensityProduct
  PartialMappingMultiplicity PartialMetricLipschitz MeasureRestriction
  MeasureApproximateJacobianUP MeasureApproximateJacobian
  ParameterizedIntegral RectifiableSetUP RectifiableCoareaUP
  RectifiableCoareaIntegrands RectifiableCoareaJacobianAlmostBound
  TotalScalarCutoff CurrentLipschitzGlobalPlateau CurrentCoefficientNorms
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  PartialAbsolutePartsGraph PartialExtendedOrderLoci
  MeasureAbsoluteSummability SlicePropertiesDegreeDensity
  SliceRectifiableZeta SliceRectifiableTwoCoarea SliceRectifiableTwoFibre
  SliceRectifiableTwoMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoMassGraph.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XI:=(inner_metric_space (@euclidean_inner_productP R N)).
Local Notation YI:=(inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Hm:=(@hausdorff_measure R XI (k+n)).
Local Notation Hk:=(@hausdorff_measure R XI k).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R (real_norm_metric_space hNX)
  (real_norm_metric_space hNY) U F.
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation HW:=(measure_restrict Hm W).
Local Notation fW:=(partial_function_source_restrict W
  (partial_function_total F)).
Local Notation J:=(slice_rectifiable_jacobian xi F).
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).
Local Notation ff:=(slice_rectifiable_fibre_field h2 xi F).
Local Notation VN d:=(@current_vector_mass R h2 N d).
Local Notation PV:=(parameterized_integral Hk (fun y=>
  real_total_integrand (fun x=>VN k (ff y x)))).

(** Source for [slice_rectifiable_two_jacobian_bound]: ap J_n f <= C
    H^m almost everywhere on W, Federer 3.2.22, pp. 259-260 (for a
    Lipschitzian map), as used without mention in 4.3.8 (2), p. 444.
    Supporting lemma (proof detail in the header). *)
Lemma slice_rectifiable_two_jacobian_bound:
  exists C:R,0<C /\ measure_almost_everywhere Hm [set x|W x->J x<=C].
Proof.
have hm:=@hausdorff_measure_is_measure R XI (k+n).
have hW:=@current_rectifiable_locus_measurable R h2 N (k+n) U K xi hXi.
have[G [V [Lip [_ [hKV [_ [hAgree [hPos [hBound _]]]]]]]]]:=
  @current_lipschitz_global_plateau_exists R N n U hU K F hF.
have hGB:@is_metric_lipschitz_bound R XI YI setT G Lip.
  split;first exact:ltW hPos.
  by move=>x y _ _;change (NY (G x-G y)<=Lip*NX (x-y));exact:hBound.
have hG:=metric_lipschitz_of_bound hGB.
have hWG x:W x->G x=F x.
  move=>hx;apply:hAgree;apply:hKV.
  exact:(@current_rectifiable_locus_in_compact R h2 N (k+n) U K xi hXi x hx).
have hExt:is_partial_function_total_extension (measure_approximate_jacobian
    HW (k+n) n (partial_function_source_restrict W
      (partial_function_total G))) J.
  rewrite (@partial_source_total_agreement X Y W G F hWG)=>x j hj.
  have hj':=(measure_approximate_jacobian_graph _ _ _ _ _ _).1 hj.
  have hJ':has_measure_approximate_jacobian HW (k+n) n fW x (J x).
    exact:(xgetPex 0 (ex_intro _ j hj')).
  exact:(partial_function_single_valued
    ((measure_approximate_jacobian_graph _ _ _ _ _ _).2 hJ') hj).
have[C [hC hCb]]:=@rectifiable_coarea_jacobian_cutoff_bounded_almost R
  (k+n) N n n W G J (current_rectifiable_field_rectifiable hXi) hW hG hExt.
exists C;split=>//.
apply:(measure_almost_everywhere_mono hm _ hCb)=>x hx hWx.
by move:hx;rewrite /= total_scalar_cutoff_on.
Qed.

(** Source for [slice_rectifiable_two_mass_graph]: the integrand of
    the inner integral of 3.2.22 (3), p. 258, for the weight ||zeta||
    on W is ||zeta_y|| on f^-1{y}, a detail of Federer 4.3.8 (2),
    p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_two_mass_graph (r:X->R) y x t:
  (forall x,r x=VN k (zeta x))->
  partial_function_graph (partial_function_zero_extension 0
    (partial_mapping_fibre fW y)
    (partial_function_source_restrict W (real_total_integrand r))) x t<->
  partial_function_graph (real_total_integrand (fun x=>VN k (ff y x))) x t.
Proof.
move=>hr;rewrite partial_function_zero_extension_graph
  real_total_integrand_graph.
have hV0:=real_seminorm_zero (current_vector_mass_real_norm h2 N k).1.
have hO:~(W x/\F x=y)->VN k (ff y x)=0.
  move=>hn;rewrite /slice_rectifiable_fibre_field;case:pselect=>hFx//.
  case:(eqVneq (zeta x) 0)=>[->//|hz].
  by case:hn;split=>//;case:(slice_rectifiable_zeta_nonzero_locus hz).
have hE:W x/\F x=y->(r x)%:E=(VN k (ff y x))%:E.
  move=>[_ hFx];rewrite hr /slice_rectifiable_fibre_field.
  by case:pselect=>// /(_ hFx).
split.
- case=>[[[hWx hFx] [_ hg]]|[hn ->]].
    by move/real_total_integrand_graph:hg=><-;rewrite hE.
  by rewrite hO.
- move=><-;case:(pselect (W x/\F x=y))=>hx.
    by left;split=>//;split;[exact:hx.1|apply/real_total_integrand_graph;
      exact:hE].
  by right;split=>//;rewrite hO.
Qed.

End SliceRectifiableTwoMassGraph.
