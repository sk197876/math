(** Federer (1969), 4.1.32, p. 393: reverse
    the orientation of the original restricted Euclidean
    current by an orientation-reversing linear involution.
    The proof is the preceding coordinate change of
    variables, 2.7.16, pp. 134–135, and determinant
    action on top forms, 1.3.4, p. 16.
    No triangulation or new measure is introduced.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentCartesianMapPullback FiniteExteriorPowers
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct EuclideanLinearMaps
  EuclideanAffineSmooth ExteriorGrading AlternatingForms AlternatingPairing
  CurrentSpaces CurrentEvaluation CurrentPointEvaluation CurrentCompactMapProper
  CurrentCompactPushforwardAlgebra CurrentCompactPushforwardTests
  CurrentJoinAffineSourcePushforward CurrentCartesianMapClass
  CurrentCompactSmoothValue SmoothFormPullbackSealed SmoothTestSpaces
  SmoothCompactSet SmoothCompactImage EuclideanCharacteristicRestriction
  EuclideanRestrictedCompactSupport EuclideanCompactSmoothAction
  EuclideanTopFormLinearPullback EuclideanLebesgueDimensions
  EuclideanLinearSubsetIntegral PartialFunctionUP PartialFunctionPrecomposition
  PartialZeroExtension MeasureUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  RealSubsetFiniteScale SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EuclideanReflectionRestrictedCurrent.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation top:=(e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Variable r:Hom X X.
Hypothesis hInvolution:cancel r r.
Hypothesis hDet:euclidean_det (hom_as_linear r)= -1.
Local Notation hAffine:=(@linear_affine_map R X X (hom_as_linear r)).
Local Notation hGlobal:=(@euclidean_affine_map_smooth R n n Full hFull r hAffine).
Local Notation hSmooth:=(@current_cartesian_factor_open_class R n n Full hFull r hGlobal).
Local Notation hImage:=(fun (x:X) (_:True)=>Logic.I).
Variable W:set X.
Hypothesis hW:measure_measurable Leb W.
Hypothesis hCompact:@compact (real_norm_metric_space hNX) W.
Local Notation T:=(@euclidean_fundamental_restricted_current R h2 n W hW).
Hypothesis hT:@compact (real_norm_metric_space hNX)
  (@current_support R h2 n Full hFull n T).
Hypothesis hImageMeasurable:measure_measurable Leb (r @` W).

(** Source for [euclidean_reflection_restricted_current]:
    r#(E^n restricted W) is minus E^n restricted r(W)
    for the original determinant-minus-one involution,
    supporting the orientation reversal in 4.1.32,
    p. 393. All original compact-region and
    measurability witnesses are allowed; neither a
    nonempty region nor positive region measure is
    required. Positive dimension is needed only to
    obtain such an involution, not as a new premise
    of this conditional identity. *)
Theorem euclidean_reflection_restricted_current:
  @current_join_affine_current R h2 n n r hAffine n T hT=
    -(@euclidean_fundamental_restricted_current R h2 n (r @` W) hImageMeasurable).
Proof.
apply:(@current_values_extensional R h2 n n Full hFull)=>phi.
pose g x:=pairing top (@current_test_value R h2 n Full hFull n phi x).
pose b:=@current_value R h2 n Full hFull n
  (@euclidean_fundamental_restricted_current R h2 n (r @` W) hImageMeasurable) phi.
pose psi:=@SmoothFormPullback.operator R h2 n n n Full Full hFull hFull
  r hImage hSmooth (smooth_test_inclusion (@current_smooth_space_laws R h2 n Full hFull n) phi).
pose a:=@current_compact_smooth_value R h2 n n Full hFull T hT psi.
have hOriginal:=@euclidean_compact_smooth_subset_action R h2 n W hW hCompact hT psi.
have hTarget:=@euclidean_fundamental_restricted_action R h2 n (r @` W) hImageMeasurable phi.
have hInjective:injective (hom_as_linear r):=can_inj hInvolution.
have hAbsDet:`|euclidean_det (hom_as_linear r)|= 1.
  by rewrite hDet normrN normr1.
have hCoordinate: is_measure_subset_integral Leb W
    (partial_function_precompose (hom_as_linear r) (real_total_integrand g)) b%:E.
  apply:(@euclidean_linear_subset_integral_iff R n (hom_as_linear r) W
    (real_total_integrand g) b%:E hInjective hW).2.
  rewrite hAbsDet mul1e;exact:hTarget.
have hComposed:is_measure_subset_integral Leb W
    (real_total_integrand (fun x=>g (r x))) b%:E.
  apply:(measure_integral_graph_equivalent _ hCoordinate)=>x y.
  rewrite !partial_function_zero_extension_graph.
  change ((W x /\partial_function_graph (real_total_integrand g) (r x) y) \/
      (~W x /\y=0%E) <->
    (W x /\partial_function_graph (real_total_integrand (fun x=>g (r x))) x y) \/
      (~W x /\y=0%E)).
  by rewrite !real_total_integrand_graph.
have hScale x:W x->pairing top (@current_smooth_value R h2 n Full hFull n psi x)=
    (-1:R)*g (r x).
  move=>_;rewrite /psi (@euclidean_top_form_linear_pullback R h2 n r hSmooth phi x).
  by rewrite hDet.
have hNegative:=@real_subset_integral_multiply_finite_scale R X Leb
  (@euclidean_lebesgue_is_measure R n) W
  (fun x=>pairing top (@current_smooth_value R h2 n Full hFull n psi x))
  (fun x=>g (r x)) b (-1) (ltac:(by rewrite oppr_eq0 oner_eq0)) hScale hComposed.
rewrite mulN1r in hNegative.
have hValue:a= -b:=EFin_inj (measure_integral_unique hOriginal hNegative).
have hPush:=@current_compact_pushforward_test_value R h2 n n n Full Full
  hFull hFull r hImage hSmooth T
  (@current_compact_map_proper R h2 n n n Full Full hFull T r hImage
    (norm_class_continuous (hSmooth 0%N)) hT) hT phi.
change (@current_value R h2 n Full hFull n
  (@current_join_affine_current R h2 n n r hAffine n T hT) phi=a) in hPush.
rewrite hPush current_value_negate;exact:hValue.
Qed.
End EuclideanReflectionRestrictedCurrent.
