(** Federer (1969), 4.1.32, p. 393: the
    literal full-dimensional affine cell has its unit
    orientation coefficient, not a volume-dependent
    multiplicity. The top-form determinant and the
    absolute determinant in the original coordinate
    substitution cancel. This supporting identity uses
    1.3.4 and 2.7.16, pp. 16 and 134–135,
    with the actual old current pushforward.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentCartesianMapPullback FiniteExteriorPowers
  Hom AffineMaps AffineMapSpaceUP RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct EuclideanLinearMaps
  EuclideanAffineSmooth ExteriorGrading AlternatingForms AlternatingPairing
  CurrentSpaces CurrentEvaluation CurrentPointEvaluation CurrentCompactMapProper
  CurrentCompactPushforwardAlgebra CurrentCompactPushforwardTests
  CurrentJoinAffineSourcePushforward CurrentCartesianMapClass
  CurrentCompactSmoothValue SmoothFormPullbackSealed SmoothTestSpaces
  EuclideanCharacteristicRestriction EuclideanRestrictedCompactSupport
  EuclideanCompactSmoothAction EuclideanTopFormAffinePullback
  EuclideanAffineSubsetIntegral EuclideanLebesgueDimensions
  PartialFunctionUP PartialFunctionPrecomposition PartialZeroExtension
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  RealSubsetFiniteScale SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EuclideanAffineRestrictedCurrent.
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
Variable L:Hom X X.
Variable z:X.
Hypothesis hInjective:injective L.
Local Notation f:=(fun x=>z+L x).
Local Notation hAffine:=(@affine_space_iso_fun_affine R X X (L,z)).
Local Notation hGlobal:=(@euclidean_affine_map_smooth R n n Full hFull f hAffine).
Local Notation hSmooth:=(@current_cartesian_factor_open_class R n n Full hFull f hGlobal).
Local Notation hImage:=(fun (x:X) (_:True)=>Logic.I).
Local Notation d:=(euclidean_det (hom_as_linear L)).
Local Notation c:=(d/`|d|).
Variable W:set X.
Hypothesis hW:measure_measurable Leb W.
Hypothesis hCompact:@compact (real_norm_metric_space hNX) W.
Local Notation T:=(@euclidean_fundamental_restricted_current R h2 n W hW).
Hypothesis hT:@compact (real_norm_metric_space hNX)
  (@current_support R h2 n Full hFull n T).
Hypothesis hImageMeasurable:measure_measurable Leb (f @` W).

(** Source for [euclidean_affine_restricted_current]:
    the original univalent affine image of E^n
    restricted W is det(L)/|det(L)| times the
    literal Euclidean restriction to f(W), supporting
    common cell multiplicities in 4.1.32, p. 393.
    The displayed factor is exactly one or minus one.
    Empty W, arbitrary original measurable/compactness
    witnesses and dimension zero are retained. *)
Theorem euclidean_affine_restricted_current:
  @current_join_affine_current R h2 n n f hAffine n T hT=
    c*:(@euclidean_fundamental_restricted_current R h2 n (f @` W) hImageMeasurable).
Proof.
apply:(@current_values_extensional R h2 n n Full hFull)=>phi.
pose g x:=pairing top (@current_test_value R h2 n Full hFull n phi x).
pose b:=@current_value R h2 n Full hFull n
  (@euclidean_fundamental_restricted_current R h2 n (f @` W) hImageMeasurable) phi.
pose psi:=@SmoothFormPullback.operator R h2 n n n Full Full hFull hFull
  f hImage hSmooth (smooth_test_inclusion (@current_smooth_space_laws R h2 n Full hFull n) phi).
pose a:=@current_compact_smooth_value R h2 n n Full hFull T hT psi.
have hNonzero:d!=0:=(@euclidean_det_injective R n (hom_as_linear L)).2 hInjective.
have hAbsNonzero:`|d|!=0 by rewrite normr_eq0.
have hOriginal:=@euclidean_compact_smooth_subset_action R h2 n W hW hCompact hT psi.
have hTarget:=@euclidean_fundamental_restricted_action R h2 n (f @` W) hImageMeasurable phi.
have hCoordinate:is_measure_subset_integral Leb W
    (partial_function_precompose f (real_total_integrand g)) (`|d|^-1*b)%:E.
  apply:(@euclidean_affine_subset_integral_iff R n L z W
    (real_total_integrand g) (`|d|^-1*b)%:E hInjective hW).2.
  rewrite -EFinM mulrA (mulfV hAbsNonzero) mul1r;exact:hTarget.
have hComposed:is_measure_subset_integral Leb W
    (real_total_integrand (fun x=>g (f x))) (`|d|^-1*b)%:E.
  apply:(measure_integral_graph_equivalent _ hCoordinate)=>x y.
  rewrite !partial_function_zero_extension_graph.
  change ((W x /\partial_function_graph (real_total_integrand g) (f x) y) \/
      (~W x /\y=0%E) <->
    (W x /\partial_function_graph (real_total_integrand (fun x=>g (f x))) x y) \/
      (~W x /\y=0%E)).
  by rewrite !real_total_integrand_graph.
have hScale x:W x->pairing top (@current_smooth_value R h2 n Full hFull n psi x)=
    d*g (f x).
  move=>_;exact:(@euclidean_top_form_affine_pullback R h2 n L z hSmooth phi x).
have hScaled:=@real_subset_integral_multiply_finite_scale R X Leb
  (@euclidean_lebesgue_is_measure R n) W
  (fun x=>pairing top (@current_smooth_value R h2 n Full hFull n psi x))
  (fun x=>g (f x)) (`|d|^-1*b) d hNonzero hScale hComposed.
rewrite mulrA in hScaled.
have hValue:a=c*b:=EFin_inj (measure_integral_unique hOriginal hScaled).
have hPush:=@current_compact_pushforward_test_value R h2 n n n Full Full
  hFull hFull f hImage hSmooth T
  (@current_compact_map_proper R h2 n n n Full Full hFull T f hImage
    (norm_class_continuous (hSmooth 0%N)) hT) hT phi.
change (@current_value R h2 n Full hFull n
  (@current_join_affine_current R h2 n n f hAffine n T hT) phi=a) in hPush.
rewrite hPush current_value_scale;exact:hValue.
Qed.
End EuclideanAffineRestrictedCurrent.

(** Source for [real_orientation_ratio_cases]: a nonzero
    real determinant divided by its absolute value is
    one or minus one, the exact unit orientation
    coefficient used in 4.1.32, p. 393. *)
Lemma real_orientation_ratio_cases (R:realType) (d:R):
  d!=0->d/`|d|= 1 \/d/`|d|= -1.
Proof.
move=>hd;case:(ltgtP d 0)=>[hNegative|hPositive|hZero].
- right;rewrite (ler0_norm (ltW hNegative)) invrN mulrN divff //.
- left;by rewrite (ger0_norm (ltW hPositive)) divff.
- exfalso;by move:hd;rewrite hZero eqxx.
Qed.
