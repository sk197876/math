(** Federer (1969), 5.2.8(1), p. 544: boundary tests can be
    cut off outside a compact neighbourhood. For a ball, the
    coordinate function on that neighbourhood fixes the sign
    of the outward normal in the action of 4.1.31, p. 391. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormBoundedLinearTopology NormDifferentialUP
  NormOpenDomainLaws NormDifferentialLocal NormDifferentialDirectional NormClassOneUP
  NormRegularity NormRegularityOperations InnerNorm HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct EuclideanScalarCoordinateMaps
  EuclideanCoordinateForms AlternatingZero CurrentSpaces CurrentScalarTestMaps
  CurrentZeroCovectorMaps CurrentFullScalarTestDifferential Distributions
  SmoothFunctionSpaceUP SmoothTestEvaluation SmoothCompactSet SmoothCutoffReplacement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactCoordinateTest.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation F := (@distribution_smooth_space R X R^o NX NS hNX hNS Full hFull).
Local Notation fv := (@distribution_smooth_value R X R^o NX NS hNX hNS Full hFull).
Local Notation hF := (@distribution_smooth_laws R X R^o NX NS hNX hNS Full hFull).
Local Notation TE := (@current_test_space R h2 n Full hFull 0).
Local Notation theta := (@current_test_value R h2 n Full hFull 0).
Local Notation coord i := (@euclidean_scalar_coordinate_map R n i).

(** Source for [compact_scalar_test_replacement]: the cutoff
    of Federer 4.1.1, pp. 344–345, preserves a smooth scalar
    function and its differential on a prescribed compact
    set, as used in 5.2.8(1), p. 544. *)
Theorem compact_scalar_test_replacement (g : X -> R^o) (A : X -> Hom X R^o)
    (K : smooth_compact_set hNX Full) :
  norm_class_all_orders hNX hNS Full g ->
  (forall x, has_norm_differential NX NS Full g x (A x)) ->
  exists (phi : TE) (D : X -> Hom X R^o),
    is_norm_class_one_field NX NS Full (fun x => zero_form_value (theta phi x)) D /\
    forall x, smooth_compact_carrier K x ->
      zero_form_value (theta phi x) = g x /\ D x = A x.
Proof.
move=>hClass hA.
have [f hf] := smooth_function_evaluation_surjective hF hClass.
pose Q := @smooth_cutoff_replacement R X R^o NX NS hNX hNS n
  (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull F fv hF K.
have [W [hW [hKW [_ hAgreement]]]] :=
  @smooth_cutoff_replacement_agrees_near_compact R X R^o NX NS hNX hNS n
    (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull F fv hF K.
pose phi := @current_zero_form_test R h2 n Full hFull (Q f).
have hOn x : W x -> zero_form_value (theta phi x) = g x.
  move=>hx.
  change (@current_zero_form_coefficient R n
    (smooth_test_value (@current_smooth_space_laws R h2 n Full hFull 0) phi x) = g x).
  rewrite /phi current_zero_form_test_values // current_scalar_zero_form_inverse.
  exact: (eq_trans (hAgreement f x hx) (hf x Logic.I)).
have [D [hD _]] := @current_full_scalar_test_differential R h2 n phi.
exists phi, D; split=>// x hx.
have hwx := hKW x hx.
split; first exact: hOn hwx.
have hOpen y : W y -> norm_domain_interior NX W y.
  rewrite openE in hW; move=>hy.
  exact: ((@norm_domain_interior_neighbourhood R X NX hNX W y).2 (hW y hy)).
have hLeft := norm_differential_restrict (fun _ _ => Logic.I) (hOpen x hwx)
  (norm_class_one_differential hD Logic.I).
have hRight := norm_differential_restrict (fun _ _ => Logic.I) (hOpen x hwx)
  (hA x).
exact: (norm_differential_unique hNX hNS
  (norm_differential_domain_agreement hNX hOn hLeft) hRight).
Qed.
(** Source for [compact_coordinate_test]: the test agrees
    with the coordinate function and its differential near
    the closed ball, fixing the sign in the application of
    Federer 4.1.31, p. 391, to 5.2.8(1), p. 544. *)
Theorem compact_coordinate_test (i : 'I_n) (K : smooth_compact_set hNX Full) :
  exists (phi : TE) (D : X -> Hom X R^o),
    is_norm_class_one_field NX NS Full (fun x => zero_form_value (theta phi x)) D /\
    forall x, smooth_compact_carrier K x ->
      zero_form_value (theta phi x) = x i /\ D x = coord i.
Proof.
apply: (@compact_scalar_test_replacement (coord i) (fun _ => coord i) K).
- move=>k; exact: (@norm_class_linear R X R^o NX NS hNX hNS Full (coord i) k
    hFull (euclidean_scalar_coordinate_bounded i)).
- exact: euclidean_coordinate_original_differential.
Qed.
End CompactCoordinateTest.
