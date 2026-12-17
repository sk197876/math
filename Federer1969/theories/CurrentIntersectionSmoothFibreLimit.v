(** Federer (1969), 4.3.20, p. 461. Every target level
    has the displayed shifted-diagonal slice. The normalized
    ball actions of 4.3.1, p. 437, converge on each compact
    test by continuity of the scalar parameter action. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading FiniteCoordinates FiniteExteriorPowers AlternatingPairing AlternatingDual
  SmoothTestSpaces CurrentSpaces CurrentDegreeTransport CurrentDegreeTransportComposition
  CurrentBoundary CurrentPointEvaluation CurrentContraction CurrentDensityAction CurrentCoefficientNorms
  CurrentVectorSpaces CurrentSmoothLebesgue CurrentSmoothDuality CurrentConstantFields
  EuclideanFundamentalCurrent CurrentAmbientCartesianProduct CurrentEuclideanLinearSmooth
  CurrentFlatLipschitzPushforwardSealed FlatCurrentsUP
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP SummableRealArithmetic
  EuclideanLebesgueDimensions EuclideanBallVolume CompactSummableFieldLaws
  MapSliceDefinition MapSliceTopAction MapSliceBallForm MapSliceLocalFlat MapSliceSmoothLimit
  SliceLocalTestLimits SlicePropertiesMass CurrentIntersectionMaps CurrentIntersectionProductVolume
  CurrentIntersectionSmoothTests CurrentIntersectionSmoothIntegral CurrentIntersectionSmoothFibreAction
  CurrentIntersectionCompactScalarDensity CurrentIntersectionCompactTestImage
  CurrentIntersectionContinuousBallMean.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothFibreLimit.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n l d : nat.
Hypothesis hl : (l<=n)%N.
Local Notation j := (n-l)%N.
Local Notation k := (j+d)%N.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i a := (@current_space R h2 i (U i) (hU i) a).
Local Notation DT i a := (@current_test_space R h2 i (U i) (hU i) a).
Local Notation TV i a := (@current_test_value R h2 i (U i) (hU i) a).
Local Notation Ev i a := (@current_value R h2 i (U i) (hU i) a).
Local Notation V a := (@current_vector_smooth_space R h2 n (U n) (hU n) a).
Local Notation inc i a := (smooth_test_inclusion (@current_smooth_space_laws R h2 i (U i) (hU i) a)).
Local Notation L a := (@current_smooth_lebesgue_map R h2 n a).
Local Notation Prod a b := (@current_ambient_cartesian_product R h2 n n a b).
Local Notation f := (@current_intersection_difference R n).
Local Notation hf := (@current_euclidean_linear_smooth R M n f (U M) (hU M)).
Local Notation hfLip := (@map_slice_smooth_local_lipschitz R M n (U M) f hf).
Local Notation Range := (fun (_ : X M) (_ : True) => (Logic.I : True)).
Local Notation s := ((-1:R)^+((n+k) * l)%N).
Local Notation b := ((-1:R)^+(n*d)%N).
Local Notation c := (b*s).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation Top := (@euclidean_fundamental_current R h2 n).
Local Notation Omega := (map_slice_volume_form h2 n).
Local Notation omega := (@current_constant_form R h2 n (U n) (hU n) n Omega).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation TT a z e := (@current_test_degree_transport R h2 M (U M) (hU M) a z e).

(** Source for [current_intersection_smooth_product_degree]: the
    degree k+l=n+d in the slice formula of Federer 4.3.20, p. 461. *)
Lemma current_intersection_smooth_product_degree : (k+l=n+d)%N.
Proof. by rewrite addnAC (subnK hl). Qed.
Local Notation e0 := current_intersection_smooth_product_degree.

Variables (e : (k+l=d+n)%N) (S : C n k) (eta : V l).
Local Notation psi := (@current_smooth_duality_lower R h2 n l hl (U n) (hU n) eta).
Local Notation Raw := (Prod k l S (L l eta)).
Local Notation P := (@current_degree_transport R h2 M (U M) (hU M) (k+l)%N (d+n)%N e Raw).
Hypothesis hP : @is_locally_flat_current R h2 M (d+n)%N (U M) (hU M) P.
Local Notation Z := (@current_intersection_smooth_fibre R h2 n j d S psi).

(** Source for [federer_4_3_20_smooth_fibre_limit]: the
    pointwise identity for every z in Federer 4.3.20, p. 461,
    with the actual local slice of 4.3.1, p. 437. *)
Theorem federer_4_3_20_smooth_fibre_limit z :
  @is_map_slice_local_at R h2 M n d (U M) (hU M) f hfLip P hP z (s*:Z z).
Proof.
apply: (@slice_local_at_limits R h2 M n d (U M) (hU M) f hfLip P hP z (s*:Z z)).2=> rho.
have [tau hTau] := @current_intersection_substitution_test R h2 n d rho.
have [v [hV _]] := @current_intersection_smooth_fibre_action R h2 n j d S psi rho tau hTau omega.
have hV0 y : pairing top (TV n n v y) = Ev M d (Z y) rho.
  by rewrite hV (@current_constant_form_values R h2 n (U n) (hU n) n Omega y Logic.I)
    (@current_intersection_volume_unit R h2 n) mul1r.
have [hU0 [D hD]] := @current_intersection_compact_scalar_density R h2 n v c.
pose P0 := @current_contraction R h2 M d n (U M) (hU M) (inc M d rho) P.
pose hP0 := @slice_local_test_contraction_flat R h2 M n d (U M) (hU M) P hP rho.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 M n n (U M) (U n)
  (hU M) (hU n) f Range hfLip P0 hP0.
have hDens : @is_current_density_action R h2 n n mu
    (@compact_summable_field_value R [the topologicalType of real_norm_metric_space (hN n)] (exterior_power (X n) n)
      (@current_vector_mass R h2 n n) (@current_vector_mass_real_norm R h2 n n) mu hm D) Q.
  move=> theta.
  have eQ := @current_intersection_compact_test_image R h2 M n d f P hP rho theta.
  fold Q in eQ.
  rewrite current_degree_transport_evaluation current_test_degree_transport_composition
    (Prop_irrelevance (eq_trans (addnC n d) (esym e)) (esym e0)) in eQ.
  change (Ev n n Q theta = b * Ev M (k+l)%N Raw
    (@current_intersection_original_test R h2 n j d rho l (esym e0) theta)) in eQ.
  rewrite (@current_intersection_smooth_integral R h2 n l d hl (esym e0) eta rho tau hTau theta S)
    mulrA in eQ.
  have [vTheta [hTheta hAct]] := @current_intersection_smooth_fibre_action R h2 n j d S psi rho tau hTau
    (inc n n theta).
  rewrite hAct in eQ.
  have hI := @real_total_integral_scale R (X n) mu hm _ _ c
    (@euclidean_fundamental_current_action R h2 n vTheta).
  rewrite eQ hD.
  have eI : (fun y => pairing ((c * pairing top (TV n n v y))*:top) (TV n n theta y)) =
      (fun y => c * pairing top (TV n n vTheta y)).
    apply: funext=> y.
    rewrite (bilZl (@pairing_bilinear R (X n) R^o n)) hTheta hV0.
    change ((c * Ev M d (Z y) rho) * pairing top (TV n n theta y) =
      c * (pairing top (TV n n theta y) * Ev M d (Z y) rho)).
    by rewrite -mulrA [Ev M d (Z y) rho * _]mulrC.
  by rewrite eI.
have hBall r := @map_slice_ball_subset_integral R h2 n Q D z r hDens.
have ePair : (fun y => pairing ((c * pairing top (TV n n v y))*:top) Omega) =
    (fun y => c * pairing top (TV n n v y)).
  apply: funext=> y.
  rewrite (bilZl (@pairing_bilinear R (X n) R^o n)) (@current_intersection_volume_unit R h2 n).
  change ((c * pairing top (TV n n v y)) * 1 = c * pairing top (TV n n v y)).
  by rewrite mulr1.
have hMean := @current_intersection_continuous_ball_mean R n
  (fun y => c * pairing top (TV n n v y)) z
  (fun r => map_slice_top_action Q (map_slice_ball_form h2 z r)) hU0
  (fun r _ => ltac:(have hb0 := hBall r; by rewrite hD ePair in hb0)).
have hScaled := slice_radial_limit_scale b hMean.
have hb : b*b = 1 by rewrite -expr2 sqrr_sign.
have eLimit : b * (c * pairing top (TV n n v z)) = s * Ev M d (Z z) rho.
  by rewrite hV0 -[c * _]mulrA (mulrA b b) hb mul1r.
rewrite eLimit in hScaled.
have eFun : (fun r => @slice_local_test_quotient R h2 M n d (U M) (hU M) f hfLip P hP rho z r) =
    (fun r => b * ((euclidean_unit_ball_volume R n * r^+n)^-1 *
      map_slice_top_action Q (map_slice_ball_form h2 z r))).
  apply: funext=> r; rewrite /slice_local_test_quotient -/P0 -/hP0 -/Q.
  by rewrite [b * (_ * _)]mulrCA.
by rewrite eFun current_value_scale.
Qed.
End CurrentIntersectionSmoothFibreLimit.
