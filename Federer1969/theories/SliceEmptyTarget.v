(** Federer (1969), 4.3.1, pp. 435, 437, in the empty target:
    the ball form is the scalar unit and the dividing volume
    is one. This handles the empty target in 4.3.6. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormRegularity NormRegularityOperations NormDifferentialLinear InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates EuclideanBallVolume
  EuclideanCoordinateForms ExteriorDeterminant CovectorProducts
  AlternatingForms AlternatingDual AlternatingPairing AlternatingZero
  CurrentDiracDensity ExteriorAlgebra ExteriorGrading ExteriorPowers FiniteExteriorPowers
  ExteriorQuotient GradedComponents SimpleZeroDegree
  CurrentSpaces CurrentEvaluation CurrentDegreeTransport CurrentContraction CurrentPointEvaluation
  CurrentTestFormProduct SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation
  SmoothFunctionTopology SmoothTestSubspaces SmoothConstantExistence
  LinearSubspaceRepresentationUP
  SmoothFormPullbackUP SmoothFormPullbackSealed DifferentialFormPullbackUP
  DifferentialFormPullbackLaws ZeroFormScalarProduct
  LipschitzUP MetricClosedBalls FlatCurrentsUP
  MapSliceBallForm MapSliceDefinition MapSliceCurrent MapSliceImage MapSliceSmoothContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [slice_empty_target_volume_unit]: the empty wedge in
    the definition of Omega of Federer 4.3.1, p. 437. Its evaluation
    on the empty coordinate product is one by 1.4.1, p. 17,
    and 1.4.3, p. 19. *)
Local Lemma slice_empty_target_volume_unit (R : realType) (h2 : (1+1:R)!=0) :
  @map_slice_volume_form R h2 0 = @zero_form R (R_n R 0) R^o 1.
Proof.
have hDual := @euclidean_coordinate_products_dual R h2 0 0 (Lambda_top 0) (Lambda_top 0).
rewrite eqxx in hDual.
have hUnit : e_lambda (@coordinate_basis R 0) (ord_tuple 0) =
    @current_scalar_multivector_unit R 0.
  apply: val_inj.
  change (component_val (e_lambda (@coordinate_basis R 0) (ord_tuple 0)) =
    component_val (@current_scalar_multivector_unit R 0)).
  by rewrite (tuple0 (ord_tuple 0)) e_lambdaE /current_scalar_multivector_unit
    zeroth_inclusion_val /exterior_scalar scale1r /= ?exterior_word_nil.
change (pairing (e_lambda (@coordinate_basis R 0) (ord_tuple 0))
  (map_slice_volume_form h2 0) = 1) in hDual.
rewrite hUnit current_scalar_multivector_unit_pairing in hDual.
by rewrite -{1}(zero_form_valueK (map_slice_volume_form h2 0)) hDual.
Qed.

Section SliceEmptyTarget.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R 0).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 0)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 0)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (fun _ : Y => True).
Local Notation hFull :=
  (fun (y : Y) (_ : True) => @norm_full_domain_interior R Y NY y).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation DT d := (@current_test_space R h2 N U hU d).
Local Notation Tr d e h := (@current_degree_transport R h2 N U hU d e h).
Local Notation Flat d := (@is_flat_current R h2 N d U hU).
Local Notation tval d := (@current_test_value R h2 N U hU d).
Local Notation hEY := (@current_smooth_space_laws R h2 0 Full hFull 0).
Local Notation hEX d := (@current_smooth_space_laws R h2 N U hU d).
Local Notation DY := (@current_test_space R h2 0 Full hFull 0).
Local Notation tY := (@current_test_value R h2 0 Full hFull 0).
Local Notation one d := (@zero_form R (R_n R d) R^o 1).

(** Source for [slice_empty_target_unit_test]: the scalar unit
    is a test form in the empty target of Federer 4.3.1, p. 437,
    since the whole space is a compact singleton. *)
Local Lemma slice_empty_target_unit_test : exists phi : DY, forall y, tY phi y = one 0.
Proof.
have [a ha] := smooth_constant_member_exists hFull hEY (one 0).
have hSingle : [set (0 : YT)] = setT.
  apply/seteqP; split=> y _; first exact: Logic.I.
  exact: coordinate_zero.
have hCompact : @compact YT setT by rewrite -hSingle; exact: compact_set1.
pose J := @Build_smooth_compact_set R Y NY hNY Full setT (fun _ _ => Logic.I) hCompact.
have hSupport : smooth_compact_support_subspace hEY a.
  by exists J; move=> x _; exact: Logic.I.
have [phi hPhi] := subspace_representation_full (smooth_test_space_laws hEY) hSupport.
exists phi=> y.
change (@current_smooth_value R h2 0 Full hFull 0 (smooth_test_inclusion hEY phi) y = one 0).
by rewrite hPhi; apply: ha.
Qed.

(** Source for [slice_empty_target_at]: direct calculation of
    the ball limit of Federer 4.3.1, p. 437, for an empty target.
    The scalar pullback uses 4.1.6, p. 354, and the smooth
    contraction of 4.3.1, p. 435. *)
Lemma slice_empty_target_at (T : C (k+0)) (hT : Flat (k+0) T) y :
  @is_map_slice_at R h2 N 0 k U hU f hf T hT y (Tr _ _ (addn0 k) T).
Proof.
have hConst : f = (fun _ => 0) by apply: funext=> x; exact: coordinate_zero.
have hF : norm_class_all_orders hNX hNY U f.
  rewrite hConst=> d.
  exact: (@norm_class_constant R X Y NX NY hNX hNY U 0 d hU).
have [phi hPhi] := slice_empty_target_unit_test.
pose F := @SmoothFormPullback.operator R h2 N 0 0 U Full hU hFull
  f (fun _ _ => Logic.I) hF (smooth_test_inclusion hEY phi).
have hFV x : U x -> @current_smooth_value R h2 N U hU 0 F x = one N.
  move=> hx.
  have hd : has_norm_differential NX NY U f x 0.
    rewrite hConst.
    exact: (@norm_differential_constant R X Y NX NY hNX hNY U x 0 (@hU x hx)).
  have hPull := smooth_form_pullback_values
    (@SmoothFormPullback.laws R h2 N 0 0 U Full hU hFull f (fun _ _ => Logic.I) hF)
    (smooth_test_inclusion hEY phi) hx hd.
  rewrite /F hPull.
  change (A_m_dual (hom_as_linear (0 : Hom X Y)) (tY phi (f x)) = one N).
  rewrite hPhi; apply: form_ext=> t.
  by rewrite A_m_dualE !zero_formE.
have hContract : @map_slice_form_contraction R h2 N 0 k U hU f hf T hT (tY phi) =
    Tr _ _ (addn0 k) T.
  rewrite (@federer_4_3_1_smooth_contraction R h2 N 0 k U hU f hf hF T hT phi).
  apply: (@current_values_extensional R h2 N k U hU)=> psi.
  have he : addnC k 0 = addn0 k := eq_irrelevance _ _.
  rewrite current_contraction_evaluation he.
  congr (@current_value R h2 N U hU k (Tr _ _ (addn0 k) T) _).
  apply: (smooth_test_values_extensional (hEX k))=> x hx.
  change (tval (0+k) (@current_test_form_product R h2 N 0 k U hU F psi) x = tval k psi x).
  by rewrite (@current_test_form_product_values R h2 N 0 k U hU F psi x hx) (hFV x hx)
    original_zero_form_wedge_scalar scale1r.
move=> psi eps he; exists 1; split; first exact: ltr01.
move=> r hr _.
have hBall : @map_slice_ball_form R h2 0 y r = tY phi.
  apply: funext=> z; rewrite hPhi /map_slice_ball_form.
  case: pselect=> hz; first exact: slice_empty_target_volume_unit.
  exfalso; apply: hz.
  rewrite (coordinate_zero y) (coordinate_zero z).
  change (is_true (mdist (0 : YT) 0 <= r)).
  by rewrite real_norm_metric_distanceE subrr (real_seminorm_zero hNY.1); exact: ltW hr.
by rewrite /map_slice_ball_quotient hBall hContract euclidean_unit_ball_volume0
  expr0 mulr1 invr1 scale1r subrr normr0.
Qed.
End SliceEmptyTarget.
