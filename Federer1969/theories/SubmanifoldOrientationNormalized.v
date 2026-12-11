(** Federer (1969), 4.2.29, p. 435. The exact Hausdorff
    carrier and unit orientation of the integration current
    of 4.1.31 determine its variation, density and support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  EuclideanSubmanifoldUP ExteriorGrading AlternatingPairing
  CurrentCoefficientNorms
  CurrentDomain CurrentVectorSpaces CurrentSpaces CurrentEvaluation
  CurrentSupportGeometry CurrentSupportAgreement CurrentTestSupportValueZero
  CurrentIntegrationCriterion DistributionIntegrationRepresentationUP
  CurrentSimpleVectorEuclideanNorm
  NormalisedCurrentSealed CurrentAlmostUnitRepresentationVariation
  CurrentPositiveUnitRepresentation CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentRepresentation HausdorffMeasure MeasureUP
  MeasureBasic MeasureRestriction OpenSubspaceMeasure
  SubspaceBorelRegularMeasure
  MeasureAlmostUP MeasureAlmostBasic MeasurePushforward MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP LatticeL1ApproximationLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubmanifoldOrientationNormalized.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation WT := (current_domain R n W).
Local Notation C := (@current_space R h2 n W hW m).
Local Notation spt := (@current_support R h2 n W hW m).
Local Notation HM := (@hausdorff_measure R XT m).
Local Notation tau := (@open_subspace_measure R XT W (measure_restrict HM B)).
Variable zeta : BT -> VT.
Variable T : C.
Hypothesis hAction : @is_submanifold_orientation_current R h2 n m W hW B zeta T.

(** Source for [submanifold_orientation_current_closure_support]:
    the integration current of Federer 4.2.29, p. 435
    is supported in the closure of its original carrier. *)
Lemma submanifold_orientation_current_closure_support :
  spt T `<=` @closure XT B.
Proof.
pose O := ~` @closure XT B.
have hO : @open XT O := closed_openC (@closed_closure XT B).
have hZero phi : @current_test_support R h2 n m W hW phi `<=` O ->
    @current_value R h2 n W hW m T phi = @current_value R h2 n W hW m 0 phi.
  move=> hPhi.
  pose f b := pairing (zeta b)
    (@current_test_value R h2 n W hW m phi (set_val b)).
  have hFunction : f = (fun _ : BT => 0).
    apply: funext=> b.
    have hNot : ~ O (set_val b).
      by move=> h; exact: h (subset_closure (set_valP b)).
    have hValue := @current_test_value_outside_support_bound
      R h2 n m W hW phi O hPhi (set_val b) hNot.
    by rewrite /f hValue (bil0r (@pairing_bilinear R X R^o m)).
  have hIntegral := hAction phi.
  pose sigma := @open_subspace_measure R XT B HM.
  change (is_measure_integral sigma (real_total_integrand f)
    (@current_value R h2 n W hW m T phi)%:E) in hIntegral.
  rewrite hFunction in hIntegral.
  have hs := @subspace_image_measure_laws R XT B HM
    (@hausdorff_measure_is_measure R XT m).
  have e := EFin_inj
    (measure_integral_unique hIntegral (@real_total_zero_integral R BT sigma
  hs)).
  by rewrite e (linear0 (@current_value R h2 n W hW m)) hom_zeroE.
have hSub := @current_support_difference_agreement R h2 n m W hW T 0 O hO hZero.
rewrite subr0 /O setCK in hSub.
by move=> x hx; exact: (hSub x hx).2.
Qed.

Hypothesis hBW : B `<=` W.
Hypothesis hB : @is_euclidean_submanifold R n m 1%N B.
Hypothesis hFinite : forall K : set XT,
  compact K -> K `<=` W -> (HM (B `&` K) < +oo)%E.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Variable hT : @is_integration_representable_current R h2 n m W hW T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m W hW T hT).
Local Notation rho := (@NormalisedCurrent.auxiliary_density R h2 n m W hW T hT).

(** Source for [submanifold_orientation_current_normalized]:
    the original variation is exactly H^m restricted to the
    manifold and the normalized density is its chosen unit
    orientation there, as used in Federer 4.2.29, p. 435. *)
Theorem submanifold_orientation_current_normalized :
  @CurrentOpenAmbientVariation.value R h2 n m W hW T hT = measure_restrict HM
  B /\
  measure_almost_everywhere mu
    [set x : WT | exists b : BT, set_val x = set_val b /\ rho x = zeta b].
Proof.
have [g [hOn [_ [_ [_ hRep]]]]] :=
  @submanifold_orientation_current_representation
  R h2 n m W hW B zeta hBW hB hFinite hZeta T hAction.
pose xi (x : WT) := g (set_val x).
have hTau := distribution_representation_measure hRep.
have hCarried : measure_almost_everywhere tau [set x : WT | B (set_val x)].
  rewrite /measure_almost_everywhere /open_subspace_measure /measure_restrict.
  have e : B `&` (set_val @` (~` [set x : WT | B (set_val x)])) = set0.
    apply/seteqP; split; last by move=> x.
    move=> x [hx [q hQ eQ]].
    apply: hQ.
    by change (B (set_val q)); rewrite eQ.
  by rewrite e (measure_empty (@hausdorff_measure_is_measure R XT m)).
have hUnit : measure_almost_everywhere tau [set x : WT | VN (xi x) = 1].
  apply: (@measure_almost_everywhere_mono R WT tau hTau _ _ _ hCarried).
  move=> x hx.
  pose b : BT := exist _ (set_val x) (mem_set hx).
  change (VN (g (set_val b)) = 1).
  rewrite (hOn b) (@current_simple_vector_euclidean_norm R h2 n m (zeta b)
    (fun _ => submanifold_orienting_simple hZeta b)).
  exact: submanifold_orienting_unit hZeta b.
have hMeasure := @current_almost_unit_representation_variation
  R h2 n m W hW T tau xi hRep hUnit hT.
split.
- rewrite current_open_ambient_variation_actual hMeasure.
  apply: funext=> A.
  rewrite /measure_pushforward /open_subspace_measure /measure_restrict.
  congr (HM _); apply/seteqP; split.
  + move=> x [hx [q hQ eQ]]; split; first exact hx.
    have hQA : A (set_val q) := hQ.
    by rewrite eQ in hQA.
  move=> x [hBx hx]; split; first exact hBx.
  by exists (exist _ x (mem_set (@hBW x hBx))).
have hRep1 : @is_current_integration_representation R h2 n m W hW T tau
    (fun x : WT => 1 *: xi x).
  by under eq_fun do rewrite scale1r.
have hAgree := @current_positive_unit_density_agreement
  R h2 n m W hW tau xi 1 ltr01 T hRep1 hUnit hT.
rewrite hMeasure in hAgree *.
apply: (@measure_almost_everywhere_mono R WT tau hTau _ _ _
  (measure_almost_everywhere_and hTau hCarried hAgree)).
move=> x [hx hX].
pose b : BT := exist _ (set_val x) (mem_set hx).
exists b; split; first reflexivity.
by rewrite hX /xi -(hOn b).
Qed.
End SubmanifoldOrientationNormalized.
