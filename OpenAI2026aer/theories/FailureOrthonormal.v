(** OpenAI (2026), Lemma 7.2. Orthonormalisation of a smooth family of injections *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

From Federer Require Import InnerConvex SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationStraightening NormCoordinateTangent.
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import EuclideanHomOperator EuclideanHomRegularity ContinuousOperatorUP
  NormOperatorNormUP HomSpaceNormTopology LinearBasis HomInner HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardProjectionFormula AllardProjectionSmooth.
From OpenAI2026aer Require Import GluedOperator GluedProduct GluedJetPair
  GluedJetSubstitution OperatorCalculus.
From Federer Require Import NormRegularityFiniteSum.
From OpenAI2026aer Require Import GluedProjection.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean.
From Federer Require Import NormDifferentialChain NormDifferentialDirectional
  CriticalRelativeDifferentialLaws RelativeClassUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From OpenAI2026aer Require Import GluedTangentProjection TangentRegularity
  TangentTensor TensorTrace MeanField.
From Federer Require Import NormDifferentialConvexBound NormDifferentialSubtraction
  InnerClosedBallConvex CoveringFamilyUP MetricClosedBalls.
From Federer Require Import FiniteIndependence FiniteSpans OrthonormalFamilies OrthonormalisationUP EuclideanHomCompositionBound
  OrthogonalBasisCriteria EuclideanStiefelInnerSplitting FrameImageSpan PositiveGramSchmidtUP
  PositiveGramSchmidt PositiveGramSchmidtSmooth EuclideanFrameAssemblySmooth.
From OpenAI2026aer Require Import GluedJet.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer Require Import LipschitzUP TangentConeUP InnerNormInequalities.
From MK2 Require Import HeightNearestSecondOperator.
From OpenAI2026aer Require Import GluedSecondForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureOrthonormal.
Variables (R : realType) (V : lmodType R) (NV : V -> R) (gv : is_real_norm NV).
Variables (l n : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation B d := (@euclidean_inner_product R d).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E l) (E n)).
Local Notation e := (@coordinate_basis R l).
Local Notation he := (@coordinate_basisP R l).
Local Notation orth := (@euclidean_coordinate_orthonormal_family R l).
Local Notation ON := (@euclidean_operator_norm R l n).
Local Notation GO := (@euclidean_operator_norm_is_norm R l n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R l n)).

(** Source for [aer_failure_orthonormal]: blueprint ce:failed
    and eq:st:centre. Apply the positive Gram–Schmidt recurrence
    to the images of the coordinate vectors. It preserves the
    span for each value of the parameter. *)
Theorem aer_failure_orthonormal (F : V -> H) k :
    (forall z, injective (F z)) -> norm_class gv GO setT F k ->
    exists G : V -> H, [ /\ norm_class gv GO setT G k,
      forall z, range (G z) = range (F z) &
      forall z v w, B n (G z v) (G z w) = B l v w ].
Proof.
move=> inj cf.
pose u := fun z i => F z (e i).
have ind z : finite_independent (u z).
  apply: (@finite_independent_map R [the finType of 'I_l] (E l) (E n)
    (hom_as_linear (F z)) e (inj z)).
  exact (orthonormal_independent (IP l) orth).
pose v := fun z => positive_gram_schmidt_family (IP n) (ind z).
have gram z : is_positive_gram_schmidt (IP n) (u z) (v z).
  exact (positive_gram_schmidt_laws (IP n) (ind z)).
have full z (_ : @setT V z) := norm_full_domain_interior NV z.
have cu i : norm_class gv (GN n) setT (fun z => u z i) k.
  have cc := @norm_class_constant R V (E l) NV (N l) gv (GN l) setT (e i) k full.
  exact (@aer_class_apply R (E l) (E n) (N l) (N n) (GN l) (GN n)
    ON GO op V NV gv setT F _ k cf cc).
have cv := @positive_gram_schmidt_norm_class R V (E n) NV gv (B n) (IP n)
  l setT (fun i z => u z i) (fun i z => v z i) k (fun z _ => gram z) cu.
pose G := fun z => euclidean_frame_assembly e (v z).
have ge z i : G z (e i) = v z i := euclidean_frame_assemblyE (v z) orth i.
have cg := @euclidean_frame_assembly_norm_class R V NV gv l n e setT
  (fun i z => v z i) k full cv.
exists G; split.
- pose id0 := hom_of_linear (linear_id H).
  have bd : norm_bounded_linear (inner_norm (@euclidean_hom_inner_productP R l n)) ON id0.
    exists 1; split; first exact ler01.
    by move=> T; rewrite /id0 hom_of_linearE /= mul1r; exact: euclidean_operator_le_hilbert_norm.
  exact (@norm_class_postcompose_linear R V H H NV _ ON gv _ GO setT G id0 k bd cg).
- move=> z.
  have left := @basis_image_finite_span R (E l) (E n) l e he (v z) (hom_as_linear (G z)) (ge z).
  have right := @basis_image_finite_span R (E l) (E n) l e he (u z) (hom_as_linear (F z))
    (fun _ => erefl _).
  have both := orthonormalisation_span (positive_gram_schmidt_orthonormalisation (gram z)).
  apply/seteqP; split=> y [x _ eqn].
  + have [w hw] := (right y).2 ((both y).2 ((left y).1 (ex_intro _ x eqn))).
    by exists w.
  have [w hw] := (left y).2 ((both y).1 ((right y).1 (ex_intro _ x eqn))).
  by exists w.
move=> z.
apply: (@orthogonal_map_basis_criterion R (E l) (E n) (B l) (B n) (IP l) (IP n)
  l e he orth (hom_as_linear (G z))).
move=> i j; rewrite !hom_as_linearE !ge.
exact (orthonormalisation_orthonormal (positive_gram_schmidt_orthonormalisation (gram z)) i j).
Qed.
End FailureOrthonormal.
