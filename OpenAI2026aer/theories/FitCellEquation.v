(** OpenAI (2026), Lemma 7.1. The Fourier multiplier and the local minimal graph equation *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology ring.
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
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean GluedTangentProjection FitProjectionMatrix FitGramFormula FitProjectionTrace FitProjectionComplex FitMeanTrace GluedMinimal
  FitWeight FitWiener FitCharacter FitConjugate FitIteration FitMatrix FitMetric FitMetricReal
  FitLaplacian FitGraphJets FitMinimalEquation FitGraphReality FitRealIteration FitVector FitColumns.
From Federer Require Import NormRegularityLocal.
From Federer Require Import ComplexScalarUP ComplexScalarSealed ComplexScalarLaws.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
From Federer Require Import CoveringFamilyUP MetricClosedBalls NormDifferentialLocal NormDifferentialDirectional.
From OpenAI2026aer Require Import FailureAffineMinimal FitGraphMinimal.
From OpenAI2026aer Require Import FitAlgebra FitValueSum FitEvaluation FitIdentity FitConcentric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCellEquation.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation H := (Hom (E m) (E l)).
Local Notation J := (Hom (E m) H).
Local Notation P := [the lmodType R of (H*J)%type].
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation GO d s := (@euclidean_operator_norm_is_norm R d s).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation he d := (@coordinate_basisP R d).
Local Notation e d := (@coordinate_basis R d).
Local Notation GH d s := (inner_norm_real_norm (@euclidean_hom_inner_productP R d s)).
Local Notation OJ := (@aer_glued_operator_norm R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation GJ := (@aer_glued_operator_metric R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation oj := (@aer_glued_operator_laws R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation NP := (@aer_glued_product_norm R H J (ON m l) OJ).
Local Notation GP := (@aer_glued_product_metric R H J (ON m l) OJ (GO m l) GJ).
Local Notation Id := (hom_of_linear (linear_id (E m))).
Local Notation L := (fun z : P => j + hom_comp i z.1).
Local Notation Q := (@aer_glued_projection R m l T p q frame).
Local Notation h z v := (p (Q z v)).
Local Notation ip d := (@euclidean_inner_product R d).
Local Notation bil d := (inner_bilinear (IP d)).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation re := (@ComplexScalars.re R).
Local Notation lift := (map_mx emb).
Local Notation V := (@aer_fit_function R m).
Local Notation system := (@aer_fit_system R m 'I_l).
Local Notation real := (@aer_fit_real_system R m 'I_l).
Local Notation grad := (@aer_fit_slope R m l).
Local Notation hess := (@aer_fit_hessian R m l).
Local Notation ev := (@aer_fit_matrix_value R m).
Local Notation vec := (@aer_fit_vector R m l).
Local Notation equation := (@aer_fit_nonlinear R m l).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation evS := (@aer_fit_slope_matrix R m l).
Local Notation evD := (@aer_fit_hessian_matrix R m l).


Local Notation chart := (@aer_glued_fields R (E m) (E l) (N m) (N l)
  (GN m) (ON m l) OJ (GO m l) GJ).
Local Notation ob := (@metric_open_ball R (X m)).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation zero := (fun _ : {ffun 'I_m -> int} => (0:C)).
Variables (t : int) (a : R) (f : 'I_l -> coeff) (Y : 'I_m -> 'I_m -> coeff).
Hypotheses (high : 3 <= t) (fc : system (t+2) f a) (rf : real f)
  (metric : aer_fit_metric t (grad f) Y a).
Variables (d : nat) (r u B : R) (z : coeff).
Hypotheses (bound : t <= d%:Z) (band : @aer_fit_band R m d r u z B).


(** Source for [aer_fit_cell_equation]: blueprint eq:ce:inverse.
    A periodic extension of the old fit solves the minimal
    graph equation wherever the multiplier is nonzero
    in the period cube. *)
Lemma aer_fit_cell_equation :
  minimal (ob 0 u) (vec f) -> forall r0, mul z (equation f Y r0) = zero.
Proof.
move=> prior r0.
have tp := le_trans (ltac:(by []) : (0:int) <= 3) high.
have zc := aer_fit_wiener_order bound (le_refl _) (aer_fit_band_bound band).
have pc := aer_fit_nonlinear_bound tp fc metric r0.
apply: (aer_fit_disjoint_identity tp zc pc)=> x cx ne.
have near := aer_fit_band_inside band cx ne.
have inside : ob 0 u x
  by rewrite /metric_open_ball /mkset (metric_sym (0:X m)) inner_metric_distanceE subr0.
exact (@aer_fit_graph_trace_zero R m l T p q frame (ob 0 u) t f a Y
  high fc rf metric prior r0 x inside).
Qed.

(** Source for [aer_fit_cell_solution]: blueprint eq:ce:inverse.
    Equality of the localised coefficients gives an exact
    solution on the ball where the multiplier is one. *)
Theorem aer_fit_cell_solution :
  (forall r0, mul z (equation f Y r0) = zero) -> minimal (ob 0 r) (vec f).
Proof.
move=> solved.
have tp := le_trans (ltac:(by []) : (0:int) <= 3) high.
have zc := aer_fit_wiener_order bound (le_refl _) (aer_fit_band_bound band).
apply: (@aer_fit_graph_minimal R m l T p q frame (ob 0 r) t f a Y
  (@metric_open_ball_open R (X m) _ _) high fc rf metric)=> r0 x inside.
rewrite /metric_open_ball /mkset (metric_sym (0:X m)) inner_metric_distanceE subr0 in inside.
have pc := aer_fit_nonlinear_bound tp fc metric r0.
have eqn := aer_fit_value_multiply x tp zc pc.
by rewrite (solved r0) aer_fit_value_zero (aer_fit_band_one band (ltW inside)) mul1r in eqn.
Qed.
End FitCellEquation.
