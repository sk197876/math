(** OpenAI (2026), Lemma 7.1. A minimal graph on the working ball *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitGraphMinimal.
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

(** Source for [aer_fit_graph_matrices]: blueprint ce:fit.
    Identify the two matrices of the geometric derivatives
    with the Fourier multipliers in the chart. *)
Lemma aer_fit_graph_matrices (U : set (X m)) t f a F M D x :
  3 <= t -> system (t+2) f a -> real f ->
  chart U (vec f) F M D -> U x ->
  lift (evS (F x,M x)) = ev (grad f) x /\
    forall j0, lift (evD (F x,M x) j0) = ev (hess f j0) x.
Proof.
move=> high fc rf fields ux.
have tp : 0 <= t := le_trans (ltac:(by []) : (0:int) <= 3) high.
have lo : (5:int) <= t+2 := lerD high (le_refl 2).
have two : system 2 f a.
  by move=> i; exact (aer_fit_wiener_order (le_trans (ltac:(by []) : (2:int) <= 5) lo)
    (le_refl _) (fc i)).
have three : system 3 f a.
  by move=> i; exact (aer_fit_wiener_order (le_trans (ltac:(by []) : (3:int) <= 5) lo)
    (le_refl _) (fc i)).
have [_ _ df dm _] := fields.
have slope := @aer_fit_vector_slope R m l U f a x _ two (df x ux).
have second := @aer_fit_vector_hessian R m l (ON m l) (GO m l) (op m l)
  U f a F x _ three df (dm x ux).
have [ra rd] := @aer_fit_graph_slope_real R m l f rf.
have gc := aer_fit_slope_bound fc.
have valS : lift (evS (F x,M x)) = ev (grad f) x.
  apply/matrixP=> b c.
  rewrite !mxE /= (slope c) /vec ffunE.
  apply: aer_fit_fixed_scalar.
  by rewrite -(aer_fit_conjugate_value x tp (gc b c)) (ra b c).
have valD j0 : lift (evD (F x,M x) j0) = ev (hess f j0) x.
  apply/matrixP=> b c.
  rewrite !mxE /= (second b c) /vec ffunE.
  apply: aer_fit_fixed_scalar.
  have bd := aer_fit_hessian_bound j0 fc b c.
  by rewrite -(aer_fit_conjugate_value x tp bd) (rd j0 b c).
by split.
Qed.

(** Source for [aer_fit_graph_trace_zero]: blueprint ce:fit.
    If the represented graph is minimal on this chart,
    its Fourier equation vanishes there. *)
Theorem aer_fit_graph_trace_zero (U : set (X m)) t f a Y :
  3 <= t -> system (t+2) f a -> real f ->
  aer_fit_metric t (grad f) Y a -> minimal U (vec f) ->
  forall j x, U x -> V (equation f Y j) x = 0.
Proof.
move=> high fc rf metric [F [M [D [fields zero]]]] j0 x ux.
have tp : 0 <= t := le_trans (ltac:(by []) : (0:int) <= 3) high.
have [valS valD] := @aer_fit_graph_matrices U t f a F M D x high fc rf fields ux.
have [_ _ inv] := metric.
rewrite (aer_fit_nonlinear_trace tp j0 x fc metric) -valD.
apply: (@aer_fit_complex_trace R m l T p q frame (F x,M x) (ev Y x) _ (zero x ux) j0).
by rewrite valS; exact (inv x).
Qed.

(** Source for [aer_fit_graph_minimal]: blueprint ce:fit.
    The local Fourier solution defines a genuine minimal graph.
    Identify its derivatives in the coordinate bases, then
    appeal to the comparison between the trace equation and
    the normal mean curvature. *)
Theorem aer_fit_graph_minimal (U : set (X m)) t f a Y :
  open U -> 3 <= t -> system (t+2) f a -> real f ->
  aer_fit_metric t (grad f) Y a ->
  (forall j x, U x -> V (equation f Y j) x = 0) ->
  minimal U (vec f).
Proof.
move=> opU high fc rf metric zero.
have tp : 0 <= t := le_trans (ltac:(by []) : (0:int) <= 3) high.
have lo : (5:int) <= t+2 := lerD high (le_refl 2).
have five : system 5 f a by move=> i; exact (aer_fit_wiener_order lo (le_refl _) (fc i)).
have inside x (ux : U x) := (norm_domain_interior_neighbourhood (GN m) U x).2
  ((inner_norm_openP (IP m) U).1 opU x ux).
have cf := norm_class_open_restriction (@subsetT _ U) inside
  (@aer_fit_vector_jet R m l 3 f a five).1.
have [F [M [D fields]]] := @aer_glued_fields_exist R (E m) (E l) (N m) (N l)
  (GN m) (GN l) (ON m l) OJ (GO m l) GJ (op m l) oj U (vec f) cf.
exists F,M,D; split=> // x ux.
have [valS valD] := @aer_fit_graph_matrices U t f a F M D x high fc rf fields ux.
have [ra rd] := @aer_fit_graph_slope_real R m l f rf.
have gc := aer_fit_slope_bound fc.
have [yc _ inv] := metric.
have ry := aer_fit_metric_real tp gc ra metric.
apply: (@aer_fit_complex_minimal R m l T p q frame (F x,M x) (ev Y x)).
- by move=> b c; rewrite !mxE -(aer_fit_conjugate_value x tp (yc b c)) (ry b c).
- by rewrite valS; exact (inv x).
move=> b; rewrite valD -(aer_fit_nonlinear_trace tp b x fc metric).
exact (zero b x ux).
Qed.
End FitGraphMinimal.
