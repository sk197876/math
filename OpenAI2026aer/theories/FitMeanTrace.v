(** OpenAI (2026), Lemma 7.1. Recovering the coordinate equation from minimality *)
From mathcomp Require Import all_boot all_order all_algebra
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
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean GluedTangentProjection FitProjectionMatrix FitGramFormula FitProjectionTrace FitProjectionComplex.
From Federer Require Import ComplexScalarUP ComplexScalarSealed ComplexScalarLaws.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMeanTrace.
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
Variable z : P.
Local Notation S := (@aer_fit_slope_matrix R m l z).
Local Notation Z := (@aer_fit_projected_matrix R m l T p q frame z).
Local Notation phi := (@aer_glued_mean R m l T p q frame).
Local Notation Gm := (1%:M+S^T *m S).
Local Notation F := (@aer_fit_hessian_matrix R m l z).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation lift := (map_mx emb).


(** Source for [aer_fit_vertical_fixed]: blueprint ce:fit.
    A vertical vector in the tangent space to a graph
    vanishes. *)
Lemma aer_fit_vertical_fixed v : i v = Q z (i v) -> v = 0.
Proof.
move=> fixed.
have [_ [_ [_ [_ [_ [qi [pi _]]]]]]] := mk2_9_2_comparison_frame frame.
have same := @aer_glued_projection_range R m l T p q frame z (i v).
rewrite -fixed pi (lin0 (hom_linear _)) in same.
by rewrite -(qi v) -same (lin0 (hom_linear _)).
Qed.

(** Source for [aer_fit_mean_trace]: blueprint ce:fit.
    The second derivative sum is vertical. Its normal
    projection vanishes precisely when the sum vanishes. *)
Lemma aer_fit_mean_trace : phi z = 0 -> forall a, \tr (Z *m F a) = 0.
Proof.
move=> minimal a.
pose g r := z.2 (h z (e n r)) (h z (e n r)).
have expand : phi z = i (\sum_(r<n) g r)-Q z (i (\sum_(r<n) g r)).
  rewrite /phi /aer_glued_acceleration /g.
  elim/big_rec2: _=> [|r X0 Y0 _ ih].
  - by rewrite !(lin0 (hom_linear _)) subrr.
  rewrite (linD (hom_linear i) (g r) X0) (linD (hom_linear (Q z)) (i (g r)) (i X0)).
  by rewrite ih [in RHS]opprD [in RHS]addrACA.
have zero : \sum_(r<n) g r = 0.
  by apply: aer_fit_vertical_fixed; apply/eqP; rewrite -subr_eq0 -expand minimal eqxx.
by rewrite -(@aer_fit_acceleration_trace R m l T p q frame z a) -/g zero ffunE.
Qed.

(** Source for [aer_fit_complex_trace]: blueprint ce:fit.
    After complexification the inverse metric is still
    unique, so any solution of the inverse metric equation
    may be used for the trace. *)
Theorem aer_fit_complex_trace (Y : 'M[C]_m) :
  (1%:M+(lift S)^T *m lift S) *m Y = 1%:M ->
  phi z = 0 -> forall a, \tr (Y *m lift (F a)) = 0.
Proof.
move=> inverse minimal a.
have right : (1%:M+(lift S)^T *m lift S) *m lift Z = 1%:M.
  have id := congr1 lift (@aer_fit_projected_inverse R m l T p q frame z).
  by rewrite map_mxM map_mxD map_mx1 map_mxM -map_trmx in id.
have [_ left] := aer_fit_inverse_symmetric inverse.
have same : lift Z = Y by rewrite -[lift Z]mul1mx -left -mulmxA right mulmx1.
by rewrite -same -map_mxM -aer_fit_lift_trace (aer_fit_mean_trace minimal a) rmorph0.
Qed.
End FitMeanTrace.
