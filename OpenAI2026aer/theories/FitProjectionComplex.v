(** OpenAI (2026), Lemma 7.1. Recovering real minimality from the coefficient equations *)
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
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean GluedTangentProjection FitProjectionMatrix FitGramFormula FitProjectionTrace.
From Federer Require Import ComplexScalarUP ComplexScalarSealed ComplexScalarLaws.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitProjectionComplex.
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


(** Source for [aer_fit_fixed_scalar]: blueprint ce:fit.
    A scalar fixed by conjugation is the embedding of its
    real part. *)
Lemma aer_fit_fixed_scalar (v : C) :
  conjugate v = v -> emb (re v) = v.
Proof.
move=> fixed.
have eqn := congr1 im fixed.
rewrite im_conjugate in eqn.
have zero : im v = 0 by lra.
by apply: coordinates_injective; rewrite ?re_embed ?im_embed ?zero.
Qed.

(** Source for [aer_fit_lift_trace]: blueprint ce:fit.
    Scalar extension preserves the trace. *)
Lemma aer_fit_lift_trace (Y : 'M[R]_m) :
  emb (\tr Y) = \tr (lift Y).
Proof.
by rewrite /mxtrace rmorph_sum; apply: eq_bigr=> b _; rewrite mxE.
Qed.

(** Source for [aer_fit_complex_minimal]: blueprint ce:fit.
    If the inverse metric and the Hessian equations hold
    after scalar extension, they hold over the reals.
    Hence the actual mean curvature vanishes. *)
Theorem aer_fit_complex_minimal (Y : 'M[C]_m) :
  (forall b c, conjugate (Y b c) = Y b c) ->
  (1%:M+(lift S)^T *m lift S) *m Y = 1%:M ->
  (forall a, \tr (Y *m lift (F a)) = 0) ->
  phi z = 0.
Proof.
move=> realY invert zero.
pose X0 := \matrix_(b<m,c<m) re (Y b c).
have same : lift X0 = Y.
  by apply/matrixP=> b c; rewrite /X0 !mxE (aer_fit_fixed_scalar (realY b c)).
apply: (@aer_fit_mean_vanish R m l T p q frame z X0).
- apply: (map_mx_inj (f:=emb)).
  by rewrite map_mxM map_mxD map_mx1 map_mxM -map_trmx same invert.
move=> a; apply: (fmorph_inj emb).
by rewrite aer_fit_lift_trace map_mxM same zero rmorph0.
Qed.
End FitProjectionComplex.
