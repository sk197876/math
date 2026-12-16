(** OpenAI (2026), Lemma 7.1. Blocks of a moving tangent plane in a fixed orthogonal frame *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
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
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean GluedTangentProjection.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
From Allard Require Import AllardOrthogonalProjectors.
From OpenAI2026aer Require Import FitProjectionMatrix.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitBlockCoordinates.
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
Variable S : G.
Local Notation proj := (set_val S : Hom (E n) (E n)).
Local Notation u d := (j (e m d)).
Local Notation v d := (i (e l d)).


(** Source for [aer_fit_horizontal_block]: blueprint eq:ce:moment.
    The second index gives the horizontal vector on which
    the tangent projection acts. *)
Definition aer_fit_horizontal_block :=
  \matrix_(a<m,b<m) p (proj (u b)) a.
Local Notation D := aer_fit_horizontal_block.

(** Source for [aer_fit_vertical_block]: blueprint eq:ce:moment.
    Keep the vertical coordinates of the same columns. *)
Definition aer_fit_vertical_block :=
  \matrix_(a<l,b<m) q (proj (u b)) a.
Local Notation B := aer_fit_vertical_block.

(** Source for [aer_fit_frame_pairing]: blueprint eq:ce:moment.
    The orthogonal splitting preserves the ambient scalar product. *)
Lemma aer_fit_frame_pairing x y :
  ip n x y = ip m (p x) (p y) + ip l (q x) (q y).
Proof.
have [ej [ei [apart [split _]]]] := mk2_9_2_comparison_frame frame.
have uj v w : ip n (j v) (j w) = ip m v w := ej v w.
have vi v w : ip n (i v) (i w) = ip l v w := ei v w.
rewrite {1}(split x) {1}(split y) (bilDl (bil n)) !(bilDr (bil n))
  uj vi apart (inner_symmetric (IP n) (i _)) apart.
by rewrite addr0 add0r.
Qed.

(** Source for [aer_fit_horizontal_symmetry]: blueprint eq:ce:moment.
    The horizontal block is self-adjoint. *)
Lemma aer_fit_horizontal_symmetry : D^T = D.
Proof.
apply/matrixP=> a b; rewrite !mxE.
rewrite -[LHS]euclidean_inner_basis -[RHS]euclidean_inner_basis
  -[LHS]euclidean_rectangular_adjoint_pairing -[RHS]euclidean_rectangular_adjoint_pairing
  (orthogonal_projector_symmetric (projection_grassmannP S)).
exact: (inner_symmetric (IP n)).
Qed.

(** Source for [aer_fit_mixed_symmetry]: blueprint eq:ce:moment.
    The projected vertical direction supplies a row of the
    vertical block in the stationarity equation. *)
Lemma aer_fit_mixed_symmetry a b :
  p (proj (v a)) b = B a b.
Proof.
rewrite mxE -[LHS]euclidean_inner_basis -[RHS]euclidean_inner_basis
  -[LHS]euclidean_rectangular_adjoint_pairing -[RHS]euclidean_rectangular_adjoint_pairing
  (orthogonal_projector_symmetric (projection_grassmannP S)).
exact: (inner_symmetric (IP n)).
Qed.

(** Source for [aer_fit_horizontal_gram]: blueprint eq:ce:moment.
    Idempotence identifies the Gram matrix of the horizontal
    columns with the horizontal block. *)
Theorem aer_fit_horizontal_gram : D *m D+B^T *m B = D.
Proof.
apply/matrixP=> a b.
have pairing : ip n (proj (u a)) (proj (u b)) = D a b.
  rewrite (inner_symmetric (IP n)) -(orthogonal_projector_symmetric (projection_grassmannP S))
    (orthogonal_projector_idempotent (projection_grassmannP S)).
  by rewrite euclidean_rectangular_adjoint_pairing euclidean_inner_basis mxE.
rewrite -[D a b]pairing aer_fit_frame_pairing [LHS]mxE
  [(D *m D) a b]mxE [(B^T *m B) a b]mxE.
congr (_ + _).
- apply: eq_bigr=> d _; by rewrite -{1}aer_fit_horizontal_symmetry !mxE.
by apply: eq_bigr=> d _; rewrite !mxE.
Qed.
End FitBlockCoordinates.
