(** OpenAI (2026), Lemma 7.1. Normal vectors associated with the vertical coordinate rows *)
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
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean GluedTangentProjection.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
From Allard Require Import AllardOrthogonalProjectors.
From OpenAI2026aer Require Import FitProjectionMatrix.
From Federer Require Import EuclideanCoordinateMetric EuclideanHomCompositionBound.
From OpenAI2026aer Require Import FitBlockCoordinates.
From Allard Require Import AllardOrthogonalComplement.
From Federer Require Import MetricSubsetBackground InnerProductLaws HomInnerCoordinates.
From OpenAI2026aer Require Import RadialProjection TiltBlock.
From OpenAI2026aer Require Import FitGapEnergy FitBlockGap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitProjectedNormals.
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
Variable z : P.
Local Notation gap := (inner_norm (@euclidean_hom_inner_productP R n n) (proj-Q z)).
Local Notation normal w := (q w-z.1 (p w)).
Local Notation A := (@aer_fit_slope_matrix R m l z).


(** Source for [aer_fit_row_vector]: blueprint eq:ce:moment.
    Each vertical basis vector is corrected by the horizontal
    row of the graph differential. *)
Definition aer_fit_row_vector (r : 'I_l) :=
  v r-\sum_(d<m) A r d *: u d.
Local Notation w := aer_fit_row_vector.

(** Source for [aer_fit_row_pairing]: blueprint eq:ce:moment.
    Pairing with the corrected basis vector gives the corresponding
    coordinate of the differentiated displacement. *)
Lemma aer_fit_row_pairing x r : ip n x (w r) = normal x r.
Proof.
rewrite /w (bilBr (bil n)) euclidean_rectangular_adjoint_pairing
  euclidean_inner_basis !ffunE aer_fit_slope_times.
congr (_-_).
elim/big_rec2: _=> [|d y t _ ih].
- by rewrite (bil0r (bil n)).
by rewrite (bilDr (bil n)) (bilZr (bil n)) ih
  euclidean_rectangular_adjoint_pairing euclidean_inner_basis.
Qed.

(** Source for [aer_fit_row_energy]: blueprint eq:ce:moment.
    Projecting the corrected vector before the pairing gives
    its projected squared length. *)
Lemma aer_fit_row_energy r :
  normal (proj (w r)) r = N n (proj (w r))^+2.
Proof.
rewrite -aer_fit_row_pairing inner_norm_sqr.
by rewrite [in RHS](orthogonal_projector_symmetric (projection_grassmannP S))
  (orthogonal_projector_idempotent (projection_grassmannP S))
  (inner_symmetric (IP n)).
Qed.

(** Source for [aer_fit_row_gap]: blueprint eq:ce:moment.
    Summing the row energies controls the full projection
    gap. The equality of the two sums is Parseval in finite
    dimensions. *)
Theorem aer_fit_row_gap :
  gap^+2 <= 2*(\sum_(r<l) N n (proj (w r))^+2).
Proof.
apply: le_trans (@aer_fit_gap_energy R m l T p q frame S z) _.
suff eqn : (\sum_(a<n) N l (normal (proj (e n a)))^+2) =
    \sum_(r<l) N n (proj (w r))^+2 by rewrite eqn.
under [in LHS]eq_bigr do rewrite inner_norm_sqr /euclidean_inner_product.
under [in RHS]eq_bigr do rewrite inner_norm_sqr /euclidean_inner_product.
rewrite exchange_big; apply: eq_bigr=> r _.
apply: eq_bigr=> a _.
by rewrite -aer_fit_row_pairing (orthogonal_projector_symmetric (projection_grassmannP S))
  (inner_symmetric (IP n)) euclidean_inner_basis.
Qed.
End FitProjectedNormals.
