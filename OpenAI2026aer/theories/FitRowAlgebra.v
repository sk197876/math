(** OpenAI (2026), Lemma 7.1. The test identity for one scaled displacement *)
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
From OpenAI2026aer Require Import FitProjectedNormals FitProjectionTrace.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitRowAlgebra.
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
Variable r : 'I_l.
Local Notation w := (@aer_fit_row_vector R m l p q z r).
Local Notation D := (@aer_fit_horizontal_block R m l p S).
Local Notation F := (@aer_fit_hessian_matrix R m l z r).
Local Notation M := (@aer_fit_projected_matrix R m l T p q frame z).
Local Notation J0 := (Hom (E m) R^o).


(** Source for [aer_fit_row_expansion]: blueprint eq:ce:moment.
    A linear functional applied to the corrected direction is
    the vertical contribution minus the horizontal correction. *)
Lemma aer_fit_row_expansion (R0 : Hom (E n) R^o) :
  R0 (v r)-(\sum_(d<m) A r d*R0 (u d)) = R0 w.
Proof.
rewrite /w /aer_fit_row_vector (linB (hom_linear _)); congr (_-_).
elim/big_rec2: _=> [|d x y _ ih].
- by rewrite (lin0 (hom_linear _)).
by rewrite (linD (hom_linear _)) (linZ (hom_linear _)) ih.
Qed.

(** Source for [aer_fit_row_trace]: blueprint eq:ce:moment.
    Differentiating the correcting coefficients leaves a
    contraction with the horizontal projection block. *)
Lemma aer_fit_row_trace (L0 : 'I_m -> J0) :
  (forall d t, L0 d t = z.2 t (e m d) r) ->
  (\sum_(d<m) L0 d (p (proj (u d)))) = \tr (D *m F).
Proof.
move=> eqn; rewrite /mxtrace; apply: eq_bigr=> d _.
rewrite mxE eqn.
pose t := p (proj (u d)).
have same : z.2 t (e m d) r = \sum_(a<m) t a*F a d.
  rewrite -{1}(euclidean_coordinate_expansion t).
  elim/big_rec2: _=> [|a x y _ ih].
  - by rewrite (lin0 (hom_linear _)) (lin0 (hom_eval_linear _)) ffunE.
  by rewrite (linD (hom_linear _)) (linZ (hom_linear _))
    (linD (hom_eval_linear _)) (linZ (hom_eval_linear _)) !ffunE ih mxE.
rewrite same; apply: eq_bigr=> a _.
by rewrite -{1}(@aer_fit_horizontal_symmetry R m l p S) !mxE.
Qed.

Variables (c delta : R) (du : J0) (Jr : Hom (E n) R^o).
Hypothesis jr : forall x, Jr x = normal x r.
Local Notation row b := (delta*du (p (proj b))+c*Jr (proj b)).

(** Source for [aer_fit_row_test_identity]: blueprint eq:ce:moment.
    Collect the terms in the projected squared length of the
    normal row, the differentiated cutoff and the curvature. *)
Theorem aer_fit_row_test_identity (L0 : 'I_m -> J0) :
  (forall d t, L0 d t = z.2 t (e m d) r) ->
  row (v r)-(\sum_(d<m) (A r d*row (u d)+c*delta*L0 d (p (proj (u d))))) =
  c*(N n (proj w))^+2+delta*du (p (proj w))-c*delta*\tr (D *m F).
Proof.
move=> eqn.
pose R0 := delta *: hom_comp du (hom_comp p proj)+c *: hom_comp Jr proj.
have act b : R0 b = row b
  by rewrite /R0 hom_addE !hom_scaleE !hom_compE.
rewrite big_split /= -mulr_sumr (aer_fit_row_trace eqn) opprD addrA.
have head : row (v r)-(\sum_(d<m) A r d*row (u d)) = row w.
  rewrite -[row (v r)]act -[row w]act.
  under eq_bigr do rewrite -act.
  exact (aer_fit_row_expansion R0).
rewrite head (jr (proj w)) (@aer_fit_row_energy R m l p q S z r) [delta*_+_]addrC.
done.
Qed.
End FitRowAlgebra.
