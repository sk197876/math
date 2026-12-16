(** OpenAI (2026), Lemma 7.1. The Hessian term in the energy estimate *)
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

Section FitRowCurvature.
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
Variable L0 : R.
Local Notation size := (m%:R*(m%:R*L0) : R).


(** Source for [aer_fit_row_curvature]: blueprint eq:ce:moment.
    The trace on the tangent plane of the graph is zero.
    The remaining contraction is linear in the projection gap. *)
Theorem aer_fit_row_curvature :
  \tr (M *m F) = 0 ->
  (forall a b, `|F a b| <= L0) ->
  `|\tr (D *m F)| <= size*gap.
Proof.
move=> minimal bounded.
have eqn : \tr (D *m F) = \tr ((D-M) *m F)
  by rewrite mulmxBl raddfB /= minimal subr0.
have [base _] := @aer_fit_projection_entries R m l T p q frame S z.
have entry (A B : 'M[R]_m) a b : (A-B) a b = A a b-B a b by rewrite mxE mxE.
have times (v0 : R) : (\sum_(d<m) v0) = m%:R*v0
  by rewrite sumr_const card_ord mulr_natl.
have row a : `|((D-M) *m F) a a| <= m%:R*(L0*gap).
  rewrite mxE.
  have cap : (\sum_(b<m) `|(D-M) a b*F b a|) <= \sum_(b<m) (L0*gap).
    apply: ler_sum=> b _; rewrite entry normrM mulrC.
    exact (ler_pM (normr_ge0 _) (normr_ge0 _) (bounded b a) (base a b)).
  rewrite times in cap.
  exact (le_trans (ler_norm_sum _ _ _) cap).
have cap : (\sum_(a<m) `|((D-M) *m F) a a|) <= \sum_(a<m) (m%:R*(L0*gap))
  by apply: ler_sum=> a _; exact (row a).
rewrite times in cap.
rewrite eqn /mxtrace -!mulrA.
exact (le_trans (ler_norm_sum _ _ _) cap).
Qed.

(** Source for [aer_fit_row_cutoff]: blueprint eq:ce:moment.
    The projection to the base does not increase the length
    of the differentiated normal vector. *)
Lemma aer_fit_row_cutoff (du : J0) K :
  0 <= K -> (forall w, `|du w| <= K*N m w) ->
  `|du (p (proj w))| <= K*N n (proj w).
Proof.
move=> kp bd.
exact (le_trans (bd _) (ler_wpM2l kp
  (@aer_fit_frame_contractions R m l T p q frame (proj w)).1)).
Qed.
End FitRowCurvature.
