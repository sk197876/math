(** OpenAI (2026), Lemma 7.1. Freezing the tangent directions for a mass test *)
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
From Federer Require Import EuclideanCoordinateMetric EuclideanHomCompositionBound InnerNormInequalities.
From OpenAI2026aer Require Import FitBlockCoordinates.
From OpenAI2026aer Require Import FitBlockGap RadialProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMassColumns.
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
Local Notation D := (@aer_fit_horizontal_block R m l p S).
Local Notation B := (@aer_fit_vertical_block R m l p q S).
Local Notation A := (@aer_fit_slope_matrix R m l z).
Local Notation M := (@aer_fit_projected_matrix R m l T p q frame z).
Local Notation gap := (inner_norm (@euclidean_hom_inner_productP R n n) (proj-Q z)).


(** Source for [aer_fit_plane_short]: blueprint ce:fit.
    Orthogonal projection does not increase length. *)
Lemma aer_fit_plane_short (w : E n) : N n (proj w) <= N n w.
Proof.
have pos := (andP (aer_radial_defect_bounds S w)).1.
rewrite /aer_radial_defect aer_tilt_formE subr_ge0 in pos.
rewrite -(ler_sqr (inner_norm_nonnegative (IP n) _) (inner_norm_nonnegative (IP n) _)).
by rewrite !inner_norm_sqr (allard_2_3_1 (projection_grassmannP S)).
Qed.

(** Source for [aer_fit_normal_lift]: blueprint ce:fit.
    Length in the vertical coordinates is Euclidean length
    after the isometric inclusion. *)
Lemma aer_fit_normal_lift (w : E l) : N n (i w) = N l w.
Proof.
have [_ [ei _]] := mk2_9_2_comparison_frame frame.
apply: inner_norm_value; first exact (inner_norm_nonnegative (IP l) _).
by rewrite inner_norm_sqr; exact (esym (ei w w)).
Qed.

Variable F0 : H.
Local Notation lift a := (u a+i (F0 (e m a))).

(** Source for [aer_fit_mass_column]: blueprint ce:fit.
    Use the tangent lift at the centre for a constant
    ambient direction. Its projected horizontal part
    differs from the original basis vector by the change
    of slope and the projection gap. *)
Theorem aer_fit_mass_column a C theta :
  N l (z.1 (e m a)) <= C ->
  N l (F0 (e m a)-z.1 (e m a)) <= theta ->
  N m (p (proj (lift a))-e m a) <= theta+gap*(1+C).
Proof.
move=> slope osc.
pose w := L z (e m a).
have wc : N n w <= 1+C.
  rewrite /w hom_addE hom_compE.
  apply: le_trans (inner_norm_triangle (IP n) _ _) _.
  by rewrite (aer_fit_frame_basis frame) aer_fit_normal_lift lerD2l.
have diff : N n (lift a-w) <= theta.
  rewrite /w hom_addE hom_compE opprD addrACA subrr add0r
    -(linB (hom_linear i)) aer_fit_normal_lift.
  exact osc.
have gc : N n ((proj-Q z) w) <= gap*(1+C).
  apply: le_trans (norm_operator_bound (op n n (proj-Q z)) w) _.
  exact (ler_pM (norm_operator_nonnegative (op n n _)) (inner_norm_nonnegative (IP n) _)
    (euclidean_operator_le_hilbert_norm _) wc).
have eqn : p (proj (lift a))-e m a =
    p (proj (lift a-w)+(proj-Q z) w).
  rewrite (linB (hom_linear proj)) (linB (hom_eval_linear _)) /w
    aer_glued_projection_fixed addrA subrK (linB (hom_linear p))
    (@aer_glued_graph_left R m l T p q frame).
  by [].
rewrite eqn; apply: le_trans (aer_fit_frame_contractions frame _).1 _.
apply: le_trans (inner_norm_triangle (IP n) _ _) _.
exact (lerD (le_trans (aer_fit_plane_short _) diff) gc).
Qed.
End FitMassColumns.
