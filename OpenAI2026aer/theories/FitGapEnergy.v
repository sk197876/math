(** OpenAI (2026), Lemma 7.1. Control of the tilt by the differentiated displacement *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitGapEnergy.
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


(** Source for [aer_fit_graph_plane]: blueprint eq:ce:moment.
    The projection formula for the graph gives an element of
    the Grassmannian on the entire space of jets. *)
Lemma aer_fit_graph_plane :
  exists D : G, (set_val D : Hom (E n) (E n)) = Q z.
Proof.
have id : is_orthogonal_projector (IP m) (he m) m Id.
  split.
  - by apply: hom_ext=> w; rewrite hom_compE.
  - by apply: symmetric_adjoint.
  exact (trace_orthonormal_identity (IP m) (he m)).
have plane := @projection_formula_orthogonal_projector R m n m (L z) Id id
  (@aer_glued_projection_injective R m l T p q frame z).
by exists (projection_grassmann_of plane).
Qed.

(** Source for [aer_fit_normal_length]: blueprint eq:ce:moment.
    The orthogonal distance to the graph plane is at most the
    length of the vertical segment to the plane. *)
Lemma aer_fit_normal_length w :
  N n (w-Q z w)^+2 <= N l (normal w)^+2.
Proof.
have [_ [ei [_ [split _]]]] := mk2_9_2_comparison_frame frame.
have same a : N n (i a)^+2 = N l a^+2 by rewrite !inner_norm_sqr; exact (ei _ _).
have diff : w-L z (p w) = i (normal w).
  by rewrite {1}(split w) hom_addE hom_compE (linB (hom_linear _)) opprD
    addrACA subrr add0r.
have [D eqn] := aer_fit_graph_plane.
have le := (andP (aer_radial_defect_bounds D (i (normal w)))).2.
rewrite /aer_radial_defect /aer_tilt_form eqn -(inner_norm_sqr (IP n)) same -diff
  (linB (hom_linear _)) aer_glued_projection_fixed in le.
by rewrite opprB addrA subrK in le.
Qed.

(** Source for [aer_fit_gap_energy]: blueprint eq:ce:moment.
    Sum over an orthonormal ambient basis. The factor two
    comes from the two complementary blocks of the gap. *)
Theorem aer_fit_gap_energy :
  gap^+2 <= 2*(\sum_(a<n) N l (normal (proj (e n a)))^+2).
Proof.
have [D eqn] := aer_fit_graph_plane.
rewrite euclidean_hilbert_hom_normE -eqn -[leLHS](divfK (lt0r_neq0 (ltr0n R 2))).
rewrite -aer_tilt_distance aer_cross_norm [leLHS]mulrC.
apply: ler_wpM2l; first exact: ler0n.
rewrite inner_norm_sqr (hom_inner_orthonormal_sum (IP n) (IP n) (he n) (he n)
  (@coordinate_basis_orthonormal R n)).
apply: ler_sum=> a _.
rewrite -(inner_norm_sqr (IP n)) hom_compE aer_perpendicularE eqn.
exact (aer_fit_normal_length _).
Qed.
End FitGapEnergy.
