(** OpenAI (2026), Lemma 7.1. Passing the projection identities to complex coefficients *)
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
From Federer Require Import EuclideanCoordinateMetric EuclideanHomCompositionBound.
From OpenAI2026aer Require Import FitBlockCoordinates.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm.
From OpenAI2026aer Require Import FitProjectionComplex FitGramFormula FitProjectionTrace
  FitBlockFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitBlockComplex.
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
Local Notation F := (@aer_fit_hessian_matrix R m l z).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation norm := (@complex_modulus R).
Local Notation lift := (map_mx emb).


(** Source for [aer_fit_complex_projected_inverse]: blueprint eq:ce:moment.
    The projected reference block is an inverse also after
    scalar extension. *)
Lemma aer_fit_complex_projected_inverse :
  (1%:M+(lift A)^T *m lift A) *m lift M = 1%:M.
Proof.
have inverse := @aer_fit_projected_inverse R m l T p q frame z.
have same := congr1 (fun X0 : 'M[R]_m => lift X0) inverse.
by rewrite map_mxM map_mxD map_mx1 map_mxM -map_trmx in same.
Qed.

(** Source for [aer_fit_reference_metric]: blueprint eq:ce:moment.
    Any pointwise inverse agrees with the actual projection of
    the graph tangent plane. *)
Theorem aer_fit_reference_metric (Y : 'M[C]_m) :
  (1%:M+(lift A)^T *m lift A) *m Y = 1%:M -> Y = lift M.
Proof.
move=> inverse.
have left := (aer_fit_inverse_symmetric aer_fit_complex_projected_inverse).2.
by rewrite -[Y]mul1mx -left -mulmxA inverse mulmx1.
Qed.

(** Source for [aer_fit_complex_projected_blocks]: blueprint eq:ce:moment.
    Preserve both symmetry and the identity for the horizontal
    columns of the moving plane. *)
Theorem aer_fit_complex_projected_blocks :
  (lift D)^T = lift D /\
  lift D *m lift D+(lift B)^T *m lift B = lift D.
Proof.
split.
- by rewrite map_trmx aer_fit_horizontal_symmetry.
have gram := @aer_fit_horizontal_gram R m l T p q frame S.
by rewrite map_trmx -!map_mxM -map_mxD gram.
Qed.

(** Source for [aer_fit_complex_trace_zero]: blueprint eq:ce:moment.
    The vanishing trace on the minimal graph is a real equation. *)
Lemma aer_fit_complex_trace_zero r :
  \tr (lift M *m lift (F r)) = 0 -> \tr (M *m F r) = 0.
Proof.
move=> zero; apply: (fmorph_inj emb).
by rewrite aer_fit_lift_trace map_mxM zero rmorph0.
Qed.
End FitBlockComplex.
