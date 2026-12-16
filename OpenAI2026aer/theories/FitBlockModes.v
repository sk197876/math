(** OpenAI (2026), Lemma 7.1. Normal rows and the pointwise Fourier defect *)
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
From OpenAI2026aer Require Import FitBlockComplex FitBlockGap FitBlockBound FitDriftFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitBlockModes.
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
Local Notation U := (@aer_fit_block_normal C m l (lift A) (lift D) (lift B)).
Local Notation force r := (@aer_fit_flux_drift C m l (lift A) (lift M) (lift (F r))).


(** Source for [aer_fit_block_row_value]: blueprint eq:ce:moment.
    The displacement derivative on the projected horizontal
    vector gives the corresponding normal block entry. *)
Lemma aer_fit_block_row_value r b :
  U r b = emb ((q (proj (u b))-z.1 (p (proj (u b)))) r).
Proof.
have eqn : U = lift (B-A *m D) by rewrite /U map_mxB map_mxM.
have slope : (A *m D) r b = z.1 (p (proj (u b))) r.
  rewrite mxE (@aer_fit_slope_times R m l z r).
  by apply: eq_bigr=> d _; rewrite [D d b]mxE.
have entry (U V : 'M[R]_(l,m)) : (U-V) r b = U r b-V r b by rewrite mxE mxE.
by rewrite eqn [lift _ r b]mxE entry slope [B r b]mxE !ffunE.
Qed.

(** Source for [aer_fit_complex_entry_gap]: blueprint eq:ce:moment.
    Scalar extension retains the projection gap bound in each
    coordinate. *)
Lemma aer_fit_complex_entry_gap :
  (forall a b, norm (lift D a b-lift M a b) <= gap) /\
  (forall r b, norm (lift B r b-(lift A *m lift M) r b) <= gap).
Proof.
have [first second] := @aer_fit_projection_entries R m l T p q frame S z.
split=> a b.
- by rewrite [lift D a b]mxE [lift M a b]mxE -rmorphB complex_modulus_real; exact: first.
rewrite -map_mxM [(lift B) a b]mxE [(lift _) a b]mxE -rmorphB complex_modulus_real.
exact: second.
Qed.

(** Source for [aer_fit_pointwise_flux_defect]: blueprint eq:ce:moment.
    The trace contraction leaves the square of the projection
    gap times the Hessian bound. *)
Theorem aer_fit_pointwise_flux_defect r L0 :
  (lift (F r))^T = lift (F r) -> \tr (lift M *m lift (F r)) = 0 ->
  (forall a b, norm (lift (F r) a b) <= L0) ->
  norm ((\sum_(a<l) \sum_(d<m) force r a d*U a d)-
    (\sum_(d<m) \sum_(c<m) lift (F r) d c*lift D d c)) <=
  m%:R*(m%:R*(L0*(n%:R*(gap*gap)))).
Proof.
move=> sym minimal bound.
have [d0 b0] := aer_fit_complex_entry_gap.
have [hs gram] := @aer_fit_complex_projected_blocks R m l T p q frame S.
exact (@aer_fit_block_defect_bound R m l (lift A) (lift M) (lift D) (lift (F r))
  (lift B) gap L0 d0 b0
  (@aer_fit_complex_projected_inverse R m l T p q frame z) hs gram sym minimal bound).
Qed.
End FitBlockModes.
