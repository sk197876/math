(** OpenAI (2026), Lemma 7.1. Control of the coordinate blocks by the projection gap *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitBlockGap.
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


(** Source for [aer_fit_frame_contractions]: blueprint eq:ce:moment.
    Both coordinate projections have norm at most one. *)
Lemma aer_fit_frame_contractions w :
  N m (p w) <= N n w /\ N l (q w) <= N n w.
Proof.
have eqn : N n w^+2 = N m (p w)^+2 + N l (q w)^+2.
  by rewrite !inner_norm_sqr; exact (aer_fit_frame_pairing frame w w).
split.
- rewrite -(ler_sqr (inner_norm_nonnegative (IP m) _) (inner_norm_nonnegative (IP n) _)).
  by rewrite eqn lerDl sqr_ge0.
rewrite -(ler_sqr (inner_norm_nonnegative (IP l) _) (inner_norm_nonnegative (IP n) _)).
by rewrite eqn lerDr sqr_ge0.
Qed.

(** Source for [aer_fit_frame_basis]: blueprint eq:ce:moment.
    The lifted coordinate vectors are unit vectors. *)
Lemma aer_fit_frame_basis a : N n (u a) = 1.
Proof.
have [ej _] := mk2_9_2_comparison_frame frame.
have eqn : ip n (u a) (u a) = ip m (e m a) (e m a) := ej _ _.
apply: inner_norm_value; first exact: ler01.
by rewrite eqn -(inner_norm_sqr (IP m)) euclidean_coordinate_unit_norm expr1n.
Qed.

(** Source for [aer_fit_basis_gap]: blueprint eq:ce:moment.
    Evaluate the difference of the two projections on a lifted
    horizontal basis vector. *)
Lemma aer_fit_basis_gap b : N n (proj (u b)-Q z (u b)) <= gap.
Proof.
have le := norm_operator_bound (op n n (proj-Q z)) (u b).
rewrite (linB (hom_eval_linear _)) aer_fit_frame_basis mulr1 in le.
exact (le_trans le (euclidean_operator_le_hilbert_norm _)).
Qed.

(** Source for [aer_fit_slope_times]: blueprint eq:ce:moment.
    Use the matrix of the derivative on an arbitrary horizontal
    vector. *)
Lemma aer_fit_slope_times a x :
  z.1 x a = \sum_(d<m) A a d*x d.
Proof.
rewrite -{1}(euclidean_coordinate_expansion x).
elim/big_rec2: _=> [|d w t _ ih].
- by rewrite (lin0 (hom_linear _)) ffunE.
by rewrite (linD (hom_linear _)) (linZ (hom_linear _)) !ffunE ih mxE mulrC.
Qed.

(** Source for [aer_fit_reference_vertical]: blueprint eq:ce:moment.
    The vertical block of the graph tangent projection is
    the slope times the inverse metric. *)
Lemma aer_fit_reference_vertical a b :
  (A *m M) a b = q (Q z (u b)) a.
Proof.
have [_ [_ [_ [_ [_ [iq [_ [qj _]]]]]]]] := mk2_9_2_comparison_frame frame.
have range := congr1 (fun t => q t) (@aer_glued_projection_range R m l T p q frame z (u b)).
rewrite hom_addE hom_compE (linD (hom_linear _)) qj iq add0r in range.
rewrite -range aer_fit_slope_times mxE.
by apply: eq_bigr=> d _; rewrite aer_fit_projected_entry.
Qed.

(** Source for [aer_fit_projection_entries]: blueprint eq:ce:moment.
    The same gap bounds every entry of the two blocks. *)
Theorem aer_fit_projection_entries :
  (forall a b, `|D a b-M a b| <= gap) /\
  (forall a b, `|B a b-(A *m M) a b| <= gap).
Proof.
split=> a b.
- have le := le_trans (aer_fit_frame_contractions (proj (u b)-Q z (u b))).1
    (aer_fit_basis_gap b).
  have bd := le_trans (@euclidean_coordinate_norm_bound R m a _) le.
  by rewrite (linB (hom_linear _)) !ffunE in bd; rewrite aer_fit_projected_entry mxE.
have le := le_trans (aer_fit_frame_contractions (proj (u b)-Q z (u b))).2
  (aer_fit_basis_gap b).
have bd := le_trans (@euclidean_coordinate_norm_bound R l a _) le.
by rewrite (linB (hom_linear _)) !ffunE in bd; rewrite aer_fit_reference_vertical mxE.
Qed.
End FitBlockGap.
