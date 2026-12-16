(** OpenAI (2026), Lemma 7.1. Recovering the inverse metric from the tangent projection *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitProjectionMatrix.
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


(** Source for [aer_fit_slope_matrix]: blueprint ce:fit.
    Use the standard bases on the two coordinate planes. *)
Definition aer_fit_slope_matrix :=
  \matrix_(a<l,b<m) z.1 (e m b) a.
Local Notation S := aer_fit_slope_matrix.

(** Source for [aer_fit_projected_matrix]: blueprint ce:fit.
    Sum the horizontal components of the projected ambient
    basis vectors against one another. *)
Definition aer_fit_projected_matrix :=
  \matrix_(b<m,c<m) \sum_(a<n) h z (e n a) b*h z (e n a) c.
Local Notation Z := aer_fit_projected_matrix.

(** Source for [aer_fit_graph_inner]: blueprint ce:fit.
    The two summands of the graph differential lie in
    orthogonal planes. *)
Lemma aer_fit_graph_inner u v :
  ip n (L z u) (L z v) = ip m u v+ip l (z.1 u) (z.1 v).
Proof.
have [ej [ei [apart _]]] := mk2_9_2_comparison_frame frame.
have uj x y : ip n (j x) (j y) = ip m x y := ej x y.
have vi x y : ip n (i x) (i y) = ip l x y := ei x y.
rewrite /L !hom_addE !hom_compE (bilDl (bil n)) !(bilDr (bil n)).
by rewrite uj vi apart (inner_symmetric (IP n) (i _) (j _)) apart addr0 add0r.
Qed.

(** Source for [aer_fit_graph_gram]: blueprint ce:fit.
    The matrix of the induced metric is the identity plus
    the product of the transposed slope and the slope. *)
Lemma aer_fit_graph_gram b c :
  (1%:M+S^T *m S) b c = ip n (L z (e m b)) (L z (e m c)).
Proof.
rewrite aer_fit_graph_inner euclidean_inner_basis !mxE.
have unit0 : e m b c = (b == c)%:R.
  by rewrite /coordinate_basis ffunE eq_sym; case: (b == c).
rewrite unit0; congr (_+_).
by apply: eq_bigr=> a _; rewrite !mxE.
Qed.

(** Source for [aer_fit_graph_symmetry]: blueprint ce:fit.
    Use the self-adjointness of the orthogonal projection. *)
Lemma aer_fit_graph_symmetry u v :
  ip n (Q z u) v = ip n u (Q z v).
Proof.
exact (@projection_formula_map_symmetric R m n (L z) Id
  (@aer_glued_projection_injective R m l T p q frame z) (fun _ => erefl _)
  (fun _ _ => erefl _) u v).
Qed.

(** Source for [aer_fit_projected_entry]: blueprint ce:fit.
    The horizontal block of the projection is also the
    matrix of inner products of its horizontal rows. *)
Lemma aer_fit_projected_entry b c :
  Z b c = h z (j (e m c)) b.
Proof.
have col a d : h z (e n a) d = Q z (j (e m d)) a.
  rewrite -euclidean_inner_basis -euclidean_rectangular_adjoint_pairing
    aer_fit_graph_symmetry.
  by rewrite (inner_symmetric (IP n)) euclidean_inner_basis.
have eqn : Z b c = ip n (Q z (j (e m c))) (Q z (j (e m b))).
  rewrite /Z mxE; apply: eq_bigr=> a _; by rewrite !col mulrC.
have idem v : Q z (Q z v) = Q z v.
  exact (@projection_formula_map_idempotent R m n (L z) Id
    (@aer_glued_projection_injective R m l T p q frame z) (fun _ => erefl _) v).
by rewrite eqn -aer_fit_graph_symmetry idem euclidean_rectangular_adjoint_pairing
  euclidean_inner_basis.
Qed.

(** Source for [aer_fit_graph_pairing]: blueprint ce:fit.
    Expand the second argument of the metric in the
    coordinate basis. *)
Lemma aer_fit_graph_pairing b u :
  ip n (L z (e m b)) (L z u) =
    \sum_(r<m) ip n (L z (e m b)) (L z (e m r))*u r.
Proof.
rewrite -{1}(euclidean_coordinate_expansion u).
elim/big_rec2: _=> [|r v w _ ih].
- by rewrite (lin0 (hom_linear _)) (bil0r (bil n)).
rewrite (linD (hom_linear _)) (linZ (hom_linear _)) (bilDr (bil n)) (bilZr (bil n)) ih.
by rewrite mulrC.
Qed.

(** Source for [aer_fit_projected_inverse]: blueprint ce:fit.
    Pairing a projected horizontal basis vector with each
    lifted basis vector gives the corresponding Kronecker
    symbol. Thus the horizontal block is the inverse metric. *)
Theorem aer_fit_projected_inverse :
  (1%:M+S^T *m S) *m Z = 1%:M.
Proof.
apply/matrixP=> b c.
rewrite mxE mxE.
have formula :
    (\sum_(r<m) (1%:M+S^T *m S) b r*Z r c) =
    ip n (L z (e m b)) (L z (h z (j (e m c)))).
  rewrite aer_fit_graph_pairing.
  by apply: eq_bigr=> r _; rewrite aer_fit_graph_gram aer_fit_projected_entry.
rewrite formula aer_glued_projection_range -aer_fit_graph_symmetry
  aer_glued_projection_fixed euclidean_rectangular_adjoint_pairing
  (aer_glued_graph_left frame) euclidean_inner_basis /coordinate_basis ffunE eq_sym.
by case: (b == c).
Qed.
End FitProjectionMatrix.
