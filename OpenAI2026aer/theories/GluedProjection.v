(** OpenAI (2026), Proposition 7.3. The tangent projector as a function of graph derivatives *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedProjection.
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


(** Source for [aer_glued_graph_left]: blueprint ce:center,
    eq:ce:geometry. The horizontal projection inverts the graph
    differential on its range. *)
Lemma aer_glued_graph_left (z : P) v : p (L z v) = v.
Proof.
have [_ [_ [_ [_ [pj [_ [pi _]]]]]]] := mk2_9_2_comparison_frame frame.
by rewrite hom_addE hom_compE (linD (hom_linear p)) pj pi addr0.
Qed.

(** Source for [aer_glued_projection_injective]: blueprint
    ce:center, eq:ce:geometry. The graph differential is injective
    at every slope, so the positive operator in Allard's formula
    is invertible. *)
Lemma aer_glued_projection_injective (z : P) :
  injective (projection_formula_operator (L z) Id).
Proof.
apply: (@projection_formula_operator_injective R m n (L z) Id
  (fun _ => erefl _) (fun _ _ => erefl _)).2=> v _ zero.
by rewrite -(aer_glued_graph_left z v) zero (lin0 (hom_linear p)).
Qed.

(** Source for [aer_glued_projection]: blueprint ce:center,
    eq:ce:geometry. Project onto the image of the linear graph. *)
Definition aer_glued_projection :=
  @allard_projection_formula_map R m n P L (fun _ => Id) aer_glued_projection_injective.

Local Notation Q := aer_glued_projection.

(** Source for [aer_glued_projection_range]: blueprint ce:center,
    eq:ce:geometry. Identify the horizontal coordinate of the
    projected vector and lift it back to the graph plane. *)
Lemma aer_glued_projection_range (z : P) v :
  L z (p (Q z v)) = Q z v.
Proof.
have [u eqn] := (@projection_formula_map_image R m n (L z) Id
  (@aer_glued_projection_injective z) (fun _ => erefl _) (Q z v)).1 (ex_intro _ v erefl).
by rewrite -eqn aer_glued_graph_left.
Qed.

(** Source for [aer_glued_projection_class]: blueprint ce:center,
    eq:ce:geometry. Apply the smooth projection formula of Allard
    (1972), 2.5(1), on the whole space of pairs. *)
Theorem aer_glued_projection_class k :
  norm_class GP (GO n n) setT Q k.
Proof.
have [d [b hb]] := @aer_glued_jet_basis R (E m) (E l) m l (e m) (e l) (he m) (he l).
have full z (_ : @setT P z) := norm_full_domain_interior NP z.
have c0 := (@aer_glued_product_projections R H J (ON m l) OJ (GO m l) GJ k).1.
have c1 := (@euclidean_operator_inner_norm_class R P NP GP d b hb m l setT
  (fun z : P => z.1) k).1 c0.
have cj := @norm_class_constant R P (Hom (E m) (E n)) NP _ GP (GH m n)
  setT j k full.
have ci := @norm_class_constant R P (Hom (E l) (E n)) NP _ GP (GH l n)
  setT i k full.
have cl : norm_class GP (GH m n) setT L k :=
  norm_class_add cj (euclidean_hom_composition_norm_class ci c1).
have unit := @norm_class_constant R P (Hom (E m) (E m)) NP _ GP (GH m m)
  setT Id k full.
apply: (@euclidean_operator_inner_norm_class R P NP GP d b hb n n setT Q k).2.
exact (@projection_formula_norm_class R P NP GP d b hb m n k setT L
  (fun _ => Id) aer_glued_projection_injective cl unit).
Qed.
End GluedProjection.
