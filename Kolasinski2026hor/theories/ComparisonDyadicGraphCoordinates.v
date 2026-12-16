(** Kolasiński, Lemma 10.13(1). The coordinate polynomial graph
    gives the intrinsic Santilli model. Its distance is bounded by the
    vertical error at the point with the same base coordinate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanRectangularAdjoint OrthogonalMaps GrassmannSubspaces ModuleQuotient SubspaceCarrier InnerProductRestriction
  InnerRestrictedNorm HilbertFormCompactness RealNormUP NormDifferentialUP PolynomialFunctions PolynomialRepresentations.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalComplement.
From Menne2012 Require Import ProjectionPairGeometry.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonPolynomialCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicGraphCoordinates.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis dim : (m <= n)%N.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation S := (set_val T : Hom (E n) (E n)).
Local Notation Q := (orthogonal_projector_perp S).
Local Notation hS := (projection_grassmannP T).
Local Notation hQ := (orthogonal_projector_perp_is_orthogonal_projector dim hS).
Local Notation U := (grassmann_val (orthogonal_projector_image hS)).
Local Notation W := (grassmann_val (orthogonal_projector_image hQ)).
Local Notation V := (subspace_space U).
Local Notation Z := (subspace_space W).
Local Notation IV := (restricted_inner_productP (IP n) U).
Local Notation IZ := (restricted_inner_productP (IP n) W).
Local Notation NV := (inner_norm IV).
Local Notation NZ := (inner_norm IZ).
Variable P : PolynomialFunction (E m) (E l).

Theorem mk2_10_13_comparison_intrinsic_polynomial :
  mk2_8_2_projections T p q -> P 0 = 0 -> has_norm_differential (N m) (N l) setT P 0 0 ->
  exists F : PolynomialFunction V Z,
    (polynomial_degree F <= polynomial_degree P)%N /\ F 0 = 0 /\ has_norm_differential NV NZ setT F 0 0 /\
    (forall x, subspace_val (F x) = i (P (p (subspace_val x)))) /\
    forall z : X n, (@santilli_3_8_graph_distance R n m T dim F z <= (N l (q z-P (p z)))%:E)%E.
Proof.
move=> frame P0 DP.
have [orth_j [orth_i [_ [decomposition [pj [_ [pi0 [_ S_E]]]]]]]] := mk2_9_2_comparison_frame frame.
have norm_i y : N n (i y) = N l y := orthogonal_map_norm (IP l) (IP n) orth_i y.
have normal_image y : W (i y).
  apply/orthogonal_projector_imageE; exists (i y).
  by rewrite orthogonal_projector_perpE S_E hom_compE pi0 (lin0 (hom_linear j)) subr0.
pose a := hom_of_linear (linear_comp (hom_as_linear p) (subspace_inclusion U)).
pose b := hom_of_linear (linear_comp (subspace_retraction W) (hom_as_linear i)).
have a_E (x : V) : a x = p (subspace_val x) by [].
have b_E (y : E l) : subspace_val (b y) = i y.
  change (subspace_val (subspace_retraction W (i y)) = i y).
  exact: (subspace_retraction_on (normal_image y)).
have bounded_a : norm_bounded_linear NV (N m) a.
  exists 1; split; first exact: ler01.
  move=> x; rewrite a_E restricted_inner_normE mul1r.
  exact: (menne_projection_contract (mk2_8_2_projections_menne frame) (subspace_val x)).1.
have bounded_b : norm_bounded_linear (N l) NZ b.
  exists 1; split; first exact: ler01.
  by move=> y; rewrite restricted_inner_normE b_E norm_i mul1r.
have [F [degree [evaluate [F0 DF]]]] := @mk2_10_13_comparison_polynomial_linear_coordinates R
  (E m) (E l) V Z (N m) (N l) NV NZ (hN m) (hN l) (inner_norm_real_norm IV) (inner_norm_real_norm IZ)
  a b P bounded_a bounded_b P0 DP.
have F_E (x : V) : subspace_val (F x) = i (P (p (subspace_val x))) by rewrite evaluate b_E a_E.
exists F; split; first exact degree.
split; first exact F0.
split; first exact DF.
split; first exact F_E.
move=> z.
have base_image : U (j (p z)) by apply/orthogonal_projector_imageE; exists z; rewrite S_E hom_compE.
pose x := subspace_lift base_image.
pose y := (subspace_val x+subspace_val (F x) : X n).
have y_graph : @santilli_3_8_polynomial_graph R n m T dim F y by exists x.
have bound : (@santilli_3_8_graph_distance R n m T dim F z <= (N n (z-y))%:E)%E.
  apply: ereal_inf_lbound; by exists y.
have equal : z-y = i (q z-P (p z)).
  rewrite /y F_E /x subspace_liftE pj.
  have difference := congr1 (fun w : E n => w-(j (p z)+i (P (p z)))) (decomposition z).
  rewrite difference (linB (hom_linear i)) opprD.
  by rewrite addrACA subrr add0r.
by rewrite equal norm_i in bound.
Qed.

End ComparisonDyadicGraphCoordinates.
