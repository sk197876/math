(** OpenAI (2026), proof of Proposition 4.3.
    Changes of physical coordinates near the support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom NormRegularity NormDifferentialUP
  NormClassOneUP.
From Federer Require Import NormAffineDilationDifferentials NormRegularityOperations
  NormDifferentialChain NormDifferentialLocal NormDifferentialArithmetic
  NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLinearJacobian FiniteCoordinates
  HilbertFormCompactness EuclideanHomOperator InnerNormInequalities.
From Federer Require Import CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact.
From OpenAI2026aer Require Import BaseDilation DilationBall DilationJacobian
  CoordinateTest ScalarMetric DilationMetric SelectionChart DilationChart
  HeightCoordinates SelectionInterior SelectionStep NearestTube.
From Federer Require Import MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Federer1959 Require Import NearestPointContinuity.
From Federer Require Import NormDifferentialDirectional NormCoordinateSystemUP
  InnerNormDifferential InnerNearestUP InnerConvex EuclideanRectangularAdjoint
  NormalConeUP.
From OpenAI2026aer Require Import ChartCoordinates DilationRoom InwardHigher
  ContactInterior ContactNearest ContactTaylor ContactDual.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ContactBaseRoom.
Variables (R : realType) (m n : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation T := (R_n R m).
Local Notation E := (R_n R n).
Local Notation H := (Hom T E).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation e := (@coordinate_basis R m).
Variables (S U W : set X) (A : set Y) (phi : E -> T) (psi : T -> E).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (B y r)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation bundle := (@metric_subset R GB (pt @^-1` U)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Variables (V : set bundle -> \bar R) (j : nat) (Z0 : E -> Hom E (R_n R j)).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation supp := (U `&` measure_support weight).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation NJ := (inner_norm (@euclidean_inner_productP R j)).
Variables (k : R) (tube : @aer_nearest_tube R n m S U k)
  (M : T -> H) (C0 : E -> Hom E T) (b : nat).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M z))
  (bp : (2 <= b)%N) (image : psi @` A = S) (convex : is_inner_convex A)
  (reg : norm_class GT GN A psi b) (high : cls A psi b k)
  (metric : aer_contact_interior_metric A psi k)
  (narrow : forall z, A z -> k*NT z <= 1/6).

(** Source for [aer_contact_base_projection]: blueprint
    lt:new-nearest and lt:config. At a support point,
    compare the displaced projection with the initial
    tangent space. The estimate applies to all z in U. *)
Lemma aer_contact_base_projection (x z : X) (u v : Y) :
    U x -> U z -> A u -> A v -> psi u = p x -> psi v = p z ->
    k*N (x-p x) <= 1/16 ->
    NT (v-u) <= 32*N (x-z) /\ N (p z-p x) <= 2*NT (v-u).
Proof.
move=> ux uz au av eqx eqz small.
have kn := aer_tube_curvature tube.
have [lo hi] := @aer_contact_chart_distance R m n A psi M b k bp kn convex reg high
  dm metric narrow u v au av.
have rem := @aer_contact_taylor R m n A psi M b k bp kn convex reg high dm u v au av.
rewrite eqx eqz in lo hi rem; split=> //.
have [_ _ tang] := @aer_chart_tangent R m n S W A phi psi chart C0 M dc dm u au.
have normal : @euclidean_inner_product R n (x-p x) (M u (v-u)) <= 0.
  apply: (aer_tube_normal tube ux).
  by rewrite -eqx tang; exists (v-u).
have near := (federer1959_nearest_point_specification (aer_tube_unique tube uz)).1.
have closer := inner_nearest_minimal_law near (subset_closure (aer_tube_range tube ux)).
exact (@aer_contact_nearest_position R n x z (p x) (p z) (M u (v-u))
  (NT (v-u)) k (inner_norm_nonnegative hA _) small lo hi normal rem closer).
Qed.

Local Notation Z := (R_n R j).
Local Notation ZV := (Hom Z E).
Local Notation B0 := (@euclidean_inner_product R n).
Local Notation BJ := (@euclidean_inner_product R j).
Local Notation oz := (@euclidean_operator_norm R j n).
Local Notation adj := (@euclidean_rectangular_adjoint R j n).
Variables (G : T -> ZV) (DG : T -> Hom T ZV).
Hypotheses (dg : is_norm_class_one_field NT oz A G DG)
  (iso : forall y, A y -> forall v w, B0 (G y v) (G y w) = BJ v w)
  (der : forall y, A y -> forall u v, N (DG y u v) <= k*NT u*NJ v).

(** Source for [aer_contact_base_room]: blueprint
    st:scaling and lt:config. Only the values of the
    frame on the enlarged patch enter this estimate. *)
Theorem aer_contact_base_room (a : T) (s h0 : R) :
    0 < s -> 4*32*h0 <= 1 -> B a (4*s) `<=` A ->
    (forall x, supp x -> patch a (4*s) (p x) -> k*N (x-p x) <= 1/16) ->
    (forall y, B a (8*s) y -> Z0 (psi y) = adj (G y)) ->
    aer_base_room S W phi psi V Z0 a s h0 100 32.
Proof.
move=> sp small wide height agree x sx px z uz near.
have short := height _ sx px.
have [u iu eqx] := px.
have au := wide _ iu.
have pv : (psi @` A) (p z) by rewrite image; exact (aer_tube_range tube uz).
have [v av eqz] := pv.
have [base chord] := @aer_contact_base_projection x z u v sx.1 uz au av eqx eqz short.
have distance : @mdist R Y u v <= 32* mdist x z.
  by rewrite metric_sym !inner_metric_distanceE.
have inside : B a (8*s) u.
  apply: (lt_trans iu); lra.
have enlarged : B a (8*s) v.
  have le := le_trans distance (@aer_room_radius R h0 32 s (mdist x z)
    (ler0n R _) small sp near).
  change (is_true (@mdist R Y a v < 8*s)).
  apply: (le_lt_trans (metric_triangle (a : Y) u v)).
  by apply: (lt_trans (ltr_leD iu le)); lra.
split.
- by rewrite -eqz; exact (norm_coordinate_backward_membership chart av).2.
- by rewrite -eqx -eqz (norm_coordinate_cancel chart au) (norm_coordinate_cancel chart av).
have ax : Z0 (p x) = adj (G u) by rewrite -eqx agree.
have az : Z0 (p z) = adj (G v) by rewrite -eqz agree.
rewrite /aer_height_coordinates ax az inner_metric_distanceE.
exact (@aer_contact_dual_height R m n j A k G DG (aer_tube_curvature tube)
  convex dg der iso u v x z (p x) (p z) au av short base chord).
Qed.
End ContactBaseRoom.
