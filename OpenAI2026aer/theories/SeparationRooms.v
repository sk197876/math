(** OpenAI (2026), Proposition 4.3. Room in the
    original chart for the application of Lemma 2.7. *)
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

From OpenAI2026aer Require Import BaseDilation SeparationDilation ContactBaseRoom.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section SeparationRooms.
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


Variables (a : T) (s h0 : R) (Q : set Y).
Local Notation F := (aer_base_dilation a s).
Local Notation ready :=
  (fun (x : Y) (u : R) => 0 < u <= 1 /\ C x (4*u) `<=` Q).
Hypotheses (sp : 0 < s) (domain : F @` Q `<=` A)
  (small : 4*32*h0 <= 1)
  (agree : forall x, Z0 x = adj (G (phi x)))
  (height : forall z, supp z -> k*N (z-p z) <= 1/16).

(** Source for [aer_separation_room_domain]: blueprint
    eq:ct:node-hypotheses. The radius in the base
    coordinates is the product of the two radii. *)
Lemma aer_separation_room_domain x u :
  ready x u -> B (F x) (4*(s*u)) `<=` A.
Proof.
move=> [_ sub].
have within : C (F x) (4*(s*u)) `<=` A.
  rewrite mulrCA -(@aer_separation_dilation_closed R m a s sp).
  by move=> _ [y cy <-]; apply: domain; exists y=> //; exact (sub _ cy).
by move=> z hz; apply: within; exact (ltW hz).
Qed.

(** Source for [aer_separation_room]: blueprint
    eq:ct:majority-matching. Use the physical patch
    of radius su/16 in the configuration estimate. *)
Lemma aer_separation_room x u :
  ready x u ->
  aer_base_room S W phi psi V Z0 (F x) (2*(s*u/16)) h0 100 32.
Proof.
move=> fit.
have up := mulr_gt0 sp (andP fit.1).1.
have room (r : R) : r <= 4*(s*u) -> B (F x) r `<=` A.
  move=> le z hz; apply: (aer_separation_room_domain fit); exact (lt_le_trans hz le).
have little : 0 < 2*(s*u/16) by lra.
have big : 4*(2*(s*u/16)) <= 4*(s*u) by lra.
apply: (@aer_contact_base_room R m n S U W A phi psi V j Z0 k tube M C0 b
  chart dc dm bp image convex reg high metric narrow G DG dg iso der
  (F x) (2*(s*u/16)) h0 little small (room _ big)).
- exact (fun z hz _ => @height z hz).
move=> y hy.
have ay := room _ (ltac:(by lra) : 8*(2*(s*u/16)) <= 4*(s*u)) y hy.
by rewrite agree (norm_coordinate_cancel chart ay).
Qed.

Variables (curved : bool) (W1 : set X) (DZ : E -> Hom E (Hom E Z)) (C2 : R).
Hypothesis frame : aer_selection_frame S curved W1 Z0 DZ C2 S.

(** Source for [aer_separation_room_frame]: blueprint
    eq:st:frame-class. Restrict the given frame to
    the enlarged patch of the working ball. *)
Lemma aer_separation_room_frame x u :
  ready x u ->
  aer_selection_frame S curved W1 Z0 DZ C2 (patch (F x) (s*u/2)).
Proof.
move=> fit.
have up := mulr_gt0 sp (andP fit.1).1.
apply: (aer_selection_frame_subset _ frame).
rewrite -image; move=> _ [z hz <-]; exists z=> //.
apply: (aer_separation_room_domain fit); apply: (lt_le_trans hz); by lra.
Qed.
End SeparationRooms.
