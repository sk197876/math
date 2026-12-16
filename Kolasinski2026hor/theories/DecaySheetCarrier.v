(** Kolasiński, Lemma 9.15. The part of the sheet carrier over
    a closed base ball stays in the corresponding ambient cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm EuclideanRectangularAdjoint MetricClosedBalls.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From MK2 Require Import Section8LemmaSetting Section8HoleRegions HeightCylinderGeometry DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetCarrier.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (A : set (X k)) (f : X k -> MP).

Definition mk2_9_15_sheet_carrier : set (X n) :=
  [set z | exists x : X k, exists y : X l,
    A x /\ menne_qpoint_support (f x) y /\ z = j x+i y].

Theorem mk2_9_15_sheet_carrier_in_cylinder (Lambda rho : R) (D : set (X k)) :
  mk2_8_2_projections T p q -> 0 <= Lambda <= 1 -> 0 <= rho -> A 0 ->
  f 0 = menne_repeated_point Q (0:X l) ->
  (forall x y, A x -> A y -> menne_matching_distance (f x) (f y) <= Lambda*mdist x y) ->
  D `<=` metric_closed_ball (0:X k) rho ->
  mk2_9_15_sheet_carrier `&` (fun z : X n => (p z : X k)) @^-1` D `<=`
    @mk2_closed_cylinder R n k T (0:X n) rho rho.
Proof.
move=> frame /andP[Lambda0 Lambda1] rho0 A0 f0 lip base.
have [_ [_ [_ [_ [jp [iq [pi0 [qj0 _]]]]]]]] := mk2_9_2_comparison_frame frame.
move=> z [[x [y [Ax [atom same]]]] Dz].
have px : p z = x by rewrite same (linD (hom_linear p)) jp pi0 addr0.
have qy : q z = y by rewrite same (linD (hom_linear q)) qj0 iq add0r.
have ball_x : metric_closed_ball (0:X k) rho x.
  rewrite -px; exact: base _ Dz.
have Lambda_half : Lambda <= 2*Lambda/2 by rewrite [2*Lambda]mulrC mulfK ?pnatr_eq0.
have height := @mk2_8_2_s_graph_height R k l Q A f Lambda (2*Lambda) rho
  A0 f0 Lambda0 Lambda_half rho0 lip x y Ax ball_x atom.
have exact_scale : 2*Lambda*rho/2 = Lambda*rho.
  by rewrite -[2*Lambda*rho]mulrA [2*(Lambda*rho)]mulrC mulfK ?pnatr_eq0.
rewrite exact_scale in height.
have near_x : N k x <= rho.
  change (is_true (mdist (0:X k) x <= rho)) in ball_x.
  by move: ball_x; rewrite inner_metric_distanceE sub0r inner_normN.
have [base_norm normal_norm] := mk2_8_2_projections_norms frame z.
rewrite /mk2_closed_cylinder /mkset subr0 base_norm normal_norm px qy.
split; first exact near_x.
have scale := ler_wpM2r rho0 Lambda1.
by apply: le_trans height _; rewrite mul1r in scale.
Qed.

End DecaySheetCarrier.
