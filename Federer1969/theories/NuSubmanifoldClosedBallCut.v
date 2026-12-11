(** Federer (1969), 4.1.7, p. 356, and 4.2.26, pp. 430, 432.
    A closed ball cut agrees with the current in the open ball
    and preserves the bound of a rectifiable representative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealMetricBackground
  HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP InnerNorm MetricClosedBalls
  CurrentSpaces CurrentMassSealed CurrentIntegrationCriterion
  CurrentSupportExtensionality CurrentWholeSupportClosed
  CurrentSliceFlatLength CurrentSlicesUP CurrentMeasurableRestriction
  IntegralCurrentClassesUP FlatBoxRigiditySpace
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  FlatChainsModNuSlice BoundaryRectifiabilityBallSlice NormalTopCoefficient
  NuRepresentativeDefinition NuRepresentativePlaneRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldClosedBallCut.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation F := (@setT X).
Local Notation hF := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n F hF m).
Local Notation M := (@CurrentMass.value R h2 n m F hF).
Local Notation Rep := (@is_integration_representable_current R h2 n m F hF).
Local Notation Spt := (@current_support R h2 n F hF m).
Variable a : X.
Variable r : R.
Local Notation B := [set x : XT | ball_distance a x <= r].
Local Notation W := [set x : XT | ball_distance a x < r].

(** Source for [nu_submanifold_closed_ball_closed]:
    The closed ball is the closed sublevel of the distance from a. *)
Lemma nu_submanifold_closed_ball_closed : closed B.
Proof.
have e : B = [set x : XT | mdist (a : XT) x <= r].
  apply: funext=> x; apply: propext.
  change (NX (x - a) <= r <-> NX (a - x) <= r).
  by rewrite (@real_seminorm_subtract R X NX hNX.1 a x).
rewrite e.
exact: metric_closed_ball_closed.
Qed.
(** Source for [nu_submanifold_open_ball_open]:
    The strict radius ball is open in the norm metric. *)
Lemma nu_submanifold_open_ball_open : open W.
Proof.
have e : W = [set x : XT | mdist (a : XT) x < r].
  apply: funext=> x; apply: propext.
  change (NX (x - a) < r <-> NX (a - x) < r).
  by rewrite (@real_seminorm_subtract R X NX hNX.1 a x).
rewrite e.
exact: metric_open_ball_open.
Qed.

Local Notation hB := nu_submanifold_closed_ball_closed.
Local Notation Cut T hT := (@nu_closed_restriction R h2 n m T hT B hB).

(** Source for [nu_submanifold_ball_cut_support]:
    The closed cut in 4.1.7, p. 356, preserves every closed carrier
    containing the intersection of the ball with the original support. *)
Lemma nu_submanifold_ball_cut_support (T : C) (hT : Rep T) (D : set XT) :
  closed D -> B `&` Spt T `<=` D -> Spt (Cut T hT) `<=` D.
Proof.
move=> hD hSub.
apply: flat_box_restriction_support_trace hD
  (@current_whole_support_closed R h2 n m hF T) _.
by move=> z hz hS; exact: (hSub (set_val z) (conj hz hS)).
Qed.

(** Source for [nu_submanifold_ball_cut_germ]:
    The 4.1.7 cut leaves the ordinary current germ unchanged on the
    interior of the ball. *)
Lemma nu_submanifold_ball_cut_germ (T : C) (hT : Rep T) :
  Spt (T - Cut T hT) `<=` ~` W.
Proof.
apply: (@nu_closed_restriction_remainder_support R h2 n m T hT B hB).
- exact: open_closedC nu_submanifold_open_ball_open.
move=> x hx; have [/ltW hL|hG] := ltP (ball_distance a x) r.
- by left.
by right; rewrite /W /= ltNge hG.
Qed.

Local Notation hLip := (@ball_distance_lipschitz R n a).
Local Notation hu := (@metric_local_lipschitz_continuous_whole R XT
  (real_line_metric R) (ball_distance a) (metric_lipschitz_is_local hLip)).
Local Notation A := (@current_slice_closed_sublevel R n F (ball_distance a) r).
Local Notation Sublevel T hT := (@current_measurable_restriction R h2 n m F hF
  T hT A (@current_slice_closed_sublevel_measurable R h2 n F hF
    (ball_distance a) hu m T hT r)).

(** Source for [nu_submanifold_ball_cut_sublevel]:
    The closed-ball and closed-sublevel presentations select the
    same restriction of 4.1.7, p. 356. *)
Local Lemma nu_submanifold_ball_cut_sublevel (T : C) (hT : Rep T) :
  Cut T hT = Sublevel T hT.
Proof.
rewrite /nu_closed_restriction.
exact: (@current_measurable_restriction_congruence R h2 n m F hF A
  T T hT hT _ _ erefl).
Qed.

(** Source for [nu_submanifold_ball_cut_add]:
    Additivity of the finite-mass closed sublevel cut of 4.2.26,
    p. 424, in the closed ball presentation of 4.1.7. *)
Lemma nu_submanifold_ball_cut_add (T S : C) (hT : Rep T) (hS : Rep S)
    (hTS : Rep (T + S)) :
  (M T < +oo)%E -> (M S < +oo)%E -> (M (T + S) < +oo)%E ->
  Cut (T + S) hTS = Cut T hT + Cut S hS.
Proof.
move=> hMT hMS hMTS; rewrite !nu_submanifold_ball_cut_sublevel.
exact: (@nu_flat_sublevel_add R h2 n F hF (ball_distance a)
  (@ball_distance_lipschitz R n a) m T S hT hS hTS r hMT hMS hMTS).
Qed.

(** Source for [nu_submanifold_ball_cut_natmul]:
    Integral multiples commute with the closed ball cut by the
    restriction formula of 4.2.26, p. 424. *)
Lemma nu_submanifold_ball_cut_natmul (T : C) (k : nat)
    (hT : Rep T) (hTk : Rep (T *+ k)) :
  (M T < +oo)%E -> Cut (T *+ k) hTk = Cut T hT *+ k.
Proof.
move=> hMT; rewrite !nu_submanifold_ball_cut_sublevel.
exact: (@nu_flat_sublevel_natmul R h2 n F hF (ball_distance a)
  (@ball_distance_lipschitz R n a) m T hT k hTk r hMT).
Qed.
End NuSubmanifoldClosedBallCut.
