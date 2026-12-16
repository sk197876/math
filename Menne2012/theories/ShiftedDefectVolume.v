(** Menne (2012), proof of Lemma 5.7(7), p. 31.
    The increase in the volume of nested balls bounds the
    change in the volume of their intersections with a fixed set.
    This gives continuity for the intermediate-value argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  EuclideanLebesgueDimensions EuclideanBallVolume RealDilationSlack.
From Menne2012 Require Import ShiftedDefectBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShiftedDefectVolume.
Variables (R : realType) (m : nat).
Local Notation X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R m)].
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation alpha := (euclidean_unit_ball_volume R m).
Variables (x c : X) (r : R).
Local Notation B := (menne_shifted_defect_ball x c r).
Hypothesis x_near : metric_closed_ball c r x.

Definition menne_shifted_defect_volume (S : set X) (t : R^o) : R^o :=
  fine (mu (S `&` B (Num.max 0 t))).

Theorem menne_shifted_defect_volume_continuous (S : set X) :
  continuous (menne_shifted_defect_volume S).
Proof.
pose U (t : R^o) : R^o := alpha * (Num.max 0 t * r)^+m.
have continuous_U : continuous U.
  have max_continuous : continuous (fun t : R^o => (Num.max 0 t : R^o)).
    by move=> t; apply: continuous_max; [exact: cvg_cst | exact: cvg_id].
  have mul_continuous : continuous (fun t : R^o => (Num.max 0 t * r : R^o)).
    move=> t; apply: (@continuousM R R^o (fun s => Num.max 0 s) (fun _ => r) t).
    - exact: max_continuous.
    - exact: cst_continuous.
  move=> t.
  apply: (@continuousM R R^o (fun _ => alpha) (fun s => (Num.max 0 s * r)^+m) t).
  - exact: cst_continuous.
  - exact: (continuous_comp (mul_continuous t)
      ((@real_integral_power_continuous R m) (Num.max 0 t * r))).
pose F := menne_shifted_defect_volume S.
have incr s t : (Num.max 0 s <= Num.max 0 t)%R ->
    0 <= F t-F s <= U t-U s.
  move=> st.
  have s0 : 0 <= Num.max 0 s by rewrite le_max lexx.
  rewrite /F /menne_shifted_defect_volume /U -mulrBr.
  exact: (menne_shifted_ball_volume_increment x_near S s0 st).
have bound s t : `|F t-F s| <= `|U t-U s|.
  have [st|ts] := leP (Num.max 0 s) (Num.max 0 t).
  - have /andP [nf e] := incr s t st.
    by rewrite ger0_norm //; exact: le_trans e (ler_norm _).
  - have /andP [nf e] := incr t s (ltW ts).
    have reverse_F : `|F t-F s| = `|F s-F t| by rewrite distrC.
    have reverse_U : `|U t-U s| = `|U s-U t| by rewrite distrC.
    by rewrite reverse_F reverse_U ger0_norm //; exact: le_trans e (ler_norm _).
move=> t; apply/(@cvgrPdist_lt R R^o)=> e ep.
have /(@cvgrPdist_lt R R^o) near_U := continuous_U t.
apply: filterS (near_U e ep)=> u hu.
change (`|F t-F u| < e).
change (is_true (`|U t-U u| < e)) in hu.
exact (le_lt_trans (bound u t) hu).
Qed.

End ShiftedDefectVolume.
