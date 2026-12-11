(** Giaquinta, Modica and Souček (1998), vol. II, Chap. 2, Sec. 4.3,
    p. 232: the set [L_u] of Lebesgue points of a Sobolev map. Blueprint
    definition [def:lebesgue] of [blueprint/gms_blueprint.tex]: a map [f]
    has the Lebesgue value [y] at [x] if the mean of [dist(f, y)] over the
    open balls [U(x,s)] tends to zero as [s] tends to zero, as in Federer
    (1969), 2.9.9, p. 156, with the value [y] in place of [f(x)]. The
    means are written with the Lebesgue norms of Gilbarg and Trudinger
    (2001), §7.1, used by the formalisation of their chapter 7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LebesgueValue.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).

(** Source for [gms_mean_vanishes]: the limit
    [lim_{s -> 0+} alpha(n)^-1 s^-n int_{U(x,s)} g dL^n = 0] in blueprint
    definition [def:lebesgue], for a nonnegative function [g]; compare
    Federer (1969), 2.9.9, p. 156. *)
Definition gms_mean_vanishes (g : X -> R) (x : X) : Prop :=
  forall e : R, 0 < e -> exists d : R, 0 < d /\
    forall s : R, 0 < s -> s < d ->
      total_scalar_lp (measure_restrict Leb [set z : T | NX (z - x) < s])
        1%:E g /\
      finite_total_scalar_lp_norm
        (measure_restrict Leb [set z : T | NX (z - x) < s]) 1%:E g
        <= e * (omega * s ^+ n).

(** Source for [gms_lebesgue_value]: blueprint definition
    [def:lebesgue] for real functions: [f] has the Lebesgue value [y] at
    [x]; the set [L_f] of Giaquinta, Modica and Souček (1998), vol. II,
    p. 232, consists of the points with a Lebesgue value. *)
Definition gms_lebesgue_value (f : X -> R) (x : X) (y : R) : Prop :=
  gms_mean_vanishes (fun z => `|f z - y|) x.

(** Source for [gms_metric_lebesgue_value]: blueprint definition
    [def:lebesgue] for maps into a metric space [Y]. *)
Definition gms_metric_lebesgue_value (Y : metricType R) (f : X -> Y)
    (x : X) (y : Y) : Prop :=
  gms_mean_vanishes (fun z => mdist (f z) y) x.

End LebesgueValue.
