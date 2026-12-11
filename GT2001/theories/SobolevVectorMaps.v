(** Gilbarg and Trudinger (2001), §7.5, p. 153, applied to the
    coordinates of a map into R^m.

    A map u from R^n to R^m is weakly differentiable when each
    coordinate function [fun x => u x j] is; the weak partial
    derivatives are collected into the linear maps [Du x], whose value
    at the i-th basis vector has j-th coordinate D_i u_j(x). This is the
    convention of Hajłasz (2000), section 3, p. 235 (“coordinate
    functions belong to W^{1,p}”), of Giaquinta, Modica and Souček
    (1998), vol. II, Chap. 2, and of Kolasiński (2026), 2.4. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerMetric InnerNorm RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP SymmetricMultiIndices
  FiniteCoordinates Distributions MeasureRestriction TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevSpaces
  SobolevTraceGradientApproximation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevVectorMaps.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation ex := (@coordinate_basis R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set T)).

(** Source for [vector_coordinate_function]: the coordinate functions of
    a map into R^m, Hajłasz (2000), section 3, p. 235. *)
Definition vector_coordinate_function (u : X -> Y) (j : 'I_m) : X -> R :=
  fun x => u x j.

(** Source for [vector_weak_partial]: the weak partial derivative
    D_i u_j of (7.16), p. 149, read off the linear map [Du x]. *)
Definition vector_weak_partial (Du : X -> Hom X Y) (i : 'I_n) (j : 'I_m) :
    X -> R :=
  fun x => Du x (ex i) j.

(** Source for [has_vector_weak_differential]: each coordinate function
    of u is weakly differentiable in the sense of (7.16), p. 149, and its
    weak partial derivatives are the entries of [Du]; this is the space
    W^1 of p. 150 applied to the coordinates. *)
Definition has_vector_weak_differential (u : X -> Y) (Du : X -> Hom X Y) :=
  forall (i : 'I_n) (j : 'I_m),
    has_weak_derivative hU (gt_one_coordinate_multiindex i)
      (vector_coordinate_function u j) (vector_weak_partial Du i j).

(** Source for [is_vector_sobolev_map]: membership of every coordinate
    function in W^{1,p}(U), §7.5, p. 153, with the weak differential
    [Du] kept as a witness. *)
Definition is_vector_sobolev_map (p : R) (u : X -> Y) (Du : X -> Hom X Y) :=
  has_vector_weak_differential u Du /\
  forall j : 'I_m,
    total_scalar_lp mu p%:E (vector_coordinate_function u j) /\
    forall i : 'I_n, total_scalar_lp mu p%:E (vector_weak_partial Du i j).

(** Source for [is_vector_zero_trace_sobolev_map]: membership of every
    coordinate function in W^{1,p}_0(U), the closure of the smooth
    compactly supported tests in §7.5, p. 154, applied to the
    coordinates of a map into R^m. *)
Definition is_vector_zero_trace_sobolev_map (p : R) (u : X -> Y)
    (Du : X -> Hom X Y) :=
  is_vector_sobolev_map p u Du /\
  forall j : 'I_m,
    in_zero_trace_sobolev_space hU 1 p (vector_coordinate_function u j).

End SobolevVectorMaps.
