(** Federer (1969), 5.2.3, pp. 536–537: the weak equation
    for a continuously differentiable map and square-integrable
    source fields. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness NormMetric NormRegularity CurrentMapDifferential
  SymmetricForms MeasureRestriction MeasureLpMembershipUP
  EuclideanLebesgueDimensions PartialFunctionUP PartialFunctionBasic EllipticL2 EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeakSystem.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation I := (@euclidean_inner_product R m).
Local Notation J := (@euclidean_inner_product R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation hI := (@euclidean_inner_productP R m).
Local Notation hJ := (@euclidean_inner_productP R k).
Local Notation hQ := (@euclidean_hom_inner_productP R m k).
Local Notation GX := (inner_norm_real_norm hI).
Local Notation GY := (inner_norm_real_norm hJ).
Local Notation GH := (inner_norm_real_norm hQ).
Local Notation T := (inner_metric_space hI).
Variable U : set X.
Local Notation mu :=
  (measure_restrict (@euclidean_lebesgue_measure R m) [set x : T | U x]).
Local Notation DF := (@current_map_differential R m k U).
Variable A : X -> S_m H R^o 2.

(** Source for [is_elliptic_weak_equation]: the weak
    identity B(Df,Dtheta)+lambda(f,theta)=(Omega,Dtheta)
    +(chi,theta) in Federer 5.2.3, p. 536. Both inhomogeneous
    terms retain their original almost-everywhere domains. *)
Definition is_elliptic_weak_equation (lambda : R)
    (Omega : partial_function T H) (chi : partial_function T Y)
    (f : X -> Y) :=
  forall theta, is_elliptic_system_test U theta ->
  exists (b a d c : R),
    is_elliptic_energy U A (DF f) (DF theta) b /\
    elliptic_l2_pairing mu J (partial_function_total f)
      (partial_function_total theta) a%:E /\
    elliptic_l2_pairing mu Q Omega (partial_function_total (DF theta)) d%:E /\
    elliptic_l2_pairing mu J chi (partial_function_total theta) c%:E /\
    b + lambda * a = d + c.

(** Source for [is_elliptic_weak_solution]: the class-one
    map f and L² data in the hypothesis of the energy
    estimate in Federer 5.2.3, p. 536. *)
Definition is_elliptic_weak_solution (lambda : R)
    (Omega : partial_function T H) (chi : partial_function T Y)
    (f : X -> Y) :=
  norm_class GX GY U f 1%N /\
  @is_measure_lp_function R T H (inner_norm hQ) GH mu 2%R Omega /\
  @is_measure_lp_function R T Y (inner_norm hJ) GY mu 2%R chi /\
  is_elliptic_weak_equation lambda Omega chi f.

(** Source for [is_elliptic_shifted_coercivity]: the
    assumption B(Dtheta,Dtheta)+lambda|theta|² >=
    mu|Dtheta|² in Federer 5.2.3, p. 536. *)
Definition is_elliptic_shifted_coercivity (lambda c : R) :=
  forall theta, is_elliptic_system_test U theta ->
  exists (b s t : R),
    is_elliptic_energy U A (DF theta) (DF theta) b /\
    elliptic_l2_pairing mu J (partial_function_total theta)
      (partial_function_total theta) s%:E /\
    is_elliptic_gradient_square U (DF theta) t /\
    c * t <= b + lambda * s.
End WeakSystem.
