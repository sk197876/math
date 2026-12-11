(** Federer (1969), 3.1.1, pp.210–211,
    supporting the orientation chart in 4.1.31:
    a class-one differential field is continuous
    on its original domain in the
    existing finite-dimensional operator norm topology. *)
From mathcomp Require Import all_boot all_order all_algebra functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormClassOneLaws NormOperatorNormUP ContinuousOperatorUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomOperator MetricSubsetBackground.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euclidean_class_one_differential_continuous]:
    the original epsilon continuity law is
    precisely continuity in the actual least
    operator norm, on the original relative domain.
    See Federer 3.1.1, pp. 210–211. *)
Theorem euclidean_class_one_differential_continuous (R : realType) m n
    (A : set (R_n R m)) (f : R_n R m->R_n R n)
    (D : R_n R m->Hom (R_n R m) (R_n R n))
    (hD : is_norm_class_one_field
      (inner_norm (@euclidean_inner_productP R m))
      (inner_norm (@euclidean_inner_productP R n)) A f D) :
  continuous (fun u : metric_subset
    (A : set (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))) =>
    (D (set_val u) : real_norm_metric_space (@euclidean_operator_norm_is_norm R m n))).
Proof.
pose S := R_n R m; pose X := R_n R n.
pose NS := inner_norm (@euclidean_inner_productP R m).
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNS := inner_norm_real_norm (@euclidean_inner_productP R m).
pose ON := @euclidean_operator_norm R m n.
pose hON := @euclidean_operator_norm_is_norm R m n.
have hO : forall x a,A x -> A a ->
    is_norm_operator_norm NS NX (D x-D a) (ON (D x-D a)).
  move=> x a _ _.
  have h := continuous_operator_norm_laws (@euclidean_hom_operator_space R m n) (D x-D a).
  change (is_norm_operator_norm NS NX (D x-D a) (ON (D x-D a))) in h.
  exact: h.
have hControl := (@norm_field_continuous_operator R S X NS NX hNS A D
  (fun x a=>ON (D x-D a)) hO).1 (norm_class_one_continuity hD).
move=> u W hW.
have [e he hBall] := (metricType_numDomainType.nbhs_mdistP (D (set_val u) : real_norm_metric_space hON) W).1 hW.
have [d [hd hSmall]] := hControl (set_val u) (set_valP u) e he.
apply: (metricType_numDomainType.nbhs_mdistP u _).2.
exists d; first exact: hd.
move=> v hv; apply: hBall.
change (is_true (ON (D (set_val u)-D (set_val v))<e)).
have heq : ON (D (set_val u)-D (set_val v)) = ON (D (set_val v)-D (set_val u)) :=
  real_seminorm_subtract hON.1 _ _.
rewrite heq.
have hMember : A (set_val u+(set_val v-set_val u)).
  by rewrite addrC subrK; exact: set_valP v.
have hDistance : NS (set_val v-set_val u)<d.
  change (is_true (NS (set_val u-set_val v)<d)) in hv.
  have hdEq : NS (set_val v-set_val u) = NS (set_val u-set_val v) :=
    real_seminorm_subtract hNS.1 _ _.
  by rewrite hdEq.
have h := hSmall (set_val v-set_val u) hMember hDistance.
have hPoint : set_val u + (set_val v-set_val u) = set_val v by rewrite addrC subrK.
by rewrite hPoint in h.
Qed.
