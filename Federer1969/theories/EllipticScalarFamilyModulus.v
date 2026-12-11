(** Federer (1969), 5.2.2, p. 533. The derivative fields
    control the local Lipschitz constants of the original
    class-one scalar maps. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric ScalarInnerProduct HilbertFormCompactness
  RealNormUP RealMetricBackground NormRegularity NormClassOneUP NormDifferentialUP
  MetricClosedBalls EllipticEquicontinuity EllipticFamilyLocalLipschitz EllipticScalarGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarFamilyModulus.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation HX := (@euclidean_inner_productP R m).
Local Notation HT := (@elliptic_scalar_gradient_productP R m).
Local Notation NX := (inner_norm HX).
Local Notation XT := (inner_metric_space HX).
Local Notation H := (Hom X R^o).
Local Notation Y := (real_line_metric R).
Variable U : set XT.
Variable f : nat -> XT -> Y.
Local Notation df := (fun i => elliptic_scalar_gradient U (f i)).

(** Source for [elliptic_scalar_family_actual_differential]:
    the derivative of each class-one approximating map in
    Federer 5.2.2, p. 533, is the actual sealed derivative. *)
Lemma elliptic_scalar_family_actual_differential :
  (forall i, norm_class (inner_norm_real_norm HX)
    (@scalar_absolute_value_norm R) U (f i) 1%N) ->
  forall i x, U x -> has_norm_differential NX (fun t : R^o => `|t|) U (f i) x (df i x).
Proof.
move=> hClass i x hx.
have [D hD] := (@norm_class_firstP R X R^o NX (fun t : R^o => `|t|)
  (inner_norm_real_norm HX) (@scalar_absolute_value_norm R) U (f i)).1 (hClass i).
have hActual := norm_class_one_differential hD hx.
by rewrite (elliptic_scalar_gradient_correct hActual).
Qed.

(** Source for [elliptic_scalar_family_lipschitz_modulus]:
    Federer 5.2.2, p. 533, the common Lipschitz bounds on
    neighbourhoods of points in U. The bound on the action
    of a derivative uses the Hilbert length in 1.7.9, p. 35. *)
Theorem elliptic_scalar_family_lipschitz_modulus :
  (forall i, norm_class (inner_norm_real_norm HX)
    (@scalar_absolute_value_norm R) U (f i) 1%N) ->
  (forall b, U b -> exists r M : R, 0 < r /\ 0 <= M /\
    metric_closed_ball b r `<=` U /\
    forall i x, metric_closed_ball b r x -> inner_norm HT (df i x) <= M) ->
  elliptic_uniform_modulus U f.
Proof.
move=> hClass hLocal.
pose HScalar := scalar_inner_productP R.
pose F i (x : XT) := (f i x : inner_metric_space HScalar).
have hNorm : inner_norm HScalar = (fun t : R^o => `|t|).
  apply: funext=> t; exact: scalar_inner_normE.
have hDiff i x : U x -> has_norm_differential NX
    (inner_norm HScalar) U (F i) x (df i x).
  rewrite hNorm; move=> hx.
  exact: (@elliptic_scalar_family_actual_differential hClass i x hx).
have hEval b : U b -> exists r M : R, 0 < r /\ 0 <= M /\
    metric_closed_ball b r `<=` U /\
    forall i x v, metric_closed_ball b r x ->
      inner_norm HScalar (df i x v) <= M * NX v.
  move=> hb; have [r [M [hr [hM [hU hF]]]]] := hLocal b hb.
  exists r,M; split=> //; split=> //; split=> // i x v hx.
  rewrite hNorm; apply: (le_trans (elliptic_scalar_gradient_apply_bound (df i x) v)).
  exact: (ler_wpM2r (inner_norm_nonnegative HX v) (hF i x hx)).
have hMod := @elliptic_family_lipschitz_modulus R X R^o _ _
  HX HScalar U F df hDiff hEval.
move=> b hb e he.
have [d [hd hD]] := hMod b hb e he.
exists d; split=> // i x hx hSmall.
rewrite real_line_metric_distanceE.
have h := hD i x hx hSmall.
rewrite inner_metric_distanceE hNorm in h.
exact: h.
Qed.
End ScalarFamilyModulus.
