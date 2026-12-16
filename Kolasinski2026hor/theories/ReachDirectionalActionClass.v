(** MK2, Corollary 3.17. Continuity of the directional
    derivative field evaluated at the moving velocity
    follows by the finite Euclidean coordinate expansion. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormRegularity NormRegularityLinearMaps
  NormRegularityOperations NormRegularityFiniteSum NormRegularityBilinear NormDifferentialUP
  FieldCoordinateFunctional EuclideanCoordinateMetric EuclideanCoordinateTopology FiniteCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachDirectionalActionClass.
Variables (R : realType) (m : nat).
Variables X Y : lmodType R.
Variables (NX : X->R) (NY : Y->R).
Hypotheses (GX : is_real_norm NX) (GY : is_real_norm NY).
Local Notation V := (R_n R m).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation NV := (inner_norm hV).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation e := (@coordinate_basis R m).
Local Notation NS := (fun z : R^o=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).

Lemma mk2_coordinate_of_class_map (A : set X) (v : X -> V) k i :
  norm_class GX GV A v k -> norm_class GX GS A (fun x=>v x i) k.
Proof.
move=> hv.
have hB : norm_bounded_linear NV NS (@field_coordinate_functional R m i).
  exists 1; split; first exact: ler01.
  by move=> z; rewrite mul1r; exact: euclidean_coordinate_norm_bound.
exact: (@norm_class_postcompose_linear R X V R^o NX NV NS GX GV GS A v
  (@field_coordinate_functional R m i) k hB hv).
Qed.

Lemma mk2_directional_action_class (A : set X) (F : X -> Hom V Y) (v : X -> V) k :
  (forall i, norm_class GX GY A (fun x=>F x (e i)) k) ->
  norm_class GX GV A v k ->
  norm_class GX GY A (fun x=>F x (v x)) k.
Proof.
move=> hF hv.
have hEq x : (\sum_(i:'I_m) v x i*:F x (e i))=F x (v x).
  rewrite -(congr1 (F x) (euclidean_coordinate_expansion (v x))) (linear_sum (hom_as_linear (F x))) /=.
  by apply: eq_bigr=> i _; rewrite (linZ (hom_linear (F x))).
apply: (@norm_class_domain_agreement R X Y NX NY GX GY A
  (fun x=>\sum_(i:'I_m) v x i*:F x (e i)) (fun x=>F x (v x)) k (fun x _=>hEq x)).
apply: norm_class_finite_sum.
- by move=> x hx; exact: (norm_class_continuous hv hx).1.
- move=> i; exact: (norm_class_scalar_product (@mk2_coordinate_of_class_map A v k i hv) (hF i)).
Qed.
End ReachDirectionalActionClass.
