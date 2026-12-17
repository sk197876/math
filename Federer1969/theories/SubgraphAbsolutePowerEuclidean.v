(** Federer (1969), 4.5.15, p. 510. Apply the class-one
    power substitution to the actual Euclidean scalar coordinate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom TensorUP RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormRegularity NormClassOneUP NormClassOneComposition NormClassOneLinearPostcompose
  NormHigherCurveDerivativeUP EuclideanOneCoordinate EuclideanOneNormDifferential
  EuclideanScalarCoordinateMaps ScalarEuclideanDifferentialTarget
  RealPower SignedRealPower SubgraphAbsolutePowerDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphAbsolutePowerEuclidean.
Variable R : realType.
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hN j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation Full j := (@setT (X j)).
Local Notation rN := (fun x : R^o => `|x|).
Local Notation hrN := (@scalar_absolute_value_norm R).
Local Notation e := (@euclidean_one_embed R).
Local Notation s := (@euclidean_one_project R).
Local Notation P := (@euclidean_scalar_coordinate_map R 1 ord0).
Local Notation E := (@scalar_euclidean_target_hom R R^o (hom_of_linear (@linear_id R R^o))).
Variable t : R.
Hypothesis ht : 1 < t.

(** Source for [subgraph_euclidean_absolute_power]: the substitution
    \(|f|^{\eta/\beta}\) of Federer 4.5.15, p. 510, on \(R^1\). *)
Definition subgraph_euclidean_absolute_power (z : X 1) : X 1 :=
  e (real_power `|s z| t).
Local Notation W := subgraph_euclidean_absolute_power.
Local Notation c z := (t * signed_real_power (t-1) (s z)).
Local Notation V := (fun x : R^o => (real_power `|x| t : R^o)).
Local Notation hV := (fun x : R^o => @scalar_coefficient_linear_map R R^o (t * signed_real_power (t-1) x)).

Local Lemma subgraph_line_embedding_bound : norm_bounded_linear rN (N 1) E.
Proof.
exists 1; split; first exact: ler01.
move=> x; change (is_true (N 1 (e x) <= 1 * `|x|)).
by rewrite euclidean_one_norm_coordinate /euclidean_one_embed ffunE mul1r.
Qed.

(** Source for [subgraph_euclidean_absolute_power_class]: the
    class-one derivative used in Federer 4.5.15, p. 510, by
    the chain rule of 3.1.1(2), p. 210. *)
Theorem subgraph_euclidean_absolute_power_class n (f : X n -> X 1) (D : X n -> Hom (X n) (X 1)) :
  is_norm_class_one_field (N n) (N 1) (Full n) f D ->
  is_norm_class_one_field (N n) (N 1) (Full n) (fun x => W (f x)) (fun x => c (f x) *: D x).
Proof.
move=> hDf.
pose g x := P (f x).
pose Dg x := hom_comp P (D x).
have hG := @norm_class_one_linear_postcompose R (X n) (X 1) R^o (N n) (N 1) rN
  (hN n) hrN (Full n) f D P hDf (@euclidean_scalar_coordinate_bounded R 1 ord0).
have hQ := @norm_class_one_composite_field R (X n) R^o R^o (N n) rN rN (hN n) hrN hrN
  (Full n) (@setT R^o) g V Dg hV hG (@subgraph_absolute_power_class_one R t ht).
pose J x := hom_comp E (hom_comp (hV (g x)) (Dg x)).
have hC := @norm_class_one_linear_postcompose R (X n) R^o (X 1) (N n) rN (N 1)
  (hN n) (hN 1) _ (fun x => V (g x)) _ E hQ subgraph_line_embedding_bound.
have eJ : J = (fun x => c (f x) *: D x).
  apply: funext=> x; apply: hom_ext=> v.
  apply: (can_inj (@euclidean_one_projectK R)).
  rewrite hom_scaleE.
  change (s (e (s (D x v) * c (f x))) = s (c (f x) *: D x v)).
  by rewrite euclidean_one_embedK /euclidean_one_project ffunE mulrC.
change (is_norm_class_one_field (N n) (N 1) (fun _ => True /\ True) (fun x => W (f x)) J) in hC.
have eA : (fun _ : X n => True /\ True) = Full n.
  by apply: funext=> x; apply: propext; split; [move=> _|split].
by rewrite eA eJ in hC.
Qed.
End SubgraphAbsolutePowerEuclidean.
