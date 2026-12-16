(** Kolasiński, Lemma 9.18, eq:fv:support and eq:fv:agree.
    Lift a base test to the ambient space using the normal cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP FiniteCoordinates EuclideanRectangularAdjoint
  NormRegularity NormRegularityBilinear NormRegularityLinearMaps NormBoundedLinearTopology
  NormDifferentialUP NormDifferentialLinear ProductInnerDifferential NormDifferentialScalarProduct
  NormOpenDomainLaws NormFiniteLinearBound ScalarCoefficientLinearAlgebra NormHigherCurveDerivativeUP.
From Allard Require Import AllardGrassmann AllardFirstVariation AllardFirstVariationFunctional.
From MK2 Require Import Section8LemmaSetting Section8GradientPointwise HeightCylinderGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetVerticalTest.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (s : R) (theta : E k -> E l) (Dtheta : E k -> Hom (E k) (E l)).
Variables (omega : E l -> R^o) (Domega : E l -> Hom (E l) R^o).
Local Notation V z := (i (theta (p z))).
Local Notation DV z := (hom_comp i (hom_comp (Dtheta (p z)) p)).
Local Notation Z := (fun z : E n => omega (q z) *: V z).
Local Notation DZ := (fun z : E n => scalar_vector_product_linear_term (omega (q z)) (V z)
  (hom_comp (Domega (q z)) q) (DV z)).

Theorem mk2_9_18_normal_cutoff_test :
  mk2_8_2_projections T p q ->
  norm_class_all_orders (hN k) (hN l) setT theta ->
  (forall x, has_norm_differential (N k) (N l) setT theta x (Dtheta x)) ->
  (forall x, 64*s <= N k x -> theta x = 0 /\ Dtheta x = 0) ->
  norm_class_all_orders (hN l) hAbs setT omega ->
  (forall y, has_norm_differential (N l) abs setT omega y (Domega y)) ->
  (forall y, 256*s <= N l y -> omega y = 0 /\ Domega y = 0) ->
  (forall y, N l y < 128*s -> omega y = 1 /\ Domega y = 0) ->
  [ /\ is_first_variation_test_field setT Z DZ,
    (forall z, 64*s <= N k (p z) \/ 256*s <= N l (q z) -> Z z = 0 /\ DZ z = 0) &
    forall z, N l (q z) < 128*s -> Z z = V z /\ DZ z = DV z ].
Proof.
move=> frame smooth_theta diff_theta small_theta smooth_omega diff_omega small_omega plateau_omega.
have bounded_p := @norm_finite_linear_bounded R (E n) (E k) (N n) (N k) (hN n) (hN k)
  n _ (@coordinate_basisP R n) p.
have bounded_q := @norm_finite_linear_bounded R (E n) (E l) (N n) (N l) (hN n) (hN l)
  n _ (@coordinate_basisP R n) q.
have bounded_i := @norm_finite_linear_bounded R (E l) (E n) (N l) (N n) (hN l) (hN n)
  l _ (@coordinate_basisP R l) i.
have smooth_v a : norm_class (hN n) (hN n) setT (fun z => V z) a.
  apply: (@norm_class_postcompose_linear R (E n) (E l) (E n) (N n) (N l) (N n)
    (hN n) (hN l) (hN n) setT _ i a bounded_i).
  exact: (@norm_class_precompose_linear R (E n) (E k) (E l) (N n) (N k) (N l)
    (hN n) (hN k) (hN l) setT theta p a bounded_p (smooth_theta a)).
have smooth_chi a : norm_class (hN n) hAbs setT (fun z => omega (q z)) a.
  exact: (@norm_class_precompose_linear R (E n) (E l) R^o (N n) (N l) abs
    (hN n) (hN l) hAbs setT omega q a bounded_q (smooth_omega a)).
have diff_v z : has_norm_differential (N n) (N n) setT (fun z => V z) z (DV z).
  have dp := @norm_differential_linear R (E n) (E k) (N n) (N k) (hN n) (hN k)
    setT z p (norm_full_domain_interior (N n) z) bounded_p.
  have dt := @norm_differential_compose_on R (E n) (E k) (E l) (N n) (N k) (N l)
    (hN n) (hN k) (hN l) setT setT p theta z p (Dtheta (p z)) (fun _ _ => I) dp (diff_theta (p z)).
  have di := @norm_differential_linear R (E l) (E n) (N l) (N n) (hN l) (hN n)
    setT (theta (p z)) i (norm_full_domain_interior (N l) _) bounded_i.
  exact: (@norm_differential_compose_on R (E n) (E l) (E n) (N n) (N l) (N n)
    (hN n) (hN l) (hN n) setT setT (fun x => theta (p x)) i z (hom_comp (Dtheta (p z)) p)
    i (fun _ _ => I) dt di).
have diff_chi z : has_norm_differential (N n) abs setT
    (fun z => omega (q z)) z (hom_comp (Domega (q z)) q).
  have dq := @norm_differential_linear R (E n) (E l) (N n) (N l) (hN n) (hN l)
    setT z q (norm_full_domain_interior (N n) z) bounded_q.
  exact: (@norm_differential_compose_on R (E n) (E l) R^o (N n) (N l) abs
    (hN n) (hN l) hAbs setT setT q omega z q (Domega (q z)) (fun _ _ => I) dq (diff_omega (q z))).
have off z : 64*s <= N k (p z) \/ 256*s <= N l (q z) -> Z z = 0 /\ DZ z = 0.
  case=> outside.
  - have [zero d_zero] := small_theta _ outside.
    split; first by rewrite zero (lin0 (hom_linear i)) scaler0.
    rewrite /scalar_vector_product_linear_term zero d_zero (lin0 (hom_linear i)).
    apply: hom_ext=> h; rewrite hom_addE hom_scaleE !hom_compE hom_zeroE.
    by rewrite (lin0 (hom_linear i)) scalar_coefficient_linear_zero hom_zeroE scaler0 addr0.
  have [zero d_zero] := small_omega _ outside.
  split; first by rewrite zero scale0r.
  rewrite /scalar_vector_product_linear_term zero d_zero scale0r addr0.
  apply: hom_ext=> h; rewrite !hom_compE !hom_zeroE.
  exact: lin0 (hom_linear (scalar_coefficient_linear_map (V z))).
split; [|exact: off|].
- pose C := @mk2_closed_cylinder R n k T (0:X n) (64*s) (256*s).
  apply: (@test_field_intro R n Z DZ C).
  - by move=> a; exact: (norm_class_scalar_product (smooth_chi a) (smooth_v a)).
  - move=> z; exact: (@norm_differential_scalar_product R (E n) (E n) (N n) (N n)
      (hN n) (hN n) setT (fun y => omega (q y)) (fun y => V y) z
      (hom_comp (Domega (q z)) q) (DV z) (diff_chi z) (diff_v z)).
  - exact: mk2_closed_cylinder_compact.
  move=> z outside; apply: (off z _).1.
  case: (lerP (64*s) (N k (p z)))=> [out_p|inside_p]; first by left.
  case: (lerP (256*s) (N l (q z)))=> [out_q|inside_q]; first by right.
  exfalso; apply: outside.
  have [on_p on_q] := mk2_8_2_projections_norms frame z.
  rewrite /C /mk2_closed_cylinder /mkset subr0 on_p (linB (hom_eval_linear z)) hom_of_linearE on_q.
  by split; apply: ltW.
move=> z inside; have [one d_zero] := plateau_omega _ inside.
split; first by rewrite one scale1r.
rewrite /scalar_vector_product_linear_term one d_zero scale1r.
apply: hom_ext=> h; rewrite hom_addE !hom_compE hom_zeroE.
by rewrite (lin0 (hom_linear (scalar_coefficient_linear_map (V z)))) add0r.
Qed.

End DecaySheetVerticalTest.
