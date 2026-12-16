(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    Each scalar slot of the Hessian is jointly smooth in the
    base point and the parameter of the gradient segment. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm HilbertFormCompactness RealNormUP ProductInner ProductInnerNormBounds ScalarInnerProduct
  NormDifferentialUP NormRegularity NormRegularityOperations NormRegularityBilinear
  NormRegularityLinearMaps NormClassHigherDerivative ContinuousMultilinearSealed ContinuousMultilinearNorm
  ContinuousMultilinearEvaluationBound SymmetricForms EllipticSystemForms.
From MK2 Require Import DecayMeanComparisonStationaryFamily.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetJointHessian.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation P := [the lmodType R of (X * R^o)%type].
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation SP := (scalar_inner_productP R).
Local Notation PP := (product_inner_productP IP SP).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation NX := (inner_norm IP).
Local Notation NP := (inner_norm PP).
Local Notation NH := (inner_norm HP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GP := (inner_norm_real_norm PP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Z j := (@ContinuousMultilinear.space R j H R^o NH NS GH GS).
Local Notation ZN j := (@ContinuousMultilinear.norm R j H R^o NH NS GH GS).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j H R^o NH NS GH GS).
Local Notation laws j := (@ContinuousMultilinear.laws R j H R^o NH NS GH GS).
Variables (U : set X) (F G : X -> H) (dG : H -> Hom H R^o) (Hess : H -> A).
Local Notation fstP := (@product_first_projection_hom R X R^o).
Local Notation sndP := (@product_second_projection_hom R X R^o).
Local Notation V := [set p : P | U (fstP p)].
Local Notation seg := (fun p : P => G (fstP p)+sndP p*:(F (fstP p)-G (fstP p))).

Theorem mk2_10_5_joint_smooth_hessian_slot (u v : H) :
  norm_class_all_orders GX GH U F -> norm_class_all_orders GX GH U G ->
  @mk2_9_23_comparison_integrand_differentials R k l dG Hess ->
  norm_class_all_orders GP GS V (fun p : P => elliptic_form_value (Hess (seg p)) u v).
Proof.
move=> smooth_F smooth_G [I [DI [smooth_I [actual_I [_ hessian_I]]]]] j.
have fst_bound : norm_bounded_linear NP NX fstP.
  exists 1; split; first exact: ler01.
  by move=> p; rewrite mul1r; exact: product_inner_first_norm_bound.
have snd_bound : norm_bounded_linear NP NS sndP.
  exists 1; split; first exact: ler01.
  move=> p; rewrite mul1r -(@scalar_inner_normE R (sndP p)).
  exact: product_inner_second_norm_bound.
have F_on_product := @norm_class_precompose_linear R P X H NP NX NH GP GX GH U F fstP j fst_bound (smooth_F j).
have G_on_product := @norm_class_precompose_linear R P X H NP NX NH GP GX GH U G fstP j fst_bound (smooth_G j).
have open_V p : V p -> norm_domain_interior NP V p.
  by move=> in_V; exact: ((norm_class_continuous F_on_product) p in_V).1.
have parameter := @norm_class_linear R P R^o NP NS GP GS V sndP j open_V snd_bound.
have segment_smooth : norm_class GP GH V seg j.
  exact: (norm_class_add G_on_product (norm_class_scalar_product parameter
    (norm_class_subtract F_on_product G_on_product))).
pose q := [ffun i : 'I_2 => tnth [tuple u; v] i].
pose D2 z := DI 2%N z.
pose Z2 := Z 2%N.
pose N2 := ZN 2%N.
pose H2 := continuous_multilinear_norm_is_norm GS (laws 2%N).
have high : norm_class GH H2 setT D2 j.
  exact: (@norm_class_higher_derivative_field R 2%N j H R^o NH NS GH GS
    (fun p => Z p) (fun p => ev p) (fun p => ZN p) (fun p => laws p)
    (fun p => @ContinuousMultilinear.space R p H Z2 NH N2 GH H2)
    (fun p => @ContinuousMultilinear.evaluation R p H Z2 NH N2 GH H2)
    (fun p => @ContinuousMultilinear.norm R p H Z2 NH N2 GH H2)
    (fun p => @ContinuousMultilinear.laws R p H Z2 NH N2 GH H2)
    setT I D2 (smooth_I (2+j)%N) (fun z _ => actual_I 2%N z)).
have evaluated : norm_class GH GS setT (fun z => ev 2%N q (D2 z)) j.
  apply: (@norm_class_postcompose_linear R H Z2 R^o NH N2 NS GH H2 GS setT D2 (ev 2%N q) j _ high).
  exact: (@continuous_multilinear_evaluation_bounded R 2%N H R^o Z2 NH NS GH
    (ev 2%N) (ZN 2%N) (laws 2%N) q).
have slot : norm_class GH GS setT (fun z => elliptic_form_value (Hess z) u v) j.
  apply: norm_class_domain_agreement _ evaluated=> z _.
  exact: esym (hessian_I z [tuple u; v]).
exact (@norm_class_compose_on R P H R^o NP NH NS GP GH GS V setT seg
  (fun z => elliptic_form_value (Hess z) u v) j (fun _ _ => Logic.I) segment_smooth slot).
Qed.

End DecayJetJointHessian.
