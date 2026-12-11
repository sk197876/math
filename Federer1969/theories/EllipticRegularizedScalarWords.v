(** Federer (1969), 5.2.6, p. 541. Regularizing all
    coordinate derivatives of the compactly localized
    distribution gives one compatible family of smooth
    scalar maps. The first-derivative action is the
    calculation already made in 4.1.1–4.1.2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP NormOpenDomainLaws NormClassOneUP NormRegularity RealMetricBackground
  Distributions SmoothTestSpaces SmoothTestEvaluation MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP RealSubsetIntegralGraph
  EllipticScalarGradient EllipticScalarDensityLimit EllipticScalarDistributionUnique EllipticGlobalSmoothing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticRegularizedScalarWords.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS setT hFull).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS setT hFull).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS setT hFull).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS setT hFull).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS setT hFull).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS setT hFull).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS setT hFull).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS setT hFull).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS setT hFull).
Local Notation e := (@coordinate_basis R m).
Local Notation deriv v := (@distribution_directional_derivative R X R^o NX NS GX GS
  setT hFull E ev hE D hD v).

(** Source for [elliptic_distribution_word]: the coordinate
    partial derivatives of the distribution used in the last
    paragraph of Federer 5.2.6, p. 541. Each derivative is the
    original continuous operator of 4.1.1, p. 346. *)
Fixpoint elliptic_distribution_word (A : DD) (w : seq 'I_m) : DD :=
  if w is i::u then deriv (e i) (elliptic_distribution_word A u) else A.

(** Source for [elliptic_scalar_directional_field_continuity]:
    a continuous derivative field from 3.1.1, p. 210,
    evaluates continuously at every fixed direction. This
    supplies the continuity needed to identify the two
    representations in Federer 5.2.6, p. 541. *)
Lemma elliptic_scalar_directional_field_continuity (G : X -> Hom X R^o) (v : X) :
  norm_field_continuous NX NS setT G ->
  norm_class_zero NX NS setT (fun x => G x v).
Proof.
move=> hG x _; split; first exact: norm_full_domain_interior.
move=> a ha.
pose C := NX v+1.
have hN := inner_norm_nonnegative hX v.
have hC : 0 < C by rewrite /C; lra.
have hA : 0 < a/C by rewrite divr_gt0.
have [r [hr hR]] := hG x Logic.I (a/C) hA.
exists r; split=> // z _ hz.
have h := hR z Logic.I hz v.
rewrite -[(-G x)%R]scaleN1r hom_addE hom_scaleE scaleN1r in h.
apply: le_lt_trans h _.
have hS : NX v < C by rewrite /C ltrDl.
have hLoc : (a/C)*NX v < (a/C)*C by rewrite ltr_pM2l.
by rewrite (divfK (lt0r_neq0 hC)) in hLoc.
Qed.

(** Source for [elliptic_regularized_scalar_words_exist]:
    the compatible regularized derivatives of Federer
    5.2.6, p. 541. Their common scale and the action of
    each original derivative identify the fields
    pointwise, by the uniqueness argument of 5.2.2. *)
Theorem elliptic_regularized_scalar_words_exist (A : DD) (eps : R) :
  0 < eps ->
  exists (g : seq 'I_m -> X -> R^o) (G : seq 'I_m -> X -> Hom X R^o),
    (forall w, norm_class_all_orders GX GS setT (g w)) /\
    (forall w, is_norm_class_one_field NX NS setT (g w) (G w)) /\
    (forall w (p : DT), is_measure_integral mu
      (real_total_integrand (fun x => g w x*tv p x))
      (dv (elliptic_distribution_word A w) (@elliptic_scalar_test_smoothing R m eps p))%:E) /\
    (forall w v (p : DT), is_measure_integral mu
      (real_total_integrand (fun x => G w x v*tv p x))
      (dv (deriv v (elliptic_distribution_word A w)) (@elliptic_scalar_test_smoothing R m eps p))%:E) /\
    forall w x i, G w x (e i) = g (i::w) x.
Proof.
move=> he.
pose P := ((X -> R^o)*(X -> Hom X R^o))%type.
pose A' := elliptic_distribution_word A.
have hChoose w : exists S : P,
    norm_class_all_orders GX GS setT S.1 /\ is_norm_class_one_field NX NS setT S.1 S.2 /\
    (forall p : DT, is_measure_integral mu
      (real_total_integrand (fun x => S.1 x*tv p x))
      (dv (A' w) (@elliptic_scalar_test_smoothing R m eps p))%:E) /\
    forall v (p : DT), is_measure_integral mu
      (real_total_integrand (fun x => S.2 x v*tv p x))
      (dv (deriv v (A' w)) (@elliptic_scalar_test_smoothing R m eps p))%:E.
  have [g [G h]] := @elliptic_smoothed_scalar_density R m (A' w) eps he.
  by exists (g,G).
have [S hS] := choice hChoose.
pose g w := (S w).1.
pose G w := (S w).2.
exists g,G; split; first exact: (fun w => (hS w).1).
split; first exact: (fun w => (hS w).2.1).
split; first exact: (fun w => (hS w).2.2.1).
split; first exact: (fun w => (hS w).2.2.2).
move=> w x i.
have hEval := @elliptic_scalar_directional_field_continuity (G w) (e i)
  (norm_class_one_continuity (hS w).2.1).
have hC1 := @elliptic_scalar_class_zero_continuous R m setT (fun x => G w x (e i)) hEval.
have hC2 := @elliptic_scalar_class_zero_continuous R m setT (g (i::w))
  (norm_class_continuous ((hS (i::w)).1 0%N)).
apply: (@elliptic_continuous_scalar_test_values_unique R m setT hFull
  (fun x => G w x (e i)) (g (i::w)) hC1 hC2 _ x Logic.I).
move=> p.
pose a := dv (A' (i::w)) (@elliptic_scalar_test_smoothing R m eps p).
exists a.
have hAgree (v : X -> R) := (@real_subset_integral_total R X mu setT v v a%:E
  (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).2.
split; apply: hAgree.
- exact: ((hS w).2.2.2 (e i) p).
- exact: ((hS (i::w)).2.2.1 p).
Qed.
End EllipticRegularizedScalarWords.
