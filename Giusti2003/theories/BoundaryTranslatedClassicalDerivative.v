(** Giusti (2003), section 3.3, pp. 88–89. The first weak
    partial of the translated smooth regularisation equals the
    translated classical partial wherever the latter formula holds. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  FiniteCoordinates RealNormUP NormMetric Hom NormDifferentialUP NormClassOneUP NormOpenDomainLaws NormClassOneNormalization
  NormClassOneRestriction NormClassOneLaws NormRegularity NormClassHigherUP NormHigherMultiPartialUP ContinuousMultilinearSealed
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevClassicalDerivative
  SobolevLocalIntegrability MollificationFirstPartial.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTranslatedClassicalDerivative.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation Z := (fun l => @ContinuousMultilinear.space R l X R^o NX NS GX GS).
Local Notation ev := (fun l => @ContinuousMultilinear.evaluation R l X R^o NX NS GX GS).
Local Notation ZN := (fun l => @ContinuousMultilinear.norm R l X R^o NX NS GX GS).
Local Notation C1 U f G := (is_norm_class_one_field NX NS U f G).
Local Notation D1 U f x G := (has_norm_differential NX NS U f x G).
Local Notation shifted z f := (fun x : X => f (z+x)).

Lemma giusti_3_6_translate_class_one (g : X -> R^o) (G : X -> Hom X R^o) z :
  C1 setT g G -> C1 setT (shifted z g) (shifted z G).
Proof.
move=> hg.
have hf : forall x, setT x -> D1 setT (shifted z g) x (G (z+x)).
  move=> x _.
  have h := @norm_differential_translate R X R^o NX NS setT g z x 0 (G (z+x))
    (@norm_class_one_differential R X R^o NX NS setT g G hg (z+x) Logic.I).
  have e0 : (fun y : X => g (z+y)-0) = shifted z g by apply: funext=> y; rewrite subr0.
  by rewrite e0 in h.
constructor.
- exact: (@norm_everywhere_differentiable_class_zero R X R^o NX NS GS setT _ _ hf).
- exact: hf.
move=> x _ eps he.
have [r [hr hR]] := (@norm_class_one_continuity R X R^o NX NS setT g G hg (z+x) Logic.I) eps he.
exists r; split=> // h _ hh v.
by rewrite addrA; exact: (hR h Logic.I hh v).
Qed.

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass)
  (hMass : (measure_restrict Leb (U : set T)) setT=mass%:E).
Local Notation L f := (total_scalar_lp (measure_restrict Leb (U : set T)) p%:E f).
Local Notation Loc := (@locally_integrable R m U).

Theorem giusti_3_6_translated_classical_partial (g q : X -> R^o) z (i : 'I_m) :
  norm_class_all_orders GX GS setT g ->
  L (shifted z g) -> L (shifted z q) ->
  (forall x, U x -> has_norm_multi_partial NX ev ZN setT g (gt_one_coordinate_multiindex i) (z+x) (q (z+x))) ->
  has_weak_derivative hU (gt_one_coordinate_multiindex i) (shifted z g) (shifted z q).
Proof.
move=> hg hgLp hqLp hPartial.
have [D hD] := (@norm_class_firstP R X R^o NX NS GX GS setT g).1 (hg 1%N).
have hG := @giusti_3_6_translate_class_one g D z hD.
have hLoc f : L f -> Loc f := @gt_7_22_lp_locally_integrable R m U p mass f hp hMass0 hMass.
apply: (@gt_7_22_classical_first_weak_derivative_on R m U hU _ _ i _
  (@norm_class_one_field_open_restriction R X R^o NX NS setT U _ _ (fun x _ => Logic.I) hU hG)
  (hLoc _ hgLp) (hLoc _ hqLp)).
move=> x hx.
symmetry.
exact: (@gt_7_3_first_partial_differential R m setT g i (z+x) (q (z+x)) (D (z+x))
  (@norm_class_one_differential R X R^o NX NS setT g D hD (z+x) Logic.I) (hPartial x hx)).
Qed.
End BoundaryTranslatedClassicalDerivative.
