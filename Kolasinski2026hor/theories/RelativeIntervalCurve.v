(** MK2, Definition 3.14. Relative class-two curves on arbitrary
    nondegenerate intervals have the two actual derivatives of
    Definition 3.4 on their entire interval. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import TensorUP Hom ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormRegularity NormClassZeroTopology NormHigherCurveDerivativeUP
  TangentConeUP TangentConeBasic RelativeClassUP PartialFunctionUP PartialFunctionExtensionSealed.
From MK2 Require Import DerivativeOnSubsets CompactCurveDerivatives.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RelativeIntervalCurve.
Variable R : realType.
Local Notation X := R^o.
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation RX := (real_norm_metric_space hNX).

(** The nondegenerate parameter interval in Definition 3.14.
    Membership of both endpoints of any segment implies
    membership of the entire segment. The parameter interval
    may be open, half-open, closed or unbounded. *)
Definition mk2_nondegenerate_real_interval (I : set X) :=
  (exists a b : R, a < b /\ I a /\ I b) /\
  forall a b : R, I a -> I b -> (`[a,b] : set X) `<=` I.

(** Definition 3.4 applies throughout any such interval. A
    compact subinterval joining the parameter to an unequal
    point supplies the inward tangent direction. *)
Lemma mk2_real_interval_tangent_spans (I : set X) (t : X) :
  mk2_nondegenerate_real_interval I -> I t -> mk2_scalar_tangent_spans I t.
Proof.
move=> [[a [b [hab [ha hb]]]] hSeg] ht T hT.
have [y [hy hne]] : exists y : X, I y /\ y != t.
  case: (eqVneq a t)=> [he|hne]; last by exists a.
  exists b; split; first exact hb.
  by rewrite -he eq_sym (lt_eqF hab).
case: (ltP y t)=> hyt.
- have hK : (`[y,t] : set X) t by change (y <= t <= t); rewrite (ltW hyt) lexx.
  apply: (@mk2_compact_interval_tangent_spans R y t t hyt hK T _).
  move=> x hx; apply: hT.
  exact: (@norm_tangent_mono R X NX `[y,t] I t (hSeg y t hy ht) x hx).
- have hty : t < y by rewrite lt_neqAle eq_sym hne hyt.
  have hK : (`[t,y] : set X) t by change (t <= t <= y); rewrite lexx ltW.
  apply: (@mk2_compact_interval_tangent_spans R t y t hty hK T _).
  move=> x hx; apply: hT.
  exact: (@norm_tangent_mono R X NX `[t,y] I t (hSeg t y ht hy) x hx).
Qed.

Variables (Y : lmodType R) (NY : Y -> R).
Hypothesis hNY : is_real_norm NY.
Local Notation derivative := (@mk2_derivative_on_subset R Y NY hNY).
Local Notation relative := (@norm_class_relative R X Y NX NY hNX hNY).

(** The actual derivative of Definition 3.4 with arbitrary
    values outside its domain. The next lemma identifies its
    value wherever a relative extension has a differential. *)
Definition mk2_real_interval_derivative (I : set X) (f : X -> Y) : X -> Y :=
  @PartialFunctionExtension.value X Y (derivative I f) 0.

Lemma mk2_real_interval_derivative_value (I U : set X) (f G : X -> Y) (t : X) (v : Y) :
  mk2_nondegenerate_real_interval I -> I t -> @open RX U ->
  (forall z, I z -> U z -> G z=f z) ->
  has_norm_differential NX NY U G t (scalar_coefficient_linear_map v) ->
  partial_function_graph (derivative I f) t v /\ mk2_real_interval_derivative I f t=v.
Proof.
move=> hI ht hU hAgree hD.
have hGraph : partial_function_graph (derivative I f) t v.
  apply/mk2_derivative_on_subsetP.
  split; first exact: (@subset_closure RX I t ht).
  split; first exact: mk2_real_interval_tangent_spans hI ht.
  exists U,G,(scalar_coefficient_linear_map v); split; first exact hU.
  split; first exact hD.
  split; first exact hAgree.
  by change (1*:v=v); rewrite scale1r.
split; first exact hGraph.
exact: (@PartialFunctionExtension.laws X Y (derivative I f) 0 t v hGraph).
Qed.

(** Local representatives of the actual first and second
    derivatives of the class-two curve in Definition 3.14. *)
Lemma mk2_real_interval_class_two_derivatives (I : set X) (f : X -> Y) :
  mk2_nondegenerate_real_interval I -> relative I I f 2%N ->
  forall t, I t -> exists (U : set X) (G V W : X -> Y),
    @open RX U /\ U t /\
    (forall z, I z -> U z -> G z=f z /\ mk2_real_interval_derivative I f z=V z /\
      mk2_real_interval_derivative I (mk2_real_interval_derivative I f) z=W z) /\
    forall z, U z -> has_norm_differential NX NY U G z (scalar_coefficient_linear_map (V z)) /\
      has_norm_differential NX NY U V z (scalar_coefficient_linear_map (W z)).
Proof.
move=> hI hf t ht.
have [U [G [htU [hG hEq]]]] := hf t ht.
have [V [hV hDiff]] := mk2_open_curve_class_derivative hG.
have [W [_ hSecond]] := mk2_open_curve_class_derivative hV.
have hU : @open RX U := @norm_class_zero_domain_open R X Y NX NY hNX U G
  (norm_class_continuous hG).
have hMatch z (hz : I z) (hzU : U z) : G z=f z := esym (hEq z hz hzU).2.
have hVMatch z (hz : I z) (hzU : U z) : mk2_real_interval_derivative I f z=V z :=
  (@mk2_real_interval_derivative_value I U f G z (V z) hI hz hU hMatch (hDiff z hzU)).2.
exists U,G,V,W; split=> //; split=> //; split.
- move=> z hz hzU; split; first exact: hMatch z hz hzU.
  split; first exact: hVMatch z hz hzU.
  exact: (@mk2_real_interval_derivative_value I U (mk2_real_interval_derivative I f) V z (W z)
    hI hz hU (fun x hx hxU => esym (hVMatch x hx hxU)) (hSecond z hzU)).2.
- by move=> z hz; split; [exact: hDiff|exact: hSecond].
Qed.
End RelativeIntervalCurve.
