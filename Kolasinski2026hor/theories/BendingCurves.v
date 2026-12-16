(** MK2, Lemma 3.9. The longitudinal and transverse estimates
    for a class-two unit-speed curve with acceleration norm at
    most one on the quarter-turn parameter interval. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP
  NormRegularity RelativeClassUP NormHigherCurveDerivativeUP
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionExtensionSealed
  CircularTrigonometrySealed.
From MK2 Require Import PositiveCosineZero DerivativeOnSubsets.
From MK2 Require Import CompactCurveExtension BendingCurveVelocity BendingCurveProjection
  BendingCurveIntegrals BendingCurveDimensionOne.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BendingCurves.
Variable R : realType.
Local Notation X := R^o.
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation pi := (@mk2_pi R).
Local Notation s := (@CircularTrigonometry.sine R).
Local Notation c := (@CircularTrigonometry.cosine R).

(** The cosine bound for every allowed ambient dimension.
    Dimension zero has no unit velocity. In dimension one the
    velocity is constant. Otherwise the intrinsic spherical cap
    bound applies to the actual derivative curve. *)
Lemma mk2_bending_longitudinal_velocity (n : nat) (U : set X) (v w : X -> R_n R n) (t : R) :
  0 <= t -> t <= pi/2 ->
  (forall z, 0 <= z <= t -> U z /\ inner_norm (@euclidean_inner_productP R n) (v z)= 1 /\
    inner_norm (@euclidean_inner_productP R n) (w z)<= 1) ->
  norm_class hNX (inner_norm_real_norm (@euclidean_inner_productP R n)) U v 1%N ->
  (forall z, U z -> has_norm_differential NX (inner_norm (@euclidean_inner_productP R n)) U v z
    (scalar_coefficient_linear_map (w z))) ->
  c t <= euclidean_inner_product (v t) (v 0).
Proof.
case: n v w=> [|[|n]] v w ht hQuarter hUnit hClass hD.
- have hz : 0 <= (0:R) <= t by rewrite lexx ht.
  have h := (hUnit 0 hz).2.1.
  have hZero : v 0=0 by apply/ffunP=> [[]].
  by move: h; rewrite hZero inner_norm0=> /eqP; rewrite eq_sym oner_eq0.
- have hConst := @mk2_bending_one_dimensional_velocity R U v t ht
    (fun z hz => conj (hUnit z hz).1 (hUnit z hz).2.1) hClass.
  have hz : 0 <= (0:R) <= t by rewrite lexx ht.
  have h := (hUnit 0 hz).2.1.
  rewrite hConst -(inner_norm_sqr (@euclidean_inner_productP R 1) (v 0)) h expr1n.
  have [_ [_ [hCos _]]] := @mk2_bending_quarter_turn R t ht hQuarter.
  exact hCos.
- have h2 : (2 <= n.+2)%N by [].
  have hz : 0 <= (0:R) <= t by rewrite lexx ht.
  have hzt : 0 <= t <= t by rewrite ht lexx.
  have [hPi _] := @mk2_bending_quarter_turn R t ht hQuarter.
  have hCap := (@mk2_spherical_intrinsic_cap R n.+2 (v 0) (v t) t
    h2 (hUnit 0 hz).2.1 (hUnit t hzt).2.1 ht hPi).1.
  apply: hCap.
  have /andP [hDist hSpeed] := @mk2_bending_velocity_distance R n.+2 v w U t ht hUnit hD.
  exact: le_trans hDist hSpeed.
Qed.

Variable n : nat.
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation B := (@euclidean_inner_product R n).
Local Notation deriv := (@mk2_derivative_on_subset R E N hN).

(** The value of the partial derivative of Definition 3.4 on a
    closed interval. The extension's value outside its exact
    domain is immaterial to either iteration of the derivative. *)
Definition mk2_interval_curve_derivative (a b : R) (f : X -> E) : X -> E :=
  @PartialFunctionExtension.value X E (deriv `[a,b] f) 0.

(** Source for [mk2_3_9_bending_curves]: all four inequalities in
    MK2 Lemma 3.9 for the actual derivatives of the original curve.
    No continuation of the speed or acceleration bounds beyond
    the quarter-turn part of the interval is needed. *)
Theorem mk2_3_9_bending_curves (a b : R) (f : X -> E) (u : E) :
  a < b -> (`[a,b] : set X) 0 ->
  @norm_class_relative R X E NX N hNX hN `[a,b] `[a,b] f 2%N ->
  let v := mk2_interval_curve_derivative a b f in
  let w := mk2_interval_curve_derivative a b v in
  f 0=0 -> v 0=u ->
  (forall z, (`[a,b] : set X) z -> 0 <= z -> z <= pi/2 -> N (v z)= 1 /\ N (w z)<= 1) ->
  forall t, (`[a,b] : set X) t -> 0 <= t -> t <= pi/2 ->
    c t <= B (v t) u /\ s t <= B (f t) u /\
    N (mk2_transverse_projection u (v t)) <= s t /\
    N (mk2_transverse_projection u (f t)) <= 1-c t.
Proof.
move=> hab h0 hRel v w hf0 hv0 hSize t ht hNonneg hQuarter.
have [U [F [V [W [hIU [hOpen [hFields [hD [hV hW]]]]]]]]] :=
  @mk2_compact_relative_class_two_fields R E N hN a b f hab hRel.
have hVEq z hz : v z=V z :=
  @PartialFunctionExtension.laws X E (deriv `[a,b] f) 0 z (V z) (hFields z hz).2.1.
have hWEq (z : X) (hz : (`[a,b] : set X) z) : w z=W z.
  have hOld := (hFields z hz).2.2.
  have hNew : partial_function_graph (deriv `[a,b] v) z (W z).
    move/mk2_derivative_on_subsetP: hOld=> [hCl [hSpan [O [G [L [hO [hDiff [hG hL]]]]]]]].
    apply/mk2_derivative_on_subsetP; split; first exact hCl.
    split; first exact hSpan.
    exists O,G,L; split; first exact hO.
    split; first exact hDiff.
    split; last exact hL.
    by move=> y hy hOy; rewrite (hG y hy hOy) (hVEq y hy).
  exact: (@PartialFunctionExtension.laws X E (deriv `[a,b] v) 0 z (W z) hNew).
have hF0 : F 0=0 by rewrite (hFields _ h0).1 hf0.
have hInitial : V 0=u by rewrite -(hVEq _ h0) hv0.
have hU : N u= 1.
  have hPi0 : 0 <= pi/2 := le_trans hNonneg hQuarter.
  by rewrite -hv0; exact: (hSize 0 h0 (lexx 0) hPi0).1.
have /andP [ha0 _] : a <= 0 <= b := h0.
have /andP [_ htb] : a <= t <= b := ht.
have hInside z : 0 <= z <= t -> (`[a,b] : set X) z.
  move=> /andP [hz0 hzt]; change (a <= z <= b).
  by rewrite (le_trans ha0 hz0) (le_trans hzt htb).
have hLengths z : 0 <= z <= t -> U z /\ N (V z)= 1 /\ N (W z)<= 1.
  move=> hz; have hzIn := hInside z hz.
  have /andP [hz0 hzt] := hz; split; first exact: hIU z hzIn.
  rewrite -(hVEq z hzIn) -(hWEq z hzIn).
  exact: hSize z hzIn hz0 (le_trans hzt hQuarter).
have hVelocity z : 0 <= z <= t -> c z <= B (V z) u /\ N (mk2_transverse_projection u (V z)) <= s z.
  move=> hz; have /andP [hz0 hzt] := hz.
  have hZQuarter := le_trans hzt hQuarter.
  have hSmall x : 0 <= x <= z -> U x /\ N (V x)= 1 /\ N (W x)<= 1.
    move=> /andP [hx0 hxz]; apply: hLengths; by rewrite hx0 (le_trans hxz hzt).
  have hCos := @mk2_bending_longitudinal_velocity n U V W z hz0 hZQuarter hSmall hV
    (fun x hx => (hD x hx).2).
  rewrite hInitial in hCos.
  split; first exact hCos.
  exact: (@mk2_bending_transverse_velocity R n u (V z) z hU (hLengths z hz).2.1 hz0 hZQuarter hCos).
have [hL hPBound] := @mk2_bending_projection_bounds R n u hU.
have [hSin hCos] := @mk2_bending_integrate_velocity R E N hN U F V
  (mk2_longitudinal_map u) (mk2_transverse_projection u) t hNonneg hF0 hL hPBound
  (fun z hz => conj (hLengths z hz).1 (hVelocity z hz))
  (fun z hz => (hD z hz).1) (norm_class_continuous hV).
have hT : 0 <= t <= t by rewrite hNonneg lexx.
have [hC hS] := hVelocity t hT.
change (is_true (s t <= B (F t) u)) in hSin.
rewrite (hVEq t ht) -(hFields t ht).1.
by split=> //; split=> //; split.
Qed.
End BendingCurves.
