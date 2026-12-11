(** Federer (1969), 5.2.6, p. 541. Once the coordinate
    sequences and their first derivatives have passed to
    the limit, the successor fields give all orders of
    regularity on the original open set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates LinearBasis
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP
  NormMetricScaleContinuity RealMetricBackground EllipticDistributionLimitUP
  NormClassOneUP NormRegularity NormRegularityFiniteSum NormRegularityLinearMaps
  ContinuousMultilinearOne ContinuousMultilinearNorm ContinuousMultilinearSealed
  NormHigherDifferentialUP NormHigherDifferentialFirst NormClassHigherFromDerivative CoordinateClassSuccessor
  EllipticScalarGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticCoordinateLimitClass.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X R^o NX NS GX GS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X R^o NX NS GX GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X R^o NX NS GX GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X R^o NX NS GX GS).
Local Notation H1 := (continuous_multilinear_norm_is_norm GS (hZ 1%N)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.

(** Source for [elliptic_scalar_class_successor]: the class
    law used in Federer 5.2.6, p. 541, after each first
    derivative has been identified. Reconstruct the
    actual derivative field from its coordinate values
    by 3.1.1 and apply 3.1.11. *)
Lemma elliptic_scalar_class_successor (f : X -> R^o) (p : 'I_m -> X -> R^o) k :
  norm_class GX GS U f 1%N ->
  (forall i, norm_class GX GS U (p i) k) ->
  (forall x, U x -> forall i, elliptic_scalar_gradient U f x (e i) = p i x) ->
  norm_class GX GS U f k.+1.
Proof.
move=> hf hp hCoord.
have [Df hDf] := (@norm_class_firstP R X R^o NX NS GX GS U f).1 hf.
have [L hL] := @coordinate_first_form_lifts_exist R m R^o NS GS.
pose G x := \sum_i L i (p i x).
pose op := @continuous_multilinear_one_operator R X R^o (Z 1%N)
  NX NS (ev 1%N) (ZN 1%N) (hZ 1%N).
have hBasis x j : op (G x) (e j) = p j x.
  change (ev 1%N [ffun _ : 'I_1 => e j] (G x) = p j x).
  rewrite /G linear_sum (bigD1 j) //=.
  rewrite (hL j).1 !ffunE eqxx scale1r.
  rewrite big1 ?addr0 // => i hi.
  by rewrite (hL i).1 !ffunE (negbTE hi) scale0r.
have hF x (hx : U x) := @norm_class_one_differential R X R^o NX NS U f Df hDf x hx.
have hOp x (hx : U x) : op (G x) = Df x.
  have hAgree i : op (G x) (e i) = Df x (e i).
    by rewrite hBasis -(elliptic_scalar_gradient_correct (hF x hx)) hCoord.
  apply: hom_ext=> y.
  have hh := basis_linear_ext (@coordinate_basisP R m)
    (hom_as_linear (op (G x))) (hom_as_linear (Df x)) (fun i => hAgree i) y.
  by rewrite !hom_as_linearE in hh.
have hHigher x (hx : U x) : has_norm_higher_differential NX ev ZN U f 1%N x (G x).
  apply: ((@norm_higher_differential_first R X R^o NX NS GX GS Z ev ZN hZ U f x (G x)).2).
  change (has_norm_differential NX NS U f x (op (G x))).
  rewrite (hOp x hx); exact: hF x hx.
have hG : norm_class GX H1 U G k.
  apply: (@norm_class_finite_sum R X (Z 1%N) NX (ZN 1%N) GX H1
    U [the finType of 'I_m] (fun i x => L i (p i x)) k hU)=> i.
  exact: (@norm_class_postcompose_linear R X R^o (Z 1%N) NX NS (ZN 1%N)
    GX GS H1 U (p i) (L i) k (hL i).2 (hp i)).
pose W j := @ContinuousMultilinear.space R j X (Z 1%N) NX (ZN 1%N) GX H1.
pose ew j := @ContinuousMultilinear.evaluation R j X (Z 1%N) NX (ZN 1%N) GX H1.
pose WN j := @ContinuousMultilinear.norm R j X (Z 1%N) NX (ZN 1%N) GX H1.
have hW j := @ContinuousMultilinear.laws R j X (Z 1%N) NX (ZN 1%N) GX H1.
exact: ((@norm_class_higher_first_field_iff R k X R^o NX NS GX GS
  Z ev ZN hZ W ew WN hW U f G (norm_class_continuous hf) hHigher).2 hG).
Qed.

(** Source for [elliptic_coordinate_limit_smooth]: the
    compatible component limits in Federer 5.2.6, p. 541,
    are smooth by induction on the remaining order of
    differentiation. The empty word gives the limit itself. *)
Theorem elliptic_coordinate_limit_smooth (g : seq 'I_m -> X -> R^o) :
  (forall s, norm_class GX GS U (g s) 1%N) ->
  (forall s x, U x -> forall i, elliptic_scalar_gradient U (g s) x (e i) = g (i::s) x) ->
  forall s, norm_class_all_orders GX GS U (g s).
Proof.
move=> hOne hValues s k; elim: k s=> [|k ih] s.
- exact: (@norm_class_lower R X R^o NX NS GX GS U (g s) 1%N 0%N (isT : (0<=1)%N) (hOne s)).
- apply: (@elliptic_scalar_class_successor (g s) (fun i => g (i::s)) k (hOne s)).
  + move=> i; exact: ih.
  + exact: hValues.
Qed.
End EllipticCoordinateLimitClass.

(** Source for [elliptic_compact_uniform_pointwise]: the
    convergence on compact sets used in Federer 5.2.6,
    p. 541, implies convergence at each point of the open
    domain, by using singleton compact sets. *)
Lemma elliptic_compact_uniform_pointwise (R : realType)
    (X : topologicalType) (Y : metricType R) (U : set X)
    (f : nat -> X -> Y) (g : X -> Y) :
  elliptic_compact_uniform_limit_on U f g ->
  forall x, U x -> (fun n => f n x) @ \oo --> g x.
Proof.
move=> h x hx V hV.
have [d hd hNear] := proj1 (metricType_numDomainType.nbhs_mdistP (g x) V) hV.
have hSingle : [set x] `<=` U by move=> y ->.
have [N _ hN] := h [set x] (@compact_set1 X x) hSingle d hd.
exists N=> // n hn.
exact: (hNear (f n x) (hN n hn x erefl)).
Qed.

(** Source for [elliptic_coordinate_regularized_limits_smooth]:
    Federer 5.2.6, p. 541, passes simultaneously from the
    scalar regularizations and their derivatives to all
    compatible higher coordinate fields. The family of
    compact-uniform limits is the conclusion of 5.2.2. *)
Theorem elliptic_coordinate_regularized_limits_smooth (R : realType) m
    (U : set (R_n R m))
    (f : nat -> seq 'I_m -> R_n R m -> R^o) (g : seq 'I_m -> R_n R m -> R^o) :
  let B := @euclidean_inner_productP R m in
  let BX := inner_metric_space B in
  let BH := inner_metric_space (@elliptic_scalar_gradient_productP R m) in
  let S := real_line_metric R in
  let GX := inner_norm_real_norm B in
  let GS := @scalar_absolute_value_norm R in
  (forall x, U x -> norm_domain_interior (inner_norm B) U x) ->
  (forall s, norm_class GX GS U (g s) 1%N) ->
  (forall s, @elliptic_compact_uniform_limit_on R BX S U (fun n => f n s) (g s)) ->
  (forall s, @elliptic_compact_uniform_limit_on R BX BH U
    (fun n => elliptic_scalar_gradient U (f n s)) (elliptic_scalar_gradient U (g s))) ->
  (forall n s x, U x -> forall j,
    elliptic_scalar_gradient U (f n s) x (@coordinate_basis R m j) = f n (j::s) x) ->
  forall s, norm_class_all_orders GX GS U (g s).
Proof.
move=> B BX BH S GX GS hU hOne hValues hGrad hNext.
apply: (@elliptic_coordinate_limit_smooth R m U hU g hOne)=> s x hx j.
pose v := @coordinate_basis R m j.
pose E (a : BH) := (a v : S).
have hE : continuous E.
  apply: (@metric_fixed_lipschitz_continuous R BH S E (inner_norm B v)
    (inner_norm_nonnegative B v))=> a b.
  rewrite real_line_metric_distanceE inner_metric_distanceE /E mulrC.
  have hEval : (a-b) v = a v-b v.
    by rewrite -[(-b)%R]scaleN1r hom_addE hom_scaleE scaleN1r.
  rewrite -hEval.
  exact: (@elliptic_scalar_gradient_apply_bound R m (a-b) v).
have hA := @elliptic_compact_uniform_pointwise R BX BH U _ _ (hGrad s) x hx.
have hB := @elliptic_compact_uniform_pointwise R BX S U _ _ (hValues (j::s)) x hx.
have hFilter : Filter (\oo : set_system nat) by typeclasses eauto.
have hEvaluated : (fun n => E (elliptic_scalar_gradient U (f n s) x)) @ \oo -->
    E (elliptic_scalar_gradient U (g s) x) :=
  @continuous_cvg nat BH S \oo hFilter _ E _ (hE (elliptic_scalar_gradient U (g s) x)) hA.
pose a n := (f n (j::s) x : S).
have hAgree : (fun n => E (elliptic_scalar_gradient U (f n s) x)) = a.
  by apply: funext=> n; rewrite /E /v hNext.
rewrite hAgree in hEvaluated.
have PF0 : ProperFilter (\oo : set_system nat) by typeclasses eauto.
have PF := @fmap_proper_filter nat S a \oo PF0.
exact: (@cvg_unique S (@metric_hausdorff R S) (a @ \oo) PF _ _ hEvaluated hB).
Qed.
