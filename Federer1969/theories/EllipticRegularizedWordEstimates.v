(** Federer (1969), 5.2.6, p. 541. On each fixed
    inner ball the regularized coordinate derivatives
    meet both bounds of the scalar compactness theorem
    5.2.2. The common constants use the previous jet
    estimates on its closed ball. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanCoordinateMetric FieldCoordinateFunctional EuclideanClosedBallCompact
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP NormDifferentialLocal NormDifferentialFiniteCalculus
  NormRegularity NormRegularityOperations NormRegularityLinearMaps CurrentMapDifferential
  CoveringFamilyUP MetricClosedBalls MeasureUP MeasureBasic MeasureRestriction PartialFunctionBasic
  BorelRegularMeasureUP RadonMeasureUP MeasurableFunctionUP
  HolderConstant EllipticL2 EllipticScalarGradient EllipticScalarFamilyModulus
  EllipticEquicontinuity EllipticHolderModulus EllipticModulusMeasurability
  EllipticScalarWordModuli EllipticBoundedFieldL2.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticRegularizedWordEstimates.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@elliptic_scalar_gradient_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation e := (@coordinate_basis R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables (V : set X) (b : T) (r : R).
Local Notation W := (metric_open_ball b r).
Local Notation K := (metric_closed_ball b r).
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation nu := (measure_restrict mu W).
Variables (f : nat -> seq 'I_m -> X -> Y) (B : nat -> R).
Local Notation D g := (@current_map_differential R m k V g).
Variable j : 'I_k.
Local Notation g n s := (fun x : X => f n s x j).
Local Notation grad A n s := (fun x : T => (elliptic_scalar_gradient A (g n s) x : HT)).

(** Source for [elliptic_regularized_scalar_word_bounds]:
    the hypotheses of 5.2.2 verified on the smaller
    ball in Federer 5.2.6, p. 541. The derivative
    compatibility uses the original sealed differential. *)
Theorem elliptic_regularized_scalar_word_bounds :
  K `<=` [set x : T | V x] ->
  (forall q, 0 <= B q) ->
  (forall n s, norm_class_all_orders GX GY V (f n s)) ->
  (forall n s x, V x -> forall i, D (f n s) x (e i)=f n (i::s) x) ->
  (forall n s x, (0<size s)%N -> K x -> NY (f n s x) <= B (size s)) ->
  (forall n s, norm_class GX GS W (g n s) 1%N) /\
  (forall n s x, W x -> forall i, grad W n s x (e i)=g n (i::s) x) /\
  (forall s, exists beta, forall n, @is_holder_bound R T HT W (grad W n s) 1 beta) /\
  forall s, exists gamma, forall n,
    (elliptic_l2_norm nu (partial_function_total (grad W n s)) <= gamma%:E)%E.
Proof.
move=> hKV hB hF hNext hBound.
have hWV x (hx : W x) : V x := hKV x (ltW hx).
pose P := @field_coordinate_functional R k j.
have hP : norm_bounded_linear NY NS P.
  exists 1; split; first exact: ler01.
  move=> y; change (`|y j| <= 1*NY y).
  by rewrite mul1r; exact: euclidean_coordinate_norm_bound.
have hClass n s q : norm_class GX GS V (g n s) q :=
  @norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS V (f n s) P q hP (hF n s q).
have hClassW n s : norm_class GX GS W (g n s) 1%N :=
  @norm_class_open_restriction R X R^o NX NS GX GS V W (g n s) 1%N hWV hW (hClass n s 1%N).
have hDV n s x (hx : V x) : has_norm_differential NX NS V (g n s) x (hom_comp P (D (f n s) x)).
  exact (@norm_differential_postcompose R X Y R^o NX NY NS GX V (f n s) x
    (D (f n s) x) P (@current_map_differential_actual R m k V (f n s) (hF n s) x hx) hP).
have hG n s x (hx : V x) i : grad V n s x (e i)=g n (i::s) x.
  change (elliptic_scalar_gradient V (g n s) x (e i)=g n (i::s) x).
  by rewrite (elliptic_scalar_gradient_correct (hDV n s x hx)) hom_compE (hNext n s x hx i).
have hEqual n s x (hx : W x) : grad W n s x=grad V n s x.
  have h := @norm_differential_restrict R X R^o NX NS V W (g n s) x
    (hom_comp P (D (f n s) x)) hWV (@hW x hx) (hDV n s x (hWV x hx)).
  change (elliptic_scalar_gradient W (g n s) x=elliptic_scalar_gradient V (g n s) x).
  by rewrite (elliptic_scalar_gradient_correct h) (elliptic_scalar_gradient_correct (hDV n s x (hWV x hx))).
have hCoord n s x (hx : K x) i : `|g n (i::s) x| <= B (size s).+1.
  apply: le_trans (@euclidean_coordinate_norm_bound R k j (f n (i::s) x)) _.
  exact: hBound n (i::s) x (ltn0Sn _) hx.
pose factor := Num.sqrt (m%:R : R).
pose beta (s : seq 'I_m) := factor*(factor*B (size s).+2).
have hMod n s :
    (forall x, K x -> NH (grad V n s x) <= factor*B (size s).+1) /\
    @is_holder_bound R T HT K (grad V n s) 1 (beta s).
  apply: (@elliptic_scalar_word_modulus R m V (g n s) (fun i => g n (i::s)) b r
    (B (size s).+1) (B (size s).+2) hKV (hB _) (hB _) (fun i => hClass n (i::s) 1%N)).
  - by move=> x hx i; exact: hG n s x (hKV x hx) i.
  - exact: hCoord.
  - move=> x hx i l.
    rewrite (hG n (i::s) x (hKV x hx) l).
    exact: hCoord n (i::s) x hx l.
have hHolder n s : @is_holder_bound R T HT W (grad W n s) 1 (beta s).
  split; first exact: (hMod n s).2.1.
  move=> x y hx hy.
  rewrite (hEqual n s x hx) (hEqual n s y hy).
  exact: ((hMod n s).2.2 x y (ltW hx) (ltW hy)).
split; first exact: hClassW.
split; first by move=> n s x hx i; rewrite hEqual //; exact: hG n s x (hWV x hx) i.
split; first by move=> s; exists (beta s)=> n; exact: hHolder n s.
have hRadon := euclidean_lebesgue_radon R m.
have hK := @euclidean_closed_metric_ball_compact R m b r.
have hWK : W `<=` K by move=> x hx; exact: ltW hx.
have hFin : (mu W < +oo)%E.
  have hFiniteK := @radon_compact_finite R T mu hRadon K hK.
  exact (le_lt_trans (measure_mono hm hWK) hFiniteK).
have hMass0 := measure_nonnegative hm W.
have hMassFin : mu W \is a fin_num by rewrite (ge0_fin_numE hMass0).
pose mass := fine (mu W).
have hMass : mu W = mass%:E := esym (fineK hMassFin).
have hM0 : 0 <= mass by move: hMass0; rewrite hMass lee_fin.
have hOpen := @metric_open_ball_open R T b r.
move=> s; exists (factor*B (size s).+1*Num.sqrt mass)=> n.
have hM := @elliptic_holder_common_modulus R T HT W (fun _ => grad W n s) 1 (beta s)
  ltr01 (fun _ => hHolder n s).
have hConstant x (_ : W x) : (fun _ : nat => grad W n s x) @ \oo --> grad W n s x.
  move=> A hA; exists 0%N => // i _; exact: nbhs_singleton hA.
have hCont := @elliptic_pointwise_limit_continuous R T HT W (fun _ => grad W n s)
  (grad W n s) hOpen hM hConstant.
have hFMeas := @elliptic_locally_continuous_measurable R T HT mu W (grad W n s)
  hm (euclidean_lebesgue_borel_regular R m) hOpen hCont.
apply: (@elliptic_pointwise_bound_finite_l2 R T (Hom X R^o) _ hH mu hm W
  (grad W n s) (factor*B (size s).+1) mass
  (mulr_ge0 (sqrtr_ge0 _) (hB _)) hM0 hMass hFMeas).
move=> x hx; rewrite (hEqual n s x hx); exact: (hMod n s).1 x (ltW hx).
Qed.
End EllipticRegularizedWordEstimates.
