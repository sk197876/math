(** Kolasiński, Lemma 10.5, equation (jc:vbounds).
    Uniformly bound the gradients of the two comparison solutions,
    and their affine combination at each parameter in [0,1]. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts FiniteCoordinates
  InnerNorm HilbertFormCompactness RealNormUP NormRegularity NormDifferentialUP Hom
  NormRegularityFiniteSum NormRegularityOperations NormRegularityLinearMaps EuclideanRankOneInner EllipticRankOneBounds SphereIntegralParametric EllipticSymbolOperator EllipticIntegrationByParts
  RegularityLinearCalculus RegularityJetPartials RegularityOmegaClasses RegularityJetRecursion
  CurrentMapDifferential RegularityStatement HoOrderBound HoOrderLift.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetGradientOrder.
Variables (R : realType) (m l : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation NX := (inner_norm IP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Variables (U K : set X) (s delta : R).
Hypotheses (s0 : 0 < s) (in_U : K `<=` U)
  (open_U : forall x, U x -> norm_domain_interior NX U x).

Lemma mk2_10_5_smooth_gradient (f : X -> Y) :
  norm_class_all_orders GX GY U f ->
  norm_class_all_orders GX (inner_norm_real_norm HP) U (@current_map_differential R m l U f).
Proof.
move=> smooth j.
pose e := @coordinate_basis R m.
pose f_i (i : 'I_m) x := @rank_one_left R m l (e i) (regularity_partial JP U f [::i] x).
have smooth_i i : norm_class GX (inner_norm_real_norm HP) U (f_i i) j.
  have partial := @regularity_partial_seq_class R m Y _ JP U f [::i] j (smooth j.+1).
  apply: (@norm_class_postcompose_linear R X Y H NX (inner_norm JP) (inner_norm HP)
    GX GY (inner_norm_real_norm HP) U _ (@rank_one_left R m l (e i)) j _ partial).
  exists 1; split; first exact: ler01.
  by move=> y; rewrite rank_one_leftE rank_one_norm coordinate_basis_inner_norm.
have sum := @norm_class_finite_sum R X H NX (inner_norm HP) GX (inner_norm_real_norm HP) U
  'I_m f_i j open_U smooth_i.
apply: norm_class_domain_agreement _ sum=> x Ux.
rewrite [RHS]hom_rank_one_sum; apply: eq_bigr=> i _.
by rewrite /f_i rank_one_leftE (regularity_partial_first_euclidean i (leqnn 1) (smooth 1%N) Ux).
Qed.

Theorem mk2_10_5_gradient_order_from_partials (f : X -> Y) (j : nat) (B : R) :
  norm_class GX GY U f j.+2 ->
  (forall w : seq 'I_m, (1 <= size w <= j.+2)%N ->
    ho_size_bound JP K s delta (regularity_partial JP U f w) (B/s^+(size w).-1)) ->
  ho_order_bound HP U K s delta j.+1 (@current_map_differential R m l U f) (m%:R * B).
Proof.
move=> smooth bounds.
apply: (@ho_order_bound_differential R m l U K s delta s0 in_U open_U f j.+1 B).
- exact: norm_class_lower (isT : (1 <= j.+2)%N) smooth.
move=> i.
exact (@ho_lift_partial_component R m l U K s delta in_U f j B smooth bounds i).
Qed.

Theorem mk2_10_5_gradient_segment_order (F G : X -> H) (j : nat) (B theta : R) :
  0 <= theta <= 1 ->
  ho_order_bound HP U K s delta j F B ->
  ho_order_bound HP U K s delta j G B ->
  ho_order_bound HP U K s delta j (fun x => G x+theta*:(F x-G x)) B.
Proof.
move=> /andP[theta0 theta1] hF hG.
have fac0 : 0 <= 1-theta by rewrite subr_ge0.
have seg : (fun x => G x+theta*:(F x-G x))=(fun x => theta*:F x+(1-theta)*:G x).
  by apply: funext=> x; rewrite scalerBr scalerBl scale1r addrCA.
have h := ho_order_bound_add s0 in_U open_U
  (ho_order_bound_scale theta s0 in_U hF) (ho_order_bound_scale (1-theta) s0 in_U hG).
rewrite (ger0_norm theta0) (ger0_norm fac0) in h.
have const : theta*B+(1-theta)*B = B by ring.
by rewrite seg; move: h; rewrite const.
Qed.

End DecayJetGradientOrder.
