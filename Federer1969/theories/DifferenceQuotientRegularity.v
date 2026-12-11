(** Federer (1969), 5.2.15, pp. 556–557: the limit argument for the
    difference quotients. A sequence g_nu of weak solutions on U(b, R1)
    of systems whose coefficients and sources satisfy the hypotheses of
    5.2.3 and 5.2.14 uniformly in nu, and which converges uniformly on
    U(b, r) to w, has differentials with a common Hölder bound on
    U(b, r) by [regularity_ball_holder_step] and a common bound of
    |D g_nu|_{b,r} by the basic estimate of 5.2.3. Hence, by 5.2.2,
    p. 533, applied to the coordinates, w is of class 1 on U(b, r),
    D w satisfies the same Hölder bound, and D g_nu converges to D w
    uniformly on the compact subsets of U(b, r). *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import Hom InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  EuclideanBallVolume MeasureUP MeasureRestriction PartialFunctionUP
  PartialFunctionBasic CoveringFamilyUP MetricClosedBalls SymmetricForms
  SymmetricOperatorNorm CurrentMapDifferential RealPower HolderConstant
  EllipticInwardBalls EllipticTestGradient EllipticL2 EllipticSystemForms
  EllipticWeakSystems EllipticDistributionLimitUP FrozenSystemStatements
  BallL2Comparisons Federer5214Lemmas HolderConstantCalculus
  DifferenceQuotientBasics RegularityBasicEstimate RegularityEquationRestrict
  RegularityHolderStep RegularityVectorWeakLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DifferenceQuotientRegularity.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NR := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation U := (@metric_open_ball R T).
Local Notation B := (@metric_closed_ball R T).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).

(** The bound of |D g|_{b,r} given by the basic estimate of 5.2.3 in
    [regularity_ball_basic_estimate]. *)
Definition regularity_gradient_bound (c M r R1 kappa sigma0 : R) : R :=
  let V1 := Num.sqrt (euclidean_unit_ball_volume R m * R1 ^+ m) in
  (sigma0 * V1 + Num.sqrt (c / 2) * Num.sqrt (M + c / 2) * (kappa * V1) /
    (R1 - r)) / (c / 2).

(** Source for [regularity_difference_quotient_limit]: Federer 5.2.15,
    pp. 556–557, the passage to the limit nu -> oo, with 5.2.3,
    pp. 535–537, 5.2.14, p. 552, and 5.2.2, p. 533. *)
Lemma regularity_difference_quotient_limit (c M delta eps Gamma : R)
    (A : nat -> X -> S_m H R^o 2) (S : nat -> X -> H)
    (g : nat -> X -> Y) (w : X -> Y) (b : T)
    (r R0 R1 h kappa sigma0 sigma1 : R) :
  @federer_5_2_14_conclusion R m k c M delta eps Gamma ->
  0 < r -> r < R0 -> R0 < R1 -> 0 < c -> c <= M -> 0 < delta ->
  delta <= 1 -> 0 <= kappa -> 0 <= sigma0 ->
  (forall i, norm_class GX GY (U b R1) (g i) 1%N) ->
  (forall i, (holder_constant (U b R1) (D (U b R1) (g i) : T -> TH) delta
    < +oo)%E) ->
  (forall i x, U b R1 x -> NY (g i x) <= kappa) ->
  (forall i, norm_class_zero NX NH (U b R1) (S i)) ->
  (forall i x, U b R1 x -> NH (S i x) <= sigma0) ->
  (forall i, (holder_constant (B b R0) (S i : T -> TH) delta
    <= sigma1%:E)%E) ->
  (forall i, is_strong_ellipticity_bound (A i b) c) ->
  (forall i, (symmetric_operator_norm GH.1 NR (A i b) <= M%:E)%E) ->
  (forall i, elliptic_coefficient_holder_bound (B b R1) (A i) delta h) ->
  real_power R1 delta * h <= c / 2 -> real_power R1 delta * h <= eps ->
  (forall i, regularity_weak_equation (U b R1) (A i) (S i) (g i)) ->
  norm_class_zero NX NY (U b r) w ->
  (forall e, 0 < e -> exists N, forall i, (N <= i)%N ->
     forall x, U b r x -> NY (g i x - w x) < e) ->
  norm_class GX GY (U b r) w 1%N /\
  is_holder_bound (U b r) (D (U b r) w : T -> TH) delta
    (@regularity_step_bound R m c M Gamma delta r R0 R1 kappa sigma0 sigma1) /\
  elliptic_compact_uniform_limit_on (U b r)
    (fun i => (D (U b r) (g i) : T -> TH)) (D (U b r) w : T -> TH).
Proof.
move=> h5214 hr hrR0 hR01 hc hcM hd hd1 hk0 hs0 hg hHolD hk hS hSb hSH hEll
  hAb hHol hSmall hEps hEq hw hLim.
have hrR1 : r < R1 := lt_trans hrR0 hR01.
have hsub : U b r `<=` U b R1 by move=> x hx; exact: lt_trans hx hrR1.
have hInt t y : U b t y -> norm_domain_interior NX (U b t) y.
  exact: elliptic_euclidean_ball_interior.
have hgr i : norm_class GX GY (U b r) (g i) 1%N.
  exact: norm_class_one_open_subset (hg i) hsub (@hInt r).
have hAgree i x : U b r x -> D (U b r) (g i) x = D (U b R1) (g i) x.
  by move=> hx; exact: current_map_differential_open_subset (hg i) hsub
    (hInt r x hx).
set beta := @regularity_step_bound R m c M Gamma delta r R0 R1 kappa sigma0
  sigma1.
set gamma := regularity_gradient_bound c M r R1 kappa sigma0.
have hHolr i : is_holder_bound (U b r) (D (U b r) (g i) : T -> TH) delta
    beta.
  apply: holder_constant_finite_bound.
  rewrite (holder_constant_agree (g := (D (U b R1) (g i) : T -> TH)));
    last exact: hAgree.
  apply: le_trans (holder_constant_subset _ _ (fun x hx => ltW hx)) _.
  exact: regularity_ball_holder_step h5214 hr hrR0 hR01 hc hcM hd (hg i)
    (hHolD i) hk0 (hk i) hs0 (hS i) (hSb i) (hSH i) (hEll i) (hAb i)
    (hHol i) hSmall hEps (hEq i).
have hL2 i :
    (elliptic_ball_l2_norm b r (Ht (D (U b r) (g i))) <= gamma%:E)%E.
  have hEqB := (regularity_ball_weak_equation (A i) (S i) (g i) b R1).1
    (hEq i).
  have [L [hL hLb]] := regularity_ball_basic_estimate hr hrR1 hc hcM hd
    (hg i) hk0 (hk i) hs0 (hS i) (hSb i) (hEll i) (hAb i) (hHol i) hSmall
    hEqB.
  have hc2 : 0 < c / 2 by rewrite divr_gt0.
  have hLg : L <= gamma by rewrite /gamma ler_pdivlMr // mulrC.
  have hDM0 := @elliptic_ball_l2_from_class_zero R m H Q hH (U b r)
    (D (U b r) (g i)) b r (fun x hx => hx)
    (elliptic_gradient_hilbert_continuous (hgr i)).
  have hDM1 := @elliptic_ball_l2_from_class_zero R m H Q hH (U b R1)
    (D (U b R1) (g i)) b r hsub
    (elliptic_gradient_hilbert_continuous (hg i)).
  apply: le_trans (_ : (1 * L)%:E <= gamma%:E)%E; last by rewrite mul1r
    lee_fin.
  apply: elliptic_ball_l2_dominated ler01 hDM0 hDM1 hL _.
  by move=> x hx; rewrite mul1r (hAgree i x hx).
exact: regularity_vector_weak_limit hr hd hd1 hgr hHolr hL2 hw hLim.
Qed.
End DifferenceQuotientRegularity.
