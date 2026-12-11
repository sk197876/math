(** Federer (1969), 5.2.15, pp. 556–557: one application of the basic
    estimate of 5.2.3, pp. 535–537, followed by 5.2.14, p. 552. For a
    weak solution g on U(b, R1) of a system with source S, whose
    coefficient A has oscillation at most min(c/2, eps) on B(b, R1),
    the Hölder constant h_delta(Dg | B(b, r)) is bounded by an
    explicit expression in sup |g|, sup |S| and h_delta(S | B(b, R0))
    for r < R0 < R1. The bound is uniform in the data, which is how
    it enters the difference-quotient argument of 5.2.15. Here the
    number Gamma of 5.2.14 is replaced by max(Gamma, 0). *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext EuclideanBallVolume MeasureUP
  MeasureRestriction PartialFunctionUP PartialFunctionBasic CoveringFamilyUP
  MetricClosedBalls SymmetricForms SymmetricOperatorNorm
  CurrentMapDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealPower
  HolderConstant EllipticInwardBalls EllipticTestGradient EllipticL2
  EllipticSystemForms EllipticWeakSystems FrozenSystemStatements
  BallL2Comparisons Federer5214Lemmas HolderConstantCalculus
  DifferenceQuotientBasics RegularityBasicEstimate RegularityEquationRestrict.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [real_power_gt0]: positive bases have positive powers,
    Federer 2.4.13, p. 88. *)
Lemma real_power_gt0 (R : realType) (x p : R) : 0 < x -> 0 < real_power x p.
Proof.
move=> hx; rewrite real_power_positive_base //.
exact: real_exponential_positive (@RealExponential.laws R) _.
Qed.

(** Source for [regularity_ereal_scale_bound]: division of an
    inequality p a <= X with p > 0 in the extended reals, as used for
    the Hölder bound of Federer 5.2.15, p. 557. *)
Lemma regularity_ereal_scale_bound (R : realType) (a : \bar R) (p z : R) :
  0 < p -> (0 <= a)%E -> (p%:E * a <= z%:E)%E -> (a <= (z / p)%:E)%E.
Proof.
case: a=> [x| |] hp //= _; last first.
  by rewrite mulry gtr0_sg // mul1e leye_eq.
by rewrite !lee_fin ler_pdivlMr // mulrC.
Qed.

Section RegularityHolderStep.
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

(** The bound of [regularity_ball_holder_step]: with
    V1 = (alpha(m) R1^m)^(1/2) and the basic-estimate bound L0 of
    |Dg|_{b,R0}, it is
    max(Gamma, 0) (L0 + R0^(m/2+delta) sigma1) / (R0 - r)^(m/2+delta). *)
Definition regularity_step_bound (c M Gamma delta r R0 R1 kappa sigma0
    sigma1 : R) : R :=
  let V1 := Num.sqrt (euclidean_unit_ball_volume R m * R1 ^+ m) in
  let L0 := (sigma0 * V1 + Num.sqrt (c / 2) * Num.sqrt (M + c / 2) *
    (kappa * V1) / (R1 - R0)) / (c / 2) in
  Num.max Gamma 0 * (L0 + real_power R0 (m%:R / 2 + delta) * sigma1) /
    real_power (R0 - r) (m%:R / 2 + delta).

(** Source for [regularity_ball_holder_step]: Federer 5.2.15,
    pp. 556–557, the estimate of 5.2.3, pp. 535–537, on U(b, R1)
    bounds |Dg|_{b,R0}, and 5.2.14, p. 552, on U(b, R0) then bounds
    h_delta(Dg | B(b, r)). *)
Lemma regularity_ball_holder_step (c M delta eps Gamma : R)
    (A : X -> S_m H R^o 2) (S : X -> H) (g : X -> Y) (b : T)
    (r R0 R1 h kappa sigma0 sigma1 : R) :
  @federer_5_2_14_conclusion R m k c M delta eps Gamma ->
  0 < r -> r < R0 -> R0 < R1 -> 0 < c -> c <= M -> 0 < delta ->
  norm_class GX GY (U b R1) g 1%N ->
  (holder_constant (U b R1) (D (U b R1) g : T -> TH) delta < +oo)%E ->
  0 <= kappa -> (forall x, U b R1 x -> NY (g x) <= kappa) ->
  0 <= sigma0 -> norm_class_zero NX NH (U b R1) S ->
  (forall x, U b R1 x -> NH (S x) <= sigma0) ->
  (holder_constant (B b R0) (S : T -> TH) delta <= sigma1%:E)%E ->
  is_strong_ellipticity_bound (A b) c ->
  (symmetric_operator_norm GH.1 NR (A b) <= M%:E)%E ->
  elliptic_coefficient_holder_bound (B b R1) A delta h ->
  real_power R1 delta * h <= c / 2 -> real_power R1 delta * h <= eps ->
  regularity_weak_equation (U b R1) A S g ->
  (holder_constant (B b r) (D (U b R1) g : T -> TH) delta <=
    (regularity_step_bound c M Gamma delta r R0 R1 kappa sigma0
      sigma1)%:E)%E.
Proof.
move=> h5214 hr hrR0 hR01 hc hcM hd hg hHolD hk0 hk hs0 hS hSb hSH hEll
  hAb hHol hSmall hEps hEq.
have hR0 : 0 < R0 := lt_trans hr hrR0.
have hInt t y : U b t y -> norm_domain_interior NX (U b t) y.
  exact: elliptic_euclidean_ball_interior.
have hsub0 : U b R0 `<=` U b R1 by move=> x hx; exact: lt_trans hx hR01.
have hg0 : norm_class GX GY (U b R0) g 1%N.
  exact: norm_class_one_open_subset hg hsub0 (@hInt R0).
have hAgree x : U b R0 x -> D (U b R0) g x = D (U b R1) g x.
  by move=> hx; exact: current_map_differential_open_subset hg hsub0
    (hInt R0 x hx).
have hEqB := (regularity_ball_weak_equation A S g b R1).1 hEq.
have [L [hL hLb]] := regularity_ball_basic_estimate hR0 hR01 hc hcM hd hg
  hk0 hk hs0 hS hSb hEll hAb hHol hSmall hEqB.
set V1 := Num.sqrt (euclidean_unit_ball_volume R m * R1 ^+ m) in hLb.
set L0 := (sigma0 * V1 + Num.sqrt (c / 2) * Num.sqrt (M + c / 2) *
  (kappa * V1) / (R1 - R0)) / (c / 2).
have hc2 : 0 < c / 2 by rewrite divr_gt0.
have hLL0 : L <= L0 by rewrite /L0 ler_pdivlMr // mulrC.
have hDC0 := elliptic_gradient_hilbert_continuous hg0.
have hDC1 := elliptic_gradient_hilbert_continuous hg.
have hDM0 := @elliptic_ball_l2_from_class_zero R m H Q hH (U b R0)
  (D (U b R0) g) b R0 (fun x hx => hx) hDC0.
have hDM1 := @elliptic_ball_l2_from_class_zero R m H Q hH (U b R1)
  (D (U b R1) g) b R0 hsub0 hDC1.
have hN0 : (elliptic_ball_l2_norm b R0 (Ht (D (U b R0) g)) <= L0%:E)%E.
  apply: le_trans (_ : (1 * L)%:E <= L0%:E)%E; last by rewrite mul1r lee_fin.
  apply: elliptic_ball_l2_dominated ler01 hDM0 hDM1 hL _.
  by move=> x hx; rewrite mul1r (hAgree x hx).
have hN00 : (0 <= elliptic_ball_l2_norm b R0 (Ht (D (U b R0) g)))%E.
  exact: elliptic_l2_norm_nonnegative
    (measure_restrict_is_measure hm (U b R0)) hDM0.
have hHolD0 :
    (holder_constant (U b R0) (D (U b R0) g : T -> TH) delta < +oo)%E.
  rewrite (holder_constant_agree (S := U b R0)
    (g := (D (U b R1) g : T -> TH))) //.
  exact: le_lt_trans (holder_constant_subset _ _ hsub0) hHolD.
have hSfin : (holder_constant (B b R0) (S : T -> TH) delta < +oo)%E.
  exact: le_lt_trans hSH (ltry _).
have [h0 hA] := hHol.
have hB01 : B b R0 `<=` B b R1.
  by move=> x hx; exact: le_trans hx (ltW hR01).
have hCoef : exists h', real_power R0 delta * h' <= eps /\
    elliptic_coefficient_holder_bound (B b R0) A delta h'.
  exists h; split.
    apply: le_trans hEps; apply: ler_wpM2r=> //.
    exact: real_power_monotone (ltW hR0) (ltW hR01) hd.
  by split=> // x y hx hy; exact: hA x y (hB01 x hx) (hB01 y hy).
have hEq0 := (regularity_ball_weak_equation A S g b R0).1
  (regularity_weak_equation_restrict hsub0 (@hInt R0) (@hInt R1) hg hEq).
have hMain := h5214 b R0 g S A hR0 hg0 hHolD0 hSfin hCoef hEll hAb hEq0 r
  hr hrR0.
have hBr : B b r `<=` U b R0 by move=> x hx; exact: le_lt_trans hx hrR0.
rewrite -(holder_constant_agree (S := B b r)
  (f := (D (U b R0) g : T -> TH))); last first.
  by move=> x hx; exact: hAgree x (hBr x hx).
set P0 := real_power (R0 - r) (m%:R / 2 + delta).
set P1 := real_power R0 (m%:R / 2 + delta).
have hP0 : 0 < P0 by apply: real_power_gt0; rewrite subr_gt0.
have hP1 : 0 <= P1 := real_power_nonnegative _ _.
set hSv := holder_constant (B b R0) (S : T -> TH) delta in hMain hSH.
set N0 := elliptic_ball_l2_norm b R0 (Ht (D (U b R0) g)) in hMain hN0 hN00.
have hSv0 : (0 <= hSv)%E := holder_constant_nonnegative _ _ _.
have hZ0 : (0 <= N0 + P1%:E * hSv)%E.
  by rewrite adde_ge0 // mule_ge0.
have hP1e : (0 <= P1%:E)%E by rewrite lee_fin.
have hZ : (N0 + P1%:E * hSv <= (L0 + P1 * sigma1)%:E)%E.
  rewrite EFinD; apply: leeD; first exact: hN0.
  by rewrite EFinM; exact: lee_pmul hP1e hSv0 (lexx _) hSH.
have hmax : (Gamma%:E <= (Num.max Gamma 0)%:E)%E.
  by rewrite lee_fin le_max lexx.
have hmax0 : (0 <= (Num.max Gamma 0)%:E)%E.
  by rewrite lee_fin le_max lexx orbT.
have hG : (Gamma%:E * (N0 + P1%:E * hSv) <=
    (Num.max Gamma 0 * (L0 + P1 * sigma1))%:E)%E.
  apply: le_trans (lee_wpmul2r hZ0 hmax) _.
  by rewrite (EFinM (Num.max Gamma 0)); exact: lee_pmul hmax0 hZ0 (lexx _) hZ.
apply: regularity_ereal_scale_bound hP0 (holder_constant_nonnegative _ _ _)
  _.
exact: le_trans hMain hG.
Qed.
End RegularityHolderStep.
