(** Kolasiński, Lemma 10.5. Scalar bounds for the differentiated
    coefficient are preserved by the average over the unit interval. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic SummableIncreasingLimits
  ProbabilityConstantIntegral Hom RealNormUP NormMetric NormRegularity NormDifferentialUP
  NormFirstTaylorCompactRemainder NormClassOneUP CompactNearbyUniformContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma mk2_10_5_scalar_average_difference_bound (R : realType) (T : choiceType)
    (mu : set T -> \bar R) (f g : T -> R) (a b M : R) :
  is_measure mu -> mu setT=(1:R)%:E ->
  is_measure_integral mu (real_total_integrand f) a%:E ->
  is_measure_integral mu (real_total_integrand g) b%:E ->
  measure_almost_everywhere mu [set t | `|f t-g t| <= M] -> `|a-b| <= M.
Proof.
move=> measure_mu mass integral_f integral_g pointwise.
have diff := @real_total_integral_subtract R T mu measure_mu f g a b integral_f integral_g.
have constant c : is_measure_integral mu (real_total_integrand (fun _ : T => c)) c%:E.
  apply: (measure_integral_graph_equivalent _ (@probability_constant_integral R T mu measure_mu c mass))=> t z.
  by rewrite real_total_integrand_graph.
have low : measure_almost_everywhere mu [set t | -M <= f t-g t].
  apply: (@measure_almost_everywhere_mono R T mu measure_mu _ _ _ pointwise)=> t.
  change (`|f t-g t| <= M -> -M <= f t-g t).
  by rewrite ler_norml=> /andP[lower _].
have high : measure_almost_everywhere mu [set t | f t-g t <= M].
  apply: (@measure_almost_everywhere_mono R T mu measure_mu _ _ _ pointwise)=> t.
  change (`|f t-g t| <= M -> f t-g t <= M).
  by rewrite ler_norml=> /andP[_ upper].
have lower := @summable_total_integral_le_almost R T mu measure_mu _ _ _ _ (constant (-M)) diff low.
have upper := @summable_total_integral_le_almost R T mu measure_mu _ _ _ _ diff (constant M) high.
rewrite ler_norml; apply/andP; split.
- by move: lower; rewrite lee_fin.
by move: upper; rewrite lee_fin.
Qed.

Section ScalarIntervalDifferentiation.
Variables (R : realType) (X Z : lmodType R) (T : choiceType).
Variables (NX : X -> R) (NZ : Z -> R) (hNZ : is_real_norm NZ).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Variables (mu : set T -> \bar R) (U : set X) (A : set Z) (x : X).
Variable S : set (real_norm_metric_space hNZ).
Variables (p : Z -> R^o) (centre : T -> Z) (J : Hom X Z) (L : T -> Hom Z R^o).
Variables (B : X -> R^o) (DB : Hom X R^o).
Local Notation integrand_value y t := (p (centre t+J (y-x))).
Local Notation integrate f y := (is_measure_integral mu (real_total_integrand f) y%:E).

Lemma mk2_10_5_scalar_average_joint_differential :
  is_measure mu -> mu setT=(1:R)%:E -> U x -> norm_domain_interior NX U x ->
  norm_bounded_linear NX NS DB ->
  norm_class hNZ GS A p 1%N -> compact S -> (S : set Z) `<=` A ->
  (forall h, NZ (J h)=NX h) ->
  measure_almost_everywhere mu [set t | S (centre t) /\ has_norm_differential NZ NS A p (centre t) (L t)] ->
  (forall y, U y -> integrate (fun t => integrand_value y t) (B y)) ->
  (forall h, integrate (fun t => L t (J h)) (DB h)) ->
  has_norm_differential NX NS U B x DB.
Proof.
move=> measure_mu mass Ux interior bounded smooth compact_S inside J_norm point averages differentials.
constructor=> // e e0.
have [d [d0 remainder]] := @norm_first_taylor_compact_remainder R Z R^o NZ NS hNZ GS A (S : set Z) p
  smooth compact_S inside e e0.
exists d; split=> // h Uh small.
have residual := @real_total_integral_subtract R T mu measure_mu _ _ _ _
  (averages (x+h) Uh) (averages x Ux).
have zero := @probability_constant_integral R T mu measure_mu 0 mass.
have zero_total : integrate (fun _ : T => 0) 0.
  by apply: (measure_integral_graph_equivalent _ zero)=> t z; rewrite real_total_integrand_graph.
have residual_integral := @real_total_integral_subtract R T mu measure_mu _ _ _ _ residual (differentials h).
rewrite -[B (x+h)-B x-DB h]subr0.
apply: (@mk2_10_5_scalar_average_difference_bound R T mu _ _ _ _ _ measure_mu mass residual_integral zero_total).
apply: (@measure_almost_everywhere_mono R T mu measure_mu _ _ _ point)=> t [in_S actual].
have J0 : J 0 = 0 := linear0 (hom_as_linear J).
have equal : x+h-x=h by rewrite [x+h]addrC addrK.
change (is_true (`|integrand_value (x+h) t-integrand_value x t-L t (J h)-0| <= e*NX h)).
rewrite subr0 equal subrr J0 addr0.
by rewrite -(J_norm h); exact: (remainder (centre t) (J h) in_S ltac:(by rewrite J_norm) (L t) actual).
Qed.


Lemma mk2_10_5_scalar_average_joint_continuity :
  is_measure mu -> mu setT=(1:R)%:E -> U x ->
  norm_class_zero NZ NS A p -> compact S -> (S : set Z) `<=` A ->
  (forall h, NZ (J h)=NX h) ->
  measure_almost_everywhere mu [set t | S (centre t)] ->
  (forall y t, U y -> S (centre t) -> A (centre t+J (y-x))) ->
  (forall y, U y -> integrate (fun t => integrand_value y t) (B y)) ->
  forall e, 0 < e -> exists d, 0 < d /\
    forall h, U (x+h) -> NX h < d -> `|B (x+h)-B x| < e.
Proof.
move=> measure_mu mass Ux continuous_p compact_S inside J_norm point in_domain averages e e0.
have half0 : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
have [d [d0 continuity]] :=
  @norm_class_zero_compact_uniform_nearby R Z R^o NZ NS hNZ GS A (S : set Z) p
    compact_S inside continuous_p _ half0.
exists d; split=> // h Uh small.
have J0 : J 0 = 0 := linear0 (hom_as_linear J).
have equal : x+h-x=h by rewrite [x+h]addrC addrK.
have e_smaller : e/2 < e.
  by rewrite ltr_pdivrMr ?ltr0n // -{1}(mulr1 e) ltr_pM2l ?ltr1n.
apply: le_lt_trans _ e_smaller.
apply: (@mk2_10_5_scalar_average_difference_bound R T mu _ _ _ _ _ measure_mu mass
  (averages (x+h) Uh) (averages x Ux)).
apply: (@measure_almost_everywhere_mono R T mu measure_mu _ _ _ point)=> t within.
change (`|integrand_value (x+h) t-integrand_value x t| <= e/2).
rewrite equal subrr J0 addr0.
apply: ltW.
have within_A := in_domain (x+h) t Uh within.
rewrite equal in within_A.
apply: (continuity (centre t) (centre t+J h) within within_A).
by rewrite [centre t+J h]addrC addrK J_norm.
Qed.

End ScalarIntervalDifferentiation.
