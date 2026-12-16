(** Kolasiński, Lemma 9.12. Apply the stationary energy bound to a
    member of the common comparison family and keep its derivative
    and pinning bounds on the smaller balls. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormDifferentialUP EuclideanHomOperator
  MetricClosedBalls CoveringFamilyUP CurrentMapDifferential MetricSubsetBackground MeasureAlmostUP MeasureRestriction
  TotalScalarLpFiniteSeminorm LipschitzUP ContinuousMultilinearSealed ContinuousMultilinearNorm RealPower.
From GT2001 Require Import PotentialMorreyMollification.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From MK2 Require Import VectorSobolevTrace DecayCommonComparisonFamily DecayCommonComparisonSlopes DecayDirichletBallData
  DecayComparisonStationaryEnergy DecaySetupScalars Section8LemmaSetting Section8GradientL2 Section8Lemma
  Section8TiltMeasures Section8HoleEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCommonComparisonAtScale.
Variables (R : realType) (k l Q : nat).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation cp := (@mk2_9_2_pinning_constant R m).
Local Notation Delta Gamma0 Gamma Gamma8 := (@mk2_9_2_comparison_derivative_constant R m Gamma0 (Gamma 2%N) Gamma8).
Local Notation U r := [set x : X m | N m (x-0) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation B d r := (@metric_closed_ball R (X d) 0 r).
Local Notation O d r := (@metric_open_ball R (X d) 0 r).
Local Notation Du r u := (@current_map_differential R m l (U r) u).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation slope := (@euclidean_operator_norm R m l).
Local Notation Solution Gamma0 Gamma dPhi dG r :=
  (@mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG r (U r) (hU r)).
Local Notation DData t := (@mk2_9_22_dirichlet_comparison_data R m l (U t) (hU t)).

Theorem mk2_9_12_common_comparison_at_scale
    (W : set (X n)) (V : set (Loc W) -> \bar R) (T : GA) (p : Hom (E n) (E m))
    (f : X m -> menne_multiple_point_space (X l) Q) (g v : X m -> X l) (F : X m -> H)
    (r0 s Lambda delta gamma eps Gamma8 cstar Gamma0 : R) (Gamma : nat -> R) (dPhi dG : H -> Hom H R^o) :
  (2 <= m)%N -> 0 < s -> 256*s < r0 -> 0 < eps -> 0 <= Lambda ->
  cp <= cstar -> cstar*Lambda <= 1/16 -> 0 <= Gamma0 -> 0 <= Gamma 2%N -> dG 0=0 ->
  g 0=0 -> (forall x y, N l (g x-g y) <= Lambda*N m (x-y)) ->
  allard_local_varifold V -> @allard_local_total_first_variation R n m W V W = 0%E -> B n (2*r0) `<=` W ->
  (forall rho, 0 < rho <= 2*r0 ->
    (mk2_squared_tilt T (allard_local_to_ambient V) (B n rho) <=
      ((((2:R)^+m*2)^-1*eps^+2)*rho^+m)%:E)%E) ->
  @mk2_8_2_t_conclusion R m l Gamma8 Q Lambda delta gamma r0 r0%:E T p W V f g ->
  let mu := local_varifold_weight V in
  let cyl := menne_cylinder T (0:X n) r0 r0%:E in
  let bad := menne_3_15_bad_set mu (@allard_local_total_first_variation R n m W V)
    (menne_local_tilt T V) cyl r0 gamma in
  let X0 := @mk2_8_2_X R m l mu p (cyl `\` bad) Q in
  @mk2_8_2_s_hypotheses R m l Q Lambda delta r0 T mu X0 f ->
  Delta Gamma0 Gamma Gamma8*eps <= Lambda -> Delta Gamma0 Gamma Gamma8*eps <= gamma/Num.sqrt (8 * m%:R) ->
  let r := 32*s in
  Solution Gamma0 Gamma dPhi dG r g v F ->
  DData r g v F dG /\ is_metric_lipschitz_bound (B m (4*s)) v Lambda /\
  forall x, B m (4*s) x -> (slope (Du r v x) <= Lambda) /\
    slope (Du r v x) <= gamma/Num.sqrt (8 * m%:R) /\ N l (v x) <= s/16.
Proof.
move=> dim s0 scale eps0 Lambda0 cp_star small G0 G2 origin g0 lip local_V stationary included tilt_bound gradient
  mu cyl bad X0 holes eL egamma r data.
have Gamma80 : 0 <= Gamma8 := le_trans ler01 gradient.1.
have [tau_range bounds] := @mk2_9_12_stationary_comparison_gradient_energy R m l Q W V T p f g
  Gamma8 Lambda delta gamma r0 s eps dim s0 scale eps0 local_V stationary included tilt_bound gradient holes.
have equal : O m r=U r.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
rewrite equal in bounds.
have [smooth [Wg [Wv [trace [action [compare [ordinary _]]]]]]] := data.
have [derivative gamma_bound values] := @mk2_9_12_slopes_of_common_comparison_solution R k l s Gamma0 Gamma8 _ eps Lambda gamma cstar
  Gamma dPhi dG g v F s0 Lambda0 cp_star small G0 G2 Gamma80 data g0 lip origin
  (bounds F ordinary Wg.2.2.2.1) (andP tau_range).2 eL egamma.
have scale0 : B m (2*s) (0:X m) by rewrite /metric_closed_ball /mkset mdistxx mulr_ge0 ?ler0n ?ltW.
have Delta0 : 0 <= Delta Gamma0 Gamma Gamma8.
  by rewrite /mk2_9_2_comparison_derivative_constant !mulr_ge0 ?real_power_nonnegative ?addr_ge0.
have slope_bound x : B m (4*s) x -> slope (Du r v x) <= Lambda.
  move=> Bx.
  have estimate := derivative x (0:X m) Bx scale0.
  apply: le_trans _ (le_trans estimate (le_trans (ler_wpM2l Delta0 (andP tau_range).2) eL)).
  rewrite lerDl; apply: mulr_ge0; first by rewrite /r mulr_ge0 ?ler0n ?ltW.
  exact: (real_seminorm_nonnegative (continuous_multilinear_norm_is_norm (GN l)
    (@ContinuousMultilinear.laws R 2%N (E m) (E l) (N m) (N l) (GN m) (GN l))).1 _).
split; first by repeat first [assumption | split].
split.
- apply: (@mk2_9_22_comparison_lipschitz_from_derivative R m l r (4*s) Lambda v _ Lambda0 smooth slope_bound).
  by rewrite /r ltr_pM2r ?ltr_nat.
by move=> x Bx; split; [exact: slope_bound|split; [exact: gamma_bound|exact: le_trans (values x Bx).1 (values x Bx).2]].
Qed.

End DecayCommonComparisonAtScale.
