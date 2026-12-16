(** Kolasiński, Lemmas 9.12 and 9.13. Retain the joint slope and
    second derivative estimate, and the pinning bound, when taking
    the solutions from the common family in 9.23. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormDifferentialUP RegularityStatement EuclideanHomOperator
  MetricClosedBalls CoveringFamilyUP CurrentMapDifferential MetricSubsetBackground MeasureAlmostUP MeasureRestriction
  TotalScalarLpFiniteSeminorm LipschitzUP ContinuousMultilinearSealed ContinuousMultilinearNorm RealPower.
From GT2001 Require Import PotentialMorreyMollification.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From MK2 Require Import VectorSobolevTrace DecayCommonComparisonFamily DecayCommonComparisonSlopes
  DecayComparisonStationaryEnergy DecaySetupScalars DecayExcess Section8LemmaSetting Section8GradientL2 Section8Lemma
  Section8TiltMeasures Section8HoleEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCommonComparisonDerivatives.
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
Local Notation jet r v := (@regularity_jet R m (E l) _ (IP l) (U r) v 2%N).
Local Notation size := (@ContinuousMultilinear.norm R 2%N (E m) (E l) (N m) (N l) (GN m) (GN l)).

Theorem mk2_9_12_common_comparison_derivative_bounds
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
  let tau := fine (@mk2_9_8_tau R m l W T (0:X n) (256*s) V) in
  [ /\ 0 <= tau <= eps,
    (forall x y, B m (4*s) x -> B m (2*s) y ->
      slope (Du r v x)+r*size (jet r v y) <= Delta Gamma0 Gamma Gamma8*tau),
    (forall x, B m (4*s) x -> slope (Du r v x) <= gamma/Num.sqrt (8 * m%:R)),
    (forall x, B m (4*s) x -> N l (v x) <= cp*Lambda*s /\ cp*Lambda*s <= s/16) &
    finite_total_scalar_lp_norm (measure_restrict (@euclidean_lebesgue_measure R m) (U r)) (2:R)%:E
      (fun x => inner_norm (@euclidean_hom_inner_productP R m l) (F x)) <=
      Gamma8*real_power (256*s) (m%:R/2)*eps ].
Proof.
move=> dim s0 scale eps0 Lambda0 cp_star small G0 G2 origin g0 lip local_V stationary included tilt_bound gradient
  mu cyl bad X0 holes eL egamma r data tau.
have Gamma80 : 0 <= Gamma8 := le_trans ler01 gradient.1.
have [tau_range bounds] := @mk2_9_12_stationary_comparison_gradient_energy R m l Q W V T p f g
  Gamma8 Lambda delta gamma r0 s eps dim s0 scale eps0 local_V stationary included tilt_bound gradient holes.
have equal : O m r=U r.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
rewrite equal in bounds.
have [smooth [Wg [Wv [trace [action [compare [ordinary _]]]]]]] := data.
have gradient_cap := bounds F ordinary Wg.2.2.2.1.
have [derivative gamma_bound values] := @mk2_9_12_slopes_of_common_comparison_solution R k l s Gamma0 Gamma8 _ eps Lambda gamma cstar
  Gamma dPhi dG g v F s0 Lambda0 cp_star small G0 G2 Gamma80 data g0 lip origin
  gradient_cap (andP tau_range).2 eL egamma.
split=> //.
apply: le_trans gradient_cap _.
exact (@ler_wpM2l R (Gamma8*real_power (256*s) (m%:R/2))
  (mulr_ge0 Gamma80 (real_power_nonnegative _ _)) tau eps (andP tau_range).2).
Qed.

End DecayCommonComparisonDerivatives.
