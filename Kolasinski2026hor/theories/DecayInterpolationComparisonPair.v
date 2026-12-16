(** Kolasiński, Lemmas 9.11–9.12 and 9.22. Apply the comparison
    construction at s and 2s with the same modified area integrand
    and the respective normalised stationary tilts. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormRegularity NormDifferentialUP
  EuclideanHomOperator MetricClosedBalls CoveringFamilyUP CurrentMapDifferential MetricSubsetBackground
  MeasureAlmostUP MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower LipschitzUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From MK2 Require Import AreaIntegrand DecaySetupScalars DecayExcess DecayDirichletBallData DecayDirichletComparisonAtScale
  DecayComparisonStationaryEnergy Section8LemmaSetting Section8GradientL2 Section8Lemma Section8TiltMeasures Section8HoleEstimate.
From GT2001 Require Import PotentialMorreyMollification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayInterpolationComparisonPair.
Variables (R : realType) (k l Q : nat).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation HForm := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm HForm).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation cp := (@mk2_9_2_pinning_constant R m).
Local Notation Delta Gamma0 Gamma2 Gamma8 := (@mk2_9_2_comparison_derivative_constant R m Gamma0 Gamma2 Gamma8).
Local Notation U r := [set x : X m | N m (x-0) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation B d r := (@metric_closed_ball R (X d) 0 r).
Local Notation Du r u := (@current_map_differential R m l (U r) u).
Local Notation DData t := (@mk2_9_22_dirichlet_comparison_data R m l (U t) (hU t)).
Local Notation onorm := (@euclidean_operator_norm R m l).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation Phi := (@mk2_7_2_area_integrand R m l).

Theorem mk2_9_22_stationary_comparison_pair :
  exists (kappa Gamma0 Gamma2 : R) (Dphi dG : H -> Hom H R^o),
    0 < kappa <= 1 /\ 0 < Gamma0 /\ 0 < Gamma2 /\
    (forall z, has_norm_differential NH (fun z : R^o => `|z|) setT Phi z (Dphi z)) /\
    forall (W : set (X n)) (V : set (Loc W) -> \bar R) (T : GA) (p : Hom (E n) (E m))
      (f : X m -> menne_multiple_point_space (X l) Q) (g : X m -> X l) (r s Lambda delta gamma eps Gamma8 cstar : R),
      (2 <= m)%N -> 0 < s -> 512*s < r -> 0 < eps -> 0 <= Lambda <= kappa -> cp <= cstar -> cstar*Lambda <= 1/16 ->
      g 0=0 -> (forall x y, N l (g x-g y) <= Lambda*N m (x-y)) ->
      allard_local_varifold V -> @allard_local_total_first_variation R n m W V W = 0%E -> B n (2*r) `<=` W ->
      (forall rho, 0 < rho <= 2*r ->
        (mk2_squared_tilt T (allard_local_to_ambient V) (B n rho) <=
          ((((2:R)^+m*2)^-1*eps^+2)*rho^+m)%:E)%E) ->
      @mk2_8_2_t_conclusion R m l Gamma8 Q Lambda delta gamma r r%:E T p W V f g ->
      let mu := local_varifold_weight V in
      let C := menne_cylinder T (0:X n) r r%:E in
      let bad := menne_3_15_bad_set mu (@allard_local_total_first_variation R n m W V)
        (menne_local_tilt T V) C r gamma in
      let X0 := @mk2_8_2_X R m l mu p (C `\` bad) Q in
      @mk2_8_2_s_hypotheses R m l Q Lambda delta r T mu X0 f ->
      Delta Gamma0 Gamma2 Gamma8*eps <= Lambda -> Delta Gamma0 Gamma2 Gamma8*eps <= gamma/Num.sqrt (8 * m%:R) ->
      exists (v w : X m -> X l) (G Dg : X m -> H),
        DData (32*s) g v G dG /\ DData (64*s) g w Dg dG /\
        is_metric_lipschitz_bound (B m (4*s)) v Lambda /\ is_metric_lipschitz_bound (B m (8*s)) w Lambda /\
        forall x, B m (8*s) x -> onorm (Du (64*s) w x) <= Lambda.
Proof.
have [kappa [Gamma0 [Gamma2 [Dphi [dG [kappa_range [G0 [G2 [actual solve]]]]]]]]] :=
  @mk2_9_22_dirichlet_comparison_at_scale R k l.
exists kappa, Gamma0, Gamma2, Dphi, dG; split=> //; split=> //; split=> //; split=> //.
move=> W V T p f g r s Lambda delta gamma eps Gamma8 cstar dim s0 scale eps0 /andP[Lambda0 LambdaK]
  cp_star small centred lip local_V stationary included tilt_bound gradient mu C bad X0 holes eL egamma.
have Gamma80 : 0 <= Gamma8 := le_trans ler01 gradient.1.
have [positive radius] : 0 < 2*s /\ 256*(2*s)<r.
  split; first by rewrite mulr_gt0 ?ltr0n.
  have scaled : (256:R)*(2*s)=512*s by ring.
  by rewrite scaled.
have small_scale : 256*s<r.
  apply: le_lt_trans _ scale.
  by rewrite ler_pM2r ?ler_nat.
have equal t : @metric_open_ball R (X m) 0 t=U t.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
have [tau_s energy_s] := @mk2_9_12_stationary_comparison_gradient_energy R m l Q W V T p f g
  Gamma8 Lambda delta gamma r s eps dim s0 small_scale eps0 local_V stationary included tilt_bound gradient holes.
have [tau_large energy_large] := @mk2_9_12_stationary_comparison_gradient_energy R m l Q W V T p f g
  Gamma8 Lambda delta gamma r (2*s) eps dim positive radius eps0 local_V stationary included tilt_bound gradient holes.
rewrite (equal (32*s)) in energy_s.
rewrite (equal (32*(2*s))) in energy_large.
have [v [G [data_s [_ [_ [_ [_ lip_s]]]]]]] := solve s g Lambda Gamma8 _ eps gamma cstar
  s0 Lambda0 LambdaK cp_star small centred lip Gamma80 (andP tau_s).2 energy_s eL egamma.
have [w [Dg [data_large [_ [_ [_ [slope_large lip_large]]]]]]] := solve (2*s) g Lambda Gamma8 _ eps gamma cstar
  positive Lambda0 LambdaK cp_star small centred lip Gamma80 (andP tau_large).2 energy_large eL egamma.
have rate64 : (32:R)*(2*s)=64*s by ring.
have rate8 : (4:R)*(2*s)=8*s by ring.
rewrite rate64 in data_large slope_large.
rewrite rate8 in slope_large lip_large.
by exists v,w,G,Dg; split=> //; split=> //; split=> //; split=> //.
Qed.

End DecayInterpolationComparisonPair.
