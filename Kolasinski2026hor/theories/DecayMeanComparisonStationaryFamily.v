(** Kolasiński, Lemma 9.23. Use the fixed comparison family for
    9.12. The larger solution supplies the derivative bound on the
    small comparison balls, and the negative norm is that of L_G(g). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormDifferentialUP
  MetricClosedBalls CoveringFamilyUP CurrentMapDifferential MetricSubsetBackground
  MeasureAlmostUP MeasureRestriction TotalScalarLpFiniteSeminorm SymmetricForms SymmetricOperatorNorm Distributions
  EllipticSystemForms RealPower NormRegularity NormHigherDifferentialUP
  ContinuousMultilinearSealed ContinuousMultilinearOne.
From GT2001 Require Import PotentialMorreyMollification.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From MK2 Require Import VectorSobolevTrace EllipticOperators NegativeNorms Ellipticity ComparisonLoneEstimate
  DecayCommonComparisonFamily DecayCommonLargeHessian DecayComparisonStationaryEnergy DecayComparisonSobolevRestriction
  DecayMeanBarycentreAction DecayBarycentreCoefficientBounds ComparisonHessianRemainder DecaySetupScalars DecayExcess
  Section8LemmaSetting Section8GradientL2 Section8Lemma Section8TiltMeasures Section8HoleEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMeanComparisonStationaryFamily.
Variables (R : realType) (k l Q : nat).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm HP).
Local Notation HN := (inner_norm_real_norm HP).
Local Notation Hessian := (S_m H R^o 2).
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
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation lp r p F := (finite_total_scalar_lp_norm (measure_restrict Leb (U r)) (p:R)%:E F).
Local Notation DD r := (@distribution_space R (E m) (E l) (N m) (N l) (GN m) (GN l) (U r) (hU r)).
Local Notation Act r := (@mk2_6_2_L_action R m l (U r) (hU r) (U r)).
Local Notation Neg r := (@mk2_6_6_negative_norm R m l (U r) (hU r) 0 +oo).
Local Notation W12 r := (@mk2_6_2_vector_w1p R m l (U r) (hU r) 2).
Local Notation Solution Gamma0 Gamma dPhi dG r :=
  (@mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG r (U r) (hU r)).
Local Notation threshold := (sval (cid (@mk2_6_14_lone_nonlinear_comparison R k l))).
Local Notation Diff D F := (fun x : X m => NH (D x-F x)).

Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o NH NS HN GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS HN GS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS HN GS).
Local Notation laws j := (@ContinuousMultilinear.laws R j H R^o NH NS HN GS).

Definition mk2_9_23_comparison_integrand_differentials (dG : H -> Hom H R^o) (Hess : H -> Hessian) :=
  exists (G : H -> R^o) (D : forall j, H -> Z j),
    norm_class_all_orders HN GS setT G /\
    (forall j z, has_norm_higher_differential NH ev ZN setT G j z (D j z)) /\
    (forall z, dG z = continuous_multilinear_one_operator (laws 1%N) (D 1%N z)) /\
    forall z t, Hess z t = ev 2%N [ffun j => tnth t j] (D 2%N z).

Theorem mk2_9_23_stationary_mean_comparison :
  exists (kappa C Gamma0 : R) (Gamma : nat -> R) (K : R -> R) (dPhi dG : H -> Hom H R^o) (Hess : H -> Hessian),
    @mk2_9_23_common_area_comparison_data R k l kappa C Gamma0 Gamma K dPhi dG Hess /\
    (forall z, NH z <= kappa -> dPhi z=dG z) /\
    mk2_9_23_comparison_integrand_differentials dG Hess /\
    forall (W : set (X n)) (V : set (Loc W) -> \bar R) (T : GA) (p : Hom (E n) (E m))
      (f : X m -> menne_multiple_point_space (X l) Q) (g : X m -> X l) (r0 Lambda delta gamma eps Gamma8 cstar : R),
      (2 <= m)%N -> 0 < eps -> 0 <= Lambda <= kappa -> cp <= cstar -> cstar*Lambda <= 1/16 -> 0 <= gamma <= 1 ->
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
      exists (v : R -> X m -> X l) (F : R -> X m -> H),
        (forall r, 0 < r -> Solution Gamma0 Gamma dPhi dG r g (v r) (F r)) /\
        forall s rho, 0 < s -> (2:R)^+15*s < r0 -> (rho = s \/ rho = 2*s) ->
          let r := 32*rho in let b := 64*s in let a := 4096*s in
          exists S : DD b, Act b dG (F a) S /\ (0 <= Neg b S < +oo)%E /\
          lp r 2 (Diff (F a) (Du r (v r))) <= 3*lp b 2 (Diff (F a) (Du a (v a))) /\
          (s^+m.+1)^-1*lp s 1 (fun x => N l (g x-v r x)) <=
            64*K C*Num.max 1 (17*C)*(s^+m)^-1*(fine (Neg b S)+(lp b 2 (Diff (F a) (Du a (v a))))^+2).
Proof.
have [kappa [C [Gamma0 [Gamma [K [dPhi [dG [Hess [G [E whole]]]]]]]]]] :=
  @mk2_9_23_common_area_comparison_family_with_derivatives R k l.
have [source [smooth [jet [dG_eq [Hess_eq agreement]]]]] := whole.
exists kappa,C,Gamma0,Gamma,K,dPhi,dG,Hess; split; first exact source.
split; first exact agreement.
split; first by exists G,E; do 3 split=> //.
have [kappa_range [C0 [G0 [Gpos [K0 [close [Hess_lip [derivative [actual [origin family]]]]]]]]]] := source.
move=> W V T p f g r0 Lambda delta gamma eps Gamma8 cstar dim eps0 /andP[Lambda0 LambdaK] cp_star small gamma_range g0 lip
  local_V stationary included tilt_bound gradient mu cyl bad X0 holes eL egamma.
have [v [F [dirichlet compare]]] := family g Lambda (andb_true_intro (conj Lambda0 LambdaK)) lip.
exists v,F; split=> //.
move=> s rho s0 scale rho_scale r b a.
have positive : 0 < 128*s by rewrite mulr_gt0 ?ltr0n.
have large_scale : 256*(128*s)<r0.
  have pow8 : (2:R)^+8 = 256 by rewrite -natrX.
  have pow7 : (2:R)^+7 = 128 by rewrite -natrX.
  by rewrite -pow8 -pow7 mulrA -exprD.
have a0 : 0 < a by rewrite /a mulr_gt0 ?ltr0n.
have b0 : 0 < b by rewrite /b mulr_gt0 ?ltr0n.
have Gamma80 : 0 <= Gamma8 := le_trans ler01 gradient.1.
have [tau_range bounds] := @mk2_9_12_stationary_comparison_gradient_energy R m l Q W V T p f g
  Gamma8 Lambda delta gamma r0 (128*s) eps dim positive large_scale eps0 local_V stationary included tilt_bound gradient holes.
have radius : (32:R)*(128*s)=a by rewrite /a; ring.
have ball t : O m t=U t.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
rewrite radius (ball a) in bounds.
have large_data := dirichlet a a0.
have ordinary := large_data.2.2.2.2.2.2.1.
have sobolev := large_data.2.1.
have H_bound := @mk2_9_23_large_comparison_hessian_from_tilt R k l s Gamma0 Gamma8 _ eps Lambda gamma cstar Gamma dPhi dG g (v a) (F a)
  s0 Lambda0 cp_star small (ltW G0) (ltW (Gpos 2%N)) Gamma80 large_data g0 lip origin
  (bounds (F a) ordinary sobolev.2.2.2.1) (andP tau_range).2 eL egamma.
have rival : W12 b g (F a).
  apply: (@mk2_9_23_comparison_sobolev_restriction R m l b a _ 2 g (F a) (ler1n R 2) sobolev).
  by rewrite /b /a ler_pM2r ?ler_nat.
have [_ [threshold_range _]] := svalP (cid (@mk2_6_14_lone_nonlinear_comparison R k l)).
have threshold1 : 0 <= threshold < 1.
  have [pos cap] := andP threshold_range.
  by rewrite (ltW pos); apply: le_lt_trans cap _; rewrite ltr_pdivrMr ?ltr0n ?mul1r ?ltr1n.
have [Hess_bound _] := @mk2_9_19_barycentre_coefficient_bounds R m l dG Hess threshold C
  threshold1 (ltW C0) origin close Hess_lip derivative.
have [avg [_ [avg_bound [_ segment]]]] := @mk2_6_14_borel_hessian_remainder R m l dG Hess 2 C
  (ler0n R 2) (ltW C0) Hess_bound Hess_lip derivative.
have L z z' t : `|dG z t-dG z' t| <= 2*NH (z-z')*NH t.
  rewrite (segment z' z t) mulrAC.
  exact: (@elliptic_form_value_bound R H NH HN (avg (z',z-z')) 2 (avg_bound (z',z-z')) t (z-z')).
have [S [action finite]] := @mk2_9_23_finite_barycentre_action R m l b g (F a) dG 2 b0 rival (ler0n R 2) origin L.
have fin_num : Neg b S \is a fin_num by rewrite (ge0_fin_numE (andP finite).1) (andP finite).2.
have value : Neg b S=(fine (Neg b S))%:E := esym (fineK fin_num).
have defect_bound : (Neg b S <= (fine (Neg b S))%:E)%E by rewrite -value.
have [energy mean] := compare s rho gamma (fine (Neg b S)) S s0 rho_scale gamma_range (fine_ge0 (andP finite).1)
  action defect_bound H_bound.
by exists S; split=> //; split=> //; split.
Qed.

End DecayMeanComparisonStationaryFamily.
