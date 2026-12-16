(** Kolasiński, Lemma 9.23. Use the actual larger solution
    on the ball of radius 4096s, with the estimate from 9.12
    on the ball of radius 256s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormRegularity
  NormDifferentialUP CurrentMapDifferential RegularityStatement ContinuousMultilinearSealed
  CoveringFamilyUP MetricClosedBalls Distributions SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  EuclideanLebesgueDimensions MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere
  TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace EllipticOperators Ellipticity NegativeNorms ComparisonLoneEstimate
  DecayMeanComparison DecayComparisonRestriction DecayComparisonGradientLipschitz
  DecayComparisonSobolevRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMeanComparisonAtScale.
Variables (R : realType) (n k : nat).
Local Notation m := n.+1.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R k).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation U r := [set x : T | NX (x-0) < r].
Local Notation V r := (@metric_open_ball R [the metricType R of T] (0%R:T) r).
Local Notation B r := (@metric_closed_ball R [the metricType R of T] (0%R:T) r).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation N r p f := (finite_total_scalar_lp_norm (mu r) p%:E f).
Local Notation W r := (@mk2_6_2_vector_w1p R m k (U r) (hU r) 2).
Local Notation Act r := (@mk2_6_2_L_action R m k (U r) (hU r) (U r)).
Local Notation Trace r := (@mk2_6_16_vector_w1p_zero_trace R m k (U r) (hU r) 2).
Local Notation DD r := (@distribution_space R X Y NX NY GX GY (U r) (hU r)).
Local Notation Neg r := (@mk2_6_6_negative_norm R m k (U r) (hU r) 0 +oo).
Local Notation grad_error D E := (fun x : T => NH (D x-E x)).
Local Notation diff g u := (fun x : T => NY (g x-u x)).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Local Notation Lap := (@mk2_6_5_laplacian_form R m k).
Local Notation eps := (sval (cid (@mk2_6_14_lone_nonlinear_comparison R n k))).
Local Notation D r w := (@current_map_differential R m k (U r) w).
Local Notation jet r w := (@regularity_jet R m Y _ JP (U r) w 2%N).
Local Notation jet_norm := (@ContinuousMultilinear.norm R 2%N X Y NX NY GX GY).

Theorem mk2_9_23_mean_comparison_at_scale :
  exists Gamma : R -> R, (forall a, 0 <= a -> 0 < Gamma a) /\
  forall (s rho Lambda gamma defect : R) (dF : H -> Hom H R^o) (Hess : H -> S_m H R^o 2)
    (u g w : X -> Y) (F G Glarge : X -> H) (S : DD (64*s)),
  let r := 32*rho in let b := 64*s in let a := 4096*s in
  0 < s -> (rho = s \/ rho = 2*s) -> 0 <= Lambda -> 0 <= gamma <= 1 -> 0 <= defect ->
  (forall z, (op (Hess z-Lap)%R <= eps%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (Lambda*NH (z-z'))%:E)%E) ->
  (forall t, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential NH (fun z : R^o => `|z|) setT (fun q => dF q t) z (L z)) /\
    forall z s, L z s = elliptic_form_value (Hess z) s t) ->
  W r u F -> W r g G -> W a g Glarge -> W a w (D a w) ->
  measure_almost_everywhere (mu r) [set x : T | has_norm_differential NX NY setT g x (G x)] ->
  measure_almost_everywhere (mu a) [set x : T | has_norm_differential NX NY setT g x (Glarge x)] ->
  Trace r (fun x => u x-g x) (fun x => F x-G x) ->
  Act r dF F 0 -> Act a dF (D a w) 0 -> Act b dF Glarge S ->
  (Neg b S <= defect%:E)%E ->
  (forall z Dz, W r z Dz -> Act r dF Dz 0 -> N r 2 (grad_error F G) <= 3*N r 2 (grad_error G Dz)) ->
  norm_class_all_orders GX GY (U a) w ->
  (forall z, B (256*s) z -> a*jet_norm (jet a w z) <= gamma/Num.sqrt (8 * m%:R)) ->
  N r 2 (grad_error Glarge F) <= 3*N b 2 (grad_error Glarge (D a w)) /\
  (s^+m.+1)^-1*N s 1 (diff g u) <=
    64*Gamma Lambda*Num.max 1 (17*Lambda)*(s^+m)^-1*(defect+(N b 2 (grad_error Glarge (D a w)))^+2).
Proof.
have [Gamma [Gamma_pos source]] := @mk2_9_23_mean_comparison_of_dirichlet_pair R n k.
exists Gamma; split=> //.
move=> s rho Lambda gamma defect dF Hess u g w F G Glarge S r b a s0 rho_value Lambda0 gamma_range defect0
  close lip hessian Wu Wg Wbig Ww d_g d_big trace act_u act_w act_g defect_bound energy smooth higher.
have nested : b <= a by rewrite /b /a ler_pM2r ?ler_nat.
have [small_w [stationary derivative]] := @mk2_9_23_restrict_smooth_comparison R m k w dF a b nested smooth Ww act_w.
have small_g := @mk2_9_23_comparison_sobolev_restriction R m k b a nested 2 g Glarge (ler1n R 2) Wbig.
have d_small : measure_almost_everywhere (mu b) [set x : T | has_norm_differential NX NY setT g x (Glarge x)].
  apply/(@restricted_almost_everywhere_iff R T Leb (U b) _).
  have h := (@restricted_almost_everywhere_iff R T Leb (U a) _).1 d_big.
  apply: (@measure_almost_everywhere_mono R T Leb measure_Leb _ _ _ h)=> x hx xb.
  exact: hx (lt_le_trans xb nested).
have equal t : V t = U t.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
have smooth_V : norm_class_all_orders GX GY (V a) w by rewrite equal.
have higher_V z : B (256*s) z ->
    a*jet_norm (@regularity_jet R m Y _ JP (V a) w 2%N z) <= gamma/Num.sqrt (8 * m%:R).
  by rewrite equal; exact: higher.
have [Lw [Lw0 [Lw_cap gradient]]] := @mk2_9_23_larger_solution_gradient_at_scale R m k s gamma w
  (ltn0Sn n) s0 gamma_range smooth_V higher_V.
rewrite !equal in gradient.
have on_ball x : U b x -> B b x.
  move=> hx; change (is_true (NX (0-x) <= b)).
  by rewrite -[0-x]opprB inner_normN; exact: ltW hx.
exact: (@source s rho Lambda Lw defect dF Hess u g w F G Glarge (D a w) S
  s0 rho_value Lambda0 Lw0 Lw_cap defect0 close lip hessian Wu Wg small_g small_w d_g d_small
  trace act_u stationary act_g defect_bound energy derivative
  (fun x y hx hy => gradient x y (on_ball x hx) (on_ball y hy))).
Qed.

End DecayMeanComparisonAtScale.
