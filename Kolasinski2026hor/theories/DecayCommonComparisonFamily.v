(** Kolasiński, Lemmas 9.12 and 9.23. Choose a single family
    of comparison solutions for the fixed barycentre and area
    integrand. Use its members at 32 rho and 4096 s in the
    mean comparison, retaining their original boundary data. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormRegularity RegularityStatement CurrentMapDifferential EuclideanLebesgueDimensions
  MeasureRestriction MeasureAlmostUP MeasureIntegralUP SummableRealFunctionUP TotalScalarLpFiniteSeminorm
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms ContinuousMultilinearSealed
  ContinuousMultilinearOne NormHigherDifferentialUP
  HoQualitative HoStatement EuclideanHomOperator CoveringFamilyUP MetricClosedBalls Distributions RealPower.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace EllipticOperators Ellipticity NegativeNorms
  AreaIntegrand AreaSchauderFinalEstimate ComparisonLoneEstimate DecayComparisonFamilyData DecayMeanComparisonAtScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCommonComparisonFamily.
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
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation O := (@euclidean_operator_norm R m k).
Local Notation TO := (real_norm_metric_space (@euclidean_operator_norm_is_norm R m k)).
Local Notation U r := [set x : T | NX (x-0) < r].
Local Notation M r := (@metric_open_ball R [the metricType R of T] (0%R:T) r).
Local Notation B r := (@metric_closed_ball R [the metricType R of T] (0%R:T) r).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure A := (measure_restrict Leb A).
Local Notation N A p f := (finite_total_scalar_lp_norm (measure A) p%:E f).
Local Notation W A hA := (@mk2_6_2_vector_w1p R m k A hA 2).
Local Notation Tr A hA := (@mk2_6_16_vector_w1p_zero_trace R m k A hA 2).
Local Notation Act A hA := (@mk2_6_2_L_action R m k A hA A).
Local Notation DD r := (@distribution_space R X Y NX NY GX GY (U r) (hU r)).
Local Notation Neg r := (@mk2_6_6_negative_norm R m k (U r) (hU r) 0 +oo).
Local Notation D A f := (@current_map_differential R m k A f).
Local Notation jet f r := (@regularity_jet R m Y _ JP (U r) f 2%N).
Local Notation jet_norm := (@ContinuousMultilinear.norm R 2%N X Y NX NY GX GY).
Local Notation err F G := (fun x : T => NH (F x-G x)).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun z : R^o => `|z|) 2).
Local Notation Lap := (@mk2_6_5_laplacian_form R m k).
Local Notation eps := (sval (cid (@mk2_6_14_lone_nonlinear_comparison R n k))).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o NH NS GH GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS GH GS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS GH GS).
Local Notation laws j := (@ContinuousMultilinear.laws R j H R^o NH NS GH GS).
Local Notation first E x := (continuous_multilinear_one_operator (laws 1%N) (E 1%N x)).

Definition mk2_9_23_comparison_solution_data
    (Gamma0 : R) (Gamma : nat -> R) (dPhi dG : H -> Hom H R^o) (r : R)
    (A : set T) (hA : forall x, A x -> norm_domain_interior NX A x) (g v : X -> Y) (F : X -> H) :=
  norm_class_all_orders GX GY A v /\
  W A hA g F /\ W A hA v (D A v) /\
  Tr A hA (fun x => v x-g x) (fun x => D A v x-F x) /\ Act A hA dG (D A v) 0 /\
  (forall w Fw, W A hA w Fw -> Act A hA dG Fw 0 -> N A 2 (err (D A v) F) <= 3*N A 2 (err F Fw)) /\
  measure_almost_everywhere (measure A) [set x : T | has_norm_differential NX NY setT g x (F x)] /\
  (forall theta, is_elliptic_system_test (M (r/4)) theta ->
    is_measure_integral Leb (real_total_integrand (fun x => dPhi (D A v x) (D setT theta x))) 0%E) /\
  (@ho_scaled_norm R T TO O (D A v) (B (r/4)) r (1/2) <=
    (Gamma0*real_power r (-(m%:R/2))*N A 2 (fun x => NH (F x)))%:E)%E /\
  forall j, (mk2_7_6_sixteenth_ball_sum v (0%R:T) r j <=
    (Gamma j*real_power r (-(m%:R/2))*N A 2 (fun x => NH (F x)))%:E)%E.

Definition mk2_9_23_common_area_comparison_data (kappa C Gamma0 : R) (Gamma : nat -> R) (K : R -> R)
    (dPhi dG : H -> Hom H R^o) (Hess : H -> S_m H R^o 2) :=
  0 < kappa <= 1 /\ 0 < C /\ 0 < Gamma0 /\ (forall j, 0 < Gamma j) /\ 0 < K C /\
  (forall z, (op (Hess z-Lap)%R <= eps%:E)%E) /\
  (forall z z', (op (Hess z-Hess z')%R <= (C*NH (z-z'))%:E)%E) /\
  (forall t, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential NH (fun z : R^o => `|z|) setT (fun q => dG q t) z (L z)) /\
    forall z v, L z v = elliptic_form_value (Hess z) v t) /\
  (forall z, has_norm_differential NH (fun z : R^o => `|z|) setT (@mk2_7_2_area_integrand R m k) z (dPhi z)) /\
  dG 0 = 0 /\
  forall (g : X -> Y) lambda, 0 <= lambda <= kappa ->
    (forall x y, NY (g x-g y) <= lambda*NX (x-y)) ->
    exists (v : R -> X -> Y) (F : R -> X -> H),
    (forall r, 0 < r -> @mk2_9_23_comparison_solution_data Gamma0 Gamma dPhi dG r (U r) (hU r) g (v r) (F r)) /\
    forall (s rho gamma defect : R) (S : DD (64*s)),
      let r := 32*rho in let b := 64*s in let a := 4096*s in
      0 < s -> (rho = s \/ rho = 2*s) -> 0 <= gamma <= 1 -> 0 <= defect ->
      Act (U b) (hU b) dG (F a) S -> (Neg b S <= defect%:E)%E ->
      (forall z, B (256*s) z -> a * jet_norm (jet (v a) a z) <= gamma/Num.sqrt (8 * m%:R)) ->
      N (U r) 2 (err (F a) (D (U r) (v r))) <= 3*N (U b) 2 (err (F a) (D (U a) (v a))) /\
      (s^+m.+1)^-1*N (U s) 1 (fun x => NY (g x-v r x)) <=
        64*K C*Num.max 1 (17*C)*(s^+m)^-1*(defect+(N (U b) 2 (err (F a) (D (U a) (v a))))^+2).

Theorem mk2_9_23_common_area_comparison_family_with_derivatives :
  exists (kappa C Gamma0 : R) (Gamma : nat -> R) (K : R -> R) (dPhi dG : H -> Hom H R^o)
    (Hess : H -> S_m H R^o 2) (G : H -> R^o) (E : forall j, H -> Z j),
  mk2_9_23_common_area_comparison_data kappa C Gamma0 Gamma K dPhi dG Hess /\
  norm_class_all_orders GH GS setT G /\
  (forall j z, has_norm_higher_differential NH ev ZN setT G j z (E j z)) /\
  (forall z, dG z = first E z) /\
  (forall z t, Hess z t = ev 2%N [ffun j => tnth t j] (E 2%N z)) /\
  forall z, NH z <= kappa -> dPhi z = dG z.
Proof.
have [kappa [epsilon [C [Gamma0 [Gamma [dPhi [dG [Hess [G [E [source smooth_data]]]]]]]]]]] :=
  @mk2_9_23_area_comparison_family_with_derivatives R n k.
have [kappa_range [eps_range [C0 [Gamma00 [Gamma_pos [close [Hess_lip [derivative [area_diff [zero solutions]]]]]]]]]] := source.
have [K [K_pos compare]] := @mk2_9_23_mean_comparison_at_scale R n k.
have close_eps z : (op (Hess z-Lap)%R <= eps%:E)%E.
  apply: le_trans (close z) _; rewrite lee_fin.
  have cap : Num.min (1/2) eps <= eps by rewrite ge_min lexx orbT.
  exact: ltW (lt_le_trans (andP eps_range).2 cap).
exists kappa,C,Gamma0,Gamma,K,dPhi,dG,Hess,G,E; split; last exact smooth_data.
split=> //; split=> //; split=> //; split=> //.
split; first exact: K_pos C (ltW C0).
split=> //; split=> //; split=> //; split=> //; split=> //.
move=> g lambda lambda_range g_lip.
have choose r : exists p : (X -> Y)*(X -> H), 0 < r ->
    @mk2_9_23_comparison_solution_data Gamma0 Gamma dPhi dG r (U r) (hU r) g p.1 p.2.
  case: (ltP 0 r)=> r0; last by exists ((fun _ => 0),(fun _ => 0)).
  have [v [F [smooth [Wg [Wv [trace [stationary [energy [d_g [area [_ [op_bound higher]]]]]]]]]]]] :=
    solutions r g lambda r0 lambda_range g_lip.
  have metric_data : @mk2_9_23_comparison_solution_data Gamma0 Gamma dPhi dG r (M r)
      (@ho_open_ball_interior R m (0:T) r) g v F.
    by repeat first [assumption | split].
  have transport (A : set T) (hA : forall x, A x -> norm_domain_interior NX A x) : A=U r ->
    @mk2_9_23_comparison_solution_data Gamma0 Gamma dPhi dG r A hA g v F ->
    @mk2_9_23_comparison_solution_data Gamma0 Gamma dPhi dG r (U r) (hU r) g v F.
    move=> e; subst A; by have -> : hA=hU r by apply: Prop_irrelevance.
  have e : M r = U r.
    by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
  by exists (v,F)=> _; exact: (@transport _ _ e metric_data).
have [p p_data] := choice choose.
exists (fun r => (p r).1),(fun r => (p r).2); split=> //.
move=> s rho gamma defect S r b a s0 rho_value gamma_range defect0 action defect_bound high.
have rho0 : 0 < rho by case: rho_value=> -> //; rewrite mulr_gt0 ?ltr0n.
have r0 : 0 < r by rewrite /r mulr_gt0 ?ltr0n.
have a0 : 0 < a by rewrite /a mulr_gt0 ?ltr0n.
have [smooth_s [Wg_s [Wv_s [trace_s [action_s [energy_s [d_s _]]]]]]] := p_data r r0.
have [smooth_a [Wg_a [Wv_a [_ [action_a [_ [d_a _]]]]]]] := p_data a a0.
exact: (@compare s rho C gamma defect dG Hess (p r).1 g (p a).1 (D (U r) (p r).1) (p r).2 (p a).2 S
  s0 rho_value (ltW C0) gamma_range defect0 close_eps Hess_lip derivative Wv_s Wg_s Wg_a Wv_a d_s d_a trace_s
  action_s action_a action defect_bound energy_s smooth_a high).
Qed.

Theorem mk2_9_23_common_area_comparison_family :
  exists (kappa C Gamma0 : R) (Gamma : nat -> R) (K : R -> R)
      (dPhi dG : H -> Hom H R^o) (Hess : H -> S_m H R^o 2),
    mk2_9_23_common_area_comparison_data kappa C Gamma0 Gamma K dPhi dG Hess.
Proof.
have [kappa [C [Gamma0 [Gamma [K [dPhi [dG [Hess [G [E [data _]]]]]]]]]]] :=
  mk2_9_23_common_area_comparison_family_with_derivatives.
by exists kappa,C,Gamma0,Gamma,K,dPhi,dG,Hess.
Qed.

End DecayCommonComparisonFamily.
