(** Kolasiński, Lemmas 9.12 and 9.23. Keep the Sobolev and
    Dirichlet comparison data of the solutions furnished by
    7.6, together with the Hessian of their common integrand. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness RealNormUP NormRegularity
  NormDifferentialUP NormDifferentialDirectional NormHigherDifferentialUP NormHigherDifferentialFirst
  ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearOne EuclideanLebesgueDimensions MeasureRestriction MeasureAlmostUP
  TotalScalarLpFiniteSeminorm CurrentMapDifferential CoveringFamilyUP MetricClosedBalls
  HoStatement HoQualitative RealPower EuclideanHomOperator NormMetric SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms MeasureIntegralUP SummableRealFunctionUP.
From MK2 Require Import AreaApproximation AreaIntegrand AreaIntegrandOrigin AreaSchauderFinalEstimate VectorSobolevTrace
  EllipticOperators Ellipticity ComparisonLoneEstimate DecayComparisonHessian.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonFamilyData.
Variables (R : realType) (n k : nat).
Local Notation m := n.+1.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R k).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space IP).
Local Notation TH := (inner_metric_space HP).
Local Notation onorm := (@euclidean_operator_norm R m k).
Local Notation TO := (real_norm_metric_space (@euclidean_operator_norm_is_norm R m k)).
Local Notation U r := (@metric_open_ball R T 0 r).
Local Notation B r := (@metric_closed_ball R T 0 r).
Local Notation hU r := (@ho_open_ball_interior R m (0:T) r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation N r f := (finite_total_scalar_lp_norm (mu r) (2:R)%:E (fun x : T => NH (f x))).
Local Notation W r := (@mk2_6_2_vector_w1p R m k (U r) (hU r) 2).
Local Notation Tr r := (@mk2_6_16_vector_w1p_zero_trace R m k (U r) (hU r) 2).
Local Notation Act r := (@mk2_6_2_L_action R m k (U r) (hU r) (U r)).
Local Notation D r u := (@current_map_differential R m k (U r) u).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 NS 2).
Local Notation Lap := (@mk2_6_5_laplacian_form R m k).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o NH NS GH GS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS GH GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS GH GS).
Local Notation hZ j := (@ContinuousMultilinear.laws R j H R^o NH NS GH GS).
Local Notation first F z := (continuous_multilinear_one_operator (hZ 1%N) (F 1%N z)).
Local Notation threshold := (sval (cid (@mk2_6_14_lone_nonlinear_comparison R n k))).
Local Notation Phi := (@mk2_7_2_area_integrand R m k).

Definition mk2_9_23_area_comparison_family_data (kappa epsilon C Gamma0 : R) (Gamma : nat -> R)
    (dPhi dG : H -> Hom H R^o) (Hess : H -> S_m H R^o 2) :=
    0 < kappa <= 1 /\ 0 < epsilon < Num.min (1/2) threshold /\ 0 < C /\
    0 < Gamma0 /\ (forall j, 0 < Gamma j) /\
    (forall z, (op (Hess z-Lap)%R <= epsilon%:E)%E) /\
    (forall z z', (op (Hess z-Hess z')%R <= (C*NH (z-z'))%:E)%E) /\
    (forall t, exists L : H -> Hom H R^o,
      (forall z, has_norm_differential NH NS setT (fun q => dG q t) z (L z)) /\
      forall z v, L z v = elliptic_form_value (Hess z) v t) /\
    (forall z, has_norm_differential NH NS setT Phi z (dPhi z)) /\ dG 0 = 0 /\
    forall r (g : X -> Y) lambda, 0 < r -> 0 <= lambda <= kappa ->
      (forall x y, NY (g x-g y) <= lambda*NX (x-y)) ->
      exists (u : X -> Y) (Fg : X -> H),
        norm_class_all_orders GX GY (U r) u /\
        W r g Fg /\ W r u (D r u) /\
        Tr r (fun x => u x-g x) (fun x => D r u x-Fg x) /\
        Act r dG (D r u) 0 /\
        (forall w Fw, W r w Fw -> Act r dG Fw 0 ->
          N r (fun x => D r u x-Fg x) <= 3*N r (fun x => Fg x-Fw x)) /\
        measure_almost_everywhere (mu r) [set x : T | has_norm_differential NX NY setT g x (Fg x)] /\
        (forall theta, is_elliptic_system_test (U (r/4)) theta ->
          is_measure_integral Leb (real_total_integrand (fun x => dPhi (D r u x)
            (@current_map_differential R m k setT theta x))) 0%E) /\
        (@ho_scaled_norm R T TH NH (D r u) (B (r/4)) r (1/2) <=
          (Gamma0*real_power r (-(m%:R/2))*N r Fg)%:E)%E /\
        (@ho_scaled_norm R T TO onorm (D r u) (B (r/4)) r (1/2) <=
          (Gamma0*real_power r (-(m%:R/2))*N r Fg)%:E)%E /\
        forall j, (mk2_7_6_sixteenth_ball_sum u (0%R:T) r j <=
          (Gamma j*real_power r (-(m%:R/2))*N r Fg)%:E)%E.

Theorem mk2_9_23_area_comparison_family_with_derivatives :
  exists (kappa epsilon C Gamma0 : R) (Gamma : nat -> R) (dPhi dG : H -> Hom H R^o)
      (Hess : H -> S_m H R^o 2) (G : H -> R^o) (E : forall j, H -> Z j),
    mk2_9_23_area_comparison_family_data kappa epsilon C Gamma0 Gamma dPhi dG Hess /\
    norm_class_all_orders GH GS setT G /\
    (forall j z, has_norm_higher_differential NH ev ZN setT G j z (E j z)) /\
    (forall z, dG z = first E z) /\
    (forall z t, Hess z t = ev 2%N [ffun j => tnth t j] (E 2%N z)) /\
    forall z, NH z <= kappa -> dPhi z = dG z.
Proof.
have [kappa [epsilon [Gamma0 [G [F [E [Gamma data]]]]]]] := @mk2_7_6_smooth_area_approximation R n k.
have [kappa_range [epsilon_range [Gamma00 [Gamma_pos [smooth_G [differentials [agreement [diagonal [lip solutions]]]]]]]]] := data.
have [C [C0 hC]] := lip.
have [Hess [Hess_slots [close [Hess_lip slots]]]] := @mk2_9_23_comparison_hessian_with_slots R m k G E epsilon C
  (ltW (andP epsilon_range).1) (fun j z => (differentials j z).2) diagonal hC.
have actual z : has_norm_differential NH NS setT Phi z (first F z).
  exact: ((@norm_higher_differential_first R H R^o NH NS GH GS Z ev ZN (fun j => hZ j) setT Phi z (F 1%N z)).1
    (differentials 1%N z).1).
have at_zero : first E 0 = 0.
  have [_ [origin _]] := @mk2_7_3_area_origin_differentials R n k.
  have inside : NH 0 <= kappa by rewrite inner_norm0; exact: ltW (andP kappa_range).1.
  rewrite -(agreement 1%N 0 inside).
  exact: (@norm_differential_unique R H R^o NH NS GH GS setT Phi 0 (first F 0) 0 (actual 0) origin).
exists kappa, epsilon, C, Gamma0, Gamma, (fun z => first F z), (fun z => first E z), Hess, G, E.
split; last first.
  split; first exact smooth_G.
  split; first by move=> j z; exact: (differentials j z).2.
  split; first by [].
  split; first exact Hess_slots.
  by move=> z hz; rewrite (agreement 1%N z hz).
split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //.
move=> r g lambda r0 lambda_range g_lip.
have [u [Fg [solution [differential [_ [area [first_H [first_op higher]]]]]]]] := solutions r g lambda r0 lambda_range g_lip.
have [smooth [sobolev_g [sobolev_u [trace [stationary compare]]]]] := solution.
by exists u, Fg; repeat first [assumption | split].
Qed.

Theorem mk2_9_23_area_comparison_family :
  exists (kappa epsilon C Gamma0 : R) (Gamma : nat -> R) (dPhi dG : H -> Hom H R^o) (Hess : H -> S_m H R^o 2),
    mk2_9_23_area_comparison_family_data kappa epsilon C Gamma0 Gamma dPhi dG Hess.
Proof.
have [kappa [epsilon [C [Gamma0 [Gamma [dPhi [dG [Hess [G [E [data _]]]]]]]]]]] :=
  mk2_9_23_area_comparison_family_with_derivatives.
by exists kappa,epsilon,C,Gamma0,Gamma,dPhi,dG,Hess.
Qed.

End DecayComparisonFamilyData.
