(** Kolasiński, Lemmas 9.12 and 9.22. Retain the Dirichlet
    conditions and the printed derivative bound for the same
    comparison map, with one modified equation at all radii. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals ereal ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormRegularity NormDifferentialUP
  EuclideanHomOperator MetricClosedBalls CoveringFamilyUP CurrentMapDifferential HoQualitative LipschitzUP
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm RegularityStatement
  MeasureAlmostUP MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import AreaIntegrand DecaySetupScalars DecayComparisonSolution DecayDirichletBallData.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayDirichletComparisonAtScale.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation HForm := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm HForm).
Local Notation onorm := (@euclidean_operator_norm R m l).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation U r := [set x : X m | N m (x-0) < r].
Local Notation V r := (@metric_open_ball R (X m) 0 r).
Local Notation C r := (@metric_closed_ball R (X m) 0 r).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation hV r := (@ho_open_ball_interior R m 0 r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation length F := (fun x : X m => NH (F x)).
Local Notation energy r F := (finite_total_scalar_lp_norm (mu r) (2:R)%:E (length F)).
Local Notation Du r u := (@current_map_differential R m l (U r) u).
Local Notation D2u r u := (@regularity_jet R m (E l) _ (IP l) (U r) u 2%N).
Local Notation jetnorm := (@ContinuousMultilinear.norm R 2%N (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation Phi := (@mk2_7_2_area_integrand R m l).
Local Notation cp := (@mk2_9_2_pinning_constant R m).
Local Notation Delta Gamma0 Gamma2 Gamma8 := (@mk2_9_2_comparison_derivative_constant R m Gamma0 Gamma2 Gamma8).
Local Notation DData U hU := (@mk2_9_22_dirichlet_comparison_data R m l U hU).

Theorem mk2_9_22_dirichlet_comparison_at_scale :
  exists (kappa Gamma0 Gamma2 : R) (Dphi dG : H -> Hom H R^o),
    0 < kappa <= 1 /\ 0 < Gamma0 /\ 0 < Gamma2 /\
    (forall z, has_norm_differential NH abs setT Phi z (Dphi z)) /\
    forall s (g : X m -> X l) Lambda Gamma8 tau eps gamma cstar,
      0 < s -> 0 <= Lambda -> Lambda <= kappa -> cp <= cstar -> cstar*Lambda <= 1/16 ->
      g 0=0 -> (forall x y, N l (g x-g y) <= Lambda*N m (x-y)) -> 0 <= Gamma8 -> tau <= eps ->
      (forall Fg, measure_almost_everywhere (mu (32*s))
        [set x : X m | has_norm_differential (N m) (N l) setT g x (Fg x)] ->
        total_scalar_lp (mu (32*s)) (2:R)%:E (length Fg) ->
        energy (32*s) Fg <= Gamma8*real_power (256*s) (m%:R/2)*tau) ->
      Delta Gamma0 Gamma2 Gamma8*eps <= Lambda ->
      Delta Gamma0 Gamma2 Gamma8*eps <= gamma/Num.sqrt (8 * m%:R) ->
      exists (u : X m -> X l) (Fg : X m -> H),
        DData (U (32*s)) (hU (32*s)) g u Fg dG /\
        (forall x y, C (4*s) x -> C (2*s) y ->
          onorm (Du (32*s) u x)+(32*s)*jetnorm (D2u (32*s) u y) <= Delta Gamma0 Gamma2 Gamma8*tau) /\
        (Delta Gamma0 Gamma2 Gamma8*tau <= Delta Gamma0 Gamma2 Gamma8*eps <= Lambda) /\
        (forall x, C (4*s) x -> onorm (Du (32*s) u x) <= gamma/Num.sqrt (8 * m%:R)) /\
        (forall x, C (4*s) x -> onorm (Du (32*s) u x) <= Lambda) /\
        is_metric_lipschitz_bound (C (4*s)) u Lambda.
Proof.
have [kappa [Gamma0 [Gamma2 [Dphi [dG [kappa_range [G0 [G2 [actual solve]]]]]]]]] :=
  @mk2_9_12_comparison_solution_dirichlet_data R k l.
exists kappa, Gamma0, Gamma2, Dphi, dG; split=> //; split=> //; split=> //; split=> //.
move=> s g Lambda Gamma8 tau eps gamma cstar s0 Lambda0 small_kappa cp_star small centred lip Gamma80 tilt_eps energy_g eps_Lambda eps_slope.
have equal t : V t=U t.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
have [u [Fg [smooth [trace [stationary [_ [derivatives [tol [slope [_ [sob_g [sob_u [ordinary compare]]]]]]]]]]]]] :=
  solve s g Lambda Gamma8 tau eps gamma cstar s0 Lambda0 small_kappa cp_star small centred lip Gamma80 tilt_eps
    ltac:(rewrite equal; exact energy_g) eps_Lambda eps_slope.
have metric_data : DData (V (32*s)) (hV (32*s)) g u Fg dG.
  by split=> //; split=> //; split=> //; split=> //; split=> //; split.
have norm_data := @mk2_9_22_dirichlet_ball_data R m l (32*s) g u Fg dG metric_data.
rewrite (equal (32*s)) in derivatives slope.
have derivative_bound x : C (4*s) x -> onorm (Du (32*s) u x) <= Lambda.
  move=> Cx.
  have at_zero : C (2*s) 0 by rewrite /metric_closed_ball /mkset mdistxx mulr_ge0 ?ler0n ?ltW.
  have sec0 : 0 <= (32*s)*jetnorm (D2u (32*s) u 0).
    apply: mulr_ge0; first by rewrite mulr_ge0 ?ler0n ?ltW.
    exact: (real_seminorm_nonnegative (continuous_multilinear_norm_is_norm (GN l)
      (@ContinuousMultilinear.laws R 2%N (E m) (E l) (N m) (N l) (GN m) (GN l))).1 _).
  have sum_bound := derivatives x 0 Cx at_zero.
  apply: le_trans _ (le_trans sum_bound (le_trans (andP tol).1 (andP tol).2)).
  by rewrite lerDl.
exists u,Fg; split=> //; split=> //; split=> //; split=> //; split=> //.
apply: (@mk2_9_22_comparison_lipschitz_from_derivative R m l (32*s) (4*s) Lambda u _ Lambda0 norm_data.1 derivative_bound).
by rewrite ltr_pM2r ?ltr_nat.
Qed.

End DecayDirichletComparisonAtScale.
