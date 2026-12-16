(** Santilli (2019), proof of Theorems 5.4 and 5.6, pp. 1043–1045.
    Transport a polynomial set model to the base of a transversal
    Lipschitz chart, retaining the positive Hölder exponent. The
    regraphing and vertical error are those of Kolasiński, Lemma 10.12. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom Bilinear
  InnerMetric InnerNorm InnerNormInequalities EuclideanRectangularAdjoint
  LipschitzUP MetricClosedBalls MeasureUP MeasurableFunctionUP PartialFunctionBasic
  HausdorffMeasure PositiveRadiusLimits EuclideanBallVolume
  EuclideanLebesgueDimensions InnerNearestUP WhitneyNearestCenters PolynomialFunctions.
From Federer1959 Require Import ReachDefinition.
From Allard Require Import AllardGrassmann.
From Menne2012 Require Import ProjectionPairGeometry.
From Santilli2019d Require Import ApproximateSetDifferentiability ApproximateFunctionDifferentiability.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame SetToFunctionPolynomialModel SetToFunctionLocalGraph
  SetToFunctionGraphError SetToFunctionCentredModel SetToFunctionRadiusError SetToFunctionApproximation.

From Federer Require Import RealPower.
From MK2 Require Import SetToFunctionHolderRadiusError SetToFunctionHolderApproximation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SetToFunctionHolder.
Variables (R : realType) (m l k : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation GA := (projection_grassmann R n m).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (S T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (A : set (X m)) (D : set (X n)) (f : E m -> E l) (x : X m) (Lip alpha : R).
Local Notation F := (fun y : X m => (j y+i (f y) : X n)).
Local Notation a := (F x).

Theorem mk2_10_12_holder_from_sets_to_functions :
  (0 < m)%N -> (0 < l)%N -> (0 < k)%N -> 0 < alpha < 1 ->
  mk2_8_2_projections S p q ->
  measure_measurable L A -> measure_measurable H D ->
  is_measure_measurable_function L (partial_function_total (f : X m -> X l)) ->
  is_metric_lipschitz_bound A (f : X m -> X l) Lip -> A x -> F @` A `<=` D ->
  (forall z, (set_val T : Hom (E n) (E n)) z = z -> p z = 0 -> z = 0) ->
  (exists (m_n : (m <= n)%N) P, @santilli_3_8_candidate R n m T m_n D a k alpha P) ->
  @santilli_2_3_density_zero R m (~` A) x ->
  @santilli_2_3_approximately_differentiable R m l A f x k alpha.
Proof.
move=> m0 l0 k0 alpha_range frame _ _ _ lip Ax image transverse [m_n [P candidate]] base_density.
have menne := mk2_8_2_projections_menne frame.
have [_ [_ [_ [_ [jp [iq [pi0 [qj0 _]]]]]]]] := mk2_9_2_comparison_frame frame.
have pF y : p (F y) = y by rewrite (linD (hom_linear p)) jp pi0 addr0.
have qF y : q (F y) = f y by rewrite (linD (hom_linear q)) qj0 iq add0r.
have p_lip : is_metric_lipschitz_bound setT (p : X n -> X m) 1.
  split; first exact: ler01.
  by move=> z w _ _; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)); exact: (menne_projection_contract menne (z-w)).1.
have q_lip : is_metric_lipschitz_bound setT (q : X n -> X l) 1.
  split; first exact: ler01.
  by move=> z w _ _; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear q)); exact: (menne_projection_contract menne (z-w)).2.
pose C := Num.sqrt (1+Lip^+2).
have root : 0 < 1+Lip^+2 by have := sqr_ge0 Lip; lra.
have C0 : 0 < C by rewrite /C sqrtr_gt0.
have graph_lip : is_metric_lipschitz_bound A F C.
  split; first exact: ltW C0.
  move=> y z Ay Az; have bound := lip.2 y z Ay Az.
  have size := @lerXn2r R 2%N _ _ (mdist_ge0 _ _) (mulr_ge0 lip.1 (mdist_ge0 _ _)) bound.
  have [_ _ square] := menne_projection_norms menne (F y-F z).
  rewrite !inner_metric_distanceE in size *.
  have compare : (N n (F y-F z))^+2 <= (C*N m (y-z))^+2.
    rewrite square (linB (hom_linear p)) (linB (hom_linear q)) !pF !qF.
    rewrite [(C*N m (y-z))^+2]exprMn /C (sqr_sqrtr (ltW root)) mulrDl mul1r.
    apply: lerD (lexx _) _.
    by rewrite -exprMn.
  by move: compare; rewrite (ler_sqr (inner_norm_nonnegative (IP n) _) (mulr_ge0 (ltW C0) (inner_norm_nonnegative (IP m) _))).
have [_ P0 DP0 _ [_ bad_ratio]] := candidate.
have [J [Dp [J0 [model_J [closed_M [smooth_J [Dp_field [Dp_inj noncontracting]]]]]]]] :=
  @mk2_10_11_polynomial_model_coordinates R m n T m_n P a p P0 DP0 transverse.
have noncontracting_J u : N m u <= N n (J u-J 0) by rewrite J0; exact: noncontracting.
have [rho [Lambda [Gamma [h [Q bounds]]]]] :=
  @mk2_10_11_regraph_and_taylor R m l n k J p q Dp (smooth_J k.+1) Dp_field Dp_inj p_lip noncontracting_J.
have [rho0 [Lambda0 [Gamma0 [degree_Q [[h0 Q0] [lip_h [local_graph Taylor]]]]]]] := bounds.
rewrite ?J0 ?pF ?qF in h0 Q0 lip_h local_graph Taylor.
rewrite model_J in local_graph.
pose M := (fun z : X n => a+z) @` (@santilli_3_8_polynomial_graph R n m T m_n P).
have M_a : M a by rewrite /M -model_J -J0; exists 0.
have M_nonempty : M !=set0 by exists a.
pose K := 1+Lambda.
have K0 : 0 < K by rewrite /K; lra.
have vertical y : A y -> mdist a (F y) < rho -> (federer1959_distance M (F y) < rho%:E)%E ->
    ((mdist (f y : X l) (h y))%:E <= K%:E * federer1959_distance M (F y))%E.
  move=> Ay F_near distance_near.
  have [w nearest] := @whitney_nearest_point_exists R n M closed_M M_nonempty (F y).
  have Mw := inner_nearest_member_law nearest.
  have equality := (federer1959_distance_nearest (F y) Mw).2 nearest.
  have w_near : mdist (F y) w < rho by move: distance_near; rewrite equality lte_fin inner_metric_distanceE.
  have y_near : metric_closed_ball x (2*rho) y.
    have cmp := p_lip.2 a (F y) I I.
    rewrite !pF mul1r in cmp.
    exact: le_trans cmp (ltW (lt_trans F_near (ltac:(lra) : rho < 2*rho))).
  have cmp := @mk2_10_11_vertical_error_bound R (X m) (X l) (X n) p q F f h
    (metric_closed_ball x (2*rho)) M a rho Lambda p_lip q_lip lip_h local_graph y w y_near (pF y) (qF y) F_near Mw w_near.
  by rewrite equality -EFinM lee_fin -inner_metric_distanceE.
have /andP[alpha0 alpha1] := alpha_range.
have [e [e0 bound]] := bad_ratio alpha0.
have H_density : positive_radius_upper_limit (fun s =>
    (H (D `&` metric_closed_ball a s `&`
      [set z | ((e*real_power s (k%:R+alpha))%:E < federer1959_distance M z)%E])/(omega*s^+m)%:E)%E) = 0%E.
  have same := @mk2_10_11_centred_model_bad_ratio R n m a D T m_n P (fun s => e*real_power s (k%:R+alpha)).
  under eq_fun do rewrite same.
  exact: bound.1.
have [threshold0 radius_error] :=
  @mk2_10_12_holder_radius_error_estimate R (X l) (X n) m k A D x F p f h (fun y : X m => (Q y : X l))
    (federer1959_distance M) C K rho Gamma alpha e alpha_range e0 k0 Ax image graph_lip C0 K0 rho0 Gamma0 p_lip
    (fun y _ => pF y) vertical Taylor H_density base_density.
have range : 0 < alpha <= 1 by rewrite alpha0 ltW.
apply: (@mk2_10_12_holder_polynomial_from_radius_estimate R m l k A x f Q alpha _ m0 l0 range
  base_density degree_Q _ threshold0 radius_error).
by rewrite Q0 h0.
Qed.

End SetToFunctionHolder.
