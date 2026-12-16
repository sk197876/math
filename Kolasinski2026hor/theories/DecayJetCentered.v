(** Kolasiński, Lemma 10.5, at the centred good point of Theorem 9.25.
    The jets are those of the comparisons used in the decay
    construction and have a common bound and a rate of convergence. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormRegularity
  CoveringFamilyUP MetricClosedBalls Hom SymmetricForms ContinuousMultilinearSealed ContinuousMultilinearNorm RegularityStatement
  EuclideanRectangularAdjoint EuclideanHomOperator HomSpaceTopology MetricSubsetBackground MetricDensities
  PositiveRadiusLimits MeasureApproximateTangentUP FiniteInnerSmoothSubmanifoldUP
  PartialFunctionUP ExtendedRealBounds RealPower MeasureRestriction TotalScalarLpFiniteSeminorm
  NormHigherDifferentialUP RegularityJetPartials PolynomialFunctions PolynomialRepresentations
  NormTaylorRemainderBound CurrentMapDifferential.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement.
From MK2 Require Import DecayAtCenteredGoodPoint DecaySetupScalars DecaySupremum DecayIteration
  DecayJetSolutionBounds DecayJetLocalEstimates DecayJetAnchorBound DecayJetConclusion DecayJetPolynomial
  DecayHeightLocalComparison DecayComparisonCutoff DecayExcess Section8LemmaSetting Section8TiltMeasures
  AreaSchauderFinalEstimate DecayComparisonGeometryData DecayComparisonRawSlope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetCentered.
Variables (R : realType) (k l Q J : nat).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (Hom (E m) (E l)).
Local Notation domain t := ([set x : X m | N m (x-0) < t]).
Local Notation Bm t := (@metric_closed_ball R (X m) (0%R:X m) t).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Local Notation B t := (@metric_closed_ball R (X n) (0%R:X n) t).
Variables (U : set (X n)) (V : set (Loc U) -> \bar R) (T : GA).
Variables (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation mu := (local_varifold_weight V).
Local Notation cp := (@mk2_9_2_pinning_constant R m).
Local Notation CHT := (@mk2_9_2_height_tilt_constant R n m).
Local Notation tilt A := (mk2_squared_tilt T (allard_local_to_ambient V) A).
Local Notation Theta := ([set x : X n | partial_function_graph (metric_density m mu) x (Q%:R:R)%:E]).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation graph f := ((fun x : X m => (j x+i (f x) : X n)) @` setT).
Local Notation beta s f := (@mk2_9_8_beta R m l U T (0%R:X n) s V (graph f)).
Local Notation zeta b := (@mk2_9_25_decay_supremum R b).
Local Notation Z h := (@ContinuousMultilinear.space R h (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation ZN h := (@ContinuousMultilinear.norm R h (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation ev h := (@ContinuousMultilinear.evaluation R h (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation jet v s h := (@regularity_jet R m (E l) _ (IP l) (domain (32*s)) (v (32*s)) h).
Local Notation scale h := ((2:R)^+h).
Local Notation energy t F := (finite_total_scalar_lp_norm
  (measure_restrict (@euclidean_lebesgue_measure R m) (domain (32*t))) (2:R)%:E
  (fun x => inner_norm (@euclidean_hom_inner_productP R m l) (F (32*t) x))).

Theorem mk2_10_5_with_comparison_geometry (contraction D : R) :
  (2 <= m)%N -> (0 < l)%N -> (0 < Q)%N -> (2 <= J)%N ->
  0 < contraction < 1 -> 0 < D -> B D `<=` U ->
  open U -> is_local_integral_varifold V -> @allard_local_total_first_variation R n m U V U = 0%E ->
  mk2_8_2_projections T p q -> Theta 0 ->
  (forall v, measure_approximate_tangent_cone (GN n) mu m (0:X n) v ->
    (set_val T : Hom (E n) (E n)) v=v) ->
  positive_radius_upper_limit (fun s => (tilt (B s)/(s^+m)%:E)%E) = 0%E ->
  (forall e, 0 < e -> exists d, 0 < d /\ forall s, 0 < s < d -> (mu (B s `\` Theta) <= (e*s^+m)%:E)%E) ->
  exists (r r0 r1 Gamma : R) (f v : R -> X m -> X l) (chi : X m -> R^o),
    let b s := fine (beta s (f s)) in
    let alpha := mk2_10_3_decay_exponent contraction in
    0 < r0 /\ r = Num.min 1 (r0/scale 20%N) /\ 0 < r <= 1 /\
    0 < r1 <= Num.min (r0/scale 18%N) (r/scale 10%N) /\ 1 <= Gamma /\
    (forall s, f s = @mk2_9_11_comparison_cutoff R m l s chi (v (32*s))) /\
    (forall s, 0 < s < r ->
      norm_class_all_orders (GN m) (GN l) setT (f s) /\
      @is_euclidean_smooth_submanifold R n m (graph (f s)) /\
      beta s (f s) \is a fin_num /\
      norm_class_all_orders (GN m) (GN l) (domain (32*s)) (v (32*s))) /\
    (exists H, 0 <= H /\ forall s, 0 < s < r -> 0 <= zeta b s <= H*real_power s alpha) /\
    (exists Lambda, 0 <= Lambda /\ forall s, 0 < s < r ->
      @mk2_9_13_comparison_geometry R m l T p s (v (32*s)) (f s) (graph (f s)) /\
      b s <= zeta b s /\
      forall x y, N m x < 3*s/2 -> N m y < 3*s/2 ->
        N l (v (32*s) x-v (32*s) y) <= Lambda*N m (x-y)) /\
    (forall s t h x, 0 < s < r1 -> s <= t <= 2*s -> (h <= J)%N -> Bm (s/2) x ->
      ZN h (jet v s h x-jet v t h x) <= Gamma*real_power s (1-h%:R)*zeta b (scale 10%N*s)) /\
    (J%:R <= alpha ->
      (extended_real_sup [set y : \bar R | exists (s : R) (h : nat) (x : X m), (0 < s < r1)%R /\ (h <= J)%N /\
        Bm (s/2)%R x /\ y=(ZN h (jet v s h x))%:E] < +oo)%E /\
      exists (L : forall h, Z h) (P : PolynomialFunction (E m) (E l)),
        (polynomial_degree P <= J)%N /\
        (forall x, P x = norm_taylor_value (fun h => ev h) (fun h (_ : E m) => L h) 0 x J) /\
        forall h, (h <= J)%N ->
          has_norm_higher_differential (N m) (fun j => ev j) (fun j => ZN j) setT P h 0 (L h) /\
          (forall s, 0 < s < r1 -> ZN h (jet v s h 0-L h) <= Gamma*real_power s (1+alpha-h%:R)) /\
          forall e, 0 < e -> exists d, 0 < d /\ forall s, 0 < s < d -> ZN h (jet v s h 0-L h) < e).
Proof.
move=> dim codim mult J2 contraction_range D0 D_U open_U integral_V stationary_V frame density tangent tilt_limit density_error.
have [eps [eps0 estimate]] := @mk2_10_5_local_comparison_jet_estimates R k l.
have [r [f [r_range [smooth [bounded [contracts construction]]]]]] :=
  @mk2_9_25_decay_at_centered_good_point R k l Q U V T p q contraction D eps eps0
    dim codim mult contraction_range D0 D_U open_U integral_V stationary_V frame density tangent tilt_limit density_error.
pose b s := fine (beta s (f s)).
have [r0 [kappa [C [G0 [Lambda [G [K [dPhi [dG [Hess [g [v [F [P [chi [C2 data]]]]]]]]]]]]]]]] := construction.
have [r_eq [r00 [L0 [C0 [small [sources [integrand [cutoff [comparison later]]]]]]]]] := data.
have [hessian_bound [bary energy_data]] := later.
have [M [M0 pinning]] := bary.
have [C20 [energy_bound comparison_geometry]] := energy_data.
have rpos := (andP r_range).1.
have Gamma_pos h : 0 < G h := sources.2.2.2.1 h.
have CHT0 : 0 < CHT.
  rewrite /mk2_9_2_height_tilt_constant; apply: mulr_gt0.
  - exact: real_power_strictly_positive _ (ltr0n R 2).
  apply: (lt_le_trans (@ltr01 R)).
  rewrite addrC lerDl.
  exact: (mulr_ge0 (sqrtr_ge0 (2:R)) (addr_ge0 (ler0n R 4) (ler0n R n))).
have cp0 : 0 <= cp.
  by rewrite /mk2_9_2_pinning_constant addr_ge0 ?mulr_ge0 ?ler0n ?real_power_nonnegative ?sqrtr_ge0 ?ler01.
have J0 : (0 < J)%N := leq_trans (ltn0Sn 1) J2.
pose M' := G J.+2*M*real_power 8 (m%:R/2).
have M'0 : 0 <= M' := mulr_ge0 (mulr_ge0 (ltW (Gamma_pos J.+2)) M0) (real_power_nonnegative _ _).
have [F0 [F01 diff_estimate]] := estimate kappa C G0 G K dPhi dG Hess J M' C2 CHT
  J0 M'0 C20 (ltW CHT0) integrand g v F.
pose r1 := Num.min (r0/scale 18%N) (r/scale 10%N).
have scale0 h : 0 < scale h by rewrite exprn_gt0 ?ltr0n.
have r10 : 0 < r1 by rewrite /r1 lt_min !divr_gt0 ?scale0 ?r00 ?rpos.
have r1_cap : r1 <= r/scale 10%N by rewrite /r1 ge_min lexx orbT.
have rp : scale 10%N*r1 <= r by move: r1_cap; rewrite ler_pdivlMr ?scale0 // mulrC.
have cp_scale : (2:R) <= scale 10%N by rewrite -[leLHS]expr1 ler_weXn2l ?ler1n.
have s_scale s : 0 < s < r1 -> 0 < scale 10%N*s < r.
  move=> /andP[s0 sh]; apply/andP; split; first exact: mulr_gt0 (scale0 _) s0.
  have near : scale 10%N*s < scale 10%N*r1 by rewrite ltr_pM2l ?scale0.
  exact: lt_le_trans near rp.
have small_r s : 0 < s < r1 -> 0 < s < r.
  move=> /[dup] ss /andP[s0 _].
  have mono : s <= scale 10%N*s.
    rewrite -{1}(mul1r s) ler_pM2r //; exact: le_trans (ler1n R 2) cp_scale.
  by rewrite s0 (le_lt_trans mono (andP (@s_scale s ss)).2).
have two_r s t : 0 < s < r1 -> s <= t <= 2*s -> 0 < t < r.
  move=> ss /andP[st tb].
  have s0 := (andP ss).1.
  have le_scaled := @ler_wpM2r R s (ltW s0) _ _ cp_scale.
  by rewrite (lt_le_trans s0 st) (le_lt_trans (le_trans tb le_scaled) (andP (@s_scale s ss)).2).
have v_smooth s : 0 < s -> norm_class_all_orders (GN m) (GN l) (domain (32*s)) (v (32*s)).
  move=> s0; exact: (comparison (32*s) (mulr_gt0 (ltr0n R 32) s0)).1.
have jet_sizes s : 0 < s < r ->
    (mk2_7_6_sixteenth_ball_sum (v (32*s)%R) (0%R:X m) (32*s)%R J.+2 <= M'%:E)%E.
  move=> sr; have s0 := (andP sr).1.
  exact: (@mk2_10_5_uniform_comparison_jet_sum R k l G0 G dPhi dG g (v (32*s)) (F (32*s))
    s M J.+2 s0 (ltW (Gamma_pos _)) M0 (comparison (32*s) (mulr_gt0 (ltr0n R 32) s0)) (pinning s sr).2).
have second_bound t : 0 < t < r -> forall y, Bm (2*t) y -> (32*t)*ZN 2%N (jet v t 2%N y) <= Lambda.
  move=> tr y near.
  have T0 := (andP tr).1.
  have zero : Bm (4*t) 0 by rewrite /metric_closed_ball /= mdistxx mulr_ge0 ?ltW ?ler0n.
  apply: le_trans _ (hessian_bound t tr 0 y zero near).
  by rewrite lerDr /euclidean_operator_norm; exact: hom_operator_norm_nonnegative.
have raw_slope t : 0 < t < r -> forall x y, N m x < 3*t/2 -> N m y < 3*t/2 ->
    N l (v (32*t) x-v (32*t) y) <= Lambda*N m (x-y).
  move=> tr.
  have t0 := (andP tr).1.
  apply: (@mk2_10_7_comparison_raw_slope R m l t Lambda (v (32*t)) t0 (ltW L0) (v_smooth t t0)).
  move=> x near.
  have zero : Bm (2*t) 0 by rewrite /metric_closed_ball /= mdistxx mulr_ge0 ?ltW ?ler0n.
  apply: le_trans _ (hessian_bound t tr x 0 near zero).
  rewrite lerDl.
  have jet0 := real_seminorm_nonnegative (continuous_multilinear_norm_is_norm (GN l)
    (@ContinuousMultilinear.laws R 2%N (E m) (E l) (N m) (N l) (GN m) (GN l))).1 (jet v t 2%N 0).
  exact: mulr_ge0 (mulr_ge0 (ler0n R 32) (ltW t0)) jet0.
have zeta_pos t : 0 < t < r -> 0 <= zeta b t.
  move=> tr.
  have ts : scale 10%N*(t/scale 10%N)=t.
    by rewrite mulrCA mulfV ?mulr1 ?(gt_eqF (scale0 _)).
  have [range _] := energy_bound (t/scale 10%N) (ltac:(by rewrite ts)).
  rewrite ts in range.
  have nonneg := le_trans (andP range).1 (andP range).2.
  by rewrite -[leLHS](mulr0 CHT) ler_pM2l in nonneg.
have adjacent s t h : 0 < s < r1 -> s <= t <= 2*s -> (h <= J)%N -> forall x, Bm (s/2) x ->
    ZN h (jet v s h x-jet v t h x) <= F0*real_power s (1-h%:R)*zeta b (scale 10%N*s).
  move=> sr st hJ x near.
  have [xi_range [E0 Ebound]] := energy_bound s (@s_scale s sr).
  have ss := @small_r s sr.
  have tr := @two_r s t sr st.
  exact: (diff_estimate s t Lambda _ _ (andP sr).1 st (ltW L0) small (@zeta_pos _ (@s_scale s sr))
    sources comparison (@second_bound s ss) (@second_bound t tr) (@jet_sizes s ss) (@jet_sizes t tr)
    xi_range E0 Ebound h x hJ near).
have [top top_bound] := bounded.
pose top' := Num.max 0 top.
have top'0 : 0 <= top' by rewrite /top' le_max lexx.
have upper s : 0 < s < r -> zeta b s <= top'.
  move=> sr; apply: le_trans (top_bound s sr) _.
  by rewrite /top' le_max lexx orbT.
pose alpha := mk2_10_3_decay_exponent contraction.
pose P0 := contraction^-1*real_power r (-alpha)*top'.
have contr0 : 0 <= contraction^-1 by rewrite invr_ge0; exact: ltW (andP contraction_range).1.
have P00 : 0 <= P0 := mulr_ge0 (mulr_ge0 contr0 (real_power_nonnegative _ _)) top'0.
have decay s : 0 < s < r -> 0 <= zeta b s <= P0*real_power s alpha.
  move=> sr; apply/andP; split; first exact: @zeta_pos s sr.
  exact: (@mk2_10_3_iterated_decay_of_contraction R (zeta b) (zeta b) r top' contraction
    rpos top'0 contraction_range upper (fun _ _ => lexx _) contracts s sr).2.
have anchor_r s : r1/4 <= s < r1 -> 0 < s < r.
  move=> /andP[lo hi]; apply: small_r; rewrite hi andbT.
  exact: lt_le_trans (divr_gt0 r10 (ltr0n R 4)) lo.
have [M0' [M0'0 anchor]] := @mk2_10_5_outer_scale_jet_bound R m l v r1 M' (cp*Lambda) J
  r10 M'0 (mulr_ge0 cp0 (ltW L0)) (fun s near => v_smooth s (andP (@anchor_r s near)).1)
  (fun s near  => @jet_sizes s (@anchor_r s near)) (fun s x near => (pinning s (@anchor_r s near)).1 x).
have [Gamma [Gamma1 [diff limits]]] := @mk2_10_5_finish_comparison_jets R m l J v (zeta b)
  r r1 alpha P0 F0 M0' r10 rp F01 P00 decay adjacent (fun s h sr hJ x near => anchor s h x sr hJ near).
exists r,r0,r1,Gamma,f,v,chi.
split; first exact r00.
split; first exact r_eq.
split; first exact r_range.
split; first by rewrite /r1 r10 lexx.
split; first exact Gamma1.
split; first exact cutoff.
split.
- move=> s sr.
  have [sf [sm fin]] := smooth s sr.
  split; first exact sf.
  split; first exact sm.
  split; first exact fin.
  exact (@v_smooth s (andP sr).1).
split; first by exists P0.
split.
- exists Lambda; split; first exact: ltW L0.
  move=> s near.
  have [geometry cap] := comparison_geometry s near.
  split; first exact geometry.
  split; first exact cap.
  exact: raw_slope s near.
split.
- by move=> s t h x sr st hJ near; exact: diff s t h sr st hJ x near.
move=> Jalpha.
have [uniform [L convergence]] := limits Jalpha.
split; first exact uniform.
have at_origin h s : (h <= J)%N -> 0 < s < r1 ->
    has_norm_higher_differential (N m) (fun j => ev j) (fun j => ZN j)
      (domain (32*s)) (v (32*s)) h 0 (jet v s h 0).
  move=> hJ /andP[s0 _].
  have zero : domain (32*s) 0 by rewrite /= subrr inner_norm0 mulr_gt0 ?ltr0n.
  exact: (@regularity_jet_actual R m (E l) _ (IP l) (domain (32*s)) (v (32*s)) h 0
    (@v_smooth s s0 h) zero).
have [poly [deg [evaluation derivatives]]] :=
  @mk2_10_5_polynomial_of_limiting_jets R m l J (fun s => domain (32*s)) (fun s => v (32*s))
    (fun s h => jet v s h 0) r1 L r10 at_origin (fun h hJ => (convergence h hJ).2).
exists L,poly; split; first exact deg.
split; first exact evaluation.
by move=> h hJ; split; [exact: derivatives h hJ | exact: convergence h hJ].
Qed.

Theorem mk2_10_5_at_centered_good_point (contraction D : R) :
  (2 <= m)%N -> (0 < l)%N -> (0 < Q)%N -> (2 <= J)%N ->
  0 < contraction < 1 -> 0 < D -> B D `<=` U ->
  open U -> is_local_integral_varifold V -> @allard_local_total_first_variation R n m U V U = 0%E ->
  mk2_8_2_projections T p q -> Theta 0 ->
  (forall v, measure_approximate_tangent_cone (GN n) mu m (0:X n) v ->
    (set_val T : Hom (E n) (E n)) v=v) ->
  positive_radius_upper_limit (fun s => (tilt (B s)/(s^+m)%:E)%E) = 0%E ->
  (forall e, 0 < e -> exists d, 0 < d /\ forall s, 0 < s < d -> (mu (B s `\` Theta) <= (e*s^+m)%:E)%E) ->
  exists (r r0 r1 Gamma : R) (f v : R -> X m -> X l) (chi : X m -> R^o),
    let b s := fine (beta s (f s)) in
    let alpha := mk2_10_3_decay_exponent contraction in
    0 < r0 /\ r = Num.min 1 (r0/scale 20%N) /\ 0 < r <= 1 /\
    0 < r1 <= Num.min (r0/scale 18%N) (r/scale 10%N) /\ 1 <= Gamma /\
    (forall s, f s = @mk2_9_11_comparison_cutoff R m l s chi (v (32*s))) /\
    (forall s, 0 < s < r ->
      norm_class_all_orders (GN m) (GN l) setT (f s) /\
      @is_euclidean_smooth_submanifold R n m (graph (f s)) /\
      beta s (f s) \is a fin_num /\
      norm_class_all_orders (GN m) (GN l) (domain (32*s)) (v (32*s))) /\
    (forall s t h x, 0 < s < r1 -> s <= t <= 2*s -> (h <= J)%N -> Bm (s/2) x ->
      ZN h (jet v s h x-jet v t h x) <= Gamma*real_power s (1-h%:R)*zeta b (scale 10%N*s)) /\
    (J%:R <= alpha ->
      (extended_real_sup [set y : \bar R | exists (s : R) (h : nat) (x : X m), (0 < s < r1)%R /\ (h <= J)%N /\
        Bm (s/2)%R x /\ y=(ZN h (jet v s h x))%:E] < +oo)%E /\
      exists (L : forall h, Z h) (P : PolynomialFunction (E m) (E l)),
        (polynomial_degree P <= J)%N /\
        (forall x, P x = norm_taylor_value (fun h => ev h) (fun h (_ : E m) => L h) 0 x J) /\
        forall h, (h <= J)%N ->
          has_norm_higher_differential (N m) (fun j => ev j) (fun j => ZN j) setT P h 0 (L h) /\
          (forall s, 0 < s < r1 -> ZN h (jet v s h 0-L h) <= Gamma*real_power s (1+alpha-h%:R)) /\
          forall e, 0 < e -> exists d, 0 < d /\ forall s, 0 < s < d -> ZN h (jet v s h 0-L h) < e).
Proof.
move=> dim codim mult J2 contraction_range D0 D_U open_U integral_V stationary_V frame density tangent tilt_limit density_error.
have [r [r0 [r1 [Gamma [f [v [chi data]]]]]]] :=
  @mk2_10_5_with_comparison_geometry contraction D dim codim mult J2 contraction_range D0 D_U
    open_U integral_V stationary_V frame density tangent tilt_limit density_error.
have [r00 [r_eq [r_range [range1 [Gamma1 [cutoff [smooth [_ [_ [adjacent polynomial]]]]]]]]]] := data.
exists r,r0,r1,Gamma,f,v,chi.
split; first exact r00.
split; first exact r_eq.
split; first exact r_range.
split; first exact range1.
split; first exact Gamma1.
split; first exact cutoff.
split; first exact smooth.
by split.
Qed.

End DecayJetCentered.
