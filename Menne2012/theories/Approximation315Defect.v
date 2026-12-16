(** Menne (2010), proof of Lemma 3.15(3), pp. 393–394.
    For small bad mass, select a balanced ball around each
    short-fibre density point, apply the shifted mass estimate,
    and use Federer 2.8.5 to sum the costs. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MetricDensities
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward PushforwardMeasurableSets
  NormMetricScaleContinuity LipschitzUP TopologicalBorel NonnegativeSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalFirstVariation AllardLocalWeightRegularity.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Lemma57Statement Lemma57Geometry ProjectionPairGeometry
  Approximation315Borel Approximation315Height Approximation315Function Approximation315Null
  Approximation315CylinderCoarea Approximation315BadProjection Approximation315ShortBall
  Approximation315ShortCover Approximation315ShiftedMass Approximation315DefectEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CylinderDefect.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n+m)).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation Y0 := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm IP).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation GB := (grassmann_bundle R (n+m) n).
Local Notation point := (@grassmann_bundle_point R (n+m) n).
Local Notation GA := (projection_grassmann R (n+m) n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation Ball := (@metric_closed_ball R Y0).
Variables (T : GA) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
Hypothesis projections : menne_3_14_projections T pi sigma.
Variables (a : X) (r : R) (h : \bar R).
Local Notation Tm := (set_val T : Hom E E).
Local Notation C := (menne_cylinder T a r h).
Local Notation U := (menne_ball_union C (2*r)).
Variable V : set (@metric_subset R GB (point @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (n+m) n U V).
Local Notation tilt := (menne_local_tilt T V).
Variables (Q : nat) (epsilon1 epsilon : R).
Local Notation c := (1-n%:R*epsilon^+2).
Local Notation B := (menne_3_15_bad_set mu variation tilt C r epsilon1).
Local Notation A := (C `\` B).
Local Notation Y := (menne_3_15_Y mu pi A Q a r).
Local Notation Z := (@menne_3_15_Z R n m pi U V A Q a r).
Local Notation W0 := (@menne_3_15_N R n m pi U V A Q a r).
Local Notation p := (fun z : X => (pi z : Y0)).
Local Notation base := (Ball (p a) r).
Local Notation C3 := (base `\` (Y `\` (p @` B))).
Local Notation D3 := (C `&` (p @^-1` C3)).
Local Notation v := (omega*r^+n).
Local Notation q := (Q%:R : R).

(** The defect estimate with the constant of 3.15(3). The height,
    counting and mass hypotheses are the preceding steps of the proof
    of 3.15 and the use of Lemma 3.11 in the small-bad-set case. *)
Theorem menne_3_15_3_of_fibre_bounds (M s kappa delta4 delta1 epsilon311 : R) :
  (0 < n)%N -> (0 < Q)%N -> 0 < r -> 0 < delta1 -> 0 < epsilon1 <= epsilon ->
  1/2 <= c -> q-1/2 <= c*(q-1/4) ->
  1 <= M -> 0 < s -> 0 <= kappa -> s^+2*(1+kappa^+2) = 1 -> 2*kappa <= delta4 ->
  epsilon1 <= epsilon311 -> is_local_integral_varifold V -> menne_locally_bounded_variation V ->
  menne_3_11_open_property m n Q M (1/4) s epsilon311 ->
  (mu U <= (M*omega*r^+n)%:E)%E ->
  (((q-1+delta1/2)*v)%:E <= c%:E * mu C)%E -> (mu C <= ((q+1)*v)%:E)%E ->
  (forall Xs : set X, Xs `<=` A -> (forall x, Xs x -> menne2012_natural_density mu x) ->
    (forall x1 x2, Xs x1 -> Xs x2 -> N (Tm (x2-x1)) <= s*N (x2-x1)) ->
    (nonnegative_sum Xs (upper_metric_density n mu) <= q%:E)%E) ->
  (forall x, A x -> (0 < upper_metric_density n mu x)%E ->
    ((Nm (sigma x-sigma a))%:E <= h-(delta4*r)%:E)%E) ->
  (Leb C3 + mu D3 <= (menne_3_15_gamma3 n Q delta1)%:E * mu B)%E.
Proof.
move=> n0 Q0 r0 delta0 epsilon_range half compare M1 s0 kappa0 s_kappa two_k e1_311
  integral_V bounded_V property311 mass_U lower_C upper_C count height.
have [e10 _] := andP epsilon_range.
have c0 : 0 < c by lra.
have open_U := @menne_ball_union_open R n m C (2*r).
have finite_U : (mu U < +oo)%E by exact: le_lt_trans mass_U (ltry _).
have mu_measure := allard_local_weight_is_measure integral_V.1.
have borel_B := @menne_3_15_bad_set_borel R n m T pi sigma a r h projections r0
  V epsilon1 integral_V bounded_V finite_U n0 e10.
have borel_A := borel_set_difference (@menne_cylinder_borel R n m T pi sigma a r h projections) borel_B.
have C_U : C `<=` U.
  move=> x Cx; exists x=> //.
  by rewrite /metric_open_ball /= mdistxx mulr_gt0.
have A_U : A `<=` U by move=> x hx; exact: C_U _ hx.1.
have B_U : B `<=` U by move=> x hx; exact: C_U _ hx.1.
have in_base x : C x -> base (p x).
  move=> Cx; change (mdist (pi a : Y0) (pi x) <= r).
  rewrite (@menne_projection_distanceE R n m pi sigma a x).1.
  exact: ((@menne_cylinder_projections R n m T pi sigma projections a x r h).1 Cx).1.
have volume : Leb base = v%:E := euclidean_closed_ball_normalized_volume (p a) (ltW r0).
have v0 : 0 < v by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R n).2.
have lip_p : is_metric_lipschitz_bound setT p 1.
  by split; first exact: ler01; move=> x y _ _; rewrite mul1r; exact: (menne_projection_distance projections x y).1.
have projection := @menne_3_15_bad_projection R (n+m) n U V B p open_U integral_V borel_B B_U
  (fun x hx => hx.2.1) lip_p.
have [meas_Y meas_Z] := @menne_3_15_YZ_measurable R n m T pi sigma projections U V A Q a r
  Q0 open_U integral_V finite_U borel_A.
have measure_L := @euclidean_lebesgue_is_measure R n.
have Y_base : Y `<=` base by move=> y [].
have Z_base : Z `<=` base by move=> y [].
have YZ := @menne_3_15_YZ_disjoint R n m pi U V A Q a r.
have disjoint : Y `<=` ~` Z.
  move=> y Yy Zy.
  have hy : (Y `&` Z) y by split.
  by move: hy; rewrite YZ.
have null := @menne_3_15_N_null R n m T pi sigma projections U V A Q s a r
  open_U integral_V A_U (ltW s0) count.
have cover : base `<=` Y `|` Z `|` W0.
  by move=> y hy; case: (pselect ((Y `|` Z) y))=> hy'; [left | right].
have coarea := @menne_3_15_cylinder_coarea_bound R n m T pi sigma projections a r h V Q epsilon1 epsilon s
  n0 Q0 r0 epsilon_range c0 integral_V bounded_V finite_U (ltW s0) count.
apply: (@menne_3_15_defect_estimate R X Y0 mu Leb p C B base Y Z W0 n Q c delta1 v
  mu_measure measure_L meas_Y YZ cover null volume coarea Q0 delta0 (ltW v0) half upper_C projection).
move=> small.
have [Y_positive _] := @menne_3_15_full_base_positive R X Y0 mu Leb p C B base Y Z W0 Q c delta1 v
  mu_measure measure_L Y_base Z_base meas_Y YZ cover null volume coarea Q0 delta0 v0 in_base lower_C small.
pose bad := measure_pushforward p (measure_restrict mu B).
pose big W := mu (C `&` (p @^-1` W)).
have badE W : bad W = mu (B `&` (p @^-1` W)).
  by rewrite /bad /measure_pushforward /measure_restrict setIC.
have measure_bad := measure_pushforward_is_measure p (measure_restrict_is_measure mu_measure B).
have meas_ball z t : measure_measurable bad (Ball z t).
  apply: pushforward_measurable_from_preimage.
  apply: measure_restrict_measurable.
  apply: (@allard_local_weight_borel_measurable R (n+m) n U V _ integral_V.1).
  apply/closed_borel_set; apply: preimage_closed; last exact: metric_closed_ball_closed.
  move=> x _; apply: (@metric_fixed_lipschitz_continuous R X Y0 p 1 ler01).
  exact: (fun z w => lip_p.2 z w Logic.I Logic.I).
have bad_base : bad base = mu B.
  by rewrite badE; congr (mu _); apply: setIidl=> x hx; exact: in_base x hx.1.
rewrite -bad_base.
apply: (@menne_3_15_short_cover_bound R n bad Z _ base r measure_bad meas_ball
  (@menne_3_15_short_density_points R n Z meas_Z)).
apply: (@menne_3_15_short_ball R n Q (p a) r c Y Z W0 big bad r0 (ltW c0) Q0 compare
  Y_base Z_base disjoint meas_Y null cover Y_positive).
- move=> z t range sub_B positive.
  have [y [Yy By]] : exists y, (Y `&` Ball z t) y.
    apply: contrapT=> empty.
    have emptyE : (Y `&` Ball z t) = set0.
      by apply/seteqP; split=> y hy; [exfalso; apply: empty; exists y |].
    by move: positive; rewrite emptyE (measure_empty measure_L) ltxx.
  exact: (@menne_3_15_shifted_full_fibre_mass R n m T pi sigma projections a r h V epsilon1 Q
    M s kappa delta4 epsilon311 z y t range M1 s0 kappa0 s_kappa two_k e1_311 integral_V
    bounded_V property311 mass_U Yy By sub_B (fun x hx => height x hx.1.1 hx.2)).
- move=> W; split.
  + apply/andP; split; first exact: measure_nonnegative mu_measure _.
    apply: le_lt_trans _ finite_U.
    by apply: (@measure_mono R X mu mu_measure)=> x hx; exact: C_U _ hx.1.
  + split.
    * apply/andP; split; first exact: measure_nonnegative measure_bad _.
      rewrite badE; apply: le_lt_trans _ finite_U.
      by apply: (@measure_mono R X mu mu_measure)=> x hx; exact: B_U _ hx.1.
    * rewrite badE; exact: coarea W.
Qed.

End CylinderDefect.
