(** Menne (2009), proof of 2.6, pp. 256–257, by the
    variant of Allard's 8.4. A sequence with common
    positive radial lower mass bounds and with first
    variation tending to zero has a stationary limit
    whose support contains the centre of the ball. The
    common lower density bound passes to the limit by
    Allard 5.4. Apply stationary monotonicity to infer
    the unit-density ball mass bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact
  EuclideanBallVolume MetricDensities MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureSupport MeasureSupportLaws PartialFunctionUP
  CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalWeightRegularity AllardLocalFirstVariation
  AllardWeakTopology AllardExtendedLimits AllardLocalWeakSelection AllardLocalWeightWeakBounds
  AllardLocalLimitStationary AllardWeakDensityLowerBound.
From Menne2009 Require Import StationaryDensityLowerBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensityCompactLimit.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable a : X.
Variable r : R.
Local Notation U := (metric_open_ball a r).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation weight V := (@local_varifold_weight R n k U V).
Local Notation variation V := (@allard_local_total_first_variation R n k U V).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Variables (V_ : nat -> set L -> \bar R) (b : nat -> R).
Local Notation density_ge_one V := [set x : X |
  (1 <= lower_metric_density k (weight V) x)%E].

Theorem menne2009_2_6_stationary_limit_mass (M c : R) :
  0 < r -> 0 <= M -> 0 < c ->
  (forall i, allard_local_varifold (V_ i)) ->
  (forall i, (weight (V_ i) U <= M%:E)%E) ->
  (forall i, (variation (V_ i) U <= (b i)%:E)%E) -> b @ \oo --> (0 : R^o) ->
  (forall i, measure_almost_everywhere_on (weight (V_ i)) U (density_ge_one (V_ i))) ->
  (forall i t, 0 < t < r -> ((c*t^+k)%:E <= weight (V_ i) (metric_closed_ball a t))%E) ->
  alpha*r^+k <= M.
Proof.
move=> r0 M0 c0 is_V_ mass_bound var_bound small_var density radial.
have open_U := @metric_open_ball_open R X a r.
have weight_total (V : set L -> \bar R) : weight V U = V setT.
  rewrite allard_local_weightE; congr V; apply/seteqP; split=> // z _.
  exact: set_valP z.
have mass_total i : (V_ i setT <= M%:E)%E by rewrite -weight_total.
have [j [V [increasing is_V total_V weak]]] :=
  @allard_local_varifold_weak_selection R n k U V_ M open_U M0 is_V_ mass_total.
pose W_ i := V_ (j i).
have indexes : j @ \oo --> \oo.
  have lower i : (i <= j i)%N.
    elim: i=> [|i ih]; first exact: leq0n.
    exact: leq_ltn_trans ih (increasing i).
  by move=> P [N _ hN]; exists N=> // i /= Ni; apply: hN; exact: leq_trans Ni (lower i).
have b0_sub : (fun i => b (j i)) @ \oo --> (0 : R^o) := cvg_comp j b indexes small_var.
have weak_tests := (allard_2_6_2_b W_ V).1 weak.
have stationary := @allard_local_limit_stationary R n k U W_ V (fun i => b (j i))
  (fun i => is_V_ (j i)) is_V weak_tests b0_sub (fun i => var_bound (j i)).
have finite_local i C : compact C -> C `<=` U -> (variation (W_ i) C < +oo)%E.
  move=> _ inside.
  have Ufin : (variation (W_ i) U < +oo)%E.
    apply: le_lt_trans (var_bound (j i)) _.
    by rewrite ltey.
  exact: le_lt_trans
    (measure_mono (allard_local_total_first_variation_is_measure (is_V_ (j i))) inside) Ufin.
have mass_below i : weight (W_ i) (U `&` partial_function_preimage
    (metric_density k (weight (W_ i))) [set s | (s < 1)%E]) = 0%E.
  apply: (measure_null_subset (allard_local_weight_is_measure (is_V_ (j i))) _ (density (j i))).
  move=> x [inside [s [graph below]]]; split=> //.
  have [_ value] := (@metric_density_graph R X k (weight (W_ i)) x s).1 graph.
  have ge_one : (1 <= lower_metric_density k (weight (W_ i)) x)%E -> False.
    by rewrite value leNgt below.
  exact: ge_one.
have density_limit : measure_almost_everywhere_on (weight V) U
    [set x | (1 <= lower_metric_density k (weight V) x)%E].
  have eventually_bounded : \forall i \near \oo, b (j i) < 1.
    move: b0_sub=> /(@cvgrPdist_lt R R^o)/(_ 1 ltr01).
    apply: filterS=> i; rewrite sub0r normrN.
    exact: le_lt_trans (ler_norm _).
  have [N _ bounded] := eventually_bounded.
  pose Z i := W_ (N+i)%N.
  have shift : (fun i => (N+i)%N) @ \oo --> \oo.
    move=> P [T _ hT]; exists T=> // i /= Ti.
    exact: hT _ (leq_trans Ti (leq_addl N i)).
  have weak_Z := cvg_comp (fun i => (N+i)%N)
    (fun i => (W_ i : allard_weak_space R L)) shift weak.
  apply: (@allard_5_4_joint_sequence R n k U U 1 Z V 1 open_U open_U (@subset_refl X U)
    ltr01 (fun i => is_V_ (j (N+i)%N)) is_V (fun i => finite_local (N+i)%N) weak_Z).
  - move=> i; apply: le_trans (var_bound _) _; rewrite lee_fin; apply: ltW; apply: bounded.
    exact: leq_addr i N.
  - have h : (fun i => weight (Z i) (U `&` partial_function_preimage
        (metric_density k (weight (Z i))) [set s | (s < 1)%E])) = (fun _ : nat => 0%E).
      by apply: funext=> i; exact: mass_below.
    rewrite h; apply/le_anti/andP; split.
    + apply: limn_esup_le=> x positive; exact: nearW (fun _ => ltW positive).
    + apply: le_trans _ (limn_einf_sup _).
      apply: limn_einf_ge=> x negative; exact: nearW (fun _ => ltW negative).
have [_ upper] := @allard_local_weight_weak_bounds R n k U W_ V open_U
  (fun i => is_V_ (j i)) is_V weak.
have measure_V := allard_local_weight_is_measure is_V.
have support_a : measure_support (weight V) a.
  apply: (measure_support_positive_neighborhood measure_V (measure_support_specification (weight V)) a).2.
  move=> G open_G Ga.
  have [e e0 contained] := (metricType_numDomainType.nbhs_mdistP a G).1
    (open_nbhs_nbhs (conj open_G Ga)).
  pose t := Num.min e r / 2.
  have min0 : 0 < Num.min e r by rewrite lt_min e0 r0.
  have t0 : 0 < t by rewrite /t divr_gt0 ?ltr0n.
  have t_small : t < Num.min e r.
    rewrite /t ltr_pdivrMr ?ltr0n //; lra.
  have /andP [te tr] : (t < e) && (t < r) by rewrite -lt_min.
  pose C := metric_closed_ball a t.
  have C_U : C `<=` U by move=> x hx; exact: le_lt_trans hx tr.
  have C_G : C `<=` G by move=> x hx; apply: contained; exact: le_lt_trans hx te.
  have limsup_bound := upper C (@euclidean_closed_metric_ball_compact R n a t) C_U.
  have lower : ((c*t^+k)%:E <= limn_esup (fun i => weight (W_ i) C))%E.
    apply: le_trans _ (limn_einf_sup _); apply: limn_einf_ge=> q below; apply: nearW=> i.
    exact: le_trans (ltW below) (radial (j i) t (ltac:(by rewrite t0 tr))).
  have positive : (0 < (c*t^+k)%:E)%E by rewrite lte_fin mulr_gt0 ?exprn_gt0.
  exact: lt_le_trans positive (le_trans lower (le_trans limsup_bound (measure_mono measure_V C_G))).
have mass_V := @menne2009_2_6_stationary_mass R n k U V a r open_U is_V stationary
  density_limit support_a r0 (@subset_refl X U).
rewrite -weight_total in total_V.
by move: (le_trans mass_V total_V); rewrite lee_fin.
Qed.

End DensityCompactLimit.
