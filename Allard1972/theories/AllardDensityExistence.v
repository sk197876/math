(** Allard (1972), 5.1(4), p. 446, as corollary al:5.1(4) of the Allard
    blueprint (sections2to5.tex), for a varifold V in an open set U of R^n
    whose first variation is a Radon measure on U: Theta^k(||V||, x) exists
    in R for ||V|| almost all x in U, and Theta^k(||V||, .) is ||V||
    measurable. By 4.3, ||delta V|| / ||V||(x) < oo for ||V|| almost all x;
    the local form [allard_4_3_3_local] follows from [allard_4_3_3_finite]
    by a compact exhaustion of U and the localisation
    [allard_radial_local_varifold]. At such x in spt ||V|| the hypothesis of
    5.1(3) ([allard_5_1_3]) holds with Lambda = ||delta V|| / ||V||(x) + 1
    and small R, and ||V||(U ~ spt ||V||) = 0.

    Divergences. ||delta V|| is a Radon measure on U is written as
    finiteness of ||delta V|| on compact subsets of U, as in
    [AllardMonotonicityLemma]. ||V|| is the measure on R^n carried by U;
    "||V|| almost all x in U" is "||V|| almost all x in R^n". In the local
    form of 4.3(3), ||delta V|| / ||V||(x) is written as the common limit
    of ||delta V|| B(x,r) / ||V|| B(x,r) as r -> 0+, which is the centred
    ball derivative of Federer 2.9.1. Theta^k(||V||, .) is the partial
    function of Federer 2.10.19 with values in the extended real line;
    its measurability is derived from the Borel measurability of the upper
    density Theta^*k(||V||, .) ([metric_upper_density_borel], Federer
    2.10.19 and 3.3.15), which agrees with Theta^k(||V||, .) wherever the
    latter exists. The blueprint argues instead with the upper
    semicontinuity of x -> t^(-k) ||V|| B(x,t) and rational t -> 0+. The
    equality ||V||(U ~ spt ||V||) = 0 is obtained from Federer 2.2.5 for
    the localised weights, since ||V|| need not be a Radon measure on
    R^n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets cardinality
  functions reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MetricClosedBalls MetricSubsetBackground EuclideanClosedBallCompact RealMetricBackground
  EuclideanBallVolume MetricDensities PositiveRadiusLimits PositiveRadiusFiniteApproximation
  PositiveRadiusEventualCongruence MetricUpperDensityBorel MeasureUP MeasureBasic
  MeasurePushforward PushforwardMeasurableSets MeasureAlmostUP MeasureAlmostBasic
  MeasureSupportUP MeasureSupport RadonSupport RadonMeasureUP PartialFunctionUP
  PartialFunctionBasic PartialFunctionPreimages MeasurableFunctionUP MeasurableBorelFamily
  MeasurableAlmostModification BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  RealExponentialSealed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardFirstVariationDerivative AllardLocalVarifolds AllardLocalFirstVariation
  AllardRadialLocalVarifold AllardMonotonicityFormula AllardMonotonicityLemma.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardDensityExistence.
Variables (R : realType) (n k : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation cb := (@metric_closed_ball R X).

(** Source for [allard_open_exhaustion]: compact exhaustion of an open set
    U of R^n used in the proof of Allard 5.1(4), p. 446: the points x with
    |x| <= j and |x - y| >= 1/(j+1) for y in R^n ~ U. Definition. *)
Definition allard_open_exhaustion (U : set X) (j : nat) : set X :=
  cb 0 j%:R `\` \bigcup_(y in ~` U) [set x | mdist y x < (j.+1%:R)^-1].

(** Source for [allard_open_exhaustion_compact]: the exhaustion sets are
    compact, being closed subsets of B(0,j). Supporting result. *)
Lemma allard_open_exhaustion_compact (U : set X) (j : nat) :
  compact (allard_open_exhaustion U j).
Proof.
apply: (subclosed_compact _ (@euclidean_closed_metric_ball_compact R n 0 j%:R)).
  rewrite /allard_open_exhaustion setDE; apply: closedI.
    exact: metric_closed_ball_closed.
  apply: open_closedC; apply: bigcup_open=> y _.
  exact: metric_open_ball_open.
by move=> x [].
Qed.

(** Source for [allard_open_exhaustion_sub]: the exhaustion sets lie in U.
    Supporting result. *)
Lemma allard_open_exhaustion_sub (U : set X) (j : nat) : allard_open_exhaustion U j `<=` U.
Proof.
move=> x [_ far]; apply: contrapT=> outside; apply: far; exists x=> //=.
by rewrite mdistxx invr_gt0 ltr0n.
Qed.

(** Source for [allard_open_exhaustion_cover]: every point of the open set
    U lies in one of the exhaustion sets. Supporting result. *)
Lemma allard_open_exhaustion_cover (U : set X) (x : X) :
  open U -> U x -> exists j, allard_open_exhaustion U j x.
Proof.
move=> open_U Ux.
have [e e0 near_U] := (metricType_numDomainType.nbhs_mdistP x U).1
  (open_nbhs_nbhs (conj open_U Ux)).
have {}e0 : (0 : R) < e by [].
have bound0 : 0 <= mdist (0 : X) x + e^-1 by rewrite addr_ge0 ?mdist_ge0 // invr_ge0 ltW.
pose j := Num.bound (mdist (0 : X) x + e^-1).
have lt_j := archi_boundP bound0.
exists j; split.
  rewrite /metric_closed_ball /=.
  have : 0 <= e^-1 by rewrite invr_ge0 ltW.
  rewrite -/j in lt_j; lra.
move=> [y outside near_y]; apply: outside; apply: near_U; rewrite /= metric_sym.
apply: lt_le_trans near_y _.
rewrite -[e]invrK lef_pV2 ?posrE ?invr_gt0 ?ltr0n //.
rewrite -/j in lt_j; have : (j%:R : R) <= j.+1%:R by rewrite ler_nat.
have : 0 <= mdist (0 : X) x by exact: mdist_ge0.
lra.
Qed.

(** Source for [allard_ratio_le]: proof of Allard 5.1(4), p. 446: if
    ||delta V|| B / ||V|| B <= Lambda, with ||V|| B finite and the
    extended-real quotient, then ||delta V|| B <= Lambda ||V|| B.
    Supporting result. *)
Lemma allard_ratio_le (v m : \bar R) (L : R) :
  (0 <= v)%E -> (0 <= m)%E -> m \is a fin_num -> (v / m <= L%:E)%E -> (v <= L%:E * m)%E.
Proof.
move=> v0; case: m=> [m||] // m0 _; rewrite lee_fin in m0.
have [->|m_ne] := eqVneq m 0.
  rewrite mule0 inve0=> ratio.
  have [v_pos|//] := ltP 0%E v.
  by rewrite gt0_muley // leNgt ltey in ratio.
have m_pos : 0 < m by rewrite lt_neqAle eq_sym m_ne.
by rewrite inver (negbTE m_ne) lee_pdivrMr.
Qed.

Section Domain.
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation mu := (varifold_weight ambient).
Local Notation ratio rho nu x := (fun r : R => (rho (cb x r) / nu (cb x r))%E).

(** Source for [allard_local_weight_outside]: Allard 3.1, p. 429: the
    weight of a varifold in U, as a measure on R^n, vanishes on R^n ~ U.
    Supporting result. *)
Lemma allard_local_weight_outside :
  @allard_local_varifold R n k U V -> mu (~` U) = 0%E.
Proof.
move=> [measure_V _].
rewrite /varifold_weight /allard_local_to_ambient /measure_pushforward.
have -> : set_val @^-1` (pi @^-1` ~` U) = set0 :> set L.
  by apply/seteqP; split=> z // outside; apply: outside; exact: set_valP z.
exact: measure_empty measure_V.
Qed.

(** Source for [allard_local_almost_everywhere]: proof of Allard 5.1(4),
    p. 446: a property holds for ||V|| almost all x if, for every compact
    subset C of U, it holds for ||V|| almost all x in C. Supporting
    result. *)
Lemma allard_local_almost_everywhere (Q : set X) :
  open U -> @allard_local_varifold R n k U V ->
  (forall C : set X, compact C -> C `<=` U -> mu (C `\` Q) = 0%E) ->
  measure_almost_everywhere mu Q.
Proof.
move=> open_U is_V null_compact.
have measure_ambient : is_measure ambient := measure_pushforward_is_measure set_val is_V.1.
have measure_mu := measure_pushforward_is_measure pi measure_ambient.
pose K := allard_open_exhaustion U.
have null_union : mu (\bigcup_(j in [set: nat]) (K j `\` Q)) = 0%E.
  apply: (measure_null_countable_union measure_mu (countableP setT))=> j _.
  exact: null_compact _ (@allard_open_exhaustion_compact U j) (@allard_open_exhaustion_sub U j).
rewrite /measure_almost_everywhere.
apply: (measure_null_subset measure_mu _
  (measure_null_union measure_mu (allard_local_weight_outside is_V) null_union)).
move=> x notQ; case: (pselect (U x))=> [Ux|outside]; last by left.
right; have [j Kj] := allard_open_exhaustion_cover open_U Ux.
by exists j.
Qed.

(** Source for [allard_4_3_3_local]: Allard 4.3, p. 435, as used in the
    proof of 5.1(4), p. 446, for V in V_k(U) with ||delta V|| a Radon
    measure on U: for ||V|| almost all x in U, ||delta V|| / ||V||(x) is a
    nonnegative real number q, the common limit of
    ||delta V|| B(x,r) / ||V|| B(x,r) as r -> 0+. Direct formalisation,
    with the divergences of the module header. *)
Theorem allard_4_3_3_local :
  open U -> @allard_local_varifold R n k U V ->
  (forall C : set X, compact C -> C `<=` U -> (variation C < +oo)%E) ->
  measure_almost_everywhere mu [set x | U x /\ exists q : R, [/\ 0 <= q,
    positive_radius_upper_limit (ratio variation mu x) = q%:E &
    positive_radius_lower_limit (ratio variation mu x) = q%:E]].
Proof.
move=> open_U is_V finite_local.
apply: allard_local_almost_everywhere=> // C compact_C C_U.
have [W [H [is_W radon_delta [open_H [C_H H_U]] _ [same_weight same_delta]]]] :=
  @allard_radial_local_varifold R n k U V C is_V open_U compact_C C_U finite_local.
have [measure_W _] := allard_3_1 is_W.
have good := allard_4_3_3_finite is_W radon_delta.
rewrite -same_weight; last by move=> x [Cx _]; exact: C_H.
apply: (measure_null_subset measure_W _ good)=> x [Cx bad] [q [q0 _ upper lower]].
apply: bad; split; first exact: C_U.
have [e e0 near_H] := (metricType_numDomainType.nbhs_mdistP x H).1
  (open_nbhs_nbhs (conj open_H (C_H x Cx))).
have same r : 0 < r < e -> ratio (total_first_variation W) (varifold_weight W) x r =
    ratio variation mu x r.
  move=> /andP [_ r_e]; have ball_H : cb x r `<=` H.
    by move=> y hy; apply: near_H; exact: le_lt_trans hy r_e.
  by rewrite same_weight // same_delta.
have [upperE lowerE] := positive_radius_limits_eventual_congr e0 same.
by exists q; split=> //; [rewrite -upperE | rewrite -lowerE].
Qed.

(** Source for [allard_local_support_almost]: proof of Allard 5.1(4),
    p. 446, with Federer 2.2.5, p. 62: ||V||(U ~ spt ||V||) = 0.
    Supporting result. *)
Lemma allard_local_support_almost :
  open U -> @allard_local_varifold R n k U V ->
  (forall C : set X, compact C -> C `<=` U -> (variation C < +oo)%E) ->
  measure_almost_everywhere mu (measure_support mu).
Proof.
move=> open_U is_V finite_local.
have measure_ambient : is_measure ambient := measure_pushforward_is_measure set_val is_V.1.
have measure_mu := measure_pushforward_is_measure pi measure_ambient.
apply: allard_local_almost_everywhere=> // C compact_C C_U.
have [W [H [is_W _ [open_H [C_H _]] _ [same_weight _]]]] :=
  @allard_radial_local_varifold R n k U V C is_V open_U compact_C C_U finite_local.
have [measure_W radon_W] := allard_3_1 is_W.
rewrite -same_weight; last by move=> x [Cx _]; exact: C_H.
apply: (measure_null_subset measure_W _ (radon_support_complement_null measure_W radon_W)).
move=> x [Cx not_support] support_W; apply: not_support.
apply: (measure_support_neighborhood_law (measure_support_specification mu) x).2.
move=> G open_G Gx null_G.
apply: ((measure_support_neighborhood_law (measure_support_specification (varifold_weight W))
  x).1 support_W (G `&` H) (openI open_G open_H) (conj Gx (C_H x Cx))).
rewrite same_weight; last by move=> y [].
by apply: (measure_null_subset measure_mu _ null_G)=> y [].
Qed.

(** Source for [allard_5_1_4]: Allard 5.1(4), p. 446, with the blueprint
    corollary al:5.1(4): if V in V_k(U) and ||delta V|| is a Radon measure
    on U, then Theta^k(||V||, x) exists in R for ||V|| almost all x in U,
    and Theta^k(||V||, .) is ||V|| measurable. Direct formalisation, with
    the divergences of the module header. *)
Theorem allard_5_1_4 :
  open U -> @allard_local_varifold R n k U V ->
  (forall C : set X, compact C -> C `<=` U -> (variation C < +oo)%E) ->
  measure_almost_everywhere mu
    [set x | exists c : R, partial_function_graph (metric_density k mu) x c%:E] /\
  @is_measure_measurable_function R X (extended_real_line R) mu (metric_density k mu).
Proof.
move=> open_U is_V finite_local.
have measure_ambient : is_measure ambient := measure_pushforward_is_measure set_val is_V.1.
have measure_mu := measure_pushforward_is_measure pi measure_ambient.
have mu_ge0 (A : set X) : (0 <= mu A)%E := measure_nonnegative measure_mu _.
have measure_variation := allard_local_total_first_variation_is_measure is_V.
have exists_density : measure_almost_everywhere mu
    [set x | exists c : R, partial_function_graph (metric_density k mu) x c%:E].
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_and measure_mu
    (allard_4_3_3_local open_U is_V finite_local)
    (allard_local_support_almost open_U is_V finite_local))).
  move=> x [[Ux [q [q0 upper _]]] support_x].
  have [e e0 near_U] := (metricType_numDomainType.nbhs_mdistP x U).1
    (open_nbhs_nbhs (conj open_U Ux)).
  have {}e0 : (0 : R) < e by [].
  have upper_le : (positive_radius_upper_limit (ratio variation mu x) <= q%:E)%E.
    by rewrite upper.
  have [d [d0 close]] := positive_radius_upper_finite_approximation upper_le ltr01.
  pose Rad := Num.min (d / 2) (e / 2).
  have Rad0 : 0 < Rad by rewrite lt_min !divr_gt0.
  have Rad_d : Rad < d by rewrite gt_min; apply/orP; left; lra.
  have Rad_e : Rad < e by rewrite gt_min; apply/orP; right; lra.
  have ball_U t : t <= Rad -> cb x t `<=` U.
    by move=> tRad y hy; apply: near_U; exact: le_lt_trans hy (le_lt_trans tRad Rad_e).
  have Lambda0 : 0 <= q + 1 by rewrite addr_ge0.
  have bound r : 0 < r -> r < Rad ->
      (variation (cb x r) <= (q + 1)%:E * mu (cb x r))%E.
    move=> r0 rRad; apply: allard_ratio_le.
    - exact: measure_nonnegative measure_variation _.
    - exact: mu_ge0.
    - rewrite ge0_fin_numE ?mu_ge0 //.
      exact: (allard_local_weight_compact_finite open_U is_V finite_local
        (@euclidean_closed_metric_ball_compact R n x r) (ball_U r (ltW rRad))).
    - by apply: close; rewrite r0 (lt_trans rRad Rad_d).
  have [_ [c density]] :=
    allard_5_1_3 open_U is_V finite_local Lambda0 support_x Rad0 (ball_U Rad (lexx _)) bound.
  by exists c.
split=> //.
have open_measurable (G : set X) : open G -> measure_measurable mu G.
  move=> open_G; apply: pushforward_measurable_from_preimage.
  apply: allard_ambient_open_measurable is_V _.
  by move/continuousP: (@grassmann_bundle_point_continuous R n k); apply.
have borel_upper := metric_upper_density_borel k measure_mu.
have measurable_upper : @is_measure_measurable_function R X (extended_real_line R) mu
    (partial_function_total (fun x : X => (upper_metric_density k mu x : extended_real_line R))).
  constructor.
    by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true measure_mu.
  move=> G open_G; rewrite partial_function_total_preimage.
  exact: open_measurable_implies_borel_measurable measure_mu open_measurable _
    (borel_upper G open_G).
apply: (measurable_function_almost_equal measure_mu measurable_upper).
apply: (measure_almost_everywhere_mono measure_mu _ exists_density)=> x [c density].
by exists c%:E; split=> //; rewrite /= density.1.
Qed.

End Domain.

End AllardDensityExistence.
