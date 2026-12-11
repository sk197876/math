(** Giaquinta, Modica and Souček (1998), vol. II, Chap. 2, Sec. 4.3,
    proof of Lemma 1, p. 232: the set of points of [D] which are not
    Lebesgue points of a Sobolev function with [p > n - 1] has [H^1]
    measure zero. Blueprint lemma [lem:hnull] of
    [blueprint/gms_blueprint.tex]: the energy measure [mu = L^n |_ g] of
    Federer (1969), 2.4.10, p. 85, with [g = |Df|^p] on [D], and the
    density estimate 2.10.19(3), p. 181, compared with Hausdorff measure
    by 2.10.2(2), p. 171; compare Evans and Gariepy (1992), §4.8,
    Theorem 1, pp. 160–162. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology NormDifferentialUP
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanBallVolume
  RealPower ExtendedPositivePower TopologicalBorel MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension PartialExtendedOrderLoci
  MeasureDensity RestrictedIntegralIdentity FiniteLpLowerLimitFiniteness
  TotalScalarLpUP TotalScalarLpFiniteSeminorm MetricClosedBalls
  MetricDensities PositiveRadiusLimits ExtendedRealBounds HausdorffMeasure
  HausdorffSphericalComparison SphericalMetricDensityTheorems
  ExtendedRealOrderTopology TotalScalarLpClosure FunctionLatticeSeminormUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevGradientLength MollificationLpRestriction PotentialMorreyMollification.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
From Giaquinta1998 Require Import GmsLebesguePoint GmsLebesgueDecay.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [gms_energy_measure]: the measure [L^n |_ g] of Federer
    (1969), 2.4.10, p. 85, with [g(x) = h(x)^p] for [x] in [D] and
    [g(x) = 0] otherwise; blueprint miniremark [mr:lebesgue], with
    [h = |W|]. *)
Definition gms_energy_measure (R : realType) (n : nat)
    (D : set (R_n R n)) (p : R) (h : R_n R n -> R) :=
  measure_with_density (@euclidean_lebesgue_measure R n)
    (partial_function_zero_extension (0 : extended_real_line R) D
      (partial_function_total (fun z => extended_positive_power (h z)%:E p))).

(** Source for [gms_finite_density_bound]: if [Theta^*1(mu, x) < T]
    then [mu(B(x,r)) <= 2 T r] for small [r > 0]; definition of the upper
    density in Federer (1969), 2.10.19, p. 181, with [alpha(1) = 2],
    2.7.16, p. 135; equation [eq:decay:density] of blueprint lemma
    [lem:decay]. *)
Lemma gms_finite_density_bound (R : realType) (X : metricType R)
    (mu : set X -> \bar R) (x : X) (T : R) :
  is_measure mu -> (mu setT < +oo)%E ->
  (upper_metric_density 1 mu x < T%:E)%E ->
  exists e : R, 0 < e /\ forall r : R, 0 < r -> r < e ->
    (mu (metric_closed_ball x r) <= (2 * T * r)%:E)%E.
Proof.
move=> hm hfin hlt.
have [e [he hsup]] : exists e : R, 0 < e /\
    (extended_real_sup (positive_radius_values (metric_ball_density 1 mu x) e)
      < T%:E)%E.
  apply: contrapT=> hno; move: hlt; apply/negP; rewrite -leNgt.
  apply: extended_real_inf_greatest=> b [e [he ->]].
  rewrite leNgt; apply/negP=> hb; apply: hno; by exists e.
exists e; split=> // r hr hre.
have hv := extended_real_sup_upper
  (S := positive_radius_values (metric_ball_density 1 mu x) e)
  (ex_intro _ r (conj (introT andP (conj hr hre)) erefl)).
have hlt' := le_lt_trans hv hsup.
have h0 : (0 <= mu (metric_closed_ball x r))%E := measure_nonnegative hm _.
have hf : mu (metric_closed_ball x r) \is a fin_num.
  rewrite ge0_fin_numE //; apply: le_lt_trans _ hfin.
  have hmo := measure_mono hm (@subsetT _ (metric_closed_ball x r)).
  exact: hmo.
have h2r : 0 < euclidean_unit_ball_volume R 1 * r ^+ 1.
  by rewrite euclidean_unit_ball_volume1 expr1 mulr_gt0.
rewrite /metric_ball_density -(fineK hf) inver (gt_eqF h2r) -EFinM lte_fin
  in hlt'.
rewrite -(fineK hf) lee_fin; apply: ltW.
move: hlt'; rewrite euclidean_unit_ball_volume1 expr1 ltr_pdivrMr ?mulr_gt0 //.
by move=> h; nra.
Qed.

(** Source for [gms_domain_open]: a set containing a ball around each of
    its points is open; auxiliary. *)
Lemma gms_domain_open (R : realType) (n : nat)
    (D : set (inner_metric_space (@euclidean_inner_productP R n))) :
  (forall x, D x ->
    norm_domain_interior (inner_norm (@euclidean_inner_productP R n)) D x) ->
  open D.
Proof.
move=> hD; rewrite openE=> x hx.
have [r [hr hball]] := hD x hx.
apply/(metricType_numDomainType.nbhs_mdistP x D).2.
exists r=> // y hy.
have := hball (y - x); rewrite [x + _]addrC subrK; apply.
move: hy; rewrite /= inner_metric_distanceE.
by rewrite -inner_normN opprB.
Qed.

Section Energy.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation MT := [the metricType R of T].
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variables (D : set X) (p : R) (h : X -> R).
Hypothesis hh0 : forall x, 0 <= h x.
Local Notation G := (partial_function_total
  (fun z => extended_positive_power (h z)%:E p)).
Local Notation hd := (partial_function_zero_extension
  (0 : extended_real_line R) D G).
Local Notation mu := (gms_energy_measure D p h).

Let hnonneg :
  measure_almost_everywhere Leb (partial_extended_nonnegative_locus hd).
Proof.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_true hLeb)).
move=> x _; case: (pselect (D x))=> hx.
  exists (extended_positive_power (h x)%:E p); split.
    by apply/(partial_function_zero_extension_on _ _ _ hx).
  exact: extended_positive_power_nonnegative.
exists 0%E; split=> //.
by apply/(partial_function_zero_extension_off _ _ _ hx).
Qed.

(** Source for [gms_energy_is_measure]: Federer (1969), 2.4.10, p. 85. *)
Lemma gms_energy_is_measure : is_measure mu.
Proof. exact: measure_with_density_is_measure hLeb _ hnonneg. Qed.

(** Source for [gms_energy_closed_measurable]: closed sets are Borel,
    hence Lebesgue measurable, hence [mu] measurable by Federer (1969),
    2.4.10, p. 85; hypothesis of 2.10.19(3), p. 181. *)
Lemma gms_energy_closed_measurable (S : set MT) :
  closed S -> measure_measurable mu S.
Proof.
move=> hS; apply: measure_with_density_measurable hLeb _ _ hnonneg _.
exact: euclidean_borel_measurable (closed_borel_set hS).
Qed.

(** Source for [gms_energy_value]: [mu(S') = int_S h^p dL^n =
    ||h||_(p,S)^p] when [S' n D = S] and [S] is Lebesgue measurable;
    Federer (1969), 2.4.10, p. 85, and 2.4.12, p. 86; blueprint miniremark
    [mr:lebesgue]. *)
Lemma gms_energy_value (S S' : set X) :
  measure_measurable Leb S -> (forall x, (S' x /\ D x) <-> S x) ->
  total_scalar_lp (measure_restrict Leb S) p%:E h ->
  mu S' = (real_power
    (finite_total_scalar_lp_norm (measure_restrict Leb S) p%:E h) p)%:E.
Proof.
move=> hS hSS' hL.
have hI := nonnegative_total_lp_power_integral
  (measure_restrict_is_measure hLeb S) hL hh0.
have hI' := (restricted_integral_zero_extension_iff hLeb _ _ hS).1 hI.
have hJ : is_measure_integral Leb
    (partial_function_zero_extension (0 : extended_real_line R) S' hd)
    (real_power (finite_total_scalar_lp_norm (measure_restrict Leb S) p%:E h)
      p)%:E.
  have hgr x z : partial_function_graph
      (partial_function_zero_extension (0 : extended_real_line R) S G) x z <->
    partial_function_graph
      (partial_function_zero_extension (0 : extended_real_line R) S' hd) x z.
    rewrite !partial_function_zero_extension_graph; have := hSS' x.
    by case: (pselect (S x)); case: (pselect (S' x)); case: (pselect (D x));
      tauto.
  apply: (measure_integral_graph_equivalent _ hI')=> x z.
  first [exact: hgr x z | exact: iff_sym (hgr x z)].
rewrite /gms_energy_measure (measure_with_density_laws Leb hd S').
rewrite /measure_subset_upper_integral.
exact: measure_upper_integral_unique
  (measure_upper_integral_specification _ _) hJ.2.1.
Qed.


Hypothesis hDm : measure_measurable Leb D.
Hypothesis hL : total_scalar_lp (measure_restrict Leb D) p%:E h.

(** Source for [gms_energy_finite]: [mu(R^n) = ||h||_(p,D)^p < oo];
    blueprint miniremark [mr:lebesgue]. *)
Lemma gms_energy_finite : (mu setT < +oo)%E.
Proof.
rewrite (gms_energy_value hDm _ hL) ?ltry // => x.
by split; [case|move=> hx; split].
Qed.

(** Source for [gms_energy_hausdorff_null]: blueprint lemma
    [lem:hnull], first assertion: the set [E] where the upper density
    [Theta^*1(mu, x)] is infinite has [H^1(E) = 0], by Federer (1969),
    2.10.19(3), p. 181, with [V = R^n], and 2.10.2(2), p. 171. *)
Lemma gms_energy_hausdorff_null :
  @hausdorff_measure R MT 1
    [set x : MT | forall t : R, (t%:E < upper_metric_density 1 mu x)%E] = 0%E.
Proof.
set E := [set x : MT | forall t : R, (t%:E < upper_metric_density 1 mu x)%E].
have hm := gms_energy_is_measure.
have hfin := gms_energy_finite.
have hM0 : (0 <= mu setT)%E by exact: (measure_nonnegative hm).
pose M := fine (mu setT).
have hMf : mu setT = M%:E by rewrite /M fineK // ge0_fin_numE.
have hM : 0 <= M by rewrite /M fine_ge0.
have hS : @spherical_measure R MT 1 E = 0%E.
  apply/eqP.
  rewrite eq_le (measure_nonnegative (spherical_measure_is_measure MT 1)).
  rewrite andbT.
  apply/lee_addgt0Pr=> e he; rewrite add0e.
  pose t := M / e + 1.
  have ht : 0 < t := ltr_wpDl (divr_ge0 hM (ltW he)) ltr01.
  have h0 := federer_2_10_19_3 hm gms_energy_closed_measurable openT
    (@subsetT _ E) (fun x hx => hx t).
  have hinv : (0 <= (t^-1)%:E)%E by rewrite lee_fin invr_ge0 ltW.
  have h1 := lee_wpmul2l hinv h0.
  rewrite muleA -EFinM mulVf ?gt_eqF // mul1e in h1.
  apply: le_trans h1 _; rewrite hMf -EFinM lee_fin.
  have hMt : M <= e * t.
    by rewrite /t mulrDr mulr1 mulrCA mulfV ?gt_eqF // mulr1 lerDl ltW.
  by rewrite mulrC ler_pdivrMr.
have hH := @hausdorff_measure_le_spherical_measure R MT 1 E.
rewrite hS in hH; apply/eqP; rewrite eq_le hH /=.
exact: (measure_nonnegative (hausdorff_measure_is_measure MT 1)).
Qed.

End Energy.

Section LebesguePoints.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation MT := [the metricType R of T].
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variables (D : set X) (hD : forall x, D x -> norm_domain_interior NX D x).
Variables (p : R) (f : X -> R) (w : 'I_n -> X -> R).
Local Notation W x := ([ffun j => w j x] : X).
Local Notation Wlen := (fun x => NX (W x)).
Local Notation LD g := (total_scalar_lp (measure_restrict Leb D) p%:E g).
Local Notation B c a := [set z : T | NX (z - c) < a].
Hypotheses (hn : (0 < n)%N) (hp : 1 < p) (hpn : (n.-1)%:R < p).
Hypothesis hf : LD f.
Hypothesis hw : forall j, LD (w j) /\
  @has_weak_derivative R n D hD 1%N (gt_one_coordinate_multiindex j) f (w j).
Local Notation mu := (gms_energy_measure D p Wlen).

Let hDm : measure_measurable Leb D.
Proof.
exact: euclidean_borel_measurable (open_borel_set (gms_domain_open hD)).
Qed.

Let hW0 x : 0 <= Wlen x.
Proof. exact: inner_norm_nonnegative. Qed.

Let hLW : LD Wlen.
Proof.
apply: (gt_sobolev_gradient_length_lp (measure_restrict_is_measure hLeb D)
  (ltW hp) (f := fun x => W x))=> i.
have -> : (fun x => W x i) = w i by apply: funext=> x; rewrite ffunE.
exact: (hw i).1.
Qed.

(** Source for [gms_energy_sobolev_finite]: [mu(R^n) = int_D |Df|^p <
    oo]; blueprint miniremark [mr:lebesgue]. *)
Lemma gms_energy_sobolev_finite : (mu setT < +oo)%E.
Proof. exact: gms_energy_finite hW0 hDm hLW. Qed.

(** Source for [gms_energy_decay_estimate]: blueprint lemma [lem:decay]
    in the form used for [lem:hnull] and [lem:sphere-holder]: if
    [B(x,r0) c D] and [mu(U(x,s)) <= T0 s] for [0 < s < e], then [f] has
    a Lebesgue value [y] at [x], and [int_{U(x,s)} |f - y| <= C s^alpha
    alpha(n) s^n] for [0 < s <= min(r0/2, e/2)], with the constant [C] of
    [gms_decay_constant] depending only on [n], [p] and [T0]. *)
Lemma gms_energy_decay_estimate (x : T) (r0 e T0 : R) :
  0 < r0 -> (forall z, NX (z - x) < r0 -> D z) -> 0 < e -> 0 <= T0 ->
  (forall s, 0 < s -> s < e -> (mu (B x s) <= (T0 * s)%:E)%E) ->
  exists y : R, gms_lebesgue_value f x y /\
    forall s, 0 < s -> s <= Num.min (r0 / 2) (e / 2) ->
      total_scalar_lp (measure_restrict Leb (B x s)) 1%:E f /\
      total_scalar_lp (measure_restrict Leb (B x s)) 1%:E
        (fun z => `|f z - y|) /\
      finite_total_scalar_lp_norm (measure_restrict Leb (B x s)) 1%:E
        (fun z => `|f z - y|) <=
      gms_decay_constant n p T0 * real_power s (gms_holder_exponent n p) *
        (@euclidean_unit_ball_volume R n * s ^+ n).
Proof.
move=> hr0 hball he hT0 hdens.
have hp1 := ltW hp.
have hp0 : 0 < p := lt_trans ltr01 hp.
pose s0 := Num.min (r0 / 2) (e / 2).
have hs0 : 0 < s0 by rewrite lt_min !divr_gt0.
have hs0r : s0 < r0.
  have h : s0 <= r0 / 2 by rewrite ge_min lexx.
  by apply: le_lt_trans h _; rewrite ltr_pdivrMr //; lra.
have hs0e : s0 < e.
  have h : s0 <= e / 2 by rewrite ge_min lexx orbT.
  by apply: le_lt_trans h _; rewrite ltr_pdivrMr //; lra.
have hsub s : s <= r0 -> forall z, B x s z -> D z.
  by move=> hs z hz; apply: hball; exact: lt_le_trans hz hs.
have hLball g s : s <= r0 -> LD g ->
    total_scalar_lp (measure_restrict Leb (B x s)) p%:E g.
  move=> hs hg.
  have hA := @measure_restrict_measurable R T Leb D (B x s)
    (@gt_ball_lebesgue_measurable R n x s).
  have [h _] := gt_7_2_restriction_lp_bound (measure_restrict_is_measure hLeb D)
    hp1 hA hg.
  have e1 : measure_restrict (measure_restrict Leb D) (B x s) =
      measure_restrict Leb (B x s).
    apply: funext=> S; rewrite /measure_restrict; congr (Leb _).
    apply/seteqP; split=> z; first by case.
    by move=> [hz hS]; split; [exact: hsub hs z hz|split].
  by rewrite e1 in h.
apply: (@gms_decay_lebesgue_estimate R n x p r0 s0 T0 f w hn hp hpn hs0 hs0r
  hT0).
- exact: hLball f r0 (lexx _) hf.
- move=> j; split; first exact: hLball (w j) r0 (lexx _) (hw j).1.
  exact: (@giusti_10_3_weak_derivative_restrict R n (B x r0) D
    (@gt_ball_norm_domain_interior R n x r0) hD (hsub r0 (lexx _)) 1%N
    (gt_one_coordinate_multiindex j) f (w j) (hw j).2).
move=> s hs hss0.
have hsr0 : s <= r0 := ltW (le_lt_trans hss0 hs0r).
have hLs := hLball Wlen s hsr0 hLW.
split=> //.
have hiff z : (B x s z /\ D z) <-> B x s z.
  by split=> [[]|h] //; split=> //; exact: hsub s hsr0 z h.
have hval := gms_energy_value (D := D) hW0
  (@gt_ball_lebesgue_measurable R n x s) hiff hLs.
have hd := hdens s hs (le_lt_trans hss0 hs0e).
have hN0 := function_seminorm_nonnegative
  (finite_total_scalar_lp_norm_laws (measure_restrict_is_measure hLeb (B x s))
    p%:E) hLs.
have hpow : real_power (finite_total_scalar_lp_norm
    (measure_restrict Leb (B x s)) p%:E Wlen) p <= T0 * s.
  by rewrite -lee_fin -hval.
rewrite -[X in X <= _](real_power_root_cancel hN0 hp0).
by apply: real_power_monotone=> //; rewrite ?real_power_nonnegative ?invr_gt0.
Qed.

(** Source for [gms_lebesgue_points_hausdorff_null]: blueprint lemma
    [lem:hnull]: the set [E] of points where the energy density
    [Theta^*1(mu, x)] is infinite has [H^1(E) = 0], and [f] has a
    Lebesgue value at each point of [D \ E] by blueprint lemma
    [lem:decay]; Giaquinta, Modica and Souček (1998), vol. II, p. 232,
    first sentence of the proof of Lemma 1. *)
Theorem gms_lebesgue_points_hausdorff_null :
  @hausdorff_measure R MT 1
    [set x : MT | forall t : R, (t%:E < upper_metric_density 1 mu x)%E] = 0%E
  /\ forall x, D x ->
    ~ (forall t : R, (t%:E < upper_metric_density 1 mu x)%E) ->
    exists y : R, gms_lebesgue_value f x y.
Proof.
split; first exact: gms_energy_hausdorff_null hW0 hDm hLW.
move=> x hx hE.
have [T0 hT0] : exists T0 : R, (upper_metric_density 1 mu x < T0%:E)%E.
  apply: contrapT=> hno; apply: hE=> t.
  rewrite ltNge; apply/negP=> ht; apply: hno; exists (t + 1).
  by apply: le_lt_trans ht _; rewrite lte_fin; lra.
have hmm := gms_energy_is_measure D p Wlen.
have [e [he hdens]] := gms_finite_density_bound hmm
  (gms_energy_finite hW0 hDm hLW) hT0.
have [r0 [hr0 hball]] := hD hx.
have hball' z : NX (z - x) < r0 -> D z.
  by move=> hz; have := hball (z - x); rewrite [x + _]addrC subrK; apply.
have ht : 0 <= 2 * `|T0| by rewrite mulr_ge0.
have hopen s : 0 < s -> s < e -> (mu (B x s) <= (2 * `|T0| * s)%:E)%E.
  move=> hs hse.
  have hcl : B x s `<=` metric_closed_ball (x : MT) s.
    move=> z hz; rewrite /metric_closed_ball /= inner_metric_distanceE.
    by rewrite -inner_normN opprB ltW.
  apply: le_trans (measure_mono hmm hcl) _; apply: le_trans (hdens s hs hse) _.
  by rewrite lee_fin ler_pM2r // ler_pM2l //; exact: ler_norm.
have [y [hy _]] := gms_energy_decay_estimate hr0 hball' he ht hopen.
by exists y.
Qed.

End LebesguePoints.
