(** Federer (1969), 4.5.4, p. 477. The volume cut out by a
    ball from a measurable set is continuous in the radius.
    The difference of the unrestricted ball volumes controls
    each increment of the restricted volume. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module realfun lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric RealNormUP HilbertFormCompactness
  MetricClosedBalls EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanBallShellNull EuclideanLebesgueDimensions MeasureUP MeasureBasic
  MeasureSplit MeasureFiniteClosure RealMetricBackground TopologicalBorel
  BorelRegularMeasureUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreBallVolumeRadius.
Variable R : realType.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Local Notation RL := (real_line_metric R).
Variable P : set X.
Variable a : X.

(** Source for [subgraph_core_restricted_radius_volume]: the
    numerator of the continuous radius quotient on p. 477. *)
Definition subgraph_core_restricted_radius_volume (s : R) : R :=
  fine (L (P `&` metric_closed_ball a s)).
Local Notation Q := subgraph_core_restricted_radius_volume.
Local Notation Ball s := (metric_closed_ball a s).
Local Notation Vol s := (alpha * (Num.max 0 s)^+n).

(** Source for [subgraph_core_total_radius_volume]: the polynomial
    ball volume of 2.7.16, p. 135. Negative radii are assigned the
    volume of the empty ball. *)
Local Lemma subgraph_core_total_radius_volume s : L (Ball s) = (Vol s)%:E.
Proof.
case: (leP 0 s) => hs.
  exact: (@euclidean_closed_ball_normalized_volume R n a s hs).
have e : Ball s = set0.
  apply/seteqP; split=> x; last by [].
  move=> hx; have h := le_trans (mdist_ge0 a x) hx.
  by move: (lt_le_trans hs h); rewrite ltxx.
have eN : (n == 0%N) = false by rewrite eq_sym (ltn_eqF hn).
by rewrite e (measure_empty hm) expr0n eN mulr0.
Qed.

(** Source for [subgraph_core_restricted_radius_volume_actual]: the
    numerator used on p. 477 is finite in every ball. *)
Lemma subgraph_core_restricted_radius_volume_actual s :
  L (P `&` Ball s) = (Q s)%:E.
Proof.
apply/esym/fineK.
have h := @measure_mono R X L hm (P `&` Ball s) (Ball s) (fun x hx => hx.2).
rewrite subgraph_core_total_radius_volume in h.
by rewrite (ge0_fin_numE (measure_nonnegative hm _)) (le_lt_trans h (ltry _)).
Qed.

(** Source for [subgraph_core_restricted_radius_volume_open]: use
    either open or closed balls in the radius argument of p. 477,
    by the equality of their Lebesgue volumes, 2.7.16, p. 135. *)
Lemma subgraph_core_restricted_radius_volume_open s : 0 < s ->
  L (P `&` [set x : X |
    inner_norm (@euclidean_inner_productP R n) (x-a) < s]) = (Q s)%:E.
Proof.
move=> hs.
pose O : set X := [set x | inner_norm (@euclidean_inner_productP R n) (x-a)<s].
have eO : O = [set x : X | mdist a x < s].
  pose N := inner_norm (@euclidean_inner_productP R n).
  have hN := inner_norm_real_norm (@euclidean_inner_productP R n).
  apply/seteqP; split=> x.
  - change (N (x-a) < s -> N (a-x) < s).
    have e : N (a-x) = N (x-a) :=
      @real_seminorm_subtract R (R_n R n) N hN.1 a x.
    by rewrite e.
  change (N (a-x) < s -> N (x-a) < s).
  have e : N (a-x) = N (x-a) :=
    @real_seminorm_subtract R (R_n R n) N hN.1 a x.
  by rewrite e.
have hOS : O `<=` Ball s.
  rewrite eO; by move=> x hx; exact: ltW hx.
have eNull : L (Ball s `\` O) = 0%E.
  by rewrite eO; exact: (@euclidean_positive_ball_shell_null R n a s hs).
apply/eqP; rewrite eq_le -subgraph_core_restricted_radius_volume_actual.
apply/andP; split.
- apply: (@measure_mono R X L hm _ _) => x [hx ho].
  exact: (conj hx (hOS x ho)).
have hCover : P `&` Ball s `<=` (P `&` O) `|` (Ball s `\` O).
  move=> x [hx hb]; case: (pselect (O x))=> ho; [left|right]; by split.
have h := @measure_binary_cover R X L hm _ _ _ hCover.
by rewrite eNull adde0 in h.
Qed.

(** Source for [subgraph_core_restricted_radius_volume_increment]:
    the increase of restricted volume between two radii is bounded
    by the volume of the unrestricted annulus, for 4.5.4, p. 477. *)
Local Lemma subgraph_core_restricted_radius_volume_increment r s : r <= s ->
  0 <= Q s - Q r <= Vol s - Vol r.
Proof.
move=> hrs.
have hSub : Ball r `<=` Ball s := fun x hx => le_trans hx hrs.
have hSubP : P `&` Ball r `<=` P `&` Ball s :=
  fun x hx => conj hx.1 (hSub x hx.2).
have hMono := measure_mono hm hSubP.
rewrite !subgraph_core_restricted_radius_volume_actual lee_fin in hMono.
apply/andP; split; first by rewrite subr_ge0.
have hCover : P `&` Ball s `<=` (P `&` Ball r) `|` (Ball s `\` Ball r).
  move=> x [hx hb]; case: (pselect (Ball r x))=> hr; [left|right]; by split.
have h := @measure_binary_cover R X L hm _ _ _ hCover.
have hFin : (L (Ball s `\` Ball r) < +oo)%E.
  have hM := @measure_mono R X L hm (Ball s `\` Ball r) (Ball s)
    (fun x hx => hx.1).
  rewrite subgraph_core_total_radius_volume in hM.
  exact: le_lt_trans hM (ltry _).
pose v := fine (L (Ball s `\` Ball r)).
have eV : L (Ball s `\` Ball r) = v%:E.
  apply/esym/fineK.
  by rewrite (ge0_fin_numE (measure_nonnegative hm _)).
have hR : measure_measurable L (Ball r).
  apply: (borel_regular_borel_measurable hm
    (euclidean_lebesgue_borel_regular R n)).
  apply: closed_borel_set.
  exact: (@metric_closed_ball_closed R X a r).
have hDec := hR (Ball s).
have eInt : Ball s `&` Ball r = Ball r by apply/setIidPr.
rewrite eInt !subgraph_core_total_radius_volume eV -EFinD in hDec.
have hDecR := EFin_inj hDec.
rewrite !subgraph_core_restricted_radius_volume_actual eV -EFinD lee_fin in h.
lra.
Qed.

(** Source for [subgraph_core_restricted_radius_volume_continuous]:
    continuity of the numerator of Federer's radius quotient,
    4.5.4, p. 477, follows from the volume of an annulus. *)
Theorem subgraph_core_restricted_radius_volume_continuous :
  continuous (Q : RL -> RL).
Proof.
have hCap r s : `|Q r - Q s| <= `|Vol r - Vol s|.
  case: (leP r s)=> hrs.
  - have /andP [hd h] := subgraph_core_restricted_radius_volume_increment hrs.
    have hVol := le_trans hd h.
    by rewrite -[Q r-Q s]opprB -[Vol r-Vol s]opprB !normrN
      (ger0_norm hd) (ger0_norm hVol).
  have /andP [hd h] :=
    subgraph_core_restricted_radius_volume_increment (ltW hrs).
  have hVol := le_trans hd h.
  by rewrite (ger0_norm hd) (ger0_norm hVol).
pose U (s : RL) : RL := Vol s.
have hMax : continuous (fun s : RL => (Num.max 0 s : RL)).
  move=> s; apply: (@continuous_max R RL (fun _ => 0) (fun u => u) s).
  - exact: cvg_cst.
  exact: cvg_id.
have hPow : continuous (fun s : RL => (s^+n : RL)).
  exact: exprn_continuous.
have hU : continuous U.
  move=> s; apply: (@continuousM R R^o (fun _ => alpha)
    (fun y => (Num.max 0 y)^+n) s).
  - exact: cst_continuous.
  exact: (@continuous_comp RL RL RL (fun y => Num.max 0 y)
    (fun y => y^+n) s (hMax s) (hPow (Num.max 0 s))).
move=> s D hD.
have [e he hBall] := proj1
  (metricType_numDomainType.nbhs_mdistP (Q s : RL) D) hD.
have hW : nbhs (U s) [set y : RL | mdist (U s) y < e].
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP (U s) _)).
  by exists e.
have [d hd hSmall] := proj1 (metricType_numDomainType.nbhs_mdistP s _)
  (hU s _ hW).
apply: (proj2 (metricType_numDomainType.nbhs_mdistP s _)).
exists d=> // y hy; apply: hBall.
have h : `|Vol s - Vol y| < e := hSmall y hy.
change (is_true (`|Q s - Q y| < e)).
exact: le_lt_trans (hCap s y) h.
Qed.

End SubgraphCoreBallVolumeRadius.
