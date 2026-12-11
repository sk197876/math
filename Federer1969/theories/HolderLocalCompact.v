(** Federer (1969), 5.2.15, p. 558, last sentence of the proof: a map
    which satisfies a Hölder condition with exponent delta on an open
    ball about each point of a set U satisfies one on every compact
    subset K of U. Finitely many balls cover K; two points closer than
    a Lebesgue number of this cover lie in one ball, and the distance
    of the images of two other points is bounded by a constant. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealPower HolderConstant CoveringFamilyUP
  CompactFiniteCover MetricClosedBalls CompactMetricOpenCoverNumber.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HolderLocalCompact.
Variable R : realType.
Variables X W : metricType R.

(** Source for [holder_bound_of_constant]: Federer 5.2.1, p. 532, a
    finite Hölder constant is a Hölder bound. *)
Lemma holder_bound_of_constant (S : set X) (g : X -> W) (delta : R) :
  (holder_constant S g delta < +oo)%E ->
  exists c, is_holder_bound S g delta c.
Proof.
move=> hS; have h0 := holder_constant_nonnegative S g delta.
case hc : (holder_constant S g delta) hS h0 => [c| |] // _ _.
by exists c; apply: holder_constant_finite_bound; rewrite hc.
Qed.

(** Source for [holder_constant_compact_local]: Federer 5.2.15,
    p. 558, the passage from Hölder conditions on the balls U(b, rho)
    to h_delta(D^q f | K) < oo for every compact subset K of U. *)
Theorem holder_constant_compact_local (U : set X) (g : X -> W)
    (delta : R) :
  0 < delta ->
  (forall b, U b -> exists r, 0 < r /\
    (holder_constant (metric_open_ball b r) g delta < +oo)%E) ->
  forall K, compact K -> K `<=` U ->
    (holder_constant K g delta < +oo)%E.
Proof.
move=> hd hloc K hK hKU.
suff [C hC] : exists C, is_holder_bound K g delta C.
  exact: le_lt_trans (holder_constant_least_finite hC) (ltry _).
have hChoose b : exists p : R * R, U b ->
    0 < p.1 /\ is_holder_bound (metric_open_ball b p.1) g delta p.2.
  case: (pselect (U b)) => hb; last by exists (0, 0).
  have [r [hr hh]] := hloc b hb.
  have [c hc] := holder_bound_of_constant hh.
  by exists (r, c).
have [rr hrr] := choice hChoose.
case: (pselect (K !=set0)) => hne; last first.
  exists 0; split=> // x y hx; exfalso; apply: hne; by exists x.
have [a0 ha0] := hne.
pose V b := metric_open_ball b (rr b).1.
have hVopen b : open (V b) := metric_open_ball_open b (rr b).1.
have hCov : K `<=` \bigcup_(b in K) V b.
  move=> x hx; exists x => //.
  by rewrite /V /metric_open_ball /= mdistxx; exact: (hrr x (hKU x hx)).1.
have [F hFK hFcov] := compact_open_finite_cover hK (fun b _ => hVopen b) hCov.
have hF b : b \in F -> K b /\ 0 < (rr b).1 /\
    is_holder_bound (V b) g delta (rr b).2.
  move=> hb; have hbK : K b by have := hFK b hb; rewrite in_setE.
  by split=> //; exact: hrr b (hKU b hbK).
have [d [hd0 hLeb]] := @compact_metric_open_cover_number R X X [set` F]
  V K hne hK (fun b _ => hVopen b) hFcov.
pose H := \big[Num.max/0]_(b <- F) (rr b).2.
pose M := \big[Num.max/0]_(b <- F)
  ((rr b).2 * real_power (rr b).1 delta + mdist (g b) (g a0)).
have hH0 : 0 <= H by rewrite /H; exact: bigmax_ge_id.
have hHb b : b \in F -> (rr b).2 <= H.
  move=> hb; rewrite /H.
  by apply: (@le_bigmax_seq _ _ _ F 0 b xpredT (fun b => (rr b).2)).
have hMb b : b \in F ->
    (rr b).2 * real_power (rr b).1 delta + mdist (g b) (g a0) <= M.
  move=> hb; rewrite /M.
  by apply: (@le_bigmax_seq _ _ _ F 0 b xpredT (fun b =>
    (rr b).2 * real_power (rr b).1 delta + mdist (g b) (g a0))).
have hM0 : 0 <= M by rewrite /M; exact: bigmax_ge_id.
have hFar x : K x -> mdist (g x) (g a0) <= M.
  move=> hx; have [b hb hxb] := hFcov x hx.
  have hbF : b \in F by exact: hb.
  have [_ [hr [hc hhb]]] := hF b hbF.
  have hbb : V b b by rewrite /V /metric_open_ball /= mdistxx.
  have h1 := hhb b x hbb hxb.
  have h2 : real_power (mdist b x) delta <= real_power (rr b).1 delta.
    by apply: real_power_monotone => //; [exact: mdist_ge0|exact: ltW].
  have h3 : (rr b).2 * real_power (mdist b x) delta <=
      (rr b).2 * real_power (rr b).1 delta by exact: ler_wpM2l.
  have h4 := metric_triangle (g x) (g b) (g a0).
  have h5 := hMb b hbF.
  rewrite (metric_sym (g x) (g b)) in h4.
  lra.
have hdp : 0 < real_power d delta := real_power_strictly_positive delta hd0.
exists (Num.max H (2 * M / real_power d delta)).
split; first by rewrite le_max hH0.
move=> x y hx hy.
have hpow0 : 0 <= real_power (mdist x y) delta := real_power_nonnegative _ _.
case: (ltP (mdist x y) d) => hxy.
  have hsmall : forall u v, [set z | z = x \/ z = y] u ->
      [set z | z = x \/ z = y] v -> mdist u v < d.
    move=> u v hu hv.
    case: hu => ->; case: hv => ->; rewrite ?mdistxx //.
    by rewrite metric_sym.
  have [b [hbF hS]] := hLeb [set z | z = x \/ z = y]
    (ex_intro _ x (conj hx (or_introl erefl))) hsmall.
  have hbF' : b \in F by exact: hbF.
  have [_ [_ [_ hhb]]] := hF b hbF'.
  have h1 := hhb x y (hS x (or_introl erefl)) (hS y (or_intror erefl)).
  apply: le_trans h1 _; apply: ler_wpM2r => //.
  by rewrite le_max hHb.
have h1 : mdist (g x) (g y) <= 2 * M.
  have h4 := metric_triangle (g x) (g a0) (g y).
  have hfx := hFar x hx; have hfy := hFar y hy.
  rewrite (metric_sym (g a0) (g y)) in h4; lra.
have h2 : real_power d delta <= real_power (mdist x y) delta.
  by apply: real_power_monotone => //; exact: ltW.
have e1 : 2 * M = 2 * M / real_power d delta * real_power d delta.
  by rewrite divfK // gt_eqF.
apply: le_trans h1 _; rewrite [X in X <= _]e1.
have hq : 0 <= 2 * M / real_power d delta.
  by apply: divr_ge0; [apply: mulr_ge0|exact: ltW].
apply: le_trans (ler_wpM2l hq h2) _.
by apply: ler_wpM2r => //; rewrite le_max lexx orbT.
Qed.
End HolderLocalCompact.
