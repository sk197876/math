(** Federer (1969), 5.2.2, p. 533. Equicontinuity extends
    convergence from countably many test points to locally
    uniform convergence, as in 2.10.21, p. 182. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology lra.
From Federer Require Import CompactCauchyLimits MetricClosedBalls
  CompactFiniteCover.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Equicontinuity.
Variable R : realType.
Variables X Y : metricType R.
Variable U : set X.
Variable f : nat -> X -> Y.

(** Source for [elliptic_uniform_modulus]: supporting
    metric hypothesis of the locally uniform subsequence argument
    in Federer 5.2.2, p. 533. At each point one radius
    serves every approximant for each requested error. *)
Definition elliptic_uniform_modulus :=
  forall x, U x -> forall e : R, 0 < e -> exists d : R, 0 < d /\
    forall i y, U y -> mdist x y < d ->
      mdist (f i x) (f i y) < e.

(** Source for [elliptic_equicontinuous_pointwise_limit]: supporting
    pointwise extension in Federer 5.2.2, p. 533.
    Convergence on a dense sequence makes each pointwise
    sequence Cauchy by the common modulus. *)
Theorem elliptic_equicontinuous_pointwise_limit (p : nat -> X) :
  (forall x, U x -> exists K : set Y, compact K /\ forall i, K (f i x)) ->
  elliptic_uniform_modulus ->
  (forall x, U x -> forall d : R, 0 < d ->
    exists j, U (p j) /\ mdist x (p j) < d) ->
  (forall j, U (p j) -> exists a : Y, (fun i => f i (p j)) @ \oo --> a) ->
  exists g : X -> Y, forall x, U x -> (fun i => f i x) @ \oo --> g x.
Proof.
move=> hCompact hMod hDense hSample.
have hAt x : exists y : Y, U x -> (fun i => f i x) @ \oo --> y.
  case: (pselect (U x))=> hx; last by exists (f 0%N x).
  pose F : set_system Y := (fun i => f i x) @ eventually.
  have hF : ProperFilter F by exact: fmap_proper_filter.
  have hCauchy : cauchy F.
    apply: (proj2 (@cauchyP R Y F hF))=> e he.
    have he4 : 0 < e/4 by rewrite divr_gt0 // ltr0n.
    have [d [hd hSmall]] := hMod x hx (e/4) he4.
    have [j [hj hNear]] := hDense x hx d hd.
    have [a ha] := hSample j hj.
    have hNbhs : nbhs a [set z | mdist a z < e/4].
      apply: (proj2 (metricType_numDomainType.nbhs_mdistP a _)).
      by exists (e/4).
    have [N _ hN] := ha _ hNbhs.
    exists (f N x); exists N=> // i hi.
    rewrite ballEmdist.
    change (is_true (mdist (f N x) (f i x) < e)).
    have hAN : mdist a (f N (p j)) < e/4 := hN N (leqnn _).
    have hAI : mdist a (f i (p j)) < e/4 := hN i hi.
    have hNpoint := hSmall N (p j) hj hNear.
    have hIpoint := hSmall i (p j) hj hNear.
    have h1 := metric_triangle (f N x) (f N (p j)) (f i x).
    have h2 := metric_triangle (f N (p j)) a (f i x).
    have h3 := metric_triangle a (f i (p j)) (f i x).
    rewrite (metric_sym (f N (p j)) a) in h2.
    rewrite (metric_sym (f i (p j)) (f i x)) in h3.
    apply: (le_lt_trans h1).
    have hTail := le_trans h2 (lerD (lexx _) h3).
    apply: le_lt_trans (lerD (lexx _) hTail) _.
    lra.
  have [K [hK hRange]] := hCompact x hx.
  have hFK : F K by exists 0%N=> // i _; exact: hRange i.
  have [y [_ hy]] := @compact_cauchy_filter_limit R Y K F hF hK hFK hCauchy.
  by exists y.
have [g hG] := choice hAt.
exists g=> x hx; exact: hG x hx.
Qed.

(** Source for [elliptic_equicontinuous_compact_limit]: supporting
    upgrade from pointwise to compact-uniform convergence in
    Federer 5.2.2, p. 533, using the finite-cover argument of 2.10.21.
    The compact set may meet every connected component of the open set. *)
Theorem elliptic_equicontinuous_compact_limit (g : X -> Y) :
  elliptic_uniform_modulus ->
  (forall x, U x -> (fun i => f i x) @ \oo --> g x) ->
  forall K, compact K -> K `<=` U -> forall e : R, 0 < e ->
    eventually [set i | forall x, K x -> mdist (g x) (f i x) < e].
Proof.
move=> hMod hCvg K hK hKU e he.
have he5 : 0 < e/5 by rewrite divr_gt0 // ltr0n.
have hRadius z : exists d : R, U z -> 0 < d /\
    forall i x, U x -> mdist z x < d -> mdist (f i z) (f i x) < e/5.
  case: (pselect (U z))=> hz; last by exists 1=> /hz.
  have [d hd] := hMod z hz (e/5) he5; by exists d.
have [d hRadiusLaw] := choice hRadius.
pose W z := [set x | mdist z x < d z].
have hW z : open (W z) := metric_open_ball_open z (d z).
have hCover : K `<=` \bigcup_(z in K) W z.
  move=> x hx; exists x=> //; rewrite /W /= mdistxx.
  exact: (hRadiusLaw x (hKU x hx)).1.
have [Z hZ hZCover] := @compact_open_finite_cover X X K W K
  hK (fun z _ => hW z) hCover.
have hNear z : K z -> eventually [set i | mdist (g z) (f i z) < e/5].
  move=> hz.
  have hNb := @nbhsx_ballx R Y (g z) (e/5) he5.
  rewrite ballEmdist in hNb.
  exact: (hCvg z (hKU z hz) _ hNb).
have hAll : eventually (\bigcap_(z in [set` Z]) [set i | mdist (g z) (f i z)<e/5]).
  apply: (@filter_bigI nat X Z _ eventually _)=> z hz; exact: (hNear z (set_mem (hZ z hz))).
have [N _ hN] := hAll.
exists N=> // i hi x hx.
have [z hz hzx] := hZCover x hx.
have hzi : mdist (g z) (f i z) < e/5 := hN i hi z hz.
have [M _ hM] := hNear x hx.
pose j := maxn M N.
have hjM : (M <= j)%N := leq_maxl _ _.
have hjN : (N <= j)%N := leq_maxr _ _.
have hxj : mdist (g x) (f j x) < e/5 := hM j hjM.
have hzj : mdist (g z) (f j z) < e/5 := hN j hjN z hz.
have hzu := hKU z (set_mem (hZ z hz)).
have hD1 := (hRadiusLaw z hzu).2 i x (hKU x hx) hzx.
have hD2 := (hRadiusLaw z hzu).2 j x (hKU x hx) hzx.
have h1 := metric_triangle (g x) (f j x) (f i x).
have h2 := metric_triangle (f j x) (f j z) (f i x).
have h3 := metric_triangle (f j z) (g z) (f i x).
have h4 := metric_triangle (g z) (f i z) (f i x).
rewrite (metric_sym (f j x) (f j z)) in h2.
rewrite (metric_sym (f j z) (g z)) in h3.
change (is_true (mdist (g x) (f i x) < e)).
apply: (le_lt_trans h1).
have hTail := le_trans h3 (lerD (lexx _) h4).
have hTail' := le_trans h2 (lerD (lexx _) hTail).
apply: le_lt_trans (lerD (lexx _) hTail') _.
lra.
Qed.
End Equicontinuity.
