(** Calderón–Zygmund (1952), Chapter I, Lemma 1, pp. 91–92.
    Selection of the balls and volume of the exceptional set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import CompactSeparatedCardinality IndexedBallSelection
  EuclideanMetricSeparability BallCoverMeasureBounds.
From CalderonZygmund1952 Require Import StoppingRadii.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StoppingCover.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Variable mu : set X -> \bar R.
Variables (t h : R).

(** Source for [cz_stopping_cover]: blueprint lem:cz1 and
    lem:split. The lower bound h on the radii makes the
    disjoint family finite for a compact set of centres. *)
Theorem cz_stopping_cover (K : set X) (M : R) :
  (0 < m)%N -> is_measure mu -> 0 < t -> 0 < h ->
  (mu setT <= M%:E)%E -> compact K ->
  exists (I : finType) (a : I -> X) (r : I -> R),
    [ /\ forall i, K (a i), forall i, cz_stopping_ball mu t h (a i) (r i),
         forall i j, i <> j -> B (a i) (r i) `&` B (a j) (r j) = set0 &
         K `<=` \bigcup_i B (a i) (5*r i) ].
Proof.
move=> mp mm tp hp mass ck.
have [L rad] := cz_stopping_radii mp mm tp hp mass.
have [r hr] := choice rad.
have low x : h <= r x by have [_ [hx _ _]] := hr x.
have pos x (_ : K x) : 0 < r x := lt_le_trans hp (low x).
have [D [sub [_ [dis [_ cover]]]]] :=
  @indexed_bounded_radius_disjoint_fivefold_cover R X X K id r
    (euclidean_metric_separable R m) pos (ex_intro _ L (fun x _ => (hr x).1)).
have [k [_ bound]] := @compact_separated_cardinal_bound R X 0 K h ck hp.
have sep x y : D x -> D y -> x <> y -> h <= mdist x y.
  move=> dx dy ne; rewrite leNgt; apply/negP=> lt.
  have both : (B x (r x) `&` B y (r y)) y.
    split; rewrite /metric_closed_ball /=.
    - exact: (le_trans (ltW lt) (low x)).
    by rewrite mdistxx; exact: (ltW (pos y (sub y dy))).
  by move: both; rewrite (dis _ _ dx dy ne).
have fd : finite_set D := card_le_finite (bound D sub sep) (@finite_finset _ (@setT 'I_k)).
pose F := fset_set D.
have mem x : x \in F <-> D x.
  rewrite /F in_fset_set //; split; [exact: set_mem|exact: mem_set].
exists [the finType of (F : Type)], (fun i => val i), (fun i => r (val i)); split.
- by move=> i; apply: sub; apply/(mem _); exact: valP.
- by move=> i; exact: (hr _).2.
- move=> i j ne; apply: dis.
  + by apply/(mem _); exact: valP.
  + by apply/(mem _); exact: valP.
  by move=> e; apply: ne; exact: val_inj e.
move=> x kx; have xin : (id @` K) x by exists x.
have [y dy yx] := cover x xin.
by exists (Sub y ((mem y).2 dy) : F).
Qed.

Variables (I : finType) (a : I -> X) (r : I -> R).
Variable vol : set X -> \bar R.

(** Source for [cz_exceptional_volume]: blueprint eq:split:sum
    and the enlargement of the cubes in eq:weak:balls.
    Only balls on which the strict mass inequality was reached
    require an exceptional set. *)
Theorem cz_exceptional_volume (D : R) :
  is_measure mu -> is_measure vol -> 0 < t -> 0 < h -> 0 <= D ->
  (forall x u, measure_measurable mu (B x u)) ->
  (forall x u, 0 < u -> (vol (B x u) <= (D*u^+m)%:E)%E) ->
  (forall i, cz_stopping_ball mu t h (a i) (r i)) ->
  (forall i j, i <> j -> B (a i) (r i) `&` B (a j) (r j) = set0) ->
  (vol (\bigcup_(i in [set i | (h < r i)%R]) B (a i) (16*r i)%R) <=
    (D*16^+m/t)%:E * mu setT)%E.
Proof.
move=> mm mv tp hp dn meas growth balls dis.
pose J := [set i | h < r i].
have nn : 0 <= D*16^+m/t := divr_ge0 (mulr_ge0 dn (exprn_ge0 m (ler0n R 16))) (ltW tp).
have cnt := finite_set_countable (@finite_finset I J).
apply: (@disjoint_reference_cover_measure_bound R X I mu vol _ setT J
  (fun i => B (a i) (r i)) (fun i => B (a i) (16*r i))
  (D*16^+m/t) mm mv nn cnt (@subset_refl X _)).
- by move=> i _; exact: subsetT.
- by move=> i _; exact: meas.
- by move=> i j _ _; exact: dis.
move=> i ji; have [hi _ [eq|high]] := balls i.
- by move: ji; rewrite /J /= eq ltxx.
have rp := lt_le_trans hp hi.
apply: (le_trans (growth _ _ (mulr_gt0 (ltr0n R 16) rp))).
have pn : (0 <= (D*16^+m/t)%:E)%E by rewrite lee_fin.
apply: (le_trans _ (lee_wpmul2l pn (ltW high))).
by rewrite -EFinM lee_fin exprMn !mulrA divfK ?(gt_eqF tp).
Qed.
End StoppingCover.
