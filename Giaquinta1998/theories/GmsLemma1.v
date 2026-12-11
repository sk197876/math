(** Giaquinta, Modica and Souček (1998), vol. II, Chap. 2, Sec. 4.3,
    Lemma 1(i), p. 232: if [u] is in [W^(1,p)] with [n - 1 < p], then for
    [L^1] almost all radii [r] every point of the sphere [Bdry U(a,r)] in
    [D] is a Lebesgue point of [u], and the Lebesgue value is the
    approximate limit of Federer (1969), 2.9.12, p. 158, with respect to
    the centred closed balls of 3.1.2, p. 212. Blueprint theorem
    [thm:main], conclusion [eq:main:lebesgue], and the first half of
    blueprint lemma [lem:scalar] of [blueprint/gms_blueprint.tex]. The
    Hölder continuity in Lemma 1(ii) is not yet formalised. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealMetricBackground Hom FiniteCoordinates
  NormDifferentialUP EuclideanLebesgueDimensions EuclideanBallVolume
  LebesgueScalarMeasure MeasureUP MeasureRestriction HausdorffMeasure
  MetricDensities PartialFunctionUP PartialFunctionBasic CenteredBallRelations
  MeasureApproximateLimitUP TotalScalarLpUP TotalScalarLpClosure
  TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevVectorMaps.
From Federer Require Import ApproximateLimitUniqueness
  EuclideanApproximateContext RealPower.
From Giaquinta1998 Require Import GmsLebesguePoint GmsRadii
  GmsApproximateLimit GmsLebesgueDecay GmsLebesgueNull GmsSphereHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Lemma1.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation MT := [the metricType R of T].
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation S := (real_line_metric R).

(** Source for [gms_4_3_lemma_1_lebesgue]: Giaquinta, Modica and Souček
    (1998), vol. II, p. 232, Lemma 1(i), for real functions: [f] is in
    [W^(1,p)(D)] with weak partial derivatives [w j] in the sense of
    Gilbarg and Trudinger (2001), (7.16), p. 149; the exceptional radii
    form an [L^1] null set [Z]. Blueprint theorem [thm:main],
    conclusion [eq:main:lebesgue], for [k = 1]; the hypothesis
    [B(a,r_a) c D] of the source is replaced by the restriction to the
    points of the spheres lying in [D]. *)
Theorem gms_4_3_lemma_1_lebesgue (D : set X)
    (hD : forall x, D x -> norm_domain_interior NX D x) (p : R)
    (f : X -> R) (w : 'I_n -> X -> R) (a : T) :
  (0 < n)%N -> 1 < p -> (n.-1)%:R < p ->
  total_scalar_lp (measure_restrict Leb D) p%:E f ->
  (forall j, total_scalar_lp (measure_restrict Leb D) p%:E (w j) /\
    @has_weak_derivative R n D hD 1%N (gt_one_coordinate_multiindex j)
      f (w j)) ->
  exists Z : set R, @lebesgue_scalar_measure R Z = 0%E /\
    forall x : T, D x -> ~ Z (NX (x - a)) ->
      exists y : R, gms_lebesgue_value f x y /\
        is_measure_approximate_limit (Leb : set MT -> \bar R)
          (@centered_closed_ball_relation R MT)
          (partial_function_total (f : X -> S)) x y.
Proof.
move=> hn hp hpn hf hw.
have [hE hpts] := gms_lebesgue_points_hausdorff_null hn hp hpn hf hw.
set E := [set x : MT | _] in hE hpts.
exists (gms_radius a @` E); split; first exact: gms_hausdorff_null_radii hE.
move=> x hx hZ.
have hxE : ~ E x by move=> h; apply: hZ; exists x.
have [y hy] := hpts x hx hxE.
exists y; split=> //.
exact: (gms_lebesgue_value_approximate_limit (Y := S) hn hy).
Qed.

(** Source for [gms_lebesgue_value_scale]: if [f] has the Lebesgue value
    [y] at [x] and [b] is a vector of [R^k], then [[z |-> f(z) b]] has the
    Lebesgue value [y b] at [x]; blueprint definition [def:lebesgue] and
    the proof of blueprint theorem [thm:main]. *)
Lemma gms_lebesgue_value_scale (k : nat) (f : X -> R) (x : X) (y : R)
    (b : R_n R k) :
  gms_lebesgue_value f x y ->
  gms_metric_lebesgue_value
    (Y := inner_metric_space (@euclidean_inner_productP R k))
    (fun z => f z *: b) x (y *: b).
Proof.
move=> hL.
pose cb := inner_norm (@euclidean_inner_productP R k) b.
have hcb : 0 <= cb := inner_norm_nonnegative _ _.
have e1 : (fun z => mdist (f z *: b : inner_metric_space
    (@euclidean_inner_productP R k)) (y *: b)) = (fun z => cb * `|f z - y|).
  apply: funext=> z; rewrite inner_metric_distanceE -scalerBl inner_normZ.
  by rewrite mulrC.
rewrite /gms_metric_lebesgue_value e1 => e he.
have he' : 0 < e / (cb + 1) by rewrite divr_gt0 // ltr_wpDl.
have [d [hd hs]] := hL _ he'.
exists d; split=> // s hs0 hsd.
have [hLs hNs] := hs s hs0 hsd.
have hm := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n)
  [set z : T | NX (z - x) < s].
have hLc := total_scalar_lp_scale hm cb hLs.
have hNc := function_seminorm_scale (finite_total_scalar_lp_norm_laws hm 1%:E)
  cb hLs.
split; first exact: hLc.
rewrite hNc ger0_norm //.
have homega : 0 <= @euclidean_unit_ball_volume R n * s ^+ n.
  by rewrite mulr_ge0 ?exprn_ge0 ?ltW //; have [_ ?] :=
    euclidean_unit_ball_volumeE R n.
apply: le_trans (ler_wpM2l hcb hNs) _.
rewrite [cb * _]mulrA; apply: (ler_wpM2r homega).
have hc1 : 0 < cb + 1 by rewrite ltr_wpDl.
have hq : cb / (cb + 1) <= 1 by rewrite ler_pdivrMr // mul1r lerDl.
by rewrite mulrCA; apply: ler_piMr (ltW he) hq.
Qed.

(** Source for [gms_4_3_lemma_1_coordinate]: Giaquinta, Modica and
    Souček (1998), vol. II, p. 232, Lemma 1(i), for the map
    [[z |-> (u(z) . e_j) b]] built from a coordinate of a vector Sobolev
    map [u] in [W^(1,p)(D, R^m)] in the sense of the formalisation of
    Gilbarg and Trudinger (2001), §7.5, p. 154, applied to coordinates;
    blueprint theorem [thm:main], conclusion [eq:main:lebesgue]. *)
Theorem gms_4_3_lemma_1_coordinate (m k : nat) (D : set X)
    (hD : forall x, D x -> norm_domain_interior NX D x) (p : R)
    (u : X -> R_n R m) (Du : X -> Hom X (R_n R m)) (j : 'I_m)
    (b : R_n R k) (a : T) :
  (0 < n)%N -> 1 < p -> (n.-1)%:R < p ->
  is_vector_sobolev_map hD p u Du ->
  exists Z : set R, @lebesgue_scalar_measure R Z = 0%E /\
    forall x : T, D x -> ~ Z (NX (x - a)) ->
      exists y : R,
        gms_metric_lebesgue_value
          (Y := inner_metric_space (@euclidean_inner_productP R k))
          (fun z => u z j *: b) x (y *: b) /\
        is_measure_approximate_limit (Leb : set MT -> \bar R)
          (@centered_closed_ball_relation R MT)
          (partial_function_total ((fun z => u z j *: b) : X ->
            inner_metric_space (@euclidean_inner_productP R k))) x (y *: b).
Proof.
move=> hn hp hpn [hdiff hlp].
have [Z [hZ hpts]] := @gms_4_3_lemma_1_lebesgue D hD p _ _ a hn hp hpn
  (hlp j).1 (fun i => conj ((hlp j).2 i) (hdiff i j)).
exists Z; split=> // x hx hxZ.
have [y [hy _]] := hpts x hx hxZ.
have hs := gms_lebesgue_value_scale b hy.
exists y; split=> //.
exact: gms_lebesgue_value_approximate_limit hn hs.
Qed.

(** Source for [gms_4_3_lemma_1_coordinate_holder]: Giaquinta, Modica
    and Souček (1998), vol. II, Chap. 2, Sec. 4.3, Lemma 1(i) and the
    Hölder continuity in Lemma 1(ii), p. 232, for the map
    [g = [z |-> (u(z) . e_j) b]] built from a coordinate of a vector
    Sobolev map [u] in [W^(1,p)(D, R^m)] with [B(a,r_a) c D]: for [L^1]
    almost all [r] in [(0, r_a)], [g] has a Lebesgue value, equal to its
    approximate limit, at every point of [Bdry U(a,r)], and the
    approximate limits of [g] are Hölder continuous on [Bdry U(a,r)] with
    exponent [1 - (n - 1)/p]. Blueprint theorem [thm:main]. *)
Theorem gms_4_3_lemma_1_coordinate_holder (m k : nat) (D : set X)
    (hD : forall x, D x -> norm_domain_interior NX D x) (p : R)
    (u : X -> R_n R m) (Du : X -> Hom X (R_n R m)) (j : 'I_m)
    (b : R_n R k) (a : T) (ra : R) :
  (0 < n)%N -> 1 < p -> (n.-1)%:R < p ->
  is_vector_sobolev_map hD p u Du ->
  (forall z : T, NX (z - a) < ra -> D z) ->
  exists Z : set R, @lebesgue_scalar_measure R Z = 0%E /\
    forall r : R, 0 < r -> r < ra -> ~ Z r ->
      (forall x : T, NX (x - a) = r ->
        exists y : R,
          gms_metric_lebesgue_value
            (Y := inner_metric_space (@euclidean_inner_productP R k))
            (fun z => u z j *: b) x (y *: b) /\
          is_measure_approximate_limit (Leb : set MT -> \bar R)
            (@centered_closed_ball_relation R MT)
            (partial_function_total ((fun z => u z j *: b) : X ->
              inner_metric_space (@euclidean_inner_productP R k)))
            x (y *: b)) /\
      exists K delta : R, 0 < delta /\
        forall (x x' : T) (Y Y' : R_n R k),
          NX (x - a) = r -> NX (x' - a) = r -> NX (x - x') < delta ->
          is_measure_approximate_limit (Leb : set MT -> \bar R)
            (@centered_closed_ball_relation R MT)
            (partial_function_total ((fun z => u z j *: b) : X ->
              inner_metric_space (@euclidean_inner_productP R k))) x Y ->
          is_measure_approximate_limit (Leb : set MT -> \bar R)
            (@centered_closed_ball_relation R MT)
            (partial_function_total ((fun z => u z j *: b) : X ->
              inner_metric_space (@euclidean_inner_productP R k))) x' Y' ->
          inner_norm (@euclidean_inner_productP R k) (Y - Y') <=
            K * real_power (NX (x - x')) (gms_holder_exponent n p).
Proof.
move=> hn hp hpn [hdiff hlp] hball.
have [Z [hZ hgood]] := @gms_4_3_lemma_1 R n D hD p _ _ hn hp hpn
  (hlp j).1 (fun i => conj ((hlp j).2 i) (hdiff i j)) a ra hball.
exists Z; split=> // r hr hra hZr.
have [hpts [K [delta [hdelta hhol]]]] := hgood r hr hra hZr.
pose YT := inner_metric_space (@euclidean_inner_productP R k).
have hapk x y : gms_lebesgue_value (fun z => u z j) x y ->
    is_measure_approximate_limit (Leb : set MT -> \bar R)
      (@centered_closed_ball_relation R MT)
      (partial_function_total ((fun z => u z j *: b) : X -> YT)) x (y *: b).
  move=> hy; exact: gms_lebesgue_value_approximate_limit hn
    (gms_lebesgue_value_scale b hy).
have huniq x (Y Y' : YT) :
    is_measure_approximate_limit (Leb : set MT -> \bar R)
      (@centered_closed_ball_relation R MT)
      (partial_function_total ((fun z => u z j *: b) : X -> YT)) x Y ->
    is_measure_approximate_limit (Leb : set MT -> \bar R)
      (@centered_closed_ball_relation R MT)
      (partial_function_total ((fun z => u z j *: b) : X -> YT)) x Y' ->
    Y = Y'.
  exact: (measure_approximate_limit_unique (euclidean_approximate_context R n)
    (@metric_hausdorff R [the metricType R of YT])).
split.
  move=> x hx; have [y [hy _]] := hpts x hx.
  by exists y; split; [exact: gms_lebesgue_value_scale|exact: hapk].
exists (inner_norm (@euclidean_inner_productP R k) b * K), delta.
split=> // x x' Y Y' hx hx' hxx' hY hY'.
have [y [hy hya]] := hpts x hx.
have [y' [hy' hya']] := hpts x' hx'.
rewrite (huniq x Y (y *: b) hY (hapk x y hy)).
rewrite (huniq x' Y' (y' *: b) hY' (hapk x' y' hy')).
rewrite -scalerBl inner_normZ mulrC -mulrA.
apply: ler_wpM2l; first exact: inner_norm_nonnegative.
exact: hhol x x' y y' hx hx' hxx' hya hya'.
Qed.

End Lemma1.
