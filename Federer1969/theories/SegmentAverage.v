(** Federer (1969), 5.2.15, pp. 555–556: the averages over
    0 <= t <= 1 defining A_nu, P_nu and Q_nu in the proof of the
    case q = 2. The average of a scalar function g continuous on a
    neighbourhood of [0, 1] is the Riemann–Stieltjes integral of
    2.5.17, p. 111, of g with respect to the identity, computed for
    g composed with the clamp onto [0, 1]. It is the limit of the
    normed tagged sums of 3.1.11, pp. 220–221, it is linear, and it
    is bounded by the supremum of |g| on [0, 1]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra ring.
From Federer Require Import RealMetricBackground RealNormUP NormMetric
  NormMetricScaleContinuity NormClassOneUP NormClassZeroTopology
  LocalUniquenessExample CurveArcLength StieltjesSums StieltjesIntegral
  StieltjesMonotone StieltjesLebesgueInduced NormedStieltjesUP
  NormedStieltjesLaws NormedStieltjesUnique NormedStieltjesLocal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SegmentAverage.
Variable R : realType.
Local Notation N := (fun s : R^o => `|s|).
Local Notation hN := (@scalar_absolute_value_norm R).
Local Notation L := (real_line_metric R).
Local Notation hId := (@identity_locally_finite_variation R).

(** Source for [segment_clamp]: the retraction of R onto [0, 1],
    supporting the averages over 0 <= t <= 1 in Federer 5.2.15,
    p. 555. *)
Definition segment_clamp (t : R) : R := Num.min 1 (Num.max 0 t).

(** Source for [segment_average]: the integral over 0 <= t <= 1 in
    the definitions of A_nu, P_nu and Q_nu, Federer 5.2.15, p. 555,
    as the Riemann–Stieltjes integral of 2.5.17, p. 111. *)
Definition segment_average (g : R -> R) : R :=
  stieltjes_integral (fun t : R => t) (fun t => g (segment_clamp t)) 0 1.

(** Source for [segment_regular]: the integrands in Federer 5.2.15,
    p. 555, are continuous on an open neighbourhood of [0, 1]; the
    condition is the class-zero condition of 3.1.1, p. 210. *)
Definition segment_regular (g : R -> R) :=
  exists A : R -> Prop, (forall t, 0 <= t <= 1 -> A t) /\
    norm_class_zero N N A g.

(** Source for [segment_clamp_id]: supporting identity for the
    averages of Federer 5.2.15, p. 555. *)
Lemma segment_clamp_id t : 0 <= t <= 1 -> segment_clamp t = t.
Proof.
move=> /andP [h0 h1]; rewrite /segment_clamp.
have -> : Num.max 0 t = t by rewrite max_r.
by rewrite min_r.
Qed.

(** Source for [segment_clamp_range]: supporting bound for the
    averages of Federer 5.2.15, p. 555. *)
Lemma segment_clamp_range t : 0 <= segment_clamp t <= 1.
Proof.
rewrite /segment_clamp; apply/andP; split.
- by rewrite le_min ler01 le_max lexx.
- by rewrite ge_min lexx.
Qed.

(** Source for [segment_clamp_lipschitz]: supporting estimate for
    the averages of Federer 5.2.15, p. 555. *)
Lemma segment_clamp_lipschitz x y :
  `|segment_clamp x - segment_clamp y| <= `|x - y|.
Proof.
have hmax (a u v : R) : `|Num.max a u - Num.max a v| <= `|u - v|.
  have h1 := ler_norm (u - v).
  have h2 : -(u - v) <= `|u - v| by rewrite -normrN ler_norm.
  rewrite ler_norml; case: (lerP a u)=> hu; case: (lerP a v)=> hv;
    rewrite ?(max_r hu) ?(max_l (ltW hu)) ?(max_r hv) ?(max_l (ltW hv));
    apply/andP; split; lra.
have hmin (a u v : R) : `|Num.min a u - Num.min a v| <= `|u - v|.
  have h1 := ler_norm (u - v).
  have h2 : -(u - v) <= `|u - v| by rewrite -normrN ler_norm.
  rewrite ler_norml; case: (lerP a u)=> hu; case: (lerP a v)=> hv;
    rewrite ?(min_l hu) ?(min_r (ltW hu)) ?(min_l hv) ?(min_r (ltW hv));
    apply/andP; split; lra.
exact: le_trans (hmin _ _ _) (hmax _ _ _).
Qed.

(** Source for [segment_clamp_continuous]: supporting continuity for
    the averages of Federer 5.2.15, p. 555. *)
Lemma segment_clamp_continuous :
  continuous (segment_clamp : L -> L).
Proof.
apply: (@metric_fixed_lipschitz_continuous R L L _ 1 ler01)=> x y.
by rewrite !real_line_metric_distanceE mul1r segment_clamp_lipschitz.
Qed.

(** Source for [segment_regular_clamp_continuous]: the clamped
    integrand is continuous, supporting Federer 5.2.15, p. 555. *)
Lemma segment_regular_clamp_continuous (g : R -> R) :
  segment_regular g ->
  continuous ((fun t => g (segment_clamp t)) : L -> L).
Proof.
move=> [A [hA hg]] t.
have hc := hA _ (segment_clamp_range t).
have hMap := @norm_class_zero_continuous_at R R^o R^o N N hN hN A g
  (segment_clamp t) hg hc.
have h1 := @segment_clamp_continuous t.
have h2 := continuous_comp (continuous_comp
  (@scalar_line_to_norm_continuous R (segment_clamp t)) hMap)
  (@scalar_norm_to_line_continuous R (g (segment_clamp t))).
exact: (continuous_comp h1 h2).
Qed.

(** Source for [segment_average_ext]: the average depends only on
    the values on [0, 1], Federer 5.2.15, p. 555. *)
Lemma segment_average_ext (g h : R -> R) :
  (forall t, 0 <= t <= 1 -> g t = h t) ->
  segment_average g = segment_average h.
Proof.
move=> hgh; rewrite /segment_average.
have -> : (fun t => g (segment_clamp t)) = (fun t => h (segment_clamp t)).
  by apply: funext=> t; rewrite hgh // segment_clamp_range.
by [].
Qed.

(** Source for [segment_averageP]: the average is the limit of the
    normed tagged sums of 3.1.11, pp. 220–221, as used in Federer
    5.2.15, p. 555. *)
Lemma segment_averageP (g : R -> R) :
  segment_regular g ->
  has_normed_stieltjes_integral N g (fun t => t) 0 1 (segment_average g).
Proof.
move=> hg.
have hc := segment_regular_clamp_continuous hg.
have h := normed_stieltjes_scalar_agreement hId hc ler01.
apply: (normed_stieltjes_integral_segment_agreement _ h)=> t ht.
by rewrite segment_clamp_id.
Qed.

(** Source for [segment_average_unique]: any value of the integral is
    the average, Federer 5.2.15, p. 555. *)
Lemma segment_average_unique (g : R -> R) (c : R) :
  segment_regular g ->
  has_normed_stieltjes_integral N g (fun t => t) 0 1 c ->
  segment_average g = c.
Proof.
move=> hg hc.
exact: (normed_stieltjes_integral_unique hN (segment_averageP hg) hc).
Qed.

(** Source for [segment_regular_add]: supporting closure property
    for the integrands of Federer 5.2.15, p. 555. *)
Lemma segment_regular_add (g h : R -> R) :
  segment_regular g -> segment_regular h ->
  segment_regular (fun t => g t + h t).
Proof.
move=> [A [hA hg]] [B [hB hh]].
exists (fun t => A t /\ B t); split.
  by move=> t ht; split; [exact: hA|exact: hB].
move=> a [ha hb]; split.
  have [r [hr hr']] := (hg a ha).1.
  have [s [hs hs']] := (hh a hb).1.
  exists (Num.min r s); split; first by rewrite lt_min hr hs.
  move=> x hx; split.
  - by apply: hr'; apply: lt_le_trans hx _; rewrite ge_min lexx.
  - by apply: hs'; apply: lt_le_trans hx _; rewrite ge_min lexx orbT.
move=> e he.
have he2 : 0 < e / 2 by lra.
have [d1 [hd1 h1]] := (hg a ha).2 _ he2.
have [d2 [hd2 h2]] := (hh a hb).2 _ he2.
exists (Num.min d1 d2); split; first by rewrite lt_min hd1 hd2.
move=> u [hu1 hu2] hu.
have hu1' : `|u| < d1 by apply: lt_le_trans hu _; rewrite ge_min lexx.
have hu2' : `|u| < d2 by apply: lt_le_trans hu _; rewrite ge_min lexx orbT.
have e1 := h1 u hu1 hu1'.
have e2 := h2 u hu2 hu2'.
have -> : g (a + u) + h (a + u) - (g a + h a) =
  (g (a + u) - g a) + (h (a + u) - h a) by ring.
by apply: le_lt_trans (ler_normD _ _) _; rewrite (splitr e); exact: ltrD.
Qed.

(** Source for [segment_regular_scale]: supporting closure property
    for the integrands of Federer 5.2.15, p. 555. *)
Lemma segment_regular_scale (c : R) (g : R -> R) :
  segment_regular g -> segment_regular (fun t => c * g t).
Proof.
move=> [A [hA hg]]; exists A; split=> // a ha; split; first exact: (hg a ha).1.
move=> e he.
have hc1 : 0 < `|c| + 1 by have := normr_ge0 c; lra.
have he' : 0 < e / (`|c| + 1) by rewrite divr_gt0.
have [d [hd h]] := (hg a ha).2 _ he'.
exists d; split=> // u hu hud.
have hlt := h u hu hud; rewrite ltr_pdivlMr // in hlt.
rewrite -mulrBr normrM; apply: le_lt_trans _ hlt; rewrite mulrC.
by apply: ler_wpM2l; [exact: normr_ge0|rewrite lerDl ler01].
Qed.

(** Source for [segment_regular_const]: supporting closure property
    for the integrands of Federer 5.2.15, p. 555. *)
Lemma segment_regular_const (c : R) : segment_regular (fun _ => c).
Proof.
exists (fun _ => True); split=> // a _; split.
  by exists 1; split=> //; exact: ltr01.
move=> e he; exists 1; split; first exact: ltr01.
by move=> u _ _; rewrite subrr normr0.
Qed.

(** Source for [segment_regular_sub]: supporting closure property
    for the integrands of Federer 5.2.15, p. 555. *)
Lemma segment_regular_sub (g h : R -> R) :
  segment_regular g -> segment_regular h ->
  segment_regular (fun t => g t - h t).
Proof.
move=> hg hh.
have := segment_regular_add hg (segment_regular_scale (-1) hh).
have -> : (fun t => g t + -1 * h t) = (fun t => g t - h t).
  by apply: funext=> t; rewrite mulN1r.
by [].
Qed.

(** Source for [segment_average_add]: the average is additive,
    Federer 5.2.15, p. 555, from 2.5.17, p. 111. *)
Lemma segment_average_add (g h : R -> R) :
  segment_regular g -> segment_regular h ->
  segment_average (fun t => g t + h t) = segment_average g + segment_average h.
Proof.
move=> hg hh.
apply: segment_average_unique; first exact: segment_regular_add.
apply: normed_stieltjes_integral_add; [exact: hN|exact: segment_averageP..].
Qed.

(** Source for [segment_average_scale]: the average is homogeneous,
    Federer 5.2.15, p. 555, from 2.5.17, p. 111. *)
Lemma segment_average_scale (c : R) (g : R -> R) :
  segment_regular g ->
  segment_average (fun t => c * g t) = c * segment_average g.
Proof.
move=> hg.
apply: segment_average_unique; first exact: segment_regular_scale.
exact: (normed_stieltjes_integral_scale hN c (segment_averageP hg)).
Qed.

(** Source for [segment_average_const]: the average of a constant,
    Federer 5.2.15, p. 555. *)
Lemma segment_average_const (c : R) : segment_average (fun _ => c) = c.
Proof.
apply: segment_average_unique; first exact: segment_regular_const.
have h :=
  @normed_stieltjes_integral_constant R R^o N hN (fun t => t) 0 1 c ler01.
by rewrite subr0 scale1r in h.
Qed.

(** Source for [segment_average_sub]: supporting difference law for
    the averages of Federer 5.2.15, p. 555. *)
Lemma segment_average_sub (g h : R -> R) :
  segment_regular g -> segment_regular h ->
  segment_average (fun t => g t - h t) = segment_average g - segment_average h.
Proof.
move=> hg hh.
have hh' := segment_regular_scale (-1) hh.
rewrite -[segment_average h]mul1r -mulNr -(segment_average_scale _ hh).
rewrite -(segment_average_add hg hh').
by apply: segment_average_ext=> t _; rewrite mulN1r.
Qed.

(** Source for [segment_average_bound]: the average is bounded by a
    bound of |g| on [0, 1], Federer 5.2.15, p. 556, from the
    inequality of 2.5.17, p. 111. *)
Lemma segment_average_bound (g : R -> R) (M : R) :
  segment_regular g -> (forall t, 0 <= t <= 1 -> `|g t| <= M) ->
  `|segment_average g| <= M.
Proof.
move=> hg hM.
have hc := segment_regular_clamp_continuous hg.
have h := @stieltjes_integral_bound R (fun t : R => t) hId
  (fun t => g (segment_clamp t)) 0 1 M hc ler01
  (fun x _ => hM _ (segment_clamp_range x)).
have hv := @monotone_total_variation R (fun t : R => t)
  (@identity_nondecreasing R) 0 1 ler01.
by rewrite hv subr0 mulr1 in h.
Qed.

(** Source for [segment_average_dist]: the averages of two functions
    differ by at most a bound of their difference on [0, 1],
    Federer 5.2.15, p. 556. *)
Lemma segment_average_dist (g h : R -> R) (M : R) :
  segment_regular g -> segment_regular h ->
  (forall t, 0 <= t <= 1 -> `|g t - h t| <= M) ->
  `|segment_average g - segment_average h| <= M.
Proof.
move=> hg hh hM; rewrite -segment_average_sub //.
by apply: segment_average_bound=> //; exact: segment_regular_sub.
Qed.
End SegmentAverage.
