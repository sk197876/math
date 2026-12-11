(** Federer (1969), 4.2.3, p. 399: the locally Lipschitzian
    retraction psi of R^m minus an interior point w onto the
    boundary of the open box W={x:a_i<x_i<b_i}, "see the proof
    of 3.2.35". The retraction is the radial projection
    psi(x)=w+nu(x-w)^{-1}(x-w) along the gauge nu of W-w.
    Proved here: the gauge laws, nu(x-w)<1 iff x in W,
    nu(x-w)<=1 iff x in Clos W, the Lipschitz constant
    (1+mD/delta)/c of psi on the region {x:nu(x-w)>=c}, and
    a globally Lipschitzian truncation psi_c agreeing with
    psi on that region and fixing Bdry W. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra ring.
From Federer Require Import RealNormUP NormMetric InnerNorm
  HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanCoordinateHom EuclideanCoordinateMetric EuclideanCoordinateTopology
  LipschitzUP LipschitzBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [box_boundary_gauge]: the gauge
    nu(v)=max_i max(v_i/(b_i-w_i),-v_i/(w_i-a_i)) of the box
    W-w, used for the retraction of Federer 4.2.3, p. 399. *)
Definition box_boundary_gauge (R : realType) m (a b w v : R_n R m) : R :=
  \big[Num.max/0]_(i < m) Num.max (v i / (b i - w i)) (- v i / (w i - a i)).

(** Source for [box_boundary_retraction]: the radial retraction
    psi(x)=w+nu(x-w)^{-1}(x-w) of R^m minus {w} onto Bdry W,
    Federer 4.2.3, p. 399. At x=w the formula gives w. *)
Definition box_boundary_retraction (R : realType) m (a b w : R_n R m)
    (x : R_n R m) : R_n R m :=
  w + (box_boundary_gauge a b w (x - w))^-1 *: (x - w).

(** Source for [box_boundary_truncated_retraction]: the
    truncation psi_c(x)=w+max(nu(x-w),c)^{-1}(x-w); it equals
    psi on {x:nu(x-w)>=c} and is Lipschitzian on all of R^m,
    as used for Federer 4.2.3, p. 399. *)
Definition box_boundary_truncated_retraction (R : realType) m
    (a b w : R_n R m) (c : R) (x : R_n R m) : R_n R m :=
  w + (Num.max (box_boundary_gauge a b w (x - w)) c)^-1 *: (x - w).

Section BoxBoundaryRetraction.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hN).
Variables a b w : X.
Hypothesis haw : forall i, a i < w i.
Hypothesis hwb : forall i, w i < b i.
Local Notation nu := (box_boundary_gauge a b w).
Implicit Types (v x y : X) (t c : R) (i : 'I_m).

Let box_boundary_scale_difference (w0 v v' : X) (s t : R) :
  w0 + s *: v - (w0 + t *: v') = s *: (v - v') + (s - t) *: v'.
Proof.
rewrite scalerBr scalerBl opprD addrACA subrr add0r.
by rewrite addrA subrK.
Qed.

Let hb i : 0 < b i - w i.
Proof. by rewrite subr_gt0. Qed.

Let ha i : 0 < w i - a i.
Proof. by rewrite subr_gt0. Qed.

(** Source for [box_boundary_gauge_ge0]: nu>=0, Federer 4.2.3,
    p. 399. *)
Lemma box_boundary_gauge_ge0 v : 0 <= nu v.
Proof.
rewrite /box_boundary_gauge.
elim/big_ind: _=> [|x y hx hy|i _]; first exact: lexx.
- by rewrite le_max hx.
- rewrite le_max; apply/orP.
  case: (lerP 0 (v i))=> hv; [left|right].
  + exact: divr_ge0 hv (ltW (hb i)).
  + by apply: divr_ge0 (ltW (ha i)); rewrite oppr_ge0 ltW.
Qed.

(** Source for [box_boundary_gauge_coordinate]: each coordinate
    obeys v_i<=nu(v)(b_i-w_i) and -v_i<=nu(v)(w_i-a_i),
    Federer 4.2.3, p. 399. *)
Lemma box_boundary_gauge_coordinate v i :
  v i <= nu v * (b i - w i) /\ - v i <= nu v * (w i - a i).
Proof.
have h := @le_bigmax _ _ _ 0 (fun i : 'I_m =>
  Num.max (v i / (b i - w i)) (- v i / (w i - a i))) i.
rewrite ge_max in h; case/andP: h=> h1 h2.
by split; rewrite -ler_pdivrMr.
Qed.

(** Source for [box_boundary_gauge_le]: nu(v)<=t as soon as
    t>=0 and every coordinate obeys the two bounds, Federer
    4.2.3, p. 399. *)
Lemma box_boundary_gauge_le v t : 0 <= t ->
  (forall i, v i <= t * (b i - w i) /\ - v i <= t * (w i - a i)) ->
  nu v <= t.
Proof.
move=> ht hv; apply: bigmax_le=> // i _; rewrite ge_max.
by have [h1 h2] := hv i; rewrite !ler_pdivrMr ?h1 ?h2.
Qed.

(** Source for [box_boundary_gauge_lt1]: nu(x-w)<1 iff x lies
    in the open box W, Federer 4.2.3, p. 399. *)
Lemma box_boundary_gauge_lt1 x : nu (x - w) < 1 <-> forall i, a i < x i < b i.
Proof.
split.
- move=> /bigmax_ltP [_ h] i; have := h i isT; rewrite gt_max.
  have hbi := hb i; have hai := ha i.
  rewrite !ltr_pdivrMr // !mul1r !ffunE=> /andP [h1 h2].
  by apply/andP; split; lra.
- move=> hx; apply/bigmax_ltP; split=> [|i _]; first exact: ltr01.
  have hbi := hb i; have hai := ha i.
  have /andP [h1 h2] := hx i.
  by rewrite gt_max !ltr_pdivrMr // !mul1r !ffunE; apply/andP; split; lra.
Qed.

(** Source for [box_boundary_gauge_le1]: nu(x-w)<=1 iff x lies
    in the closed box Clos W, Federer 4.2.3, p. 399. *)
Lemma box_boundary_gauge_le1 x :
  nu (x - w) <= 1 <-> forall i, a i <= x i <= b i.
Proof.
split.
- move=> /bigmax_leP [_ h] i; have := h i isT; rewrite ge_max.
  have hbi := hb i; have hai := ha i.
  rewrite !ler_pdivrMr // !mul1r !ffunE=> /andP [h1 h2].
  by apply/andP; split; lra.
- move=> hx; apply/bigmax_leP; split=> [|i _]; first exact: ler01.
  have hbi := hb i; have hai := ha i.
  have /andP [h1 h2] := hx i.
  by rewrite ge_max !ler_pdivrMr // !mul1r !ffunE; apply/andP; split; lra.
Qed.

(** Source for [box_boundary_gaugeZ]: nu(tv)=t nu(v) for t>=0,
    Federer 4.2.3, p. 399. *)
Lemma box_boundary_gaugeZ t v : 0 <= t -> nu (t *: v) = t * nu v.
Proof.
move=> ht; rewrite /box_boundary_gauge.
rewrite (big_morph (fun r => t * r) (fun p q : R => maxr_pMr p q ht) (mulr0 t)).
apply: eq_bigr=> i _; rewrite maxr_pMr // !ffunE.
by rewrite !mulrA mulrN.
Qed.

(** Source for [box_boundary_coordinate_le_norm]: |v_i|<=|v| for
    the Euclidean norm, supporting Federer 4.2.3, p. 399. *)
Lemma box_boundary_coordinate_le_norm (v : X) i : `|v i| <= N v.
Proof.
have h := euclidean_coordinate_bound v i.
by rewrite euclidean_coordinate_unit_norm mulr1 in h.
Qed.

(** Source for [box_boundary_norm_coordinate_sum]: |v|<=sum_i|v_i|,
    supporting Federer 4.2.3, p. 399. *)
Lemma box_boundary_norm_coordinate_sum (v : X) : N v <= \sum_i `|v i|.
Proof.
rewrite -{1}(euclidean_coordinate_expansion v).
apply: le_trans (real_seminorm_sum hN.1 _) _.
apply: ler_sum=> i _.
by rewrite (real_seminorm_scale hN.1) euclidean_coordinate_unit_norm mulr1.
Qed.

Section Constants.
Variables delta D : R.
Hypothesis hdelta : 0 < delta.
Hypothesis hdeltab : forall i, delta <= b i - w i.
Hypothesis hdeltaa : forall i, delta <= w i - a i.
Hypothesis hDb : forall i, b i - w i <= D.
Hypothesis hDa : forall i, w i - a i <= D.

(** Source for [box_boundary_gauge_lipschitz]: nu(v)<=nu(v')+|v-v'|/delta,
    so nu is Lipschitzian with constant 1/delta, Federer 4.2.3,
    p. 399. *)
Lemma box_boundary_gauge_lipschitz v (v' : X) :
  nu v <= nu v' + N (v - v') / delta.
Proof.
have hd := box_boundary_coordinate_le_norm (v - v').
have hnu := box_boundary_gauge_ge0 v'.
have hq : 0 <= N (v - v') / delta.
  exact: divr_ge0 (real_seminorm_nonnegative hN.1 _) (ltW hdelta).
apply: box_boundary_gauge_le; first exact: addr_ge0.
move=> i; have [h1 h2] := box_boundary_gauge_coordinate v' i.
have hbi := hdeltab i; have hai := hdeltaa i.
have hc := hd i; rewrite !ffunE in hc.
have /andP [hl hu] : - N (v - v') <= v i - v' i <= N (v - v').
  rewrite -ler_norml; exact: hc.
have hqb : N (v - v') <= N (v - v') / delta * (b i - w i).
  rewrite mulrAC ler_pdivlMr // ler_wpM2l //.
  exact: real_seminorm_nonnegative hN.1 _.
have hqa : N (v - v') <= N (v - v') / delta * (w i - a i).
  rewrite mulrAC ler_pdivlMr // ler_wpM2l //.
  exact: real_seminorm_nonnegative hN.1 _.
by rewrite !mulrDl; split; lra.
Qed.

(** Source for [box_boundary_coordinate_gauge]: |v_i|<=D nu(v),
    supporting Federer 4.2.3, p. 399. *)
Lemma box_boundary_coordinate_gauge v i : `|v i| <= D * nu v.
Proof.
have [h1 h2] := box_boundary_gauge_coordinate v i.
have hnu := box_boundary_gauge_ge0 v.
have hb' := ler_wpM2l hnu (hDb i); have ha' := ler_wpM2l hnu (hDa i).
rewrite ler_norml mulrC; apply/andP; split; lra.
Qed.

(** Source for [box_boundary_norm_gauge]: |v|<=mD nu(v),
    supporting Federer 4.2.3, p. 399. *)
Lemma box_boundary_norm_gauge v : N v <= m%:R * D * nu v.
Proof.
apply: le_trans (box_boundary_norm_coordinate_sum v) _.
apply: le_trans (ler_sum _ (fun i _ => box_boundary_coordinate_gauge v i)) _.
by rewrite sumr_const card_ord -[_ *+ m]mulr_natl mulrA.
Qed.

(** Source for [box_boundary_max_distance]: truncation from
    below by c is 1-Lipschitzian, supporting Federer 4.2.3,
    p. 399. *)
Lemma box_boundary_max_distance (s t c : R) :
  `|Num.max s c - Num.max t c| <= `|s - t|.
Proof.
have h1 := ler_norm (s - t); have h2 := ler_norm (t - s).
rewrite distrC in h2.
by case: (leP s c)=> hs; case: (leP t c)=> ht; rewrite ler_norml;
  apply/andP; split; lra.
Qed.

(** Source for [box_boundary_truncated_retraction_lipschitz]: for
    c>0 the truncation psi_c is Lipschitzian on R^m with constant
    (1+mD/delta)/c, Federer 4.2.3, p. 399. *)
Lemma box_boundary_truncated_retraction_lipschitz c : 0 < c -> 0 <= D ->
  @is_metric_lipschitz_bound R XT XT setT
    (box_boundary_truncated_retraction a b w c)
    ((1 + m%:R * D / delta) / c).
Proof.
move=> hc hD0.
have hK : 0 <= m%:R * D := mulr_ge0 (ler0n _ _) hD0.
have hKd : 0 <= m%:R * D / delta := divr_ge0 hK (ltW hdelta).
split; first by apply: divr_ge0 (ltW hc); apply: addr_ge0 ler01 hKd.
move=> x y _ _; rewrite !real_norm_metric_distanceE.
rewrite /box_boundary_truncated_retraction.
set v := x - w; set v' := y - w.
set p := Num.max (nu v) c; set q := Num.max (nu v') c.
have hp : c <= p by rewrite /p le_max lexx orbT.
have hq : c <= q by rewrite /q le_max lexx orbT.
have hp0 : 0 < p := lt_le_trans hc hp.
have hq0 : 0 < q := lt_le_trans hc hq.
have hxy : v - v' = x - y by rewrite /v /v' opprB addrA subrK.
set e := N (x - y).
have he : 0 <= e := real_seminorm_nonnegative hN.1 _.
have hpq : `|q - p| <= e / delta.
  apply: le_trans (box_boundary_max_distance _ _ _) _.
  have h1 := box_boundary_gauge_lipschitz v v'.
  have h2 := box_boundary_gauge_lipschitz v' v.
  rewrite (real_seminorm_subtract hN.1) hxy -/e in h2.
  rewrite hxy -/e in h1.
  by rewrite ler_norml; apply/andP; split; lra.
have hv' : N v' <= m%:R * D * q.
  apply: le_trans (box_boundary_norm_gauge v') _.
  have hnq : nu v' <= q by rewrite /q le_max lexx.
  rewrite -subr_ge0 -mulrBr; apply: mulr_ge0.
    by apply: mulr_ge0 hD0; exact: ler0n.
  by rewrite subr_ge0.
rewrite box_boundary_scale_difference.
apply: le_trans (real_seminorm_triangle hN.1 _ _) _.
rewrite !(real_seminorm_scale hN.1) hxy -/e.
have hpq' : p^-1 - q^-1 = (q - p) / (p * q).
  by field; apply/andP; split; rewrite gt_eqF.
have hpqV : 0 < (p * q)^-1 by rewrite invr_gt0 mulr_gt0.
rewrite hpq' normrM (gtr0_norm hpqV) normfV (gtr0_norm hp0).
have hsecond : `|q - p| * (p * q)^-1 * N v' <= m%:R * D * e / delta / p.
  have hpq0 : 0 < p * q := mulr_gt0 hp0 hq0.
  apply: (@le_trans _ _ (e / delta / (p * q) * (m%:R * D * q))).
    apply: ler_pM.
    - by apply: divr_ge0 (ltW hpq0); exact: normr_ge0.
    - exact: real_seminorm_nonnegative hN.1 _.
    - by apply: ler_wpM2r hpq; rewrite invr_ge0 ltW.
    - exact: hv'.
  rewrite le_eqVlt; apply/orP; left; apply/eqP.
  by field; apply/and3P; split; rewrite gt_eqF.
apply: le_trans (lerD (lexx _) hsecond) _.
have -> : p^-1 * e + m%:R * D * e / delta / p =
    (1 + m%:R * D / delta) * e / p.
  by field; apply/andP; split; rewrite gt_eqF.
have hcp : p^-1 <= c^-1 by rewrite lef_pV2 ?posrE.
have hge : 0 <= (1 + m%:R * D / delta) * e.
  by apply: mulr_ge0 _ he; exact: addr_ge0 ler01 hKd.
rewrite [_ / c * _]mulrAC.
exact: ler_wpM2l hge _ _ hcp.
Qed.

(** Source for [box_boundary_gauge_positive]: nu(x-w)>0 for x<>w,
    Federer 4.2.3, p. 399. *)
Lemma box_boundary_gauge_positive x : x != w -> 0 < nu (x - w).
Proof.
move=> hx; rewrite lt_def box_boundary_gauge_ge0 andbT.
apply/eqP=> h0; move/eqP: hx; apply.
have h := box_boundary_norm_gauge (x - w); rewrite h0 mulr0 in h.
apply/eqP; rewrite -subr_eq0; apply/eqP; apply: hN.2.
by apply/eqP; rewrite eq_le h (real_seminorm_nonnegative hN.1).
Qed.
End Constants.

(** Source for [box_boundary_retraction_truncated]: psi=psi_c on
    {x:nu(x-w)>=c}, Federer 4.2.3, p. 399. *)
Lemma box_boundary_retraction_truncated c x : c <= nu (x - w) ->
  box_boundary_retraction a b w x = box_boundary_truncated_retraction a b w c x.
Proof.
by move=> hx; rewrite /box_boundary_truncated_retraction max_l.
Qed.

(** Source for [box_boundary_truncated_retraction_fixed]: psi_c is the
    identity on Bdry W={x:nu(x-w)=1} when c<=1, Federer 4.2.3,
    p. 399. *)
Lemma box_boundary_truncated_retraction_fixed c x : c <= 1 ->
  nu (x - w) = 1 -> box_boundary_truncated_retraction a b w c x = x.
Proof.
move=> hc hx; rewrite /box_boundary_truncated_retraction hx max_l //.
by rewrite invr1 scale1r addrC subrK.
Qed.

(** Source for [box_boundary_truncated_retraction_boundary]: psi_c
    maps {x:nu(x-w)>=c} into Bdry W={y:nu(y-w)=1} when c>0,
    Federer 4.2.3, p. 399. *)
Lemma box_boundary_truncated_retraction_boundary c x : 0 < c ->
  c <= nu (x - w) -> nu (box_boundary_truncated_retraction a b w c x - w) = 1.
Proof.
move=> hc hx; rewrite /box_boundary_truncated_retraction max_l //.
have hnu : 0 < nu (x - w) := lt_le_trans hc hx.
rewrite addrAC subrr add0r box_boundary_gaugeZ ?invr_ge0 ?ltW //.
by rewrite mulVf // gt_eqF.
Qed.

(** Source for [box_boundary_retraction_fixed]: psi is the identity
    on Bdry W, Federer 4.2.3, p. 399. *)
Lemma box_boundary_retraction_fixed x : nu (x - w) = 1 ->
  box_boundary_retraction a b w x = x.
Proof.
move=> hx; rewrite (box_boundary_retraction_truncated (c:=1)) ?hx //.
exact: box_boundary_truncated_retraction_fixed.
Qed.

(** Source for [box_boundary_retraction_boundary]: psi maps R^m
    minus {w} into Bdry W, Federer 4.2.3, p. 399. *)
Lemma box_boundary_retraction_boundary x : 0 < nu (x - w) ->
  nu (box_boundary_retraction a b w x - w) = 1.
Proof.
move=> hx; rewrite (box_boundary_retraction_truncated (lexx _)).
exact: box_boundary_truncated_retraction_boundary.
Qed.

(** Source for [box_boundary_retraction_lipschitz]: on the region
    {x:nu(x-w)>=c}, c>0, the retraction psi has Lipschitz constant
    (1+mD/delta)/c, whenever delta<=min(b_i-w_i,w_i-a_i) and
    max(b_i-w_i,w_i-a_i)<=D, Federer 4.2.3, p. 399. *)
Lemma box_boundary_retraction_lipschitz (delta D c : R) :
  0 < delta -> (forall i, delta <= b i - w i) ->
  (forall i, delta <= w i - a i) -> (forall i, b i - w i <= D) ->
  (forall i, w i - a i <= D) -> 0 <= D -> 0 < c ->
  @is_metric_lipschitz_bound R XT XT [set x | c <= nu (x - w)]
    (box_boundary_retraction a b w) ((1 + m%:R * D / delta) / c).
Proof.
move=> hd hdb hda hDb hDa hD hc.
have [hL hf] :=
  box_boundary_truncated_retraction_lipschitz hd hdb hda hDb hDa hc hD.
split=> // x y hx hy.
rewrite (box_boundary_retraction_truncated hx).
rewrite (box_boundary_retraction_truncated hy).
exact: hf.
Qed.
End BoxBoundaryRetraction.
