(** Giusti (2003), section 10.2, pp. 355–357. The centred
    half-cube has one normal interval of length r and n tangential
    intervals of length 2r. Its Euclidean radius bound supplies the
    geometric factor in (10.23)–(10.24). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  InnerMetric InnerNorm InnerConvex HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNormedTopology InnerNormTopologyAdapters EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  MeasureUP MeasureRestriction BorelRegularMeasureUP TopologicalBorel.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCube.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation low r i := (if i == ord0 then 0 else -r).

Definition giusti_10_7_half_cube (r : R) : set E :=
  [set x | forall i : 'I_m, low r i < x i < r].
Local Notation Q := giusti_10_7_half_cube.

Lemma giusti_10_7_half_cube_open r : open (Q r).
Proof.
pose p i (x : E) := (x i : R^o).
pose W i := p i @^-1` `](low r i), r[.
have hW i : open (W i).
  have hCont : continuous (p i) := @euclidean_coordinate_continuous R m i.
  have hOpen : @open R^o [set t : R^o | t \in `](low r i), r[] by apply: interval_open.
  exact: (@continuousP E R^o (p i)).1 hCont _ hOpen.
rewrite openE=> x hx.
have e : Q r = [set z : E | forall i : 'I_m, W i z].
  apply/seteqP; split=> z hz i; have h := hz i.
  - change (is_true (z i \in `](low r i), r[)); by rewrite in_itv.
  change (is_true (z i \in `](low r i), r[)) in h.
  by rewrite in_itv in h.
rewrite e.
apply: (@filter_forall E [the finType of 'I_m] W (nbhs x) (nbhs_filter x))=> i.
have h := hW i; rewrite openE in h; apply: h.
by have h0 := hx; rewrite e in h0; exact: h0 i.
Qed.

Lemma giusti_10_7_half_cube_interior r x : Q r x -> norm_domain_interior NX (Q r) x.
Proof.
move=> hx.
apply: (@norm_domain_interior_neighbourhood R X NX GX (Q r) x).2.
have hO := @giusti_10_7_half_cube_open r.
have hNT : open (Q r : set T) := (@inner_norm_openP R X _ hX (Q r)).1 hO.
exact: open_nbhs_nbhs (conj hNT hx).
Qed.

Lemma giusti_10_7_half_cube_convex r : is_inner_convex (Q r).
Proof.
move=> x y hx hy t ht ht1 i.
have /andP[hxl hxu] := hx i.
have /andP[hyl hyu] := hy i.
rewrite !ffunE.
change (is_true (low r i < (1-t)*x i+t*y i < r)).
case: (eqVneq t 0)=> [->|ht0]; first by rewrite subr0 mul1r mul0r addr0 hxl hxu.
have htP : 0 < t by rewrite lt_neqAle eq_sym ht0 ht.
have htN : 0 <= 1-t by rewrite subr_ge0.
apply/andP; split.
- have h1 := @ler_wpM2l R (1-t) htN _ _ (ltW hxl).
  have h2 : t*low r i < t*y i by rewrite (ltr_pM2l htP).
  have h3 := ler_ltD h1 h2; nra.
have h1 := @ler_wpM2l R (1-t) htN _ _ (ltW hxu).
have h2 : t*y i < t*r by rewrite (ltr_pM2l htP).
have h3 := ler_ltD h1 h2; nra.
Qed.

Lemma giusti_10_7_half_cube_nested r s : r <= s -> Q r `<=` Q s.
Proof.
move=> hrs x hx i; have /andP[hl hu] := hx i; apply/andP; split; last exact: lt_le_trans hu hrs.
case e: (i == ord0) in hl *=> //.
have hN : -s <= -r by rewrite lerN2.
exact: le_lt_trans hN hl.
Qed.

Theorem giusti_10_7_half_cube_volume r : 0 < r ->
  measure_measurable Leb (Q r) /\ Leb (Q r) = (r*(2*r)^+n)%:E.
Proof.
move=> hr.
split.
- exact: (@borel_regular_borel_measurable R E Leb (@euclidean_lebesgue_is_measure R m)
    (@euclidean_lebesgue_borel_regular R m) (Q r) (open_borel_set (@giusti_10_7_half_cube_open r))).
rewrite /giusti_10_7_half_cube (@euclidean_open_box R m (fun i => low r i) (fun _ => r)); last first.
  by move=> i; case: (i == ord0); have := hr; lra.
congr (_%:E).
rewrite big_ord_recl eqxx subr0.
congr (r*_).
transitivity (\prod_(i < n) (2*r)).
- by apply: eq_bigr=> i _; rewrite lift_eqF opprK mulrDl !mul1r.
by rewrite prodr_const card_ord.
Qed.

Theorem giusti_10_7_half_cube_radius r : 0 < r ->
  forall x, Q r x -> NX x <= Num.sqrt (m%:R)*r.
Proof.
move=> hr x hx.
have hCoord i : `|x i| <= r.
  have /andP[hl hu] := hx i.
  rewrite ler_norml; apply/andP; split; last exact: ltW hu.
  case: (i == ord0) in hl *; last exact: ltW hl.
  have hN : -r <= 0 by rewrite oppr_le0 ltW.
  exact: le_trans hN (ltW hl).
have hR := mulr_ge0 (sqrtr_ge0 (m%:R : R)) (ltW hr).
rewrite -(ler_sqr (inner_norm_nonnegative hX x) hR) exprMn sqr_sqrtr ?ler0n //.
rewrite inner_norm_sqr /euclidean_inner_product.
have eSum : m%:R*r^+2 = \sum_(i < m) r^+2 by rewrite sumr_const card_ord; exact: (mulr_natl (r^+2) m).
rewrite eSum.
apply: ler_sum=> i _.
have h : `|x i|^+2 <= r^+2 by rewrite (ler_sqr (normr_ge0 _) (ltW hr)); exact: hCoord.
rewrite -normrX (ger0_norm (sqr_ge0 (x i))) in h.
by rewrite -expr2.
Qed.
End BoundaryHalfCube.
