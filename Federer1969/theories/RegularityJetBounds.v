(** Federer (1969), 5.2.15, p. 555: the numbers alpha_p and the
    Lipschitz bounds Lip(D^p G | W) <= alpha_(p+1) of p. 556 on a
    convex set W. A function f of class n on A has continuous
    differentials D^p f, p <= n, of 3.1.11, pp. 218–220. On a convex
    subset W of A on which ||D^(p+1) f|| <= alpha, the mean value
    estimate of 2.2.7, p. 64, gives ||D^p f(z) - D^p f(z')|| <=
    alpha |z - z'|. Near a point z0 of A the norms ||D^p f|| are
    bounded and D^p f is close to D^p f(z0). The results are then
    stated for the integrand G of 5.2.15 through regularity_first
    and regularity_second. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormClassOneUP NormClassHigherUP NormClassHigherFields
  NormHigherDifferentialUP NormHigherDifferential
  NormHigherDifferentialFields ContinuousMultilinearUP
  ContinuousMultilinearNorm MultilinearSuccessorArguments
  NormSuccessorContractionBound NormDifferentialConvexBound
  NormClassZeroTopology InnerConvex PartialFunctionUP
  PartialFunctionExtensionSealed NormRegularity ContinuousMultilinearSealed
  GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerProductUP InnerNorm HilbertFormCompactness ProductInner
  RegularityStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [regularity_finite_radius]: the minimum of finitely
    many positive radii, as in the choice of W in Federer 5.2.15,
    p. 555. *)
Lemma regularity_finite_radius (R : realType) (n : nat)
    (Pr : nat -> R -> Prop) :
  (forall p r s, 0 < s -> s <= r -> Pr p r -> Pr p s) ->
  (forall p, (p <= n)%N -> exists r, 0 < r /\ Pr p r) ->
  exists r, 0 < r /\ forall p, (p <= n)%N -> Pr p r.
Proof.
move=> hmono; elim: n=> [|n ih] h.
  have [r [hr hP]] := h 0%N (leqnn 0).
  by exists r; split=> // p; rewrite leqn0=> /eqP ->.
have [r [hr hP]] := ih (fun p hp => h p (leqW hp)).
have [s [hs hQ]] := h n.+1 (leqnn _).
have hm : 0 < Num.min r s by rewrite lt_min hr hs.
exists (Num.min r s); split=> // p; rewrite leq_eqVlt=> /orP [/eqP ->|hp].
  by apply: hmono hQ=> //; rewrite ge_min lexx orbT.
by apply: hmono (hP p hp)=> //; rewrite ge_min lexx.
Qed.

Section JetBounds.
Variable R : realType.
Variables X Y : lmodType R.
Variables (NX : X -> R) (NY : Y -> R).
Hypothesis hNX : is_real_norm NX.
Hypothesis hNY : is_real_norm NY.
Local Notation Z :=
  (fun j => @ContinuousMultilinear.space R j X Y NX NY hNX hNY).
Local Notation ev :=
  (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY hNX hNY).
Local Notation ZN :=
  (fun j => @ContinuousMultilinear.norm R j X Y NX NY hNX hNY).
Local Notation hZ :=
  (fun j => @ContinuousMultilinear.laws R j X Y NX NY hNX hNY).
Variables (A : X -> Prop) (f : X -> Y).
Local Notation J k := (@PartialFunctionExtension.value X (Z k)
  (@norm_higher_differential R X Y NX NY hNX hNY Z ev ZN hZ A f k) 0).

(** Source for [regularity_jet_bound_value]: the total representative of
    D^k f agrees with the actual value, Federer 3.1.11, pp. 218–219. *)
Lemma regularity_jet_bound_value k x z :
  has_norm_higher_differential NX ev ZN A f k x z -> J k x = z.
Proof.
move=> h.
have hg := (@norm_higher_differential_graph R X Y NX NY hNX hNY Z ev ZN hZ
  A f k x z).2 h.
exact: (@PartialFunctionExtension.laws _ _ _ 0 _ _ hg).
Qed.

(** Source for [regularity_jet_bound_fields]: for f of class n the total
    representatives J p, p <= n, are the differentials D^p f on A and
    are continuous there, Federer 3.1.11, p. 220. *)
Lemma regularity_jet_bound_fields n :
  norm_class hNX hNY A f n ->
  (forall p, (p <= n)%N -> forall a, A a ->
    has_norm_higher_differential NX ev ZN A f p a (J p a)) /\
  (forall p, (p <= n)%N -> norm_class_zero NX (ZN p) A (J p)).
Proof.
move=> hf.
have [D [hD hc]] := @norm_class_higher_fields R X Y NX NY hNX hNY Z ev ZN hZ
  A f n hf.
have hJ p a : (p <= n)%N -> A a -> J p a = D p a.
  by move=> hp ha; apply: regularity_jet_bound_value; exact: hD.
split=> p hp; first by move=> a ha; rewrite hJ //; exact: hD.
move=> a ha; have [hi hcont] := hc p hp a ha; split=> // e he.
have [d [hd hb]] := hcont e he.
exists d; split=> // h hh hs.
by rewrite !hJ //; exact: hb.
Qed.

(** Source for [regularity_jet_lipschitz]: Federer 5.2.15, p. 556,
    Lip(D^p G | W) <= alpha_(p+1), by 2.2.7, p. 64, and the
    recursion D^(p+1) f = D(D^p f) of 3.1.11, p. 219. *)
Lemma regularity_jet_lipschitz (W : set X) (n p : nat) (alpha : R) :
  norm_class hNX hNY A f n -> (p < n)%N -> W `<=` A ->
  is_inner_convex W -> 0 <= alpha ->
  (forall z, W z -> ZN p.+1 (J p.+1 z) <= alpha) ->
  forall z z', W z -> W z' -> ZN p (J p z - J p z') <= alpha * NX (z - z').
Proof.
move=> hf hp hWA hW ha hb.
have [hF _] := regularity_jet_bound_fields hf.
have hZp : is_real_norm (ZN p) :=
  continuous_multilinear_norm_is_norm hNY (hZ p).
apply: (@norm_differential_convex_bound R X (Z p) NX (ZN p) hNX hZp A W (J p)
  alpha hW ha)=> a hWa.
have hAa := hWA a hWa.
have [L [hL he]] := @norm_higher_differential_field_step_elim R X Y NX hNX Z
  ev ZN A f p (J p) a (J p.+1 a) (hF p (ltnW hp)) (hF p.+1 hp a hAa).
exists L; split=> // v.
have [C [_ [hCb hCe]]] :=
  @continuous_multilinear_successor_contraction_unit_bound R p X Y NX NY hNX
    Z ev ZN hZ.
have -> : L v = C (J p.+1 a) v.
  apply: (continuous_multilinear_extensional (hZ p))=> u.
  by rewrite he hCe.
apply: le_trans (hCb _ _) _.
apply: ler_wpM2r; first exact: (real_seminorm_nonnegative hNX.1).
exact: hb.
Qed.

(** Source for [regularity_jet_local_control]: continuity of the
    differentials D^p f, p <= n, at a point z0 of A, Federer 3.1.11,
    p. 220, used for the choice of W in 5.2.15, p. 555. *)
Lemma regularity_jet_local_control (n : nat) (z0 : X) (e : R) :
  norm_class hNX hNY A f n -> A z0 -> 0 < e ->
  exists r, 0 < r /\ (forall z, NX (z - z0) < r -> A z) /\
    forall p, (p <= n)%N -> forall z, NX (z - z0) < r ->
      ZN p (J p z - J p z0) < e.
Proof.
move=> hf hz0 he.
have [_ hC] := regularity_jet_bound_fields hf.
pose Pr p (r : R) := forall z, NX (z - z0) < r ->
  A z /\ ZN p (J p z - J p z0) < e.
have hmono p r s : 0 < s -> s <= r -> Pr p r -> Pr p s.
  by move=> _ hsr hr z hz; apply: hr; exact: lt_le_trans hz hsr.
have [r [hr hP]] := regularity_finite_radius hmono
  (fun p hp => norm_class_zero_local_control hNX (hC p hp) hz0 he).
exists r; split=> //; split.
  by move=> z hz; exact: (hP 0%N (leq0n n) z hz).1.
by move=> p hp z hz; exact: (hP p hp z hz).2.
Qed.

(** Source for [regularity_norm_ball_convex]: open balls of a norm
    are convex, as used for W in Federer 5.2.15, p. 555. *)
Lemma regularity_norm_ball_convex (z0 : X) (r : R) :
  is_inner_convex [set z | NX (z - z0) < r].
Proof.
move=> x y hx hy t ht0 ht1.
have hE : (1 - t) *: x + t *: y - z0 =
    (1 - t) *: (x - z0) + t *: (y - z0).
  by rewrite !scalerBr addrACA -opprD -scalerDl subrK scale1r.
rewrite /= hE.
apply: le_lt_trans (real_seminorm_triangle hNX.1 _ _) _.
rewrite !(real_seminorm_scale hNX.1) !ger0_norm ?subr_ge0 //.
have h1t : 0 <= 1 - t by rewrite subr_ge0.
case: (eqVneq t 0)=> [->|ht].
  by rewrite subr0 mul1r mul0r addr0.
have htp : 0 < t by rewrite lt_def ht ht0.
have h1 := ler_wpM2l h1t (ltW hx).
have h2 : t * NX (y - z0) < t * r by rewrite ltr_pM2l.
lra.
Qed.
End JetBounds.

Section RegularityJetBounds.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ZG :=
  (fun j => @ContinuousMultilinear.space R j P R^o NP NS GP GS).
Local Notation evG :=
  (fun j => @ContinuousMultilinear.evaluation R j P R^o NP NS GP GS).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation hZG :=
  (fun j => @ContinuousMultilinear.laws R j P R^o NP NS GP GS).
Local Notation jet V G j := (@regularity_integrand_jet R m k V G j).
Local Notation first := (@regularity_first R m k).
Local Notation second := (@regularity_second R m k).

(** Source for [regularity_first_bound]: |<w, DG(z)>| <=
    ||DG(z)|| |w|, Federer 3.1.11, p. 219. *)
Lemma regularity_first_bound (V : set P) (G : P -> R^o) (w z : P) :
  `|first V G w z| <= ZNG 1%N (jet V G 1%N z) * NP w.
Proof.
have hb := multilinear_operator_bound
  (continuous_multilinear_norm_laws (hZG 1%N) (jet V G 1%N z))
  [ffun j => tnth [tuple w] j].
by rewrite big_ord1 ffunE in hb.
Qed.

(** Source for [regularity_second_bound]: |<w1 o w2, D^2 G(z)>| <=
    ||D^2 G(z)|| |w1| |w2|, Federer 3.1.11, p. 219. *)
Lemma regularity_second_bound (V : set P) (G : P -> R^o) (w1 w2 z : P) :
  `|second V G w1 w2 z| <= ZNG 2%N (jet V G 2%N z) * NP w1 * NP w2.
Proof.
have hb := multilinear_operator_bound
  (continuous_multilinear_norm_laws (hZG 2%N) (jet V G 2%N z))
  [ffun j => tnth [tuple w1; w2] j].
by rewrite big_ord_recr big_ord1 !ffunE /= mulrA in hb.
Qed.

(** Source for [regularity_first_difference_bound]: the first
    differential of G is Lipschitz on W with constant alpha_2,
    Federer 5.2.15, p. 556. *)
Lemma regularity_first_difference_bound (V W : set P) (G : P -> R^o)
    (n : nat) (alpha : R) (w z z' : P) :
  norm_class GP GS V G n -> (2 <= n)%N -> W `<=` V -> is_inner_convex W ->
  0 <= alpha -> (forall y, W y -> ZNG 2%N (jet V G 2%N y) <= alpha) ->
  W z -> W z' ->
  `|first V G w z - first V G w z'| <= alpha * NP w * NP (z - z').
Proof.
move=> hG hn hWV hW ha hb hz hz'.
have hL := regularity_jet_lipschitz hG hn hWV hW ha hb hz hz'.
have hd := multilinear_operator_bound
  (continuous_multilinear_norm_laws (hZG 1%N)
    (jet V G 1%N z - jet V G 1%N z')) [ffun j => tnth [tuple w] j].
rewrite big_ord1 ffunE /= linearB in hd.
apply: le_trans hd _.
rewrite mulrAC; apply: ler_wpM2r; first exact: inner_norm_nonnegative.
exact: hL.
Qed.

(** Source for [regularity_second_difference_bound]: the second
    differential of G is Lipschitz on W with constant alpha_3,
    Federer 5.2.15, p. 556. *)
Lemma regularity_second_difference_bound (V W : set P) (G : P -> R^o)
    (n : nat) (alpha : R) (w1 w2 z z' : P) :
  norm_class GP GS V G n -> (3 <= n)%N -> W `<=` V -> is_inner_convex W ->
  0 <= alpha -> (forall y, W y -> ZNG 3%N (jet V G 3%N y) <= alpha) ->
  W z -> W z' ->
  `|second V G w1 w2 z - second V G w1 w2 z'| <=
    alpha * NP w1 * NP w2 * NP (z - z').
Proof.
move=> hG hn hWV hW ha hb hz hz'.
have hL := regularity_jet_lipschitz hG hn hWV hW ha hb hz hz'.
have hd := multilinear_operator_bound
  (continuous_multilinear_norm_laws (hZG 2%N)
    (jet V G 2%N z - jet V G 2%N z')) [ffun j => tnth [tuple w1; w2] j].
rewrite big_ord_recr big_ord1 !ffunE /= linearB in hd.
apply: le_trans hd _.
have hw : 0 <= NP w1 * NP w2 by rewrite mulr_ge0 ?inner_norm_nonnegative.
have -> : alpha * NP w1 * NP w2 * NP (z - z') =
    alpha * NP (z - z') * (NP w1 * NP w2) by ring.
by apply: ler_wpM2r; [exact: hw|exact: hL].
Qed.

(** Source for [regularity_jet_local_bounds]: Federer 5.2.15,
    p. 555, the choice of a convex neighbourhood W of z0 in V with
    finite alpha_p = sup ||D^p G|| on W for p <= n, and on which
    D^p G stays within e of D^p G(z0). *)
Lemma regularity_jet_local_bounds (V : set P) (G : P -> R^o) (n : nat)
    (z0 : P) (e : R) :
  norm_class GP GS V G n -> V z0 -> 0 < e ->
  exists r, 0 < r /\ (forall z, NP (z - z0) < r -> V z) /\
    is_inner_convex [set z | NP (z - z0) < r] /\
    forall p, (p <= n)%N -> forall z, NP (z - z0) < r ->
      ZNG p (jet V G p z - jet V G p z0) < e /\
      ZNG p (jet V G p z) <= ZNG p (jet V G p z0) + e.
Proof.
move=> hG hz0 he.
have [r [hr [hV hC]]] := regularity_jet_local_control hG hz0 he.
exists r; split=> //; split=> //; split.
  exact: regularity_norm_ball_convex GP z0 r.
move=> p hp z hz; have hd := hC p hp z hz; split=> //.
have hZp := continuous_multilinear_norm_is_norm GS (hZG p).
have -> : jet V G p z = jet V G p z0 + (jet V G p z - jet V G p z0).
  by rewrite addrC subrK.
apply: le_trans (real_seminorm_triangle hZp.1 _ _) _.
by rewrite lerD2l ltW.
Qed.

(** Source for [regularity_second_local_close]: Federer 5.2.15,
    p. 555, near z0 the second differential of G is uniformly close
    to D^2 G(z0). *)
Lemma regularity_second_local_close (V : set P) (G : P -> R^o) (n : nat)
    (z0 : P) (e : R) :
  norm_class GP GS V G n -> (2 <= n)%N -> V z0 -> 0 < e ->
  exists r, 0 < r /\ (forall z, NP (z - z0) < r -> V z) /\
    forall z w1 w2, NP (z - z0) < r ->
      `|second V G w1 w2 z - second V G w1 w2 z0| <= e * NP w1 * NP w2.
Proof.
move=> hG hn hz0 he.
have [r [hr [hV [_ hC]]]] := regularity_jet_local_bounds hG hz0 he.
exists r; split=> //; split=> // z w1 w2 hz.
have [hd _] := hC 2%N hn z hz.
have hb := multilinear_operator_bound
  (continuous_multilinear_norm_laws (hZG 2%N)
    (jet V G 2%N z - jet V G 2%N z0)) [ffun j => tnth [tuple w1; w2] j].
rewrite big_ord_recr big_ord1 !ffunE /= linearB mulrA in hb.
apply: le_trans hb _.
rewrite -!mulrA; apply: ler_wpM2r; last exact: ltW.
by rewrite mulr_ge0 ?inner_norm_nonnegative.
Qed.
End RegularityJetBounds.
