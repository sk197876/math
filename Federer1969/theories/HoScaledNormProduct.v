(** MK2.tex, mr:H:cited, ll. 2290–2300, with Federer (1969), 5.2.1,
    p. 532: the scaled norm |v|_(oo,K) + t^delta h_delta(v|K) of
    [ho_scaled_norm] for maps into inner product spaces.
    - [ho_holder_bound_product]: for a bilinear pairing beta with
      |beta(a, b)| <= C |a| |b|, sup bounds a1, b1 and Hölder bounds
      a2, b2 of u, v give the Hölder bound C (a1 b2 + a2 b1) of
      beta(u, v);
    - [ho_scaled_norm_product_bound]: in the same situation the
      scaled norm of beta(u, v) is at most
      C (a1 + t^delta a2) (b1 + t^delta b2);
    - [ho_scaled_norm_product]: the inequality (eq:hnorm:mult),
      l. 2296, scaled(beta(u, v)) <= C scaled(u) scaled(v), for finite
      scaled norms on a nonempty set and t > 0;
    - [ho_scaled_norm_scale_product]: the instance of a real factor
      times a vector-valued map (C = 1);
    - [ho_scaled_norm_add]: scaled(u + v) <= scaled(u) + scaled(v). *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal ereal topology lra ring.
From Federer Require Import InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric ScalarInnerProduct RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealPower HolderConstant HolderConstantCalculus
  HoStatement HoScaledNormLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoScaledNormProduct.
Variables (R : realType) (T : metricType R).
Variables (W1 W2 W3 : lmodType R) (B1 : W1 -> W1 -> R) (B2 : W2 -> W2 -> R)
  (B3 : W3 -> W3 -> R).
Hypotheses (h1 : is_inner_product B1) (h2 : is_inner_product B2)
  (h3 : is_inner_product B3).
Local Notation N1 := (inner_norm h1).
Local Notation N2 := (inner_norm h2).
Local Notation N3 := (inner_norm h3).
Local Notation M1 := (inner_metric_space h1).
Local Notation M2 := (inner_metric_space h2).
Local Notation M3 := (inner_metric_space h3).
Variables (beta : W1 -> W2 -> W3) (C : R).
Hypothesis beta_subl : forall a a' b, beta (a - a') b = beta a b - beta a' b.
Hypothesis beta_subr : forall a b b', beta a (b - b') = beta a b - beta a b'.
Hypothesis beta_norm : forall a b, N3 (beta a b) <= C * N1 a * N2 b.
Hypothesis C_ge0 : 0 <= C.

(** Source for [ho_holder_bound_product]: MK2 (eq:hnorm:mult), l. 2296:
    beta(u x, v x) - beta(u y, v y) =
    beta(u x, v x - v y) + beta(u x - u y, v y). *)
Lemma ho_holder_bound_product (K : set T) (u : T -> M1) (v : T -> M2)
    (delta a1 a2 b1 b2 : R) :
  0 <= a1 -> 0 <= b1 ->
  (forall x, K x -> N1 (u x) <= a1) -> is_holder_bound K u delta a2 ->
  (forall x, K x -> N2 (v x) <= b1) -> is_holder_bound K v delta b2 ->
  is_holder_bound K ((fun x => beta (u x) (v x)) : T -> M3) delta
    (C * (a1 * b2 + a2 * b1)).
Proof.
move=> ha1 hb1 hu [ha2 hhu] hv [hb2 hhv]; split.
  by apply: mulr_ge0=> //; apply: addr_ge0; exact: mulr_ge0.
move=> x y hx hy; rewrite inner_metric_distanceE.
have hE : beta (u x) (v x) - beta (u y) (v y) =
    beta (u x) (v x - v y) + beta (u x - u y) (v y).
  by rewrite beta_subl beta_subr addrA subrK.
rewrite hE; apply: le_trans (inner_norm_triangle h3 _ _) _.
set p := real_power (mdist x y) delta.
have hp : 0 <= p := real_power_nonnegative _ _.
have hdu := hhu x y hx hy; have hdv := hhv x y hx hy.
rewrite inner_metric_distanceE in hdu hdv.
rewrite !mulrDr mulrDl; apply: lerD.
  apply: le_trans (beta_norm _ _) _.
  rewrite -!mulrA; apply: ler_wpM2l=> //.
  apply: le_trans (ler_wpM2r (inner_norm_nonnegative h2 _) (hu x hx)) _.
  by apply: ler_wpM2l=> //; rewrite mulrC.
apply: le_trans (beta_norm _ _) _.
rewrite -!mulrA; apply: ler_wpM2l=> //.
apply: le_trans (ler_wpM2l (inner_norm_nonnegative h1 _) (hv y hy)) _.
rewrite mulrC [a2 * _]mulrC -mulrA; apply: ler_wpM2l=> //.
by rewrite mulrC.
Qed.

(** Source for [ho_scaled_norm_product_bound]: MK2 (eq:hnorm:mult),
    l. 2296, in terms of bounds: the scaled norm of beta(u, v) is at
    most C (a1 + t^delta a2) (b1 + t^delta b2). *)
Lemma ho_scaled_norm_product_bound (K : set T) (u : T -> M1) (v : T -> M2)
    (t delta a1 a2 b1 b2 : R) :
  0 <= a1 -> 0 <= b1 ->
  (forall x, K x -> N1 (u x) <= a1) -> is_holder_bound K u delta a2 ->
  (forall x, K x -> N2 (v x) <= b1) -> is_holder_bound K v delta b2 ->
  (@ho_scaled_norm R T M3 N3 (fun x => beta (u x) (v x)) K t delta <=
    (C * (a1 + real_power t delta * a2) * (b1 + real_power t delta * b2))%:E)%E.
Proof.
move=> ha1 hb1 hu hhu hv hhv.
have [ha2 _] := hhu; have [hb2 _] := hhv.
have hH := ho_holder_bound_product ha1 hb1 hu hhu hv hhv.
have hS x : K x -> N3 (beta (u x) (v x)) <= C * a1 * b1.
  move=> hx; apply: le_trans (beta_norm _ _) _.
  apply: ler_pM; [|exact: inner_norm_nonnegative| |exact: hv x hx].
  - by apply: mulr_ge0=> //; exact: inner_norm_nonnegative.
  - by apply: ler_wpM2l=> //; exact: hu x hx.
apply: le_trans (ho_scaled_norm_bound t (hS) (holder_constant_least_finite hH))
  _.
rewrite lee_fin; set p := real_power t delta.
have hp : 0 <= p := real_power_nonnegative _ _.
have hr : C * (a1 + p * a2) * (b1 + p * b2) - (C * a1 * b1 +
    p * (C * (a1 * b2 + a2 * b1))) = C * (p * a2) * (p * b2) by ring.
rewrite -subr_ge0 hr; apply: mulr_ge0; first exact: mulr_ge0 (mulr_ge0 _ _).
exact: mulr_ge0.
Qed.

(** Source for [ho_scaled_norm_parts]: MK2 mr:H:cited, l. 2290: a finite
    scaled norm s on a nonempty set with t > 0 splits as s = a1 +
    t^delta a2, a1 the supremum of the norms and a2 the Hölder
    constant. *)
Lemma ho_scaled_norm_parts (W : lmodType R) (B : W -> W -> R)
    (hB : is_inner_product B) (K : set T) (v : T -> inner_metric_space hB)
    (t delta s : R) (x0 : T) :
  K x0 -> 0 < t ->
  @ho_scaled_norm R T (inner_metric_space hB) (inner_norm hB) v K t delta
    = s%:E ->
  exists a1 a2 : R, 0 <= a1 /\ 0 <= a2 /\
    s = a1 + real_power t delta * a2 /\
    (forall x, K x -> inner_norm hB (v x) <= a1) /\
    is_holder_bound K v delta a2.
Proof.
move=> hx0 ht; rewrite /ho_scaled_norm.
have hP : 0 < real_power t delta.
  rewrite real_power_positive_base //.
  exact: real_exponential_positive (@RealExponential.laws R) _.
have hS0 : ((inner_norm hB (v x0))%:E <=
    ereal_sup [set (inner_norm hB (v x))%:E | x in K])%E.
  by apply: ereal_sup_ubound; exists x0.
have hSub x : K x -> ((inner_norm hB (v x))%:E <=
    ereal_sup [set (inner_norm hB (v x))%:E | x in K])%E.
  by move=> hx; apply: ereal_sup_ubound; exists x.
have hH0 := holder_constant_nonnegative K v delta.
have hHb : forall a2, holder_constant K v delta = a2%:E ->
    is_holder_bound K v delta a2.
  by move=> a2 hh; apply: holder_constant_finite_bound; rewrite hh.
move: hS0 hSub hH0 hHb.
case: (ereal_sup _)=> [a1| |];
  case: (holder_constant K v delta)=> [a2| |] hS0 hSub hH0 hHb hs //.
- move: hs; rewrite -EFinM -EFinD=> -[<-]; exists a1, a2.
  have ha1 : 0 <= a1.
    by apply: le_trans (inner_norm_nonnegative hB (v x0)) _; rewrite -lee_fin.
  split=> //; split; first by rewrite -lee_fin.
  split=> //; split; last exact: hHb.
  by move=> x hx; rewrite -lee_fin; exact: hSub.
all: by move: hs; rewrite ?gt0_muley ?lte_fin // ?addey ?addye.
Qed.

(** Source for [ho_scaled_norm_product]: MK2 (eq:hnorm:mult), l. 2296:
    scaled(beta(u, v)) <= C scaled(u) scaled(v) for finite scaled norms
    on a nonempty set, t > 0. *)
Lemma ho_scaled_norm_product (K : set T) (u : T -> M1) (v : T -> M2)
    (t delta su sv : R) (x0 : T) :
  K x0 -> 0 < t ->
  @ho_scaled_norm R T M1 N1 u K t delta = su%:E ->
  @ho_scaled_norm R T M2 N2 v K t delta = sv%:E ->
  (@ho_scaled_norm R T M3 N3 (fun x => beta (u x) (v x)) K t delta <=
    (C * su * sv)%:E)%E.
Proof.
move=> hx0 ht hu hv.
have [a1 [a2 [ha1 [_ [-> [hub hhu]]]]]] := ho_scaled_norm_parts hx0 ht hu.
have [b1 [b2 [hb1 [_ [-> [hvb hhv]]]]]] := ho_scaled_norm_parts hx0 ht hv.
exact: ho_scaled_norm_product_bound.
Qed.
End HoScaledNormProduct.

Section HoScaledNormSum.
Variables (R : realType) (T : metricType R).
Variables (W : lmodType R) (B : W -> W -> R).
Hypothesis hB : is_inner_product B.
Local Notation N := (inner_norm hB).
Local Notation MW := (inner_metric_space hB).
Local Notation hS := (scalar_inner_productP R).

(** Source for [ho_scaled_norm_add]: MK2 mr:H:cited, l. 2290, with the
    triangle inequality of Federer 1.7.1, p. 28:
    scaled(u + v) <= scaled(u) + scaled(v). *)
Lemma ho_scaled_norm_add (K : set T) (u v : T -> MW) (t delta : R) :
  (@ho_scaled_norm R T MW N ((fun x => (u x + v x)%R) : T -> MW) K t delta <=
    @ho_scaled_norm R T MW N u K t delta +
    @ho_scaled_norm R T MW N v K t delta)%E.
Proof.
rewrite /ho_scaled_norm addeACA; apply: leeD.
  apply: ge_ereal_sup=> _ [x hx <-].
  apply: le_trans (_ : ((N (u x))%:E + (N (v x))%:E <= _)%E).
    by rewrite -EFinD lee_fin; exact: inner_norm_triangle.
  by apply: leeD; apply: ereal_sup_ubound; exists x.
have hp : (0 <= (real_power t delta)%:E)%E.
  by rewrite lee_fin; exact: real_power_nonnegative.
rewrite -ge0_muleDr //; last exact: holder_constant_nonnegative.
  by apply: lee_pmul=> //; [exact: holder_constant_nonnegative|
    exact: holder_constant_add].
exact: holder_constant_nonnegative.
Qed.

(** Source for [ho_scaled_norm_scale_product]: MK2 (eq:hnorm:mult),
    l. 2296, for the pairing of a real factor and a vector:
    scaled(a v) <= scaled(a) scaled(v). *)
Lemma ho_scaled_norm_scale_product (K : set T)
    (a : T -> inner_metric_space hS) (v : T -> MW) (t delta sa sv : R)
    (x0 : T) :
  K x0 -> 0 < t ->
  @ho_scaled_norm R T (inner_metric_space hS) (inner_norm hS) a K t delta
    = sa%:E ->
  @ho_scaled_norm R T MW N v K t delta = sv%:E ->
  (@ho_scaled_norm R T MW N ((fun x => (a x *: v x)%R) : T -> MW) K t delta <=
    (sa * sv)%:E)%E.
Proof.
move=> hx0 ht ha hv.
have hb (r : R^o) (w : W) :
    N (r *: w) <= 1 * inner_norm hS r * N w.
  by rewrite inner_normZ scalar_inner_normE mul1r.
have := @ho_scaled_norm_product R T R^o W W _ _ _ hS hB hB
  (fun (r : R^o) (w : W) => r *: w) 1 (fun a a' b => scalerBl a a' b)
  (fun a b b' => scalerBr a b b') hb ler01 K a v t delta sa sv x0 hx0 ht ha
  hv.
by rewrite mul1r.
Qed.
End HoScaledNormSum.
