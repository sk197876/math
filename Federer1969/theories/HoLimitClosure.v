(** MK2.tex, thm:ho, proof, ll. 2938–2943, and lem:ho:tower, proof,
    ll. 2633–2640 (with Federer (1969), 5.2.2, p. 533, and 5.2.1,
    p. 532): bounds of the scaled norm [ho_scaled_norm] pass to
    pointwise limits.

    - [ho_scaled_norm_pointwise_limit]: if the scaled norms of g_n on K
      are at most C and g_n -> w pointwise on K, then the scaled norm
      of w on K is at most C;
    - [ho_scaled_norm_limit]: the same under compact-uniform
      convergence on an open set containing K. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal ereal topology lra ring.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealPower HolderConstant HolderConstantCalculus
  EllipticDistributionLimitUP HoStatement HoScaledNormLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoLimitClosure.
Variables (R : realType) (T W : metricType R) (N : W -> R).
Hypothesis hN : forall a b : W, N a <= N b + mdist a b.

(** Source for [ho_scaled_norm_point]: MK2 mr:H:cited, l. 2290: a
    bound C of the scaled norm gives |v(x0)| + t^delta h_delta(v|K)
    <= C for every x0 in K. *)
Lemma ho_scaled_norm_point (v : T -> W) (K : set T) (t delta C : R)
    (x0 : T) :
  K x0 -> (ho_scaled_norm N v K t delta <= C%:E)%E ->
  ((N (v x0))%:E + (real_power t delta)%:E * holder_constant K v delta
    <= C%:E)%E.
Proof.
move=> hx0; apply: le_trans; rewrite /ho_scaled_norm; apply: leeD=> //.
by apply: ereal_sup_ubound; exists x0.
Qed.

(** Source for [ho_scaled_norm_pointwise_limit]: MK2 thm:ho, proof,
    ll. 2938–2943: the supremum and the Hölder constant of a pointwise
    limit are controlled by the uniform bound C of the scaled norms. *)
Lemma ho_scaled_norm_pointwise_limit (g : nat -> T -> W) (w : T -> W)
    (K : set T) (t delta C : R) :
  0 < t ->
  (forall x, K x -> forall e : R, 0 < e -> exists n0, forall n,
    (n0 <= n)%N -> mdist (w x) (g n x) < e) ->
  (forall n, (ho_scaled_norm N (g n) K t delta <= C%:E)%E) ->
  (ho_scaled_norm N w K t delta <= C%:E)%E.
Proof.
move=> ht hlim hC.
have hP : 0 < real_power t delta := real_power_strictly_positive delta ht.
have hP0 : real_power t delta != 0 by rewrite gt_eqF.
(* a single index for finitely many points *)
have hpts (x0 x y : T) e : K x0 -> K x -> K y -> 0 < e ->
    exists n, mdist (w x0) (g n x0) < e /\ mdist (w x) (g n x) < e /\
      mdist (w y) (g n y) < e.
  move=> h0 hx hy he.
  have [n0 hn0] := hlim x0 h0 e he; have [n1 hn1] := hlim x hx e he.
  have [n2 hn2] := hlim y hy e he.
  exists (maxn n0 (maxn n1 n2)); split; first by apply: hn0; rewrite leq_maxl.
  split; first by apply: hn1; rewrite leq_max leq_maxl orbT.
  by apply: hn2; rewrite leq_max leq_maxr !orbT.
(* the bound at a point x0 of K *)
have hbound x0 : K x0 ->
    is_holder_bound K w delta ((C - N (w x0)) / real_power t delta).
  move=> h0.
  have hgn n : is_holder_bound K (g n) delta
      ((C - N (g n x0)) / real_power t delta).
    apply: holder_constant_finite_bound.
    have hpt := ho_scaled_norm_point h0 (hC n).
    move: hpt (holder_constant_nonnegative K (g n) delta).
    case: (holder_constant K (g n) delta)=> [H| |] //; last first.
      by rewrite gt0_muley ?lte_fin // addey.
    rewrite -!EFinM -EFinD !lee_fin=> hpt _.
    by rewrite ler_pdivlMr // mulrC lerBrDl.
  have hge e : 0 < e -> - e <= C - N (w x0).
    move=> he; have [n [hn _]] := hpts x0 x0 x0 e h0 h0 h0 he.
    have [h1 _] := hgn n.
    have h2 : N (w x0) <= N (g n x0) + e.
      by apply: le_trans (hN (w x0) (g n x0)) _; rewrite lerD2l ltW.
    move: h1; rewrite pmulr_lge0 ?invr_gt0 // subr_ge0=> h1.
    have h3 : N (w x0) <= C + e by apply: le_trans h2 _; rewrite lerD2r.
    lra.
  split.
    apply: divr_ge0; last exact: ltW.
    by apply/ler_addgt0Pr=> e he; have := hge e he; lra.
  move=> x y hx hy.
  apply/ler_addgt0Pr=> e he.
  pose d := real_power (mdist x y) delta.
  have hd0 : 0 <= d := real_power_nonnegative _ _.
  pose e1 := e / (2 + d / real_power t delta).
  have hden : 0 < 2 + d / real_power t delta.
    by rewrite ltr_wpDr // divr_ge0 // ltW.
  have he1 : 0 < e1 by rewrite divr_gt0.
  have [n [hn0 [hnx hny]]] := hpts x0 x y e1 h0 hx hy he1.
  have [_ hgnb] := hgn n.
  have hxy := hgnb x y hx hy.
  have hN0 : C - N (g n x0) <= C - N (w x0) + e1.
    by have := hN (w x0) (g n x0); lra.
  have htri : mdist (w x) (w y) <=
      mdist (w x) (g n x) + mdist (g n x) (g n y) + mdist (g n y) (w y).
    apply: le_trans (metric_triangle (w x) (g n y) (w y)) _.
    by rewrite lerD2r; exact: metric_triangle.
  apply: le_trans htri _.
  rewrite (metric_sym (g n y)).
  apply: le_trans (_ : e1 + (C - N (w x0) + e1) / real_power t delta * d +
      e1 <= _).
    apply: lerD; last exact: ltW.
    apply: lerD; first exact: ltW.
    apply: le_trans hxy _; apply: ler_wpM2r=> //.
    by apply: ler_wpM2r; [rewrite invr_ge0 ltW|].
  have -> : e1 + (C - N (w x0) + e1) / real_power t delta * d + e1 =
      (C - N (w x0)) / real_power t delta * d +
      e1 * (2 + d / real_power t delta).
    by rewrite /= mulrDl; field.
  by rewrite lerD2l /e1 mulfVK ?gt_eqF.
(* the Hölder constant of w is finite *)
have [H [hH hH0]] : exists H : R,
    holder_constant K w delta = H%:E /\ 0 <= H.
  have hle : exists c : R, (holder_constant K w delta <= c%:E)%E.
    have [[x0 h0]|hK0] := pselect (exists x0, K x0).
      by exists ((C - N (w x0)) / real_power t delta);
        exact: holder_constant_least_finite (hbound x0 h0).
    exists 0; apply: holder_constant_least_finite; split=> // x y hx.
    by exfalso; apply: hK0; exists x.
  have [c hc] := hle.
  move: hc (holder_constant_nonnegative K w delta).
  case: (holder_constant K w delta)=> // H _ hH.
  by exists H; rewrite -lee_fin.
rewrite /ho_scaled_norm hH -EFinM.
rewrite (_ : C%:E = (C - real_power t delta * H)%:E +
  (real_power t delta * H)%:E); last by rewrite -EFinD subrK.
apply: leeD=> //; apply: ge_ereal_sup=> _ [x0 h0 <-]; rewrite lee_fin.
have := holder_constant_least_finite (hbound x0 h0); rewrite hH lee_fin.
rewrite ler_pdivlMr // => h.
have : real_power t delta * H = H * real_power t delta by rewrite mulrC.
lra.
Qed.

(** Source for [ho_scaled_norm_limit]: MK2 thm:ho, proof, ll.
    2938–2943, and lem:ho:tower, proof, l. 2633: under compact-uniform
    convergence g_n -> w on U, a uniform bound C of the scaled norms of
    g_n on K, K contained in U, bounds the scaled norm of w on K. *)
Lemma ho_scaled_norm_limit (U K : set T) (g : nat -> T -> W) (w : T -> W)
    (t delta C : R) :
  0 < t -> K `<=` U ->
  elliptic_compact_uniform_limit_on U g w ->
  (forall n, (ho_scaled_norm N (g n) K t delta <= C%:E)%E) ->
  (ho_scaled_norm N w K t delta <= C%:E)%E.
Proof.
move=> ht hKU hlim; apply: ho_scaled_norm_pointwise_limit=> // x hx e he.
have hc : compact [set x] by exact: compact_set1.
have hxU : [set x] `<=` U by move=> y ->; exact: hKU.
have [n0 _ hn0] := hlim [set x] hc hxU e he.
by exists n0=> n hn; exact: hn0 n hn x erefl.
Qed.
End HoLimitClosure.
